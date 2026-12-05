module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2202_11308.ConvergenceRate
public import Papers.arxiv_2202_11308.Defs
public import Papers.arxiv_2202_11308.GlobalConvergence
public import Papers.arxiv_2202_11308.GlobalFlows
public import Papers.arxiv_2202_11308.MinorPerm
public import Papers.arxiv_2202_11308.StableManifold
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Manifold.Instances.Stiefel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2202_11308.StiefelManifold

/-!
# Rectangular Oja Flow (`p ≤ n`, `p < n`) on the Stiefel Manifold

Formalization of Section 5.4 (, `\eqref{eq:pdODE}`) of Jian-Guo Liu and Zibu
Liu, *Convergence of Oja's online principal component flow* (`arXiv:2202.11308`), reducing the
`n × p` (`p ≤ n`) semi-decoupling Oja ODE on the Stiefel manifold `St(p, n)` (`Qᵀ Q = I_p`) to
an orthogonal `O(n)` completion `Q₁ = [Q₀, R₀]` and transferring global uniqueness, Theorem 5.1,
Theorem 5.2, and Theorem 5.3 convergence rates to the first `p` columns.

## Source correspondence

- Rectangular Stiefel bridge & `\eqref{eq:pdODE}` (Section 5.4, lines 1065–1075):
  `rectColFrameToMatrix`, `mem_stiefel_iff_transpose_mul_self`, `ojaRectUpperTri`, `ojaRectField`,
  `ojaRectField_col`, `ojaRectField_eq_ojaField`, `submatrix_id_castLE_ojaField_eq_ojaRectField`,
  `transpose_mul_self_of_hasDerivAt_ojaRectField`.
- Orthogonal completion `Q₁ = [Q₀, R₀] ∈ O(n)` & semi-decoupling uniqueness (Section 5.4,
  lines 1077–1086): `exists_orthogonalGroup_extension`, `existsUnique_ojaRectSol`, `ojaRectSol`,
  `ojaRectSol_eq_submatrix_ojaFlowSol`, `eqOn_Ici_submatrix_ojaFlowSol_of_hasDerivAt`.
- Inherited convergence & exponential rates (Section 5.4, line 1086):
  `tendsto_ojaRectSol_of_extension`, `tendsto_ojaRectSol_exists_signedPerm_cols`,
  `tendsto_of_hasDerivAt_ojaRectField`, `submatrix_ojaLimitMatrix_eq_of_extension`,
  `HasLeadingPrincipalMinorsRect`, `rectMinorPivotRatio`,
  `minorPerm_castLE_eq_of_hasLeadingPrincipalMinorsRect`, `minorPivotRatio_eq_rectMinorPivotRatio`,
  `tendsto_ojaRectSol_col_of_hasLeadingPrincipalMinorsRect`, `expConv_ojaRectSol`,
  `exists_pos_abs_sq_sub_kroneckerDelta_le_exp_rect`,
  `exists_pos_l2Norm_col_sub_sign_single_le_exp_rect`, `ojaRectExample42_nontrivial_benchmark`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2202_11308

section RectMatrixCalculus

private def rectMatrixEntryCLM {l m : ℕ} (r : Fin l) (c : Fin m) :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hsq : (M r c) ^ 2 ≤ ‖M‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        calc (M r c) ^ 2 = M r c * M r c := sq _
          _ ≤ ∑ j : Fin m, M r j * M r j :=
              Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (M r j)) (Finset.mem_univ c)
          _ ≤ ∑ i : Fin l, ∑ j : Fin m, M i j * M i j :=
              Finset.single_le_sum
                (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (M i j))
                (Finset.mem_univ r)
      change |M r c| ≤ ‖M‖
      nlinarith [sq_abs (M r c), abs_nonneg (M r c), norm_nonneg M]

private lemma rectMatrixEntryCLM_apply {l m : ℕ} (r : Fin l) (c : Fin m)
    (M : Matrix (Fin l) (Fin m) ℝ) : rectMatrixEntryCLM r c M = M r c := by rfl

private def rectMatrixTransposeCLM {l m : ℕ} :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin l) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ Matrix.transpose_add _ _
      map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ }
    1
    fun M ↦ by
      rw [one_mul]
      have hsq : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
        simpa [Matrix.transpose_apply] using
          (Finset.sum_comm (f := fun (i : Fin m) (j : Fin l) ↦ M j i * M j i))
      change ‖Mᵀ‖ ≤ ‖M‖
      nlinarith [norm_nonneg Mᵀ, norm_nonneg M]

private lemma continuous_rectMatrixEntry {l m : ℕ} (r : Fin l) (c : Fin m) :
    Continuous (fun M : Matrix (Fin l) (Fin m) ℝ ↦ M r c) :=
  (rectMatrixEntryCLM r c).continuous

private lemma continuous_rectMatrixTranspose {l m : ℕ} :
    Continuous (Matrix.transpose : Matrix (Fin l) (Fin m) ℝ → Matrix (Fin m) (Fin l) ℝ) :=
  rectMatrixTransposeCLM.continuous

private lemma rectMatrix_eq_sum_single {l m : ℕ} (M : Matrix (Fin l) (Fin m) ℝ) :
    M = ∑ r : Fin l, ∑ c : Fin m, (M r c) • Matrix.single r c (1 : ℝ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : β))
  | insert a s ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun x ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_rectMatrix_of_entries {α : Type*} [TopologicalSpace α] {l m : ℕ}
    {f : α → Matrix (Fin l) (Fin m) ℝ} (hf : ∀ r : Fin l, ∀ c : Fin m, Continuous fun x ↦ f x r c) :
    Continuous f := by
  rw [show f = fun x ↦ ∑ r : Fin l, ∑ c : Fin m, (f x r c) • Matrix.single r c (1 : ℝ) from
    funext fun x ↦ rectMatrix_eq_sum_single (f x)]
  exact continuous_sum_finset Finset.univ fun r _ ↦ continuous_sum_finset Finset.univ fun c _ ↦
    (hf r c).smul continuous_const

private lemma continuousOn_sum_finset_rect {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} (S : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α ↦ (0 : β)) s)
  | insert a S ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x from
        funext fun x ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_rectMatrix_of_entries {α : Type*} [TopologicalSpace α] {l m : ℕ}
    {s : Set α} {f : α → Matrix (Fin l) (Fin m) ℝ}
    (hf : ∀ r : Fin l, ∀ c : Fin m, ContinuousOn (fun x ↦ f x r c) s) :
    ContinuousOn f s := by
  have heq : f = fun x ↦ ∑ r : Fin l, ∑ c : Fin m, (f x r c) • Matrix.single r c (1 : ℝ) := by
    funext x; exact rectMatrix_eq_sum_single (f x)
  rw [heq]
  exact continuousOn_sum_finset_rect Finset.univ fun r _ ↦
    continuousOn_sum_finset_rect Finset.univ fun c _ ↦ (hf r c).smul continuousOn_const

private lemma continuousOn_rectMatrix_mul {α : Type*} [TopologicalSpace α] {l m k : ℕ}
    {s : Set α} {f : α → Matrix (Fin l) (Fin m) ℝ} {g : α → Matrix (Fin m) (Fin k) ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x * g x) s := by
  refine continuousOn_rectMatrix_of_entries fun r c ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact continuousOn_sum_finset_rect Finset.univ fun i _ ↦
    ((continuous_rectMatrixEntry r i).continuousOn.comp hf (Set.mapsTo_univ _ _)).mul
      ((continuous_rectMatrixEntry i c).continuousOn.comp hg (Set.mapsTo_univ _ _))

private lemma continuous_rectMatrix_mul {α : Type*} [TopologicalSpace α] {l m k : ℕ}
    {f : α → Matrix (Fin l) (Fin m) ℝ} {g : α → Matrix (Fin m) (Fin k) ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ f x * g x := by
  refine continuous_rectMatrix_of_entries fun r c ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact continuous_sum_finset Finset.univ fun i _ ↦
    ((continuous_rectMatrixEntry r i).comp hf).mul ((continuous_rectMatrixEntry i c).comp hg)

private lemma hasDerivAt_rectMatrix_iff {l m : ℕ} {f : ℝ → Matrix (Fin l) (Fin m) ℝ}
    {f' : Matrix (Fin l) (Fin m) ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ (r : Fin l) (c : Fin m), HasDerivAt (fun s ↦ f s r c) (f' r c) t := by
  constructor
  · intro hf r c
    exact (rectMatrixEntryCLM r c).hasFDerivAt.comp_hasDerivAt t hf
  · intro hf
    have heq : f = fun s ↦ ∑ r : Fin l, ∑ c : Fin m, (f s r c) • Matrix.single r c (1 : ℝ) := by
      funext s; exact rectMatrix_eq_sum_single (f s)
    have heq' : f' = ∑ r : Fin l, ∑ c : Fin m, (f' r c) • Matrix.single r c (1 : ℝ) :=
      rectMatrix_eq_sum_single f'
    rw [heq, heq']
    exact HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun c _ ↦
      (hf r c).smul_const (Matrix.single r c (1 : ℝ))

private lemma hasDerivAt_rectMatrix_mul {l m k : ℕ}
    {f : ℝ → Matrix (Fin l) (Fin m) ℝ} {g : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {f' : Matrix (Fin l) (Fin m) ℝ} {g' : Matrix (Fin m) (Fin k) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  rw [hasDerivAt_rectMatrix_iff] at hf hg ⊢
  intro r c
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hf r i).mul (hg i c)
  simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_rectMatrix_transpose {l m : ℕ}
    {f : ℝ → Matrix (Fin l) (Fin m) ℝ} {f' : Matrix (Fin l) (Fin m) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t :=
  rectMatrixTransposeCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_submatrix_castLE {n p : ℕ} (hp : p ≤ n)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {Q' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s ↦ (Q s).submatrix id (Fin.castLE hp))
      (Q'.submatrix id (Fin.castLE hp)) t := by
  rw [hasDerivAt_rectMatrix_iff]
  intro r c
  exact (hasDerivAt_matrix_iff.mp hQ) r (Fin.castLE hp c)

end RectMatrixCalculus

section RectStiefelBridge

/-- Continuous linear equivalence between `p`-frames in `EuclideanSpace ℝ (Fin n)` and
`Matrix (Fin n) (Fin p) ℝ`. -/
def rectColFrameToMatrix (n p : ℕ) :
    (Fin p → EuclideanSpace ℝ (Fin n)) ≃L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
  let e : (Fin p → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ (v j).ofLp i
      invFun := fun M j ↦ WithLp.toLp 2 (M.col j)
      left_inv := fun _ ↦ by ext j i; rfl
      right_inv := fun _ ↦ by ext i j; rfl
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp }
  { toLinearEquiv := e
    continuous_toFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap }

theorem rectColFrameToMatrix_def (n p : ℕ) (v : Fin p → EuclideanSpace ℝ (Fin n)) :
    rectColFrameToMatrix n p v = Matrix.of fun i j ↦ (v j).ofLp i := by rfl

@[simp]
theorem rectColFrameToMatrix_apply (n p : ℕ) (v : Fin p → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin p) :
    rectColFrameToMatrix n p v i j = (v j).ofLp i := by rfl

@[simp]
theorem rectColFrameToMatrix_symm_apply (n p : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    (rectColFrameToMatrix n p).symm M j = WithLp.toLp 2 (M.col j) := by rfl

/-- Gram matrix identity `(rectColFrameToMatrix n p v)ᵀ * rectColFrameToMatrix n p v` computes
columnwise inner products `⟪v i, v j⟫_ℝ`. -/
theorem transpose_rectColFrameToMatrix_mul (n p : ℕ)
    (u v : Fin p → EuclideanSpace ℝ (Fin n)) (i j : Fin p) :
    ((rectColFrameToMatrix n p u)ᵀ * rectColFrameToMatrix n p v) i j = ⟪u i, v j⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectColFrameToMatrix_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp [dotProduct]

/-- A `p`-frame `v : Fin p → EuclideanSpace ℝ (Fin n)` lies in
`TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p` iff `(rectColFrameToMatrix n p v)ᵀ * ... = 1`. -/
theorem mem_stiefel_iff_transpose_mul_self {n p : ℕ}
    (v : Fin p → EuclideanSpace ℝ (Fin n)) :
    v ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p ↔
      (rectColFrameToMatrix n p v)ᵀ * rectColFrameToMatrix n p v = 1 := by
  rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
  refine ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · ext i j
    simpa [transpose_rectColFrameToMatrix_mul, Matrix.one_apply] using h i j
  · simpa [transpose_rectColFrameToMatrix_mul, Matrix.one_apply] using
      congr_fun (congr_fun h i) j

end RectStiefelBridge

section RectOjaField

variable {n p : ℕ}

/-- Upper-triangular coupling matrix `T_p(A, Q) ∈ ℝ^{p × p}` for rectangular `Q : Matrix (Fin n)
(Fin p) ℝ`: `2 (Qᵀ A Q)_{r, c}` for `r < c`, `(Qᵀ A Q)_{r, r}` for `r = c`, `0` for `c < r`. -/
def ojaRectUpperTri (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r c ↦
    if r < c then 2 * (Qᵀ * A * Q) r c
    else if r = c then (Qᵀ * A * Q) r c
    else 0

theorem ojaRectUpperTri_def (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ) :
    ojaRectUpperTri A Q = Matrix.of fun r c ↦
      if r < c then 2 * (Qᵀ * A * Q) r c
      else if r = c then (Qᵀ * A * Q) r c
      else 0 := by rfl

@[simp]
theorem ojaRectUpperTri_apply (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ)
    (r c : Fin p) :
    ojaRectUpperTri A Q r c =
      if r < c then 2 * (Qᵀ * A * Q) r c
      else if r = c then (Qᵀ * A * Q) r c
      else 0 := by rfl

/-- `ojaRectUpperTri A Q` is upper triangular (`BlockTriangular id`). -/
theorem ojaRectUpperTri_isUpperTriangular (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) : (ojaRectUpperTri A Q).BlockTriangular id := by
  intro r c hrc
  have hlt : c < r := hrc
  simp [ojaRectUpperTri_apply, not_lt_of_gt hlt, ne_of_gt hlt]

private lemma add_transpose_ojaRectUpperTri {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (Q : Matrix (Fin n) (Fin p) ℝ) :
    ojaRectUpperTri A Q + (ojaRectUpperTri A Q)ᵀ = 2 • (Qᵀ * A * Q) := by
  have hsym : (Qᵀ * A * Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  ext r c
  have hcr : (Qᵀ * A * Q) c r = (Qᵀ * A * Q) r c := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym.eq r) c
  simp only [Matrix.add_apply, Matrix.transpose_apply, ojaRectUpperTri_apply, Matrix.smul_apply]
  rcases lt_trichotomy r c with h | rfl | h
  · simp [h, h.not_gt, h.ne']
  · simp; ring
  · simp [h, h.not_gt, h.ne', hcr]

/-- Rectangular Oja matrix vector field `G_p(A, Q) = A Q - Q T_p(A, Q)` on `ℝ^{n × p}` matching
`\eqref{eq:pdODE}`. -/
def ojaRectField (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  A * Q - Q * ojaRectUpperTri A Q

theorem ojaRectField_def (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ) :
    ojaRectField A Q = A * Q - Q * ojaRectUpperTri A Q := by rfl

/-- Columnwise form of `\eqref{eq:pdODE}`: column `j` of `ojaRectField A Q` equals
`A q_j - (q_j · A q_j) q_j - 2 ∑_{i < j} (q_i · A q_j) q_i`. -/
theorem ojaRectField_col (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) :
    (ojaRectField A Q).col j =
      A *ᵥ Q.col j - (Q.col j ⬝ᵥ (A *ᵥ Q.col j)) • Q.col j -
        (2 : ℝ) • ∑ i ∈ Finset.Iio j, (Q.col i ⬝ᵥ (A *ᵥ Q.col j)) • Q.col i := by
  rw [ojaRectField_def]
  ext r
  simp only [Matrix.col_apply, Matrix.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  have hmul : (A * Q) r j = (A *ᵥ Q.col j) r := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
  have hqAq (i : Fin p) : (Qᵀ * A * Q) i j = Q.col i ⬝ᵥ (A *ᵥ Q.col j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Matrix.col_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hQT : (Q * ojaRectUpperTri A Q) r j =
      Q r j * (Q.col j ⬝ᵥ (A *ᵥ Q.col j)) +
        ∑ i ∈ Finset.Iio j, 2 * (Q r i * (Q.col i ⬝ᵥ (A *ᵥ Q.col j))) := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : Q r j * ojaRectUpperTri A Q j j = Q r j * (Q.col j ⬝ᵥ (A *ᵥ Q.col j)) := by
      simp [ojaRectUpperTri_apply, hqAq]
    rw [hdiag]
    congr 1
    have hsub : Finset.Iio j ⊆ Finset.univ.erase j := fun i hi ↦
      Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hi), Finset.mem_univ i⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_Iio.mp hi
      simp only [ojaRectUpperTri_apply, hij, ↓reduceIte, hqAq]
      ring
    · intro i hi hni
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      have hnotlt : ¬ i < j := fun h ↦ hni (Finset.mem_Iio.mpr h)
      simp [ojaRectUpperTri_apply, hnotlt, hne]
  rw [hmul, hQT, Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.Iio j, 2 * (Q r i * (Q.col i ⬝ᵥ (A *ᵥ Q.col j))) =
      ∑ i ∈ Finset.Iio j, 2 * ((Q.col i ⬝ᵥ (A *ᵥ Q.col j)) * Q r i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- When `p = n`, `ojaRectField A Q` coincides with `ojaField A Q`. -/
theorem ojaRectField_eq_ojaField (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaRectField A Q = ojaField A Q := by
  rw [ojaField_eq_sub_mul_ojaUpperTri, ojaRectField_def]
  have hT : ojaRectUpperTri A Q = ojaUpperTri A Q := by
    ext r c
    simp [ojaRectUpperTri_apply, ojaUpperTri_apply]
  rw [hT]

/-- **Semi-decoupling property (Section 5.4)**: for `p ≤ n`, restricting `ojaField A Q` to the
first `p` columns depends solely on the first `p` columns of `Q` and equals `ojaRectField`. -/
theorem submatrix_id_castLE_ojaField_eq_ojaRectField (hp : p ≤ n)
    (A Q : Matrix (Fin n) (Fin n) ℝ) :
    (ojaField A Q).submatrix id (Fin.castLE hp) =
      ojaRectField A (Q.submatrix id (Fin.castLE hp)) := by
  ext r j
  have hc1 := congr_fun (ojaField_col A Q (Fin.castLE hp j)) r
  have hc2 := congr_fun (ojaRectField_col A (Q.submatrix id (Fin.castLE hp)) j) r
  have hcol_eq (i : Fin p) : (Q.submatrix id (Fin.castLE hp)).col i = Q.col (Fin.castLE hp i) := by
    ext x; rfl
  rw [Matrix.submatrix_apply, id_eq]
  change (ojaField A Q).col (Fin.castLE hp j) r =
    (ojaRectField A (Q.submatrix id (Fin.castLE hp))).col j r
  rw [hc1, hc2]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hcol_eq]
  congr 1
  congr 1
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < Fin.castLE hp j),
          (Q.col i ⬝ᵥ (A *ᵥ Q.col (Fin.castLE hp j))) * Q.col i r =
        ∑ i ∈ Finset.Iio j,
          (Q.col (Fin.castLE hp i) ⬝ᵥ (A *ᵥ Q.col (Fin.castLE hp j))) *
            Q.col (Fin.castLE hp i) r := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val, lt_trans (Finset.mem_filter.mp hi).2 j.is_lt⟩)
      (fun i hi ↦ Finset.mem_Iio.mpr ((Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun (i : Fin p) hi ↦
        have hij : i < j := Finset.mem_Iio.mp hi
        ⟨Fin.castLE hp i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]

private def ojaRectUpperTriPart (M : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r c ↦ if r < c then 2 * M r c else if r = c then M r c else 0

private lemma norm_ojaRectUpperTriPart_le (M : Matrix (Fin p) (Fin p) ℝ) :
    ‖ojaRectUpperTriPart M‖ ≤ 2 * ‖M‖ := by
  have hsq : ‖ojaRectUpperTriPart M‖ ^ 2 ≤ (2 * ‖M‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ by
      simp only [ojaRectUpperTriPart, Matrix.of_apply]
      split_ifs <;> nlinarith [mul_self_nonneg (M r c)]
  nlinarith [norm_nonneg (ojaRectUpperTriPart M), norm_nonneg M]

/-- Continuous dependence of `ojaRectUpperTri A` on `Q` under the Frobenius topology. -/
theorem continuous_ojaRectUpperTri (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (ojaRectUpperTri (p := p) A) := by
  refine continuous_rectMatrix_of_entries fun r c ↦ ?_
  have hQ : Continuous (fun Q : Matrix (Fin n) (Fin p) ℝ ↦ (Qᵀ * A * Q) r c) :=
    (continuous_rectMatrixEntry r c).comp
      (continuous_rectMatrix_mul
        (continuous_rectMatrix_mul continuous_rectMatrixTranspose continuous_const)
        continuous_id)
  simp only [ojaRectUpperTri_apply]
  split_ifs
  · exact continuous_const.mul hQ
  · exact hQ
  · exact continuous_const

/-- Continuous dependence of `ojaRectField A` on `Q` under the Frobenius topology. -/
theorem continuous_ojaRectField (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (ojaRectField (p := p) A) :=
  (continuous_rectMatrix_mul continuous_const continuous_id).sub
    (continuous_rectMatrix_mul continuous_id (continuous_ojaRectUpperTri A))

/-- `ojaRectField A` is locally Lipschitz on every Frobenius closed ball. -/
theorem lipschitzOnWith_closedBall_ojaRectField (A : Matrix (Fin n) (Fin n) ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (ojaRectField (p := p) A) (Metric.closedBall 0 R) := by
  let K : ℝ≥0 := ⟨‖A‖ + 6 * R ^ 2 * ‖A‖, by positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_⟩
  have hn1 : ‖Q₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hQ₁
  have hn2 : ‖Q₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hQ₂
  have hdiffM : ‖Q₁ᵀ * A * Q₁ - Q₂ᵀ * A * Q₂‖ ≤ 2 * R * ‖A‖ * ‖Q₁ - Q₂‖ := by
    have halg : Q₁ᵀ * A * Q₁ - Q₂ᵀ * A * Q₂ =
        (Q₁ - Q₂)ᵀ * A * Q₁ + Q₂ᵀ * A * (Q₁ - Q₂) := by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have ht1 : ‖(Q₁ - Q₂)ᵀ * A * Q₁‖ ≤ R * ‖A‖ * ‖Q₁ - Q₂‖ := by
      calc ‖(Q₁ - Q₂)ᵀ * A * Q₁‖ ≤ ‖(Q₁ - Q₂)ᵀ * A‖ * ‖Q₁‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖(Q₁ - Q₂)ᵀ‖ * ‖A‖) * ‖Q₁‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = ‖Q₁ - Q₂‖ * ‖A‖ * ‖Q₁‖ := by rw [Matrix.frobenius_norm_transpose]
        _ ≤ ‖Q₁ - Q₂‖ * ‖A‖ * R := by gcongr
        _ = R * ‖A‖ * ‖Q₁ - Q₂‖ := by ring
    have ht2 : ‖Q₂ᵀ * A * (Q₁ - Q₂)‖ ≤ R * ‖A‖ * ‖Q₁ - Q₂‖ := by
      calc ‖Q₂ᵀ * A * (Q₁ - Q₂)‖ ≤ ‖Q₂ᵀ * A‖ * ‖Q₁ - Q₂‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖Q₂ᵀ‖ * ‖A‖) * ‖Q₁ - Q₂‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = ‖Q₂‖ * ‖A‖ * ‖Q₁ - Q₂‖ := by rw [Matrix.frobenius_norm_transpose]
        _ ≤ R * ‖A‖ * ‖Q₁ - Q₂‖ := by gcongr
    rw [halg]
    exact (norm_add_le _ _).trans (by linarith)
  have hT_eq (Q : Matrix (Fin n) (Fin p) ℝ) :
      ojaRectUpperTri A Q = ojaRectUpperTriPart (Qᵀ * A * Q) := by
    ext r c; simp [ojaRectUpperTri_apply, ojaRectUpperTriPart]
  have hT_sub_eq : ojaRectUpperTri A Q₁ - ojaRectUpperTri A Q₂ =
      ojaRectUpperTriPart (Q₁ᵀ * A * Q₁ - Q₂ᵀ * A * Q₂) := by
    rw [hT_eq, hT_eq]
    ext r c
    simp only [ojaRectUpperTriPart, Matrix.sub_apply, Matrix.of_apply]
    split_ifs <;> ring
  have hT_diff : ‖ojaRectUpperTri A Q₁ - ojaRectUpperTri A Q₂‖ ≤ 4 * R * ‖A‖ * ‖Q₁ - Q₂‖ := by
    rw [hT_sub_eq]
    exact (norm_ojaRectUpperTriPart_le _).trans (by linarith)
  have hT1_norm : ‖ojaRectUpperTri A Q₁‖ ≤ 2 * R ^ 2 * ‖A‖ := by
    rw [hT_eq]
    have hM1 : ‖Q₁ᵀ * A * Q₁‖ ≤ R ^ 2 * ‖A‖ := by
      calc ‖Q₁ᵀ * A * Q₁‖ ≤ ‖Q₁ᵀ * A‖ * ‖Q₁‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖Q₁ᵀ‖ * ‖A‖) * ‖Q₁‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = ‖Q₁‖ * ‖A‖ * ‖Q₁‖ := by rw [Matrix.frobenius_norm_transpose]
        _ ≤ R * ‖A‖ * R := by gcongr
        _ = R ^ 2 * ‖A‖ := by ring
    exact (norm_ojaRectUpperTriPart_le _).trans (by linarith)
  have hQ_term : ‖Q₁ * ojaRectUpperTri A Q₁ - Q₂ * ojaRectUpperTri A Q₂‖ ≤
      6 * R ^ 2 * ‖A‖ * ‖Q₁ - Q₂‖ := by
    have halg : Q₁ * ojaRectUpperTri A Q₁ - Q₂ * ojaRectUpperTri A Q₂ =
        (Q₁ - Q₂) * ojaRectUpperTri A Q₁ + Q₂ * (ojaRectUpperTri A Q₁ - ojaRectUpperTri A Q₂) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hs1 : ‖(Q₁ - Q₂) * ojaRectUpperTri A Q₁‖ ≤ 2 * R ^ 2 * ‖A‖ * ‖Q₁ - Q₂‖ :=
      (Matrix.frobenius_norm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_left hT1_norm (norm_nonneg _)).trans_eq (by ring)
    have hs2 : ‖Q₂ * (ojaRectUpperTri A Q₁ - ojaRectUpperTri A Q₂)‖ ≤
        4 * R ^ 2 * ‖A‖ * ‖Q₁ - Q₂‖ :=
      (Matrix.frobenius_norm_mul _ _).trans <|
        (mul_le_mul hn2 hT_diff (norm_nonneg _) hR).trans_eq (by ring)
    rw [halg]
    exact (norm_add_le _ _).trans (by linarith)
  have hA_term : ‖A * Q₁ - A * Q₂‖ ≤ ‖A‖ * ‖Q₁ - Q₂‖ := by
    rw [← Matrix.mul_sub]
    exact Matrix.frobenius_norm_mul A (Q₁ - Q₂)
  rw [dist_eq_norm, dist_eq_norm, ojaRectField_def, ojaRectField_def,
    show (A * Q₁ - Q₁ * ojaRectUpperTri A Q₁) - (A * Q₂ - Q₂ * ojaRectUpperTri A Q₂) =
      (A * Q₁ - A * Q₂) - (Q₁ * ojaRectUpperTri A Q₁ - Q₂ * ojaRectUpperTri A Q₂) by abel]
  refine (norm_sub_le _ _).trans ?_
  calc ‖A * Q₁ - A * Q₂‖ + ‖Q₁ * ojaRectUpperTri A Q₁ - Q₂ * ojaRectUpperTri A Q₂‖
      ≤ ‖A‖ * ‖Q₁ - Q₂‖ + 6 * R ^ 2 * ‖A‖ * ‖Q₁ - Q₂‖ := add_le_add hA_term hQ_term
    _ = (K : ℝ) * ‖Q₁ - Q₂‖ := by
        change ‖A‖ * ‖Q₁ - Q₂‖ + 6 * R ^ 2 * ‖A‖ * ‖Q₁ - Q₂‖ =
          (‖A‖ + 6 * R ^ 2 * ‖A‖) * ‖Q₁ - Q₂‖
        ring

end RectOjaField

section RectInvarianceAndCompletion

variable {n p : ℕ}

/-- Every `Q : Matrix (Fin n) (Fin p) ℝ` with `Qᵀ * Q = 1` has Frobenius norm `√p`. -/
theorem norm_sq_of_transpose_mul_self {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Qᵀ * Q = 1) :
    ‖Q‖ ^ 2 = p := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hQ]
  simp [Matrix.trace]

/-- Every `Q : Matrix (Fin n) (Fin p) ℝ` with `Qᵀ * Q = 1` lies in `closedBall 0 (√p + 1)`. -/
theorem mem_closedBall_of_transpose_mul_self {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Qᵀ * Q = 1) :
    Q ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin p) ℝ) (Real.sqrt p + 1) := by
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg Q),
    norm_sq_of_transpose_mul_self hQ]
  linarith

private lemma transpose_mul_self_of_hasDerivAt_pm_ojaRectField (c : ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (hQ0 : (Q 0)ᵀ * Q 0 = 1)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (c • ojaRectField A (Q t)) t) (t : ℝ) (ht : 0 ≤ t) :
    (Q t)ᵀ * Q t = 1 := by
  let D : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ (Q s)ᵀ * Q s - 1
  have hQ_cont : ContinuousOn Q (Set.Icc 0 t) :=
    fun s hs ↦ (hQ s hs.1).continuousAt.continuousWithinAt
  have hT_cont : ContinuousOn (fun s ↦ ojaRectUpperTri A (Q s)) (Set.Icc 0 t) :=
    (continuous_ojaRectUpperTri A).continuousOn.comp hQ_cont (Set.mapsTo_univ _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hT_cont
  have hD_cont : ContinuousOn D (Set.Icc 0 t) :=
    (continuousOn_rectMatrix_mul
      (continuous_rectMatrixTranspose.continuousOn.comp hQ_cont (Set.mapsTo_univ _ _))
      hQ_cont).sub continuousOn_const
  have hD0 : D 0 = 0 := by simp [D, hQ0]
  have hD_deriv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt D
        (-(c • (D s * ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ * D s)))
        (Set.Ici s) s := by
    intro s hs
    have hprod := hasDerivAt_rectMatrix_mul (hasDerivAt_rectMatrix_transpose (hQ s hs.1))
      (hQ s hs.1)
    have hdD := hprod.sub_const (1 : Matrix (Fin p) (Fin p) ℝ)
    have hTadd := add_transpose_ojaRectUpperTri hA (Q s)
    have hQsq : (Q s)ᵀ * Q s = D s + 1 := by simp [D]
    have halg : (c • ojaRectField A (Q s))ᵀ * Q s + (Q s)ᵀ * (c • ojaRectField A (Q s)) =
        -(c • (D s * ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ * D s)) := by
      have h_inner :
          ((Q s)ᵀ * A - (ojaRectUpperTri A (Q s))ᵀ * (Q s)ᵀ) * Q s +
            (Q s)ᵀ * (A * Q s - Q s * ojaRectUpperTri A (Q s)) =
          -(D s * ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ * D s) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc ((ojaRectUpperTri A (Q s))ᵀ) (Q s)ᵀ,
          ← Matrix.mul_assoc (Q s)ᵀ (Q s), hQsq, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
          Matrix.mul_one, ← Matrix.mul_assoc (Q s)ᵀ A (Q s)]
        have h_sum : (Q s)ᵀ * A * Q s + (Q s)ᵀ * A * Q s =
            ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ := by
          simpa only [two_smul] using hTadd.symm
        calc (Q s)ᵀ * A * Q s - ((ojaRectUpperTri A (Q s))ᵀ * D s + (ojaRectUpperTri A (Q s))ᵀ) +
              ((Q s)ᵀ * A * Q s - (D s * ojaRectUpperTri A (Q s) + ojaRectUpperTri A (Q s)))
            = ((Q s)ᵀ * A * Q s + (Q s)ᵀ * A * Q s) - (ojaRectUpperTri A (Q s))ᵀ -
                ojaRectUpperTri A (Q s) -
                (D s * ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ * D s) := by abel
          _ = -(D s * ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ * D s) := by
                rw [h_sum]; abel
      rw [ojaRectField_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_mul, hA.eq, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h_inner,
        smul_neg]
    rw [halg] at hdD
    exact hdD.hasDerivWithinAt
  have hD_bound : ∀ s ∈ Set.Ico 0 t,
      ‖-(c • (D s * ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ * D s))‖ ≤
        (|c| * (2 * M)) * ‖D s‖ := by
    intro s hs
    have hTs : ‖ojaRectUpperTri A (Q s)‖ ≤ M := hM s ⟨hs.1, hs.2.le⟩
    have h1 : ‖D s * ojaRectUpperTri A (Q s)‖ ≤ M * ‖D s‖ :=
      (Matrix.frobenius_norm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_left hTs (norm_nonneg _)).trans_eq (mul_comm _ _)
    have h2 : ‖(ojaRectUpperTri A (Q s))ᵀ * D s‖ ≤ M * ‖D s‖ :=
      (Matrix.frobenius_norm_mul _ _).trans <| by
        rw [Matrix.frobenius_norm_transpose]
        exact mul_le_mul_of_nonneg_right hTs (norm_nonneg _)
    calc ‖-(c • (D s * ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ * D s))‖
        = |c| * ‖D s * ojaRectUpperTri A (Q s) + (ojaRectUpperTri A (Q s))ᵀ * D s‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * (‖D s * ojaRectUpperTri A (Q s)‖ + ‖(ojaRectUpperTri A (Q s))ᵀ * D s‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg c)
      _ ≤ |c| * (M * ‖D s‖ + M * ‖D s‖) := by gcongr
      _ = (|c| * (2 * M)) * ‖D s‖ := by ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hD_cont hD_deriv hD0 hD_bound t ⟨ht, le_refl t⟩
  exact sub_eq_zero.mp hzero

/-- Forward Stiefel invariance for `\eqref{eq:pdODE}`: if `A` is symmetric and `Q(t)` solves
`\dot Q = ojaRectField A (Q t)` on `[0, ∞)` with `Q(0)ᵀ Q(0) = I_p`, then `Q(t)ᵀ Q(t) = I_p` for
all `t ≥ 0`. -/
theorem transpose_mul_self_of_hasDerivAt_ojaRectField {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (hQ0 : (Q 0)ᵀ * Q 0 = 1)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaRectField A (Q t)) t) (t : ℝ) (ht : 0 ≤ t) :
    (Q t)ᵀ * Q t = 1 :=
  transpose_mul_self_of_hasDerivAt_pm_ojaRectField 1 hA hQ0
    (fun s hs ↦ by simpa only [one_smul] using hQ s hs) t ht

/-- **Orthonormal completion (Section 5.4)**: for `p ≤ n` and any `Q₀ : Matrix (Fin n) (Fin p) ℝ`
satisfying `Q₀ᵀ * Q₀ = 1`, there exists `Q₁ ∈ O(n)` whose first `p` columns equal `Q₀`. -/
theorem exists_orthogonalGroup_extension (hp : p ≤ n) {Q₀ : Matrix (Fin n) (Fin p) ℝ}
    (hQ₀ : Q₀ᵀ * Q₀ = 1) :
    ∃ Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ, Q₁.submatrix id (Fin.castLE hp) = Q₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := by
    simp [E]
  let v : Fin n → E := fun j ↦
    if hj : j.val < p then WithLp.toLp 2 (Q₀.col ⟨j.val, hj⟩) else 0
  let s : Set (Fin n) := {j : Fin n | j.val < p}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hj₁ : j₁.1.val < p := j₁.2
    have hj₂ : j₂.1.val < p := j₂.2
    simp only [Set.domRestrict_apply, v, hj₁, hj₂, ↓reduceDIte]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hmul : (Q₀ᵀ * Q₀) ⟨j₁.1.val, hj₁⟩ ⟨j₂.1.val, hj₂⟩ =
        (WithLp.toLp 2 (Q₀.col ⟨j₁.1.val, hj₁⟩)).ofLp ⬝ᵥ
          (WithLp.toLp 2 (Q₀.col ⟨j₂.1.val, hj₂⟩)).ofLp := by
      simp [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply]
    rw [← hmul, hQ₀]
    by_cases heq : j₁ = j₂
    · subst heq; simp
    · have hne : (⟨j₁.1.val, hj₁⟩ : Fin p) ≠ ⟨j₂.1.val, hj₂⟩ := fun h ↦
        heq (Subtype.ext (Fin.ext (congr_arg (Fin.val : Fin p → ℕ) h)))
      simp [Matrix.one_apply_ne hne, heq]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  refine ⟨colFrameToMatrix n b, (mem_orthogonalGroup_colFrameToMatrix_iff b).mpr ?_, ?_⟩
  · rw [TauCeti.mem_stiefel_iff]
    exact b.orthonormal
  · ext i j
    have hj_mem : Fin.castLE hp j ∈ s := j.is_lt
    have hbj := hb (Fin.castLE hp j) hj_mem
    have hjlt : (Fin.castLE hp j).val < p := j.is_lt
    simp only [Matrix.submatrix_apply, id_eq, colFrameToMatrix_apply, hbj, v, hjlt, ↓reduceDIte]
    rfl

end RectInvarianceAndCompletion

section RectFlowAndUniqueness

variable {n p : ℕ}

private lemma eqOn_Ici_submatrix_ojaFlowSol_aux (hp : p ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaRectField A (Q t)) t) :
    Set.EqOn Q (fun t ↦ (ojaFlowSol A hA Q₁ hQ₁ t).submatrix id (Fin.castLE hp)) (Set.Ici 0) := by
  let R : ℝ := Real.sqrt p + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_ojaRectField (p := p) A hR
  let P : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦
    (ojaFlowSol A hA Q₁ hQ₁ t).submatrix id (Fin.castLE hp)
  have hP0 : P 0 = Q₀ := by simp [P, hQ₁_sub]
  have hP_deriv (s : ℝ) : HasDerivAt P (ojaRectField A (P s)) s := by
    have hs := hasDerivAt_submatrix_castLE hp (hasDerivAt_ojaField_ojaFlowSol A hA Q₁ hQ₁ s)
    rwa [submatrix_id_castLE_ojaField_eq_ojaRectField hp] at hs
  have hP_mem (s : ℝ) : (P s)ᵀ * P s = 1 := by
    have hQtQ : (ojaFlowSol A hA Q₁ hQ₁ s)ᵀ * ojaFlowSol A hA Q₁ hQ₁ s = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
        (mem_orthogonalGroup_ojaFlowSol A hA Q₁ hQ₁ s)
    ext i j
    have hij := congr_fun (congr_fun hQtQ (Fin.castLE hp i)) (Fin.castLE hp j)
    simpa [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij
  exact fun t ht ↦ ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ ojaRectField A)
    (s := fun _ ↦ Metric.closedBall 0 R) (K := K) (a := 0) (b := t) (fun _ _ ↦ hK)
    (fun s hs ↦ (hQ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hQ s hs.1).hasDerivWithinAt)
    (fun s hs ↦ mem_closedBall_of_transpose_mul_self
      (transpose_mul_self_of_hasDerivAt_ojaRectField hA (h0 ▸ hQ₀) hQ s hs.1))
    (fun s _ ↦ (hP_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hP_deriv s).hasDerivWithinAt)
    (fun s _ ↦ mem_closedBall_of_transpose_mul_self (hP_mem s))
    (by simp [h0, hP0]) ⟨ht, le_rfl⟩

private lemma eq_submatrix_ojaFlowSol_aux (hp : p ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t : ℝ, HasDerivAt Q (ojaRectField A (Q t)) t) :
    Q = fun t ↦ (ojaFlowSol A hA Q₁ hQ₁ t).submatrix id (Fin.castLE hp) := by
  let P : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦
    (ojaFlowSol A hA Q₁ hQ₁ t).submatrix id (Fin.castLE hp)
  have hpos := eqOn_Ici_submatrix_ojaFlowSol_aux hp hA hQ₀ hQ₁ hQ₁_sub h0 (fun t _ ↦ hQ t)
  let R : ℝ := Real.sqrt p + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_ojaRectField (p := p) A hR
  have hK_neg : LipschitzOnWith K (fun M : Matrix (Fin n) (Fin p) ℝ ↦ -ojaRectField A M)
      (Metric.closedBall 0 R) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, show (-ojaRectField A x) - (-ojaRectField A y) =
      -(ojaRectField A x - ojaRectField A y) by abel, norm_neg, ← dist_eq_norm]
    exact hK.dist_le_mul x hx y hy
  let Qrev : ℝ → Matrix (Fin n) (Fin p) ℝ := fun s ↦ Q (-s)
  let Prev : ℝ → Matrix (Fin n) (Fin p) ℝ := fun s ↦ P (-s)
  have hQrev_deriv (s : ℝ) : HasDerivAt Qrev ((-1 : ℝ) • ojaRectField A (Qrev s)) s := by
    rw [hasDerivAt_rectMatrix_iff]
    intro r c
    simpa only [Qrev, zero_sub, neg_one_smul, Matrix.neg_apply, neg_mul] using
      ((hasDerivAt_rectMatrix_iff.mp (hQ (0 - s))) r c).comp_const_sub (0 : ℝ) s
  have hP_deriv (s : ℝ) : HasDerivAt P (ojaRectField A (P s)) s := by
    have hs := hasDerivAt_submatrix_castLE hp (hasDerivAt_ojaField_ojaFlowSol A hA Q₁ hQ₁ s)
    rwa [submatrix_id_castLE_ojaField_eq_ojaRectField hp] at hs
  have hPrev_deriv (s : ℝ) : HasDerivAt Prev (-ojaRectField A (Prev s)) s := by
    rw [hasDerivAt_rectMatrix_iff]
    intro r c
    simpa only [Prev, zero_sub, Matrix.neg_apply, neg_mul] using
      ((hasDerivAt_rectMatrix_iff.mp (hP_deriv (0 - s))) r c).comp_const_sub (0 : ℝ) s
  have hP_mem (s : ℝ) : (P s)ᵀ * P s = 1 := by
    have hQtQ : (ojaFlowSol A hA Q₁ hQ₁ s)ᵀ * ojaFlowSol A hA Q₁ hQ₁ s = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
        (mem_orthogonalGroup_ojaFlowSol A hA Q₁ hQ₁ s)
    ext i j
    have hij := congr_fun (congr_fun hQtQ (Fin.castLE hp i)) (Fin.castLE hp j)
    simpa [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij
  have hneg : ∀ s ≥ 0, Qrev s = Prev s := fun s hs ↦
    ODE_solution_unique_of_mem_Icc_right (v := fun _ M ↦ -ojaRectField A M)
      (s := fun _ ↦ Metric.closedBall 0 R) (K := K) (a := 0) (b := s) (fun _ _ ↦ hK_neg)
      (fun u _ ↦ (hQrev_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ by simpa only [neg_one_smul] using (hQrev_deriv u).hasDerivWithinAt)
      (fun u hu ↦ mem_closedBall_of_transpose_mul_self
        (transpose_mul_self_of_hasDerivAt_pm_ojaRectField (-1) hA (by simp [Qrev, h0, hQ₀])
          (fun w _ ↦ hQrev_deriv w) u hu.1))
      (fun u _ ↦ (hPrev_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hPrev_deriv u).hasDerivWithinAt)
      (fun u _ ↦ mem_closedBall_of_transpose_mul_self (hP_mem (-u)))
      (by simp [Qrev, Prev, h0, P, hQ₁_sub]) ⟨hs, le_rfl⟩
  funext t
  rcases le_total 0 t with ht | ht
  · exact hpos ht
  · simpa [Qrev, Prev] using hneg (-t) (neg_nonneg.mpr ht)

/-- **Global existence and uniqueness for `\eqref{eq:pdODE}` (`p ≤ n`)**: for every symmetric
`A` and every `Q₀ : Matrix (Fin n) (Fin p) ℝ` with `Q₀ᵀ * Q₀ = 1`, there exists a unique global
solution `Q : ℝ → Matrix (Fin n) (Fin p) ℝ` with `Q 0 = Q₀` and
`∀ t, HasDerivAt Q (ojaRectField A (Q t)) t`. -/
theorem existsUnique_ojaRectSol (hp : p ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1) :
    ∃! Q : ℝ → Matrix (Fin n) (Fin p) ℝ,
      Q 0 = Q₀ ∧ ∀ t : ℝ, HasDerivAt Q (ojaRectField A (Q t)) t := by
  obtain ⟨Q₁, hQ₁, hQ₁_sub⟩ := exists_orthogonalGroup_extension hp hQ₀
  let P : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦
    (ojaFlowSol A hA Q₁ hQ₁ t).submatrix id (Fin.castLE hp)
  have hP_deriv (t : ℝ) : HasDerivAt P (ojaRectField A (P t)) t := by
    have hs := hasDerivAt_submatrix_castLE hp (hasDerivAt_ojaField_ojaFlowSol A hA Q₁ hQ₁ t)
    rwa [submatrix_id_castLE_ojaField_eq_ojaRectField hp] at hs
  refine ⟨P, ⟨by simp [P, hQ₁_sub], hP_deriv⟩, ?_⟩
  rintro Q ⟨h0, hQ⟩
  exact eq_submatrix_ojaFlowSol_aux hp hA hQ₀ hQ₁ hQ₁_sub h0 hQ

/-- Canonical global solution of `\eqref{eq:pdODE}` for `p ≤ n` starting at `Q₀` with
`Q₀ᵀ * Q₀ = 1`. -/
def ojaRectSol (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hQ₀ : Q₀ᵀ * Q₀ = 1) : ℝ → Matrix (Fin n) (Fin p) ℝ :=
  (existsUnique_ojaRectSol hp hA hQ₀).choose

@[simp]
theorem ojaRectSol_zero (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hQ₀ : Q₀ᵀ * Q₀ = 1) :
    ojaRectSol hp A hA Q₀ hQ₀ 0 = Q₀ :=
  (existsUnique_ojaRectSol hp hA hQ₀).choose_spec.1.1

/-- `ojaRectSol` solves `\dot Q = ojaRectField A (Q t)` for all `t : ℝ`. -/
theorem hasDerivAt_ojaRectSol (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hQ₀ : Q₀ᵀ * Q₀ = 1) (t : ℝ) :
    HasDerivAt (ojaRectSol hp A hA Q₀ hQ₀) (ojaRectField A (ojaRectSol hp A hA Q₀ hQ₀ t)) t :=
  (existsUnique_ojaRectSol hp hA hQ₀).choose_spec.1.2 t

/-- **Section 5.4 restriction identity**: for every orthogonal completion `Q₁ ∈ O(n)` of `Q₀`
(`Q₁.submatrix id (Fin.castLE hp) = Q₀`), `ojaRectSol` coincides identically on `ℝ` with the
first `p` columns of `ojaFlowSol A hA Q₁ hQ₁`. -/
theorem ojaRectSol_eq_submatrix_ojaFlowSol (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀) (t : ℝ) :
    ojaRectSol hp A hA Q₀ hQ₀ t = (ojaFlowSol A hA Q₁ hQ₁ t).submatrix id (Fin.castLE hp) :=
  congrFun
    (eq_submatrix_ojaFlowSol_aux hp hA hQ₀ hQ₁ hQ₁_sub (ojaRectSol_zero hp A hA Q₀ hQ₀)
      (hasDerivAt_ojaRectSol hp A hA Q₀ hQ₀))
    t

/-- Global Stiefel invariance: `(ojaRectSol ... t)ᵀ * ojaRectSol ... t = 1` for all `t : ℝ`. -/
theorem transpose_mul_self_ojaRectSol (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hQ₀ : Q₀ᵀ * Q₀ = 1) (t : ℝ) :
    (ojaRectSol hp A hA Q₀ hQ₀ t)ᵀ * ojaRectSol hp A hA Q₀ hQ₀ t = 1 := by
  obtain ⟨Q₁, hQ₁, hQ₁_sub⟩ := exists_orthogonalGroup_extension hp hQ₀
  rw [ojaRectSol_eq_submatrix_ojaFlowSol hp A hA hQ₀ hQ₁ hQ₁_sub t]
  have hQtQ : (ojaFlowSol A hA Q₁ hQ₁ t)ᵀ * ojaFlowSol A hA Q₁ hQ₁ t = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (mem_orthogonalGroup_ojaFlowSol A hA Q₁ hQ₁ t)
  ext i j
  have hij := congr_fun (congr_fun hQtQ (Fin.castLE hp i)) (Fin.castLE hp j)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij

/-- Forward-time uniqueness on `[0, ∞)` for `\eqref{eq:pdODE}`. -/
theorem eqOn_Ici_ojaRectSol (hp : p ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaRectField A (Q t)) t) :
    Set.EqOn Q (ojaRectSol hp A hA Q₀ hQ₀) (Set.Ici 0) := by
  obtain ⟨Q₁, hQ₁, hQ₁_sub⟩ := exists_orthogonalGroup_extension hp hQ₀
  intro t ht
  rw [ojaRectSol_eq_submatrix_ojaFlowSol hp A hA hQ₀ hQ₁ hQ₁_sub t]
  exact eqOn_Ici_submatrix_ojaFlowSol_aux hp hA hQ₀ hQ₁ hQ₁_sub h0 hQ ht

/-- Forward-time semi-decoupling uniqueness: any forward solution `Q` of `\eqref{eq:pdODE}`
agrees on `[0, ∞)` with the first `p` columns of `ojaFlowSol A hA Q₁ hQ₁` for any orthogonal
completion `Q₁`. -/
theorem eqOn_Ici_submatrix_ojaFlowSol_of_hasDerivAt (hp : p ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaRectField A (Q t)) t) :
    Set.EqOn Q (fun t ↦ (ojaFlowSol A hA Q₁ hQ₁ t).submatrix id (Fin.castLE hp)) (Set.Ici 0) :=
  eqOn_Ici_submatrix_ojaFlowSol_aux hp hA hQ₀ hQ₁ hQ₁_sub h0 hQ

/-- Global uniqueness on `ℝ` for `\eqref{eq:pdODE}`. -/
theorem eq_ojaRectSol (hp : p ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t : ℝ, HasDerivAt Q (ojaRectField A (Q t)) t) :
    Q = ojaRectSol hp A hA Q₀ hQ₀ :=
  (existsUnique_ojaRectSol hp hA hQ₀).unique ⟨h0, hQ⟩
    ⟨ojaRectSol_zero hp A hA Q₀ hQ₀, hasDerivAt_ojaRectSol hp A hA Q₀ hQ₀⟩

end RectFlowAndUniqueness

section RectConvergenceAndStableManifold

variable {n p : ℕ}

private lemma continuous_submatrix_castLE (hp : p ≤ n) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.submatrix id (Fin.castLE hp)) :=
  continuous_rectMatrix_of_entries fun r c ↦ continuous_matrixEntry r (Fin.castLE hp c)

/-- **Section 5.4 convergence via orthogonal completion**: for strictly decreasing `lmb`, every
orthogonal completion `Q₁ ∈ O(n)` of `Q₀` predicts the exact limit
`(ojaLimitMatrix Q₁ _).submatrix id (Fin.castLE hp)` of `ojaRectSol`. -/
theorem tendsto_ojaRectSol_of_extension (hp : p ≤ n) {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀) :
    Tendsto
      (ojaRectSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
      atTop
      (𝓝 ((ojaLimitMatrix Q₁ (isUnit_det_of_mem_orthogonalGroup hQ₁)).submatrix
        id (Fin.castLE hp))) := by
  have hlim := (continuous_submatrix_castLE hp).continuousAt.tendsto.comp
    (tendsto_ojaFlowSol_ojaLimitMatrix hlmb Q₁ hQ₁)
  refine hlim.congr fun t ↦ ?_
  exact (ojaRectSol_eq_submatrix_ojaFlowSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
    hQ₀ hQ₁ hQ₁_sub t).symm

/-- Columnwise limit of `ojaRectSol` along the columns of any orthogonal completion `Q₁`. -/
theorem tendsto_ojaRectSol_col_of_extension (hp : p ≤ n) {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀) (j : Fin p) :
    Tendsto
      (fun t ↦ (ojaRectSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t).col j)
      atTop
      (𝓝 ((ojaLimitMatrix Q₁ (isUnit_det_of_mem_orthogonalGroup hQ₁)).col (Fin.castLE hp j))) := by
  have hmap : Continuous fun M : Matrix (Fin n) (Fin p) ℝ ↦ M.col j :=
    continuous_pi fun r ↦ continuous_rectMatrixEntry r j
  have hcomp := hmap.continuousAt.tendsto.comp
    (tendsto_ojaRectSol_of_extension hp hlmb hQ₀ hQ₁ hQ₁_sub)
  have hcol_eq :
      ((ojaLimitMatrix Q₁ (isUnit_det_of_mem_orthogonalGroup hQ₁)).submatrix
          id (Fin.castLE hp)).col j =
        (ojaLimitMatrix Q₁ (isUnit_det_of_mem_orthogonalGroup hQ₁)).col (Fin.castLE hp j) := by
    ext r; rfl
  rwa [Function.comp_def, hcol_eq] at hcomp

/-- Independence of the limiting `n × p` matrix on the choice of orthogonal completion `Q₁`: any
two orthogonal completions `Q₁, Q₂ ∈ O(n)` of `Q₀` yield the same first `p` columns of
`ojaLimitMatrix`. -/
theorem submatrix_ojaLimitMatrix_eq_of_extension (hp : p ≤ n)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hQ₂_sub : Q₂.submatrix id (Fin.castLE hp) = Q₀) :
    (ojaLimitMatrix Q₁ (isUnit_det_of_mem_orthogonalGroup hQ₁)).submatrix id (Fin.castLE hp) =
      (ojaLimitMatrix Q₂ (isUnit_det_of_mem_orthogonalGroup hQ₂)).submatrix id (Fin.castLE hp) := by
  let lmb : Fin n → ℝ := fun i ↦ -(i : ℝ)
  have hlmb : StrictAnti lmb := fun _ _ h ↦ neg_lt_neg (Nat.cast_lt.mpr h)
  exact tendsto_nhds_unique
    (tendsto_ojaRectSol_of_extension hp hlmb hQ₀ hQ₁ hQ₁_sub)
    (tendsto_ojaRectSol_of_extension hp hlmb hQ₀ hQ₂ hQ₂_sub)

/-- **Section 5.4 / Theorem 5.1–5.2 inherited convergence**: for injective `lmb`, every trajectory
of `\eqref{eq:pdODE}` converges to the first `p` columns of some `Q_* ∈ signedPermSet n`. -/
theorem tendsto_ojaRectSol_exists_signedPerm_cols (hp : p ≤ n) {lmb : Fin n → ℝ}
    (hlmb : Function.Injective lmb) {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1) :
    ∃ Q_star ∈ signedPermSet n,
      Tendsto
        (ojaRectSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
        atTop
        (𝓝 (Q_star.submatrix id (Fin.castLE hp))) := by
  obtain ⟨Q₁, hQ₁, hQ₁_sub⟩ := exists_orthogonalGroup_extension hp hQ₀
  obtain ⟨Q_star, hQ_star, hlim⟩ := tendsto_ojaFlowSol hlmb Q₁ hQ₁
  refine ⟨Q_star, hQ_star, ?_⟩
  have hcomp := (continuous_submatrix_castLE hp).continuousAt.tendsto.comp hlim
  refine hcomp.congr fun t ↦ ?_
  exact (ojaRectSol_eq_submatrix_ojaFlowSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
    hQ₀ hQ₁ hQ₁_sub t).symm

/-- **Section 5.4 forward-solution convergence**: for strictly decreasing `lmb`, any forward
solution `Q` of `\eqref{eq:pdODE}` starting at `Q₀` (`Q₀ᵀ Q₀ = 1`) converges to the first `p`
columns of `ojaLimitMatrix Q₁ _` for every orthogonal completion `Q₁ ∈ O(n)` of `Q₀`. -/
theorem tendsto_of_hasDerivAt_ojaRectField (hp : p ≤ n) {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaRectField (Matrix.diagonal lmb) (Q t)) t) :
    Tendsto Q atTop
      (𝓝 ((ojaLimitMatrix Q₁ (isUnit_det_of_mem_orthogonalGroup hQ₁)).submatrix
        id (Fin.castLE hp))) := by
  have heq := eqOn_Ici_ojaRectSol hp (Matrix.isSymm_diagonal lmb) hQ₀ h0 hQ
  exact (tendsto_ojaRectSol_of_extension hp hlmb hQ₀ hQ₁ hQ₁_sub).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq ht).symm)

/-- Leading principal minor condition for rectangular `Q₀ : Matrix (Fin n) (Fin p) ℝ` (`p ≤ n`):
every `(k + 1) × (k + 1)` leading principal submatrix `Q₀[0..k; 0..k]` (`k < p`) is nonsingular. -/
def HasLeadingPrincipalMinorsRect (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hp : p ≤ n) : Prop :=
  ∀ k : Fin p,
    (Q₀.submatrix (Fin.castLE ((Nat.succ_le_of_lt k.is_lt).trans hp))
      (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0

theorem hasLeadingPrincipalMinorsRect_def (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hp : p ≤ n) :
    HasLeadingPrincipalMinorsRect Q₀ hp = ∀ k : Fin p,
      (Q₀.submatrix (Fin.castLE ((Nat.succ_le_of_lt k.is_lt).trans hp))
        (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0 := by rfl

theorem hasLeadingPrincipalMinorsRect_iff (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hp : p ≤ n) :
    HasLeadingPrincipalMinorsRect Q₀ hp ↔ ∀ k : Fin p,
      (Q₀.submatrix (Fin.castLE ((Nat.succ_le_of_lt k.is_lt).trans hp))
        (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0 := by rfl

/-- When `p = n`, `HasLeadingPrincipalMinorsRect` coincides with `HasAllLeadingPrincipalMinors`. -/
theorem hasLeadingPrincipalMinorsRect_iff_hasAllLeadingPrincipalMinors
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    HasLeadingPrincipalMinorsRect Q₀ le_rfl ↔ HasAllLeadingPrincipalMinors Q₀ := by
  rw [hasLeadingPrincipalMinorsRect_iff, hasAllLeadingPrincipalMinors_iff]

/-- Intrinsic pivot ratio `z_k` of `Q₀ : Matrix (Fin n) (Fin p) ℝ` (`k < p`) determined directly
by the first `p` leading principal minors of `Q₀`, independent of any orthogonal completion. -/
def rectMinorPivotRatio (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hp : p ≤ n) (k : Fin p) : ℝ :=
  (Q₀.submatrix (Fin.castLE ((Nat.succ_le_of_lt k.is_lt).trans hp))
      (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det /
    (Q₀.submatrix (Fin.castLE (k.is_lt.le.trans hp)) (Fin.castLE k.is_lt.le)).det

theorem rectMinorPivotRatio_def (Q₀ : Matrix (Fin n) (Fin p) ℝ) (hp : p ≤ n) (k : Fin p) :
    rectMinorPivotRatio Q₀ hp k =
      (Q₀.submatrix (Fin.castLE ((Nat.succ_le_of_lt k.is_lt).trans hp))
          (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det /
        (Q₀.submatrix (Fin.castLE (k.is_lt.le.trans hp)) (Fin.castLE k.is_lt.le)).det := by rfl

@[simp]
theorem rectMinorPivotRatio_zero (hp : p ≤ n) [NeZero p] (Q₀ : Matrix (Fin n) (Fin p) ℝ) :
    rectMinorPivotRatio Q₀ hp 0 = Q₀ ⟨0, lt_of_lt_of_le (Fin.is_lt (0 : Fin p)) hp⟩ 0 := by
  rw [rectMinorPivotRatio_def]
  have hc0 : Fintype.card (Fin (0 : Fin p).val) = 0 := by rw [Fintype.card_fin, Fin.val_zero]
  have hc1 : Fintype.card (Fin ((0 : Fin p).val + 1)) = 1 := by
    rw [Fintype.card_fin, Fin.val_zero]
  let i₀ : Fin ((0 : Fin p).val + 1) := Fin.last (0 : Fin p).val
  have hr : Fin.castLE ((Nat.succ_le_of_lt (0 : Fin p).is_lt).trans hp) i₀ =
      ⟨0, lt_of_lt_of_le (Fin.is_lt (0 : Fin p)) hp⟩ := Fin.ext rfl
  have hc : Fin.castLE (Nat.succ_le_of_lt (0 : Fin p).is_lt) i₀ = 0 := Fin.ext rfl
  rw [det_eq_one_of_card_eq_zero hc0, div_one, det_eq_elem_of_card_eq_one hc1 i₀,
    Matrix.submatrix_apply, hr, hc]

/-- Under `HasLeadingPrincipalMinorsRect Q₀ hp`, every `rectMinorPivotRatio Q₀ hp k` is nonzero. -/
theorem rectMinorPivotRatio_ne_zero {Q₀ : Matrix (Fin n) (Fin p) ℝ} {hp : p ≤ n}
    (hlead : HasLeadingPrincipalMinorsRect Q₀ hp) (k : Fin p) :
    rectMinorPivotRatio Q₀ hp k ≠ 0 := by
  rw [rectMinorPivotRatio_def]
  refine div_ne_zero (hlead k) ?_
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hc0 : Fintype.card (Fin k.val) = 0 := by rw [Fintype.card_fin, hk0]
    rw [det_eq_one_of_card_eq_zero hc0]
    exact one_ne_zero
  · let k' : Fin p := ⟨k.val - 1, (Nat.sub_lt hkpos Nat.zero_lt_one).trans k.is_lt⟩
    have hk_eq : k'.val + 1 = k.val := Nat.sub_add_cancel hkpos
    have hsub : Q₀.submatrix (Fin.castLE (k.is_lt.le.trans hp)) (Fin.castLE k.is_lt.le) =
        (Q₀.submatrix (Fin.castLE ((Nat.succ_le_of_lt k'.is_lt).trans hp))
          (Fin.castLE (Nat.succ_le_of_lt k'.is_lt))).submatrix
          (finCongr hk_eq.symm) (finCongr hk_eq.symm) := by
      ext r c; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self (finCongr hk_eq.symm)]
    exact hlead k'

/-- Any orthogonal completion `Q₁ ∈ O(n)` of `Q₀` satisfying `HasLeadingPrincipalMinorsRect Q₀ hp`
satisfies `HasLeadingPrincipalMinors Q₁ p`. -/
theorem hasLeadingPrincipalMinors_of_hasLeadingPrincipalMinorsRect {hp : p ≤ n}
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hlead : HasLeadingPrincipalMinorsRect Q₀ hp)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀) :
    HasLeadingPrincipalMinors Q₁ p := by
  rw [hasLeadingPrincipalMinors_iff]
  intro k hk
  let kf : Fin p := ⟨k.val, hk⟩
  have hsub : Q₁.submatrix (Fin.castLE (Nat.succ_le_of_lt k.is_lt))
      (Fin.castLE (Nat.succ_le_of_lt k.is_lt)) =
      Q₀.submatrix (Fin.castLE ((Nat.succ_le_of_lt kf.is_lt).trans hp))
        (Fin.castLE (Nat.succ_le_of_lt kf.is_lt)) := by
    ext r c
    have h := congr_fun (congr_fun hQ₁_sub (Fin.castLE (Nat.succ_le_of_lt k.is_lt) r))
      (Fin.castLE (Nat.succ_le_of_lt kf.is_lt) c)
    simpa [Matrix.submatrix_apply, id_eq] using h
  rw [hsub]
  exact hlead kf

/-- Under `HasLeadingPrincipalMinorsRect Q₀ hp`, every orthogonal completion `Q₁ ∈ O(n)` fixes the
first `p` indices under `minorPerm`: `minorPerm Q₁ hdet (Fin.castLE hp k) = Fin.castLE hp k`. -/
theorem minorPerm_castLE_eq_of_hasLeadingPrincipalMinorsRect {hp : p ≤ n}
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hlead : HasLeadingPrincipalMinorsRect Q₀ hp)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁_det : IsUnit Q₁.det)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀) (k : Fin p) :
    minorPerm Q₁ hQ₁_det (Fin.castLE hp k) = Fin.castLE hp k := by
  have hall : ∀ (r : ℕ) (hr : r < p),
      minorPerm Q₁ hQ₁_det ⟨r, lt_of_lt_of_le hr hp⟩ = ⟨r, lt_of_lt_of_le hr hp⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      let m : Fin n := ⟨r, lt_of_lt_of_le hr hp⟩
      have hprev : (fun i : Fin m.val ↦ minorPerm Q₁ hQ₁_det (Fin.castLE m.is_lt.le i)) =
          Fin.castLE m.is_lt.le :=
        funext fun i ↦ ih i.val i.is_lt (lt_trans i.is_lt hr)
      rw [minorPerm_apply_eq_iff, hprev]
      refine ⟨?_, fun c hc ↦ ?_⟩
      · have hsnoc : Fin.snoc (Fin.castLE m.is_lt.le) m =
            Fin.castLE (Nat.succ_le_of_lt m.is_lt) :=
          funext (Fin.lastCases (by simp; rfl) fun j ↦ by simp)
        rw [hsnoc]
        exact (hasLeadingPrincipalMinors_iff Q₁ p).mp
          (hasLeadingPrincipalMinors_of_hasLeadingPrincipalMinorsRect hlead hQ₁_sub) m hr
      · let i₀ : Fin m.val := ⟨c.val, hc⟩
        refine det_zero_of_column_eq (Fin.castSucc_ne_last i₀) fun row ↦ ?_
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.snoc_castSucc, Fin.snoc_last]
        rfl
  exact hall k.val k.is_lt

/-- Under `HasLeadingPrincipalMinorsRect Q₀ hp`, `minorPivotRatio Q₁ hdet (Fin.castLE hp k)` agrees
with the intrinsic `rectMinorPivotRatio Q₀ hp k` for every orthogonal completion `Q₁ ∈ O(n)`. -/
theorem minorPivotRatio_eq_rectMinorPivotRatio {hp : p ≤ n}
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hlead : HasLeadingPrincipalMinorsRect Q₀ hp)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁_det : IsUnit Q₁.det)
    (hQ₁_sub : Q₁.submatrix id (Fin.castLE hp) = Q₀) (k : Fin p) :
    minorPivotRatio Q₁ hQ₁_det (Fin.castLE hp k) = rectMinorPivotRatio Q₀ hp k := by
  rw [minorPivotRatio_def, rectMinorPivotRatio_def]
  let kf : Fin n := Fin.castLE hp k
  have hcol_num :
      (fun i : Fin (kf.val + 1) ↦
          minorPerm Q₁ hQ₁_det (Fin.castLE (Nat.succ_le_of_lt kf.is_lt) i)) =
        Fin.castLE (Nat.succ_le_of_lt kf.is_lt) :=
    funext fun i ↦ minorPerm_castLE_eq_of_hasLeadingPrincipalMinorsRect hlead hQ₁_det hQ₁_sub
      ⟨i.val, lt_of_lt_of_le i.is_lt (Nat.succ_le_of_lt k.is_lt)⟩
  have hcol_den :
      (fun i : Fin kf.val ↦ minorPerm Q₁ hQ₁_det (Fin.castLE kf.is_lt.le i)) =
        Fin.castLE kf.is_lt.le :=
    funext fun i ↦ minorPerm_castLE_eq_of_hasLeadingPrincipalMinorsRect hlead hQ₁_det hQ₁_sub
      ⟨i.val, lt_of_lt_of_le i.is_lt k.is_lt.le⟩
  have hsub_num :
      Q₁.submatrix (Fin.castLE (Nat.succ_le_of_lt kf.is_lt))
          (fun i ↦ minorPerm Q₁ hQ₁_det (Fin.castLE (Nat.succ_le_of_lt kf.is_lt) i)) =
        Q₀.submatrix (Fin.castLE ((Nat.succ_le_of_lt k.is_lt).trans hp))
          (Fin.castLE (Nat.succ_le_of_lt k.is_lt)) := by
    rw [hcol_num]
    ext r c
    have h := congr_fun
      (congr_fun hQ₁_sub (Fin.castLE ((Nat.succ_le_of_lt k.is_lt).trans hp) r))
      (Fin.castLE (Nat.succ_le_of_lt k.is_lt) c)
    simpa [Matrix.submatrix_apply, id_eq] using h
  have hsub_den :
      Q₁.submatrix (Fin.castLE kf.is_lt.le)
          (fun i ↦ minorPerm Q₁ hQ₁_det (Fin.castLE kf.is_lt.le i)) =
        Q₀.submatrix (Fin.castLE (k.is_lt.le.trans hp)) (Fin.castLE k.is_lt.le) := by
    rw [hcol_den]
    ext r c
    have h := congr_fun (congr_fun hQ₁_sub (Fin.castLE (k.is_lt.le.trans hp) r))
      (Fin.castLE k.is_lt.le c)
    simpa [Matrix.submatrix_apply, id_eq] using h
  change (Q₁.submatrix (Fin.castLE (Nat.succ_le_of_lt kf.is_lt))
      (fun i ↦ minorPerm Q₁ hQ₁_det (Fin.castLE (Nat.succ_le_of_lt kf.is_lt) i))).det /
    (Q₁.submatrix (Fin.castLE kf.is_lt.le)
      (fun i ↦ minorPerm Q₁ hQ₁_det (Fin.castLE kf.is_lt.le i))).det = _
  rw [hsub_num, hsub_den]

/-- **Section 5.4 / Theorem 5.2 under `HasLeadingPrincipalMinorsRect`**: when all `p` leading
principal minors of `Q₀` are nonzero and `lmb` is strictly decreasing, column `k : Fin p` of
`ojaRectSol` converges to `Real.sign (rectMinorPivotRatio Q₀ hp k) • Pi.single (Fin.castLE hp k) 1`.
-/
theorem tendsto_ojaRectSol_col_of_hasLeadingPrincipalMinorsRect (hp : p ≤ n)
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb) {Q₀ : Matrix (Fin n) (Fin p) ℝ}
    (hQ₀ : Q₀ᵀ * Q₀ = 1) (hlead : HasLeadingPrincipalMinorsRect Q₀ hp) (k : Fin p) :
    Tendsto
      (fun t ↦ (ojaRectSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t).col k)
      atTop
      (𝓝 (Real.sign (rectMinorPivotRatio Q₀ hp k) • Pi.single (Fin.castLE hp k) (1 : ℝ))) := by
  obtain ⟨Q₁, hQ₁, hQ₁_sub⟩ := exists_orthogonalGroup_extension hp hQ₀
  have hlim := tendsto_ojaRectSol_col_of_extension hp hlmb hQ₀ hQ₁ hQ₁_sub k
  have hperm := minorPerm_castLE_eq_of_hasLeadingPrincipalMinorsRect hlead
    (isUnit_det_of_mem_orthogonalGroup hQ₁) hQ₁_sub k
  have hratio := minorPivotRatio_eq_rectMinorPivotRatio hlead
    (isUnit_det_of_mem_orthogonalGroup hQ₁) hQ₁_sub k
  rw [← hperm, ojaLimitMatrix_col, hratio] at hlim
  exact hlim

/-- **Section 5.4 / Theorem 5.3 for forward solutions (`p ≤ n`)**: for `2 ≤ n`, strictly
decreasing `lmb`, `Q₀ᵀ Q₀ = 1`, and `HasLeadingPrincipalMinorsRect Q₀ hp`, every entry `(i, j)`
of a forward solution `Q` of `\eqref{eq:pdODE}` satisfies
`|Q(t)_{i,j}^2 - δ_{i,j}| ≤ C * exp(-2 * ν_{i ∧ j} * t)` for all `t ≥ 0`. -/
theorem exists_pos_abs_sq_sub_kroneckerDelta_le_exp_rect (hn : 2 ≤ n) (hp : p ≤ n)
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb) {Q₀ : Matrix (Fin n) (Fin p) ℝ}
    (hQ₀ : Q₀ᵀ * Q₀ = 1) (hlead : HasLeadingPrincipalMinorsRect Q₀ hp)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaRectField (Matrix.diagonal lmb) (Q t)) t) :
    ∃ C > 0, ∀ t ≥ 0, ∀ (i : Fin n) (j : Fin p),
      |Q t i j ^ 2 - (if i = Fin.castLE hp j then (1 : ℝ) else 0)| ≤
        C * Real.exp (-2 * ojaExpRate lmb (min i (Fin.castLE hp j)) * t) := by
  obtain ⟨Q₁, hQ₁, hQ₁_sub⟩ := exists_orthogonalGroup_extension hp hQ₀
  obtain ⟨C, hC, hrate⟩ := expConv_ojaFlowSol_prefix hn hlmb hQ₁ hp
    (hasLeadingPrincipalMinors_of_hasLeadingPrincipalMinorsRect hlead hQ₁_sub)
  have heq := eqOn_Ici_submatrix_ojaFlowSol_of_hasDerivAt hp (Matrix.isSymm_diagonal lmb) hQ₀ hQ₁
    hQ₁_sub h0 hQ
  refine ⟨C, hC, fun t ht i j ↦ ?_⟩
  have hij : min i.val (Fin.castLE hp j).val < p :=
    lt_of_le_of_lt (min_le_right _ _) j.is_lt
  simpa only [heq ht, Matrix.submatrix_apply, id_eq] using hrate t ht i (Fin.castLE hp j) hij

/-- **Section 5.4 / Theorem 5.3 for `ojaRectSol`**: exponential entrywise convergence rate for the
canonical `n × p` (`p ≤ n`) solution under `HasLeadingPrincipalMinorsRect Q₀ hp`. -/
theorem expConv_ojaRectSol (hn : 2 ≤ n) (hp : p ≤ n) {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    (hlead : HasLeadingPrincipalMinorsRect Q₀ hp) :
    ∃ C > 0, ∀ t ≥ 0, ∀ (i : Fin n) (j : Fin p),
      |(ojaRectSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t) i j ^ 2 -
          (if i = Fin.castLE hp j then (1 : ℝ) else 0)| ≤
        C * Real.exp (-2 * ojaExpRate lmb (min i (Fin.castLE hp j)) * t) :=
  exists_pos_abs_sq_sub_kroneckerDelta_le_exp_rect hn hp hlmb hQ₀ hlead
    (ojaRectSol_zero hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
    (fun t _ ↦ hasDerivAt_ojaRectSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀
      hQ₀ t)

private lemma l2Norm_sq_rectCol_sub_sign_single {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Qᵀ * Q = 1)
    (k : Fin p) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hp : p ≤ n) :
    ‖WithLp.toLp 2 (Q.col k - ε • Pi.single (Fin.castLE hp k) (1 : ℝ))‖ ^ 2 =
      2 * (1 - ε * Q (Fin.castLE hp k) k) := by
  have hcol1 : ∑ i : Fin n, Q i k ^ 2 = 1 := by
    have h := congr_fun (congr_fun hQ k) k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using h
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, Matrix.col_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  have hsplit : ∑ i : Fin n, (Q i k - if i = Fin.castLE hp k then ε else 0) ^ 2 =
      ∑ i : Fin n, (Q i k ^ 2 - 2 * ε * (if i = Fin.castLE hp k then Q i k else 0) +
        (if i = Fin.castLE hp k then ε ^ 2 else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcol1, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ (Fin.castLE hp k),
    Finset.sum_ite_eq' Finset.univ (Fin.castLE hp k)]
  simp only [Finset.mem_univ, ↓reduceIte, hε2]
  ring

/-- **Section 5.4 / Section 1.3 (`(205)`) Euclidean `ℓ_2` rate for `p ≤ n` forward solutions**:
each column `k : Fin p` satisfies `‖q_k(t) - sgn(z_k) e_k‖_2 ≤ C * exp(-ν_k * t)` on `[0, ∞)`. -/
theorem exists_pos_l2Norm_col_sub_sign_single_le_exp_rect_of_hasDerivAt (hp : p ≤ n)
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb) {Q₀ : Matrix (Fin n) (Fin p) ℝ}
    (hQ₀ : Q₀ᵀ * Q₀ = 1) (hlead : HasLeadingPrincipalMinorsRect Q₀ hp)
    {Q : ℝ → Matrix (Fin n) (Fin p) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaRectField (Matrix.diagonal lmb) (Q t)) t) (k : Fin p) :
    ∃ C > 0, ∀ t ≥ 0,
      ‖WithLp.toLp 2 ((Q t).col k -
        Real.sign (rectMinorPivotRatio Q₀ hp k) • Pi.single (Fin.castLE hp k) (1 : ℝ))‖ ≤
          C * Real.exp (-ojaExpRate lmb (Fin.castLE hp k) * t) := by
  let kf : Fin n := Fin.castLE hp k
  let ε : ℝ := Real.sign (rectMinorPivotRatio Q₀ hp k)
  have hε : ε = 1 ∨ ε = -1 := by
    rw [or_comm]
    exact Real.sign_apply_eq_of_ne_zero _ (rectMinorPivotRatio_ne_zero hlead k)
  have hε2 : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> simp [h1]
  have heq := eqOn_Ici_ojaRectSol hp (Matrix.isSymm_diagonal lmb) hQ₀ h0 hQ
  by_cases hn : 2 ≤ n
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
      exists_pos_abs_sq_sub_kroneckerDelta_le_exp_rect hn hp hlmb hQ₀ hlead h0 hQ
    have hcol_lim : Tendsto (fun t ↦ (Q t).col k) atTop
        (𝓝 (ε • Pi.single kf (1 : ℝ))) :=
      (tendsto_ojaRectSol_col_of_hasLeadingPrincipalMinorsRect hp hlmb hQ₀ hlead k).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (congr_arg (·.col k) (heq ht)).symm)
    have hdiag_lim : Tendsto (fun t ↦ ε * Q t kf k) atTop (𝓝 1) := by
      have hcoord : Tendsto (fun t ↦ Q t kf k) atTop (𝓝 ε) := by
        have h := (continuous_apply kf).continuousAt.tendsto.comp hcol_lim
        dsimp only [ε, kf]
        simpa only [Function.comp_def, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, ↓reduceIte, mul_one] using h
      have hε_mul : ε * ε = 1 := by simpa [sq] using hε2
      simpa [hε_mul] using hcoord.const_mul ε
    obtain ⟨T₀, hT₀⟩ :=
      eventually_atTop.mp (hdiag_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    let T : ℝ := max T₀ 0
    let C₁ : ℝ := Real.sqrt (2 * C₀)
    let C : ℝ := max C₁ (2 * Real.exp (ojaExpRate lmb kf * T))
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
    have hmem := transpose_mul_self_of_hasDerivAt_ojaRectField
      (Matrix.isSymm_diagonal lmb) (h0 ▸ hQ₀) hQ t ht
    have hkk_le : Q t kf k ^ 2 ≤ 1 := by
      have h1 : ∑ i : Fin n, Q t i k ^ 2 = 1 := by
        have h := congr_fun (congr_fun hmem k) k
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using h
      exact (Finset.single_le_sum (f := fun i : Fin n ↦ Q t i k ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ kf)).trans_eq h1
    have hεQ_sq : (ε * Q t kf k) ^ 2 ≤ 1 := by
      calc (ε * Q t kf k) ^ 2 = ε ^ 2 * Q t kf k ^ 2 := by ring
        _ = Q t kf k ^ 2 := by rw [hε2, one_mul]
        _ ≤ 1 := hkk_le
    by_cases htT : T ≤ t
    · have hpos_diag : 0 ≤ ε * Q t kf k := (hT₀ t ((le_max_left T₀ 0).trans htT)).le
      have hεQ_le : ε * Q t kf k ≤ 1 := by nlinarith
      have hsq_le : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single kf (1 : ℝ))‖ ^ 2 ≤
          2 * (1 - Q t kf k ^ 2) := by
        rw [l2Norm_sq_rectCol_sub_sign_single hmem k hε hp]
        have hfac : 1 - Q t kf k ^ 2 = (1 - ε * Q t kf k) * (1 + ε * Q t kf k) := by nlinarith [hε2]
        nlinarith [hfac, hpos_diag, hεQ_le]
      have hrate := hC₀ t ht kf k
      have hkk : |Q t kf k ^ 2 - 1| = 1 - Q t kf k ^ 2 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hkk_le)]
      simp only [kf, ↓reduceIte, min_self] at hrate
      rw [hkk] at hrate
      have hnorm_sq : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single kf (1 : ℝ))‖ ^ 2 ≤
          (C₁ * Real.exp (-ojaExpRate lmb kf * t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
          show -ojaExpRate lmb kf * t + -ojaExpRate lmb kf * t = -2 * ojaExpRate lmb kf * t
            by ring]
        linarith
      have hnorm_le : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single kf (1 : ℝ))‖ ≤
          C₁ * Real.exp (-ojaExpRate lmb kf * t) := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ((Q t).col k - ε • Pi.single kf (1 : ℝ))),
          mul_nonneg (Real.sqrt_nonneg (2 * C₀)) (Real.exp_pos (-ojaExpRate lmb kf * t)).le]
      exact hnorm_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have ht_lt : t ≤ T := le_of_not_ge htT
      have hnorm_le2 : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single kf (1 : ℝ))‖ ≤ 2 := by
        have hsq : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single kf (1 : ℝ))‖ ^ 2 ≤ 4 := by
          rw [l2Norm_sq_rectCol_sub_sign_single hmem k hε hp]
          have hq_ge : -1 ≤ ε * Q t kf k := by nlinarith
          linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ((Q t).col k - ε • Pi.single kf (1 : ℝ)))]
      have hrate_nn : 0 ≤ ojaExpRate lmb kf := (ojaExpRate_pos hn hlmb kf).le
      have hexp_ge : Real.exp (-ojaExpRate lmb kf * T) ≤ Real.exp (-ojaExpRate lmb kf * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2_le :
          2 ≤ (2 * Real.exp (ojaExpRate lmb kf * T)) * Real.exp (-ojaExpRate lmb kf * t) := by
        calc (2 : ℝ) =
              (2 * Real.exp (ojaExpRate lmb kf * T)) * Real.exp (-ojaExpRate lmb kf * T) := by
              rw [mul_assoc, ← Real.exp_add, show ojaExpRate lmb kf * T + -ojaExpRate lmb kf * T = 0
                by ring, Real.exp_zero, mul_one]
          _ ≤ (2 * Real.exp (ojaExpRate lmb kf * T)) * Real.exp (-ojaExpRate lmb kf * t) := by
              gcongr
      exact hnorm_le2.trans (h2_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_pos _).le))
  · have hn_lt : n < 2 := lt_of_not_ge hn
    have hconst_n : n = 1 := by
      have hne0 : n ≠ 0 := by rintro rfl; exact Fin.elim0 kf
      omega
    subst hconst_n
    have hp1 : p = 1 := by
      have hp_pos : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k)
      omega
    subst hp1
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hQ00_sq : Q₀ 0 0 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hQ₀ 0) 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← sq] using h
    have hQ₀_sp : Q₀ ∈ signedPermSet 1 := by
      rw [mem_signedPermSet_iff]
      refine ⟨fun _ ↦ Q₀ 0 0, 1, fun _ ↦ sq_eq_one_iff.mp hQ00_sq, ?_⟩
      rw [Matrix.permMatrix_one, Matrix.mul_one]
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp
    have hQ₀_orth : Q₀ ∈ Matrix.orthogonalGroup (Fin 1) ℝ :=
      mem_orthogonalGroup_of_mem_signedPermSet hQ₀_sp
    have hQ_sq : ∀ s ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q s)) s :=
      fun s hs ↦ by
        have hQs_orth : Q s ∈ Matrix.orthogonalGroup (Fin 1) ℝ :=
          (Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mpr
            (transpose_mul_self_of_hasDerivAt_ojaRectField (Matrix.isSymm_diagonal lmb)
              (h0 ▸ hQ₀) hQ s hs)
        simpa only [ojaRectField_eq_ojaField,
          ojaField_eq_ojaFlowField_of_mem_orthogonalGroup _ hQs_orth] using hQ s hs
    have heq_sq := eqOn_Ici_ojaFlowSol (Matrix.isSymm_diagonal lmb) hQ₀_orth h0 hQ_sq
    refine ⟨1, one_pos, fun t ht ↦ ?_⟩
    have hQt_eq : Q t = Q₀ := by
      rw [heq_sq ht, ojaFlowSol_eq_const_of_mem_signedPermSet lmb hQ₀_sp hQ₀_orth t]
    have hε_eq : ε = Q₀ 0 0 := by
      dsimp only [ε]
      rw [rectMinorPivotRatio_zero hp,
        show (⟨0, lt_of_lt_of_le (Fin.is_lt (0 : Fin 1)) hp⟩ : Fin 1) = 0 from
          Subsingleton.elim _ _]
      rcases sq_eq_one_iff.mp hQ00_sq with h1 | h1
      · rw [h1, Real.sign_one]
      · rw [h1]; exact Real.sign_of_neg (by norm_num)
    have hsq_0 :
        ‖WithLp.toLp 2 ((Q t).col 0 - ε • Pi.single (Fin.castLE hp 0) (1 : ℝ))‖ = 0 := by
      have h0' :
          ‖WithLp.toLp 2 ((Q t).col 0 - ε • Pi.single (Fin.castLE hp 0) (1 : ℝ))‖ ^ 2 = 0 := by
        rw [l2Norm_sq_rectCol_sub_sign_single (hQt_eq ▸ hQ₀) 0 hε hp, hQt_eq,
          show Fin.castLE hp (0 : Fin 1) = (0 : Fin 1) from Subsingleton.elim _ _, ← hε_eq]
        have hε_mul : ε * ε = 1 := by simpa [sq] using hε2
        rw [hε_mul, sub_self, mul_zero]
      exact sq_eq_zero_iff.mp h0'
    rw [hsq_0]
    positivity

/-- **Section 5.4 / Section 1.3 (`(205)`) Euclidean `ℓ_2` rate for `ojaRectSol`**:
`‖q_k(t) - sgn(z_k) e_k‖_2 ≤ C * exp(-ν_k * t)` on `[0, ∞)` for every `k : Fin p`. -/
theorem exists_pos_l2Norm_col_sub_sign_single_le_exp_rect (hp : p ≤ n) {lmb : Fin n → ℝ}
    (hlmb : StrictAnti lmb) {Q₀ : Matrix (Fin n) (Fin p) ℝ} (hQ₀ : Q₀ᵀ * Q₀ = 1)
    (hlead : HasLeadingPrincipalMinorsRect Q₀ hp) (k : Fin p) :
    ∃ C > 0, ∀ t ≥ 0,
      ‖WithLp.toLp 2
          ((ojaRectSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t).col k -
            Real.sign (rectMinorPivotRatio Q₀ hp k) • Pi.single (Fin.castLE hp k) (1 : ℝ))‖ ≤
        C * Real.exp (-ojaExpRate lmb (Fin.castLE hp k) * t) :=
  exists_pos_l2Norm_col_sub_sign_single_le_exp_rect_of_hasDerivAt hp hlmb hQ₀ hlead
    (ojaRectSol_zero hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
    (fun t _ ↦ hasDerivAt_ojaRectSol hp (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀
      hQ₀ t)
    k

end RectConvergenceAndStableManifold

section RectBenchmark

/-- Concrete `4 × 2` (`p = 2 < n = 4`) orthonormal-column initial matrix mixing coordinates across
`(e₀, e₂)` and `(e₁, e₃)` with nonzero leading principal minors `3 / 5` and `3 / 13`. -/
def ojaRectExample42 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![3 / 5, 0], ![0, 5 / 13], ![4 / 5, 0], ![0, 12 / 13]]

theorem ojaRectExample42_def :
    ojaRectExample42 = Matrix.of ![![3 / 5, 0], ![0, 5 / 13], ![4 / 5, 0], ![0, 12 / 13]] := by
  rfl

theorem ojaRectExample42_transpose_mul_self :
    ojaRectExample42ᵀ * ojaRectExample42 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ojaRectExample42_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem ojaRectExample42_hasLeadingPrincipalMinorsRect :
    HasLeadingPrincipalMinorsRect ojaRectExample42 (by decide : 2 ≤ 4) := by
  intro k
  fin_cases k
  · have hc1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    rw [Matrix.det_eq_elem_of_card_eq_one hc1 0, Matrix.submatrix_apply]
    simp [ojaRectExample42_def]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, ojaRectExample42_def, Matrix.of_apply, Fin.isValue]
    norm_num

/-- Non-vacuity witness for Section 5.4 (`p = 2 < n = 4`): `ojaRectExample42` is non-equilibrium
orthonormal-column data converging exponentially to `[e₀, e₁]` under `\eqref{eq:pdODE}`. -/
theorem ojaRectExample42_nontrivial_benchmark :
    let lmb : Fin 4 → ℝ := ![4, 3, 2, 1]
    (2 : ℕ) < 4 ∧
      StrictAnti lmb ∧
      ojaRectExample42ᵀ * ojaRectExample42 = 1 ∧
      HasLeadingPrincipalMinorsRect ojaRectExample42 (by decide : 2 ≤ 4) ∧
      Tendsto
        (ojaRectSol (by decide : 2 ≤ 4) (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
          ojaRectExample42 ojaRectExample42_transpose_mul_self)
        atTop
        (𝓝 (Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]])) ∧
      (∃ C > 0, ∀ t ≥ 0, ∀ (i : Fin 4) (j : Fin 2),
        |(ojaRectSol (by decide : 2 ≤ 4) (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
            ojaRectExample42 ojaRectExample42_transpose_mul_self t) i j ^ 2 -
            (if i = Fin.castLE (by decide : 2 ≤ 4) j then (1 : ℝ) else 0)| ≤
          C * Real.exp (-2 * ojaExpRate lmb (min i (Fin.castLE (by decide : 2 ≤ 4) j)) * t)) := by
  dsimp only
  let lmb : Fin 4 → ℝ := ![4, 3, 2, 1]
  have hlmb : StrictAnti lmb := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp only [lmb]; norm_num)
  have h0_pos : 0 < rectMinorPivotRatio ojaRectExample42 (by decide : 2 ≤ 4) 0 := by
    rw [rectMinorPivotRatio_zero]
    simp [ojaRectExample42_def]
  have h1_pos : 0 < rectMinorPivotRatio ojaRectExample42 (by decide : 2 ≤ 4) 1 := by
    rw [rectMinorPivotRatio_def, Matrix.det_fin_two,
      Matrix.det_eq_elem_of_card_eq_one (Fintype.card_fin 1) 0]
    simp only [Matrix.submatrix_apply, ojaRectExample42_def, Matrix.of_apply, Fin.isValue]
    norm_num
  have hcol0 := tendsto_ojaRectSol_col_of_hasLeadingPrincipalMinorsRect (by decide : 2 ≤ 4) hlmb
    ojaRectExample42_transpose_mul_self ojaRectExample42_hasLeadingPrincipalMinorsRect 0
  have hcol1 := tendsto_ojaRectSol_col_of_hasLeadingPrincipalMinorsRect (by decide : 2 ≤ 4) hlmb
    ojaRectExample42_transpose_mul_self ojaRectExample42_hasLeadingPrincipalMinorsRect 1
  rw [Real.sign_of_pos h0_pos, one_smul] at hcol0
  rw [Real.sign_of_pos h1_pos, one_smul] at hcol1
  have hlim :
      Tendsto
        (ojaRectSol (by decide : 2 ≤ 4) (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
          ojaRectExample42 ojaRectExample42_transpose_mul_self)
        atTop
        (𝓝 (Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]])) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    fin_cases j
    · have hi := (continuous_apply i).continuousAt.tendsto.comp hcol0
      fin_cases i <;> simpa [Function.comp_def, Matrix.col_apply, Pi.single_apply] using hi
    · have hi := (continuous_apply i).continuousAt.tendsto.comp hcol1
      fin_cases i <;> simpa [Function.comp_def, Matrix.col_apply, Pi.single_apply] using hi
  exact ⟨by omega, hlmb, ojaRectExample42_transpose_mul_self,
    ojaRectExample42_hasLeadingPrincipalMinorsRect, hlim,
    expConv_ojaRectSol (by decide : 2 ≤ 4) (by decide : 2 ≤ 4) hlmb
      ojaRectExample42_transpose_mul_self ojaRectExample42_hasLeadingPrincipalMinorsRect⟩

end RectBenchmark

end Papers.arxiv_2202_11308

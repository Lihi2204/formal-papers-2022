module

/- Source paper attribution (adapted work):
   Adapted from: Vladimir Zolotov, "Scalar product and distance in barycentric
   coordinates", arXiv:2212.11712, https://arxiv.org/abs/2212.11712.
   Copyright (c) 2022 Vladimir Zolotov. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11712.ScalarProduct

/-!
# Induced Symmetric Bilinear Forms on General-Position Configurations

This module develops the induced symmetric bilinear form associated with a candidate pairwise
squared-distance matrix on an affine basis (Sections 6.3–6.4 of Vladimir Zolotov, *"Scalar product
and distance in barycentric coordinates"*, `arXiv:2212.11712`,
`BaryProduct.tex`):

- `Papers.arxiv_2212_11712.stdSimplexVertices` and `Papers.arxiv_2212_11712.stdSimplexBasis`:
  the canonical $k + 1$ general-position vertices and affine basis in `Fin k → ℝ`.
- `Papers.arxiv_2212_11712.dispCoords`: linear map assigning to each vector $v \in M$ its unique
  displacement-coordinate tuple relative to an `AffineBasis ι ℝ M`.
- `Papers.arxiv_2212_11712.inducedBilinForm`: the symmetric bilinear form induced on $M$ via the
  barycentric scalar-product formula from a symmetric matrix $D$, together with existence and
  uniqueness (`Papers.arxiv_2212_11712.existsUnique_isSymm_bilinForm_sqDistMatrix_of_affineBasis`,
  `Papers.arxiv_2212_11712.existsUnique_isSymm_bilinForm_sqDistMatrix_stdSimplexVertices`) and
  equivalence between quadratic nonnegativity and zero-sum negative type
  (`Papers.arxiv_2212_11712.inducedBilinForm_sqNorm_nonneg_iff_zero_sum_nonpos`).
-/

public section

namespace Papers.arxiv_2212_11712

open scoped BigOperators InnerProductSpace Matrix

section InducedBilinearForm

/-- Canonical `k + 1` general-position vertices in `Fin k → ℝ`: vertex `0` at the origin `0` and
vertex `i.succ` at the standard basis vector `Pi.single i 1`. -/
noncomputable def stdSimplexVertices (k : ℕ) : Fin (k + 1) → Fin k → ℝ :=
  Fin.cases 0 fun i ↦ Pi.single i 1

/-- Definitional unfolding of `Papers.arxiv_2212_11712.stdSimplexVertices`. -/
theorem stdSimplexVertices_def (k : ℕ) :
    stdSimplexVertices k = Fin.cases 0 fun i ↦ Pi.single i 1 := by
  rfl

/-- Vertex `0` of `stdSimplexVertices k` is `0`. -/
@[simp, grind =]
theorem stdSimplexVertices_zero (k : ℕ) :
    stdSimplexVertices k 0 = 0 := by
  rfl

/-- Vertex `i.succ` of `stdSimplexVertices k` is `Pi.single i 1`. -/
@[simp, grind =]
theorem stdSimplexVertices_succ (k : ℕ) (i : Fin k) :
    stdSimplexVertices k i.succ = Pi.single i 1 := by
  rfl

/-- The `k + 1` vertices `stdSimplexVertices k` are affinely independent in `Fin k → ℝ`. -/
theorem affineIndependent_stdSimplexVertices (k : ℕ) :
    AffineIndependent ℝ (stdSimplexVertices k) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hcomb
  rw [Finset.univ.weightedVSub_eq_linear_combination hw0] at hcomb
  have hsucc (r : Fin k) : w r.succ = 0 := by
    have hr := congrArg (fun f : Fin k → ℝ ↦ f r) hcomb
    rw [Fin.sum_univ_succ, stdSimplexVertices_zero, smul_zero, zero_add, Finset.sum_apply] at hr
    simp only [stdSimplexVertices_succ, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Pi.zero_apply] at hr
    simpa using hr
  have hzero : w 0 = 0 := by
    rw [Fin.sum_univ_succ] at hw0
    simp only [hsucc, Finset.sum_const_zero, add_zero] at hw0
    exact hw0
  intro j
  exact Fin.cases hzero hsucc j

/-- Explicit normalized barycentric coordinates of any `p : Fin k → ℝ` with respect to
`stdSimplexVertices k`. -/
theorem isNormBaryCoords_stdSimplexVertices (k : ℕ) (p : Fin k → ℝ) :
    IsNormBaryCoords (stdSimplexVertices k) p (Fin.cases (1 - ∑ i : Fin k, p i) p) := by
  rw [isNormBaryCoords_iff]
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.cases_zero]
    simp only [Fin.cases_succ]
    ring
  · ext r
    rw [Fin.sum_univ_succ, Fin.cases_zero, stdSimplexVertices_zero, smul_zero, zero_add,
      Finset.sum_apply]
    simp only [Fin.cases_succ, stdSimplexVertices_succ, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp

/-- The `k + 1` vertices `stdSimplexVertices k` affinely span `Fin k → ℝ`. -/
theorem affineSpan_stdSimplexVertices_eq_top (k : ℕ) :
    affineSpan ℝ (Set.range (stdSimplexVertices k)) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  exact (isNormBaryCoords_stdSimplexVertices k p).mem_affineSpan

/-- Canonical `AffineBasis (Fin (k + 1)) ℝ (Fin k → ℝ)` formed by `stdSimplexVertices k`. -/
noncomputable def stdSimplexBasis (k : ℕ) : AffineBasis (Fin (k + 1)) ℝ (Fin k → ℝ) :=
  AffineBasis.mk (stdSimplexVertices k) (affineIndependent_stdSimplexVertices k)
    (affineSpan_stdSimplexVertices_eq_top k)

/-- Definitional unfolding of `Papers.arxiv_2212_11712.stdSimplexBasis`. -/
theorem stdSimplexBasis_def (k : ℕ) :
    stdSimplexBasis k =
      AffineBasis.mk (stdSimplexVertices k) (affineIndependent_stdSimplexVertices k)
        (affineSpan_stdSimplexVertices_eq_top k) := by
  rfl

/-- Evaluation of `stdSimplexBasis k` at vertex `j`. -/
@[simp, grind =]
theorem stdSimplexBasis_apply (k : ℕ) (j : Fin (k + 1)) :
    stdSimplexBasis k j = stdSimplexVertices k j := by
  rfl

section GeneralAffineBasis

variable {ι M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Linear map assigning to each vector `v : M` its unique displacement-coordinate tuple
`fun i ↦ (b.coord i).linear v` relative to an affine basis `b : AffineBasis ι ℝ M`. -/
noncomputable def dispCoords (b : AffineBasis ι ℝ M) : M →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i ↦ (b.coord i).linear

/-- Definitional unfolding of `Papers.arxiv_2212_11712.dispCoords`. -/
theorem dispCoords_def (b : AffineBasis ι ℝ M) :
    dispCoords b = LinearMap.pi fun i ↦ (b.coord i).linear := by
  rfl

/-- Coordinatewise evaluation of `dispCoords b v`. -/
@[simp, grind =]
theorem dispCoords_apply (b : AffineBasis ι ℝ M) (v : M) (i : ι) :
    dispCoords b v i = (b.coord i).linear v := by
  rfl

/-- For any basepoint `p : M`, `dispCoords b v` equals `b.coords (v + p) - b.coords p`. -/
theorem dispCoords_eq_coords_sub (b : AffineBasis ι ℝ M) (v p : M) :
    dispCoords b v = b.coords (v + p) - b.coords p := by
  ext i
  have hvadd : b.coord i (v + p) = (b.coord i).linear v + b.coord i p :=
    (b.coord i).map_vadd p v
  simp only [dispCoords_apply, Pi.sub_apply, AffineBasis.coords_apply, hvadd, add_sub_cancel_right]

/-- Difference of basis vertices `b i - b j` maps under `dispCoords b` to
`Pi.single i 1 - Pi.single j 1`. -/
theorem dispCoords_sub_vertex [DecidableEq ι] (b : AffineBasis ι ℝ M) (i j : ι) :
    dispCoords b (b i - b j) = Pi.single i 1 - Pi.single j 1 := by
  have hsub := dispCoords_eq_coords_sub b (b i - b j) (b j)
  rw [sub_add_cancel] at hsub
  rw [hsub]
  ext k
  simp only [Pi.sub_apply, AffineBasis.coords_apply, b.coord_apply, Pi.single_apply, eq_comm]

section FintypeBasis

variable [Fintype ι]

/-- For an affine basis `b : AffineBasis ι ℝ M` and any point `q : M`, `b.coords q` gives
generalized normalized barycentric coordinates of `q`. -/
theorem isNormBaryCoords_coords (b : AffineBasis ι ℝ M) (q : M) :
    IsNormBaryCoords b q (b.coords q) := by
  rw [isNormBaryCoords_iff_affineCombination]
  exact ⟨b.sum_coord_apply_eq_one q, b.affineCombination_coord_eq_self q⟩

/-- Every vector `v : M` has `dispCoords b v` as a generalized displacement vector with respect to
`b`. -/
theorem isDispVector_dispCoords (b : AffineBasis ι ℝ M) (v : M) :
    IsDispVector b v (dispCoords b v) := by
  rw [isDispVector_iff]
  refine ⟨0, b.coords 0, isNormBaryCoords_coords b 0, ?_⟩
  have heq : b.coords 0 + dispCoords b v = b.coords (v + 0) := by
    rw [dispCoords_eq_coords_sub b v 0, add_sub_cancel]
  rw [heq]
  exact isNormBaryCoords_coords b (v + 0)

/-- Relative to an affine basis `b`, a tuple `vbar : ι → ℝ` is a generalized displacement vector of
`v` if and only if `vbar = dispCoords b v`. -/
theorem isDispVector_iff_eq_dispCoords (b : AffineBasis ι ℝ M) (v : M) (vbar : ι → ℝ) :
    IsDispVector b v vbar ↔ vbar = dispCoords b v :=
  ⟨fun hv ↦ eq_of_isDispVector b.ind hv (isDispVector_dispCoords b v),
    fun h ↦ h ▸ isDispVector_dispCoords b v⟩

/-- The coordinate sum `∑ i, dispCoords b v i` vanishes for every `v : M`. -/
theorem sum_dispCoords_eq_zero (b : AffineBasis ι ℝ M) (v : M) :
    ∑ i, dispCoords b v i = 0 :=
  (isDispVector_dispCoords b v).sum_eq_zero

/-- Linear reconstruction `∑ i, dispCoords b v i • b i = v` for every `v : M`. -/
theorem sum_dispCoords_smul_eq (b : AffineBasis ι ℝ M) (v : M) :
    ∑ i, dispCoords b v i • b i = v :=
  (isDispVector_dispCoords b v).sum_smul_eq

/-- Right-inverse law on the zero-sum hyperplane: for any `w : ι → ℝ` with `∑ i, w i = 0`,
`dispCoords b (∑ i, w i • b i) = w`. -/
theorem dispCoords_sum_smul_eq (b : AffineBasis ι ℝ M) {w : ι → ℝ} (hw : ∑ i, w i = 0) :
    dispCoords b (∑ i, w i • b i) = w := by
  have : Nonempty ι := b.nonempty
  have hdisp : IsDispVector b (∑ i, w i • b i) w :=
    isDispVector_iff_sum_eq_zero_and_sum_smul.mpr ⟨hw, rfl⟩
  exact ((isDispVector_iff_eq_dispCoords b _ w).mp hdisp).symm

/-- Bilinear form on `M` induced via the barycentric scalar-product formula `(BSP)` by an affine
basis `b : AffineBasis ι ℝ M` and a candidate squared-distance matrix `D : Matrix ι ι ℝ`:
`inducedBilinForm b D u v = dispCoords b u ⬝ᵥ ((-((1 / 2 : ℝ)) • D) *ᵥ dispCoords b v)`. -/
noncomputable def inducedBilinForm (b : AffineBasis ι ℝ M) (D : Matrix ι ι ℝ) :
    LinearMap.BilinForm ℝ M :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ dispCoords b u ⬝ᵥ ((-((1 / 2 : ℝ)) • D) *ᵥ dispCoords b v))
    (fun u₁ u₂ v ↦ by rw [map_add, add_dotProduct])
    (fun c u v ↦ by rw [map_smul, smul_dotProduct, smul_eq_mul])
    (fun u v₁ v₂ ↦ by rw [map_add, Matrix.mulVec_add, dotProduct_add])
    (fun c u v ↦ by rw [map_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul])

/-- Definitional unfolding of `Papers.arxiv_2212_11712.inducedBilinForm`. -/
theorem inducedBilinForm_def (b : AffineBasis ι ℝ M) (D : Matrix ι ι ℝ) :
    inducedBilinForm b D =
      LinearMap.mk₂ ℝ
        (fun u v ↦ dispCoords b u ⬝ᵥ ((-((1 / 2 : ℝ)) • D) *ᵥ dispCoords b v))
        (fun u₁ u₂ v ↦ by rw [map_add, add_dotProduct])
        (fun c u v ↦ by rw [map_smul, smul_dotProduct, smul_eq_mul])
        (fun u v₁ v₂ ↦ by rw [map_add, Matrix.mulVec_add, dotProduct_add])
        (fun c u v ↦ by rw [map_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]) := by
  rfl

/-- Bilinear evaluation of `inducedBilinForm b D` at `(u, v)`. -/
@[simp, grind =]
theorem inducedBilinForm_apply (b : AffineBasis ι ℝ M) (D : Matrix ι ι ℝ) (u v : M) :
    inducedBilinForm b D u v = dispCoords b u ⬝ᵥ ((-((1 / 2 : ℝ)) • D) *ᵥ dispCoords b v) := by
  rfl

/-- Factored scalar representation of `inducedBilinForm b D u v`. -/
theorem inducedBilinForm_eq_neg_half_mul (b : AffineBasis ι ℝ M) (D : Matrix ι ι ℝ) (u v : M) :
    inducedBilinForm b D u v = -(1 / 2 : ℝ) * (dispCoords b u ⬝ᵥ (D *ᵥ dispCoords b v)) := by
  rw [inducedBilinForm_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Double-sum expansion `u ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, u i * v j * A i j`. -/
theorem dotProduct_mulVec_eq_sum (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, u i * v j * A i j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Double-sum expansion of `inducedBilinForm b D u v`. -/
theorem inducedBilinForm_eq_sum (b : AffineBasis ι ℝ M) (D : Matrix ι ι ℝ) (u v : M) :
    inducedBilinForm b D u v =
      -(1 / 2 : ℝ) * ∑ i, ∑ j, dispCoords b u i * dispCoords b v j * D i j := by
  rw [inducedBilinForm_eq_neg_half_mul, dotProduct_mulVec_eq_sum]

/-- When `D` is symmetric, `inducedBilinForm b D` is a symmetric bilinear form on `M`. -/
theorem isSymm_inducedBilinForm (b : AffineBasis ι ℝ M) {D : Matrix ι ι ℝ} (hD : D.IsSymm) :
    (inducedBilinForm b D).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  rw [inducedBilinForm_eq_sum, inducedBilinForm_eq_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hD.apply i j]
  ring

/-- When `D` is symmetric with zero diagonal (`∀ i, D i i = 0`), the squared-distance matrix of `b`
with respect to `inducedBilinForm b D` recovers `D`. -/
theorem sqDistMatrix_inducedBilinForm (b : AffineBasis ι ℝ M) {D : Matrix ι ι ℝ}
    (hD_symm : D.IsSymm) (hD_diag : ∀ i, D i i = 0) :
    sqDistMatrix (inducedBilinForm b D) b = D := by
  classical
  ext i j
  rw [sqDistMatrix_apply, inducedBilinForm_eq_neg_half_mul, dispCoords_sub_vertex]
  rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, single_dotProduct, single_dotProduct, single_dotProduct,
    single_dotProduct]
  simp only [one_mul, Matrix.col_apply, hD_diag i, hD_diag j, hD_symm.apply j i]
  ring

/-- Uniqueness via `theorem_bsp`: any symmetric bilinear form `B` on `M` satisfying
`sqDistMatrix B b = D` equals `inducedBilinForm b D`. -/
theorem eq_inducedBilinForm_of_sqDistMatrix_eq (b : AffineBasis ι ℝ M)
    {B : LinearMap.BilinForm ℝ M} {D : Matrix ι ι ℝ} (hB : B.IsSymm)
    (hD : sqDistMatrix B b = D) :
    B = inducedBilinForm b D := by
  ext u v
  rw [theorem_bsp hB (isDispVector_dispCoords b u) (isDispVector_dispCoords b v), hD,
    inducedBilinForm_apply]

/-- Nonnegativity of the quadratic form `sqNorm (inducedBilinForm b D)` across all vectors `v : M`
is equivalent to the negative-type inequality `∑ i, ∑ j, c i * c j * D i j ≤ 0` for all zero-sum
weight vectors `c : ι → ℝ`. -/
theorem inducedBilinForm_sqNorm_nonneg_iff_zero_sum_nonpos (b : AffineBasis ι ℝ M)
    (D : Matrix ι ι ℝ) :
    (∀ v : M, 0 ≤ sqNorm (inducedBilinForm b D) v) ↔
      ∀ c : ι → ℝ, ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * D i j ≤ 0 := by
  constructor
  · intro hpos c hc
    have hv := hpos (∑ i, c i • b i)
    rw [sqNorm_apply, inducedBilinForm_eq_sum, dispCoords_sum_smul_eq b hc] at hv
    linarith
  · intro hneg v
    have hc := hneg (dispCoords b v) (sum_dispCoords_eq_zero b v)
    rw [sqNorm_apply, inducedBilinForm_eq_sum]
    linarith

end FintypeBasis

/-- **Existence and uniqueness of the induced symmetric bilinear form on an affine basis**: for any
finite affine basis `b : AffineBasis ι ℝ M` and any hollow symmetric matrix `D : Matrix ι ι ℝ`,
there exists a unique symmetric bilinear form `B` on `M` with `sqDistMatrix B b = D`. -/
theorem existsUnique_isSymm_bilinForm_sqDistMatrix_of_affineBasis [Finite ι]
    (b : AffineBasis ι ℝ M) {D : Matrix ι ι ℝ} (hD_symm : D.IsSymm) (hD_diag : ∀ i, D i i = 0) :
    ∃! B : LinearMap.BilinForm ℝ M, B.IsSymm ∧ sqDistMatrix B b = D := by
  cases nonempty_fintype ι
  exact ⟨inducedBilinForm b D,
    ⟨isSymm_inducedBilinForm b hD_symm, sqDistMatrix_inducedBilinForm b hD_symm hD_diag⟩,
    fun _ ⟨hB_symm, hB_mat⟩ ↦ eq_inducedBilinForm_of_sqDistMatrix_eq b hB_symm hB_mat⟩

/-- **Existence and uniqueness of the induced pseudo-Euclidean scalar product on `Fin k → ℝ`**:
for any hollow symmetric `(k + 1) × (k + 1)` matrix `D`, there exists a unique symmetric bilinear
form `B` on `Fin k → ℝ` agreeing with `D` on `stdSimplexVertices k`. -/
theorem existsUnique_isSymm_bilinForm_sqDistMatrix_stdSimplexVertices (k : ℕ)
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hD_symm : D.IsSymm)
    (hD_diag : ∀ i, D i i = 0) :
    ∃! B : LinearMap.BilinForm ℝ (Fin k → ℝ),
      B.IsSymm ∧ sqDistMatrix B (stdSimplexVertices k) = D :=
  existsUnique_isSymm_bilinForm_sqDistMatrix_of_affineBasis (stdSimplexBasis k) hD_symm hD_diag

end GeneralAffineBasis

end InducedBilinearForm

end Papers.arxiv_2212_11712

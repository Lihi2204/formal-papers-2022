module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Aragon, Julian Fernandez Bonder,
   Diana Rubio, "Effective numerical computation of $p(x)-$Laplace equations in 2D",
   arXiv:2204.08054v2, https://arxiv.org/abs/2204.08054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PlanarTriangle
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Relation
public import Papers.arxiv_2204_08054.ScalarAlgorithm

/-!
# 2D $P_1$ Triangular Finite Element Discretization of the Decomposition–Coordination Method

This module formalizes the two-dimensional piecewise-linear ($P_1$) triangular finite element
discretization of the decomposition–coordination algorithm from Adriana Aragón, Julián Fernández
Bonder, and Diana Rubio, *Effective numerical computation of $p(x)$-Laplace equations in 2D*
(`arXiv:2204.08054v2`), built on `FiniteElement.PlanarTriangle` and `Matrix.PosDef` infrastructure
under standard Lean axioms.

## Main declarations

* Mesh and $P_1$ geometry: `Vec2`, `prodToVec2`, `Triangulation2D`, `triCoords`, `triArea`,
  `triArea_pos`, `elemVertices_injective`, `triBarycenter`, `p1GradOnElem`, `basisGradOnElem`,
  `p1GradOnElem_eq_sum_basisGradOnElem`, `p1GradOnElem_eq_zero_iff`.
* Stiffness matrix and discrete divergence: `stiffnessMatrix`,
  `stiffnessMatrix_eq_two_smul_ellipticStiffnessMatrix`, `isSymm_stiffnessMatrix`,
  `posSemidef_stiffnessMatrix`, `dotProduct_stiffnessMatrix_mulVec`,
  `dotProduct_stiffnessMatrix_mulVec_self`, `elemExponents`, `divVector`, `dotProduct_divVector`.
* Dirichlet imposition and interior positive definiteness: `InteriorIdx`, `interiorStiffness`,
  `dirichletRhsAdjustment`, `extendWithDirichlet`, `restrictInterior`, `extendZeroDirichlet`,
  `posDef_interiorStiffness_iff_dirichlet_anchors`, `ElemAdjacent`,
  `posDef_interiorStiffness_of_dirichlet_reachable`, `solveInteriorPoisson`,
  `existsUnique_interiorPoisson`, `interiorStiffnessLinearEquiv`, `solveDiscretePoisson`,
  `existsUnique_discretePoisson`.
* Discrete iteration and stopping criterion: `solveAlgVecEqBisection`, `femDecompStep`,
  `femDecompStep_bisection`, `tendsto_femDecompStep_bisection`, `femDecompStep_weakPoisson`,
  `femDecompStep_algEq`, `femDecompStep_eta_eq`, `femDecompStep_fixedPoint_iff`, `relError`,
  `IsConverged`, `isConverged_iff`.
* Concrete $2 \times 2$ unit-square witness: `unitSquare2x2Mesh`,
  `posDef_interiorStiffness_unitSquare2x2`, `exists_nontrivial_femDecompStep_unitSquare2x2`,
  `erratum_lines225_229_sign_counterexample`.

## Source correspondence

* Section 3 (`vertex_coordinates`, `elem_vertices`, `dirichlet`, `A`): `Triangulation2D`,
  `triCoords`, `triArea`, `p1GradOnElem`, `basisGradOnElem`, `stiffnessMatrix`.
* Section 3.1–3.3: `elemExponents`, `interiorStiffness`, `dirichletRhsAdjustment`,
  `solveDiscretePoisson`, `divVector`, `femDecompStep`, `femDecompStep_bisection`, `relError`,
  `IsConverged`.

## Formalization Notes

* Section 3.2 (lines 225 and 229 of `aragon-bonder-rubio.tex`, `arXiv:2204.08054v2`): step 1 defines
  `g(k) = ∫_Ω (η - ν) · ∇φ_k dx` (missing the minus sign from integrating `∇ · (η - ν)` by
  parts against `φ_k ∈ H^1_0(Ω)`), and step 2 solves `A u = g + f` instead of `A u = f - g`
  (as required by `\eqref{eq.u}` and Section 4, line 358). Consequently, a true discrete
  $p$-Laplacian solution fails to be a fixed point of the literal `A u = g + f` update
  (verified on the $2 \times 2$ unit-square mesh for $p = 4$ in
  `erratum_lines225_229_sign_counterexample`). The definition `femDecompStep` uses
  `fVec - divVector T η ν`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2204_08054

/-! ### 1. Planar Euclidean Vectors and `Triangulation2D` Geometry -/

section PlanarVectors

/-- Canonical planar Euclidean vector space `ℝ²` endowed with Euclidean `ℓ²` norm/inner product. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Embed a Cartesian coordinate pair `(x, y) : ℝ × ℝ` into `Vec2`. -/
def prodToVec2 (p : ℝ × ℝ) : Vec2 := WithLp.toLp 2 ![p.1, p.2]
/-- Definitional unfolding of `prodToVec2`. -/
theorem prodToVec2_def (p : ℝ × ℝ) : prodToVec2 p = WithLp.toLp 2 ![p.1, p.2] := rfl
@[simp, grind =] theorem prodToVec2_apply_zero (p : ℝ × ℝ) : prodToVec2 p 0 = p.1 := rfl
@[simp, grind =] theorem prodToVec2_apply_one (p : ℝ × ℝ) : prodToVec2 p 1 = p.2 := rfl
@[simp] theorem prodToVec2_zero : prodToVec2 (0 : ℝ × ℝ) = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem prodToVec2_add (p q : ℝ × ℝ) :
    prodToVec2 (p + q) = prodToVec2 p + prodToVec2 q := by ext i; fin_cases i <;> rfl
@[simp] theorem prodToVec2_sub (p q : ℝ × ℝ) :
    prodToVec2 (p - q) = prodToVec2 p - prodToVec2 q := by ext i; fin_cases i <;> rfl
@[simp] theorem prodToVec2_smul (c : ℝ) (p : ℝ × ℝ) :
    prodToVec2 (c • p) = c • prodToVec2 p := by ext i; fin_cases i <;> rfl
@[simp] theorem prodToVec2_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    prodToVec2 (∑ i ∈ s, f i) = ∑ i ∈ s, prodToVec2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, prodToVec2_add, ih, Finset.sum_insert ha]
@[simp, grind =] theorem inner_prodToVec2 (p q : ℝ × ℝ) :
    ⟪prodToVec2 p, prodToVec2 q⟫_ℝ = p.1 * q.1 + p.2 * q.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, prodToVec2_apply_zero, prodToVec2_apply_one]; ring
@[simp, grind =] theorem norm_sq_prodToVec2 (p : ℝ × ℝ) :
    ‖prodToVec2 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_prodToVec2]; ring
private lemma inner_vec2_eq (u v : Vec2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

end PlanarVectors

section TriangulationGeometry

/-- Planar triangular finite element mesh with `Nn` vertices, `Nt` positively oriented triangular
elements, and a set `dirichlet` of Dirichlet boundary vertex indices. -/
structure Triangulation2D (Nn Nt : ℕ) where
  /-- Planar coordinates of the `Nn` mesh vertices. -/
  vertexCoords : Fin Nn → ℝ × ℝ
  /-- Triple of vertex indices forming each of the `Nt` triangular elements. -/
  elemVertices : Fin Nt → Fin 3 → Fin Nn
  /-- Finset of vertex indices carrying Dirichlet boundary conditions. -/
  dirichlet : Finset (Fin Nn)
  /-- Positive orientation (positive area) of every triangular element. -/
  elemNondegen :
    ∀ t : Fin Nt, FiniteElement.PlanarTriangle.IsPositivelyOriented
      (fun k ↦ vertexCoords (elemVertices t k))

variable {Nn Nt : ℕ}

/-- Triangle vertex coordinates `(x₀, x₁, x₂)` of element `t`. -/
def triCoords (T : Triangulation2D Nn Nt) (t : Fin Nt) : Fin 3 → ℝ × ℝ :=
  fun k ↦ T.vertexCoords (T.elemVertices t k)
/-- Definitional unfolding of `triCoords`. -/
theorem triCoords_def (T : Triangulation2D Nn Nt) (t : Fin Nt) :
    triCoords T t = fun k ↦ T.vertexCoords (T.elemVertices t k) := rfl
@[simp, grind =] theorem triCoords_apply (T : Triangulation2D Nn Nt) (t : Fin Nt) (k : Fin 3) :
    triCoords T t k = T.vertexCoords (T.elemVertices t k) := rfl

/-- Area `|T_t|` of triangular element `t`. -/
def triArea (T : Triangulation2D Nn Nt) (t : Fin Nt) : ℝ :=
  FiniteElement.PlanarTriangle.signedArea (triCoords T t)
/-- Definitional unfolding of `triArea`. -/
theorem triArea_def (T : Triangulation2D Nn Nt) (t : Fin Nt) :
    triArea T t = FiniteElement.PlanarTriangle.signedArea (triCoords T t) := rfl
/-- Strict positivity of every element area `triArea T t`. -/
theorem triArea_pos (T : Triangulation2D Nn Nt) (t : Fin Nt) : 0 < triArea T t := T.elemNondegen t
/-- Non-vanishing of every element area `triArea T t`. -/
theorem triArea_ne_zero (T : Triangulation2D Nn Nt) (t : Fin Nt) : triArea T t ≠ 0 :=
  (triArea_pos T t).ne'
/-- Every triangular element `t` is nondegenerate (`signedArea ≠ 0`). -/
theorem elemNondegenerate (T : Triangulation2D Nn Nt) (t : Fin Nt) :
    FiniteElement.PlanarTriangle.IsNondegenerate (triCoords T t) :=
  (T.elemNondegen t).isNondegenerate
/-- The three local vertex indices of every nondegenerate triangle are pairwise distinct. -/
theorem elemVertices_injective (T : Triangulation2D Nn Nt) (t : Fin Nt) :
    Function.Injective (T.elemVertices t) := by
  intro k₁ k₂ heq; by_contra hne
  exact triArea_ne_zero T t <| FiniteElement.PlanarTriangle.signedArea_eq_zero_of_eq
    (T := triCoords T t) hne (by simp [triCoords_apply, heq])

/-- Barycenter `(x₀ + x₁ + x₂) / 3` of triangular element `t`. -/
def triBarycenter (T : Triangulation2D Nn Nt) (t : Fin Nt) : ℝ × ℝ :=
  ((1 / 3 : ℝ) * ∑ k : Fin 3, (triCoords T t k).1,
   (1 / 3 : ℝ) * ∑ k : Fin 3, (triCoords T t k).2)
/-- Definitional unfolding of `triBarycenter`. -/
theorem triBarycenter_def (T : Triangulation2D Nn Nt) (t : Fin Nt) :
    triBarycenter T t = ((1 / 3 : ℝ) * ∑ k : Fin 3, (triCoords T t k).1,
      (1 / 3 : ℝ) * ∑ k : Fin 3, (triCoords T t k).2) := rfl
@[simp, grind =] theorem triBarycenter_fst (T : Triangulation2D Nn Nt) (t : Fin Nt) :
    (triBarycenter T t).1 = (1 / 3 : ℝ) * ∑ k : Fin 3, (triCoords T t k).1 := rfl
@[simp, grind =] theorem triBarycenter_snd (T : Triangulation2D Nn Nt) (t : Fin Nt) :
    (triBarycenter T t).2 = (1 / 3 : ℝ) * ∑ k : Fin 3, (triCoords T t k).2 := rfl

/-- Constant `P₁` gradient of a local nodal vector `u : Fin 3 → ℝ` on element `t` in `Vec2`. -/
def p1GradOnElem (T : Triangulation2D Nn Nt) (t : Fin Nt) (u : Fin 3 → ℝ) : Vec2 :=
  prodToVec2 (FiniteElement.PlanarTriangle.p1Grad (triCoords T t) u)
/-- Definitional unfolding of `p1GradOnElem`. -/
theorem p1GradOnElem_def (T : Triangulation2D Nn Nt) (t : Fin Nt) (u : Fin 3 → ℝ) :
    p1GradOnElem T t u = prodToVec2 (FiniteElement.PlanarTriangle.p1Grad (triCoords T t) u) := rfl
@[simp] theorem p1GradOnElem_zero (T : Triangulation2D Nn Nt) (t : Fin Nt) :
    p1GradOnElem T t 0 = 0 := by simp [p1GradOnElem_def]
@[simp] theorem p1GradOnElem_add (T : Triangulation2D Nn Nt) (t : Fin Nt) (u v : Fin 3 → ℝ) :
    p1GradOnElem T t (u + v) = p1GradOnElem T t u + p1GradOnElem T t v := by simp [p1GradOnElem_def]
@[simp] theorem p1GradOnElem_sub (T : Triangulation2D Nn Nt) (t : Fin Nt) (u v : Fin 3 → ℝ) :
    p1GradOnElem T t (u - v) = p1GradOnElem T t u - p1GradOnElem T t v := by simp [p1GradOnElem_def]
@[simp] theorem p1GradOnElem_smul (T : Triangulation2D Nn Nt) (t : Fin Nt) (c : ℝ)
    (u : Fin 3 → ℝ) : p1GradOnElem T t (c • u) = c • p1GradOnElem T t u := by
  simp [p1GradOnElem_def]
@[simp] theorem p1GradOnElem_const (T : Triangulation2D Nn Nt) (t : Fin Nt) (c : ℝ) :
    p1GradOnElem T t (fun _ ↦ c) = 0 := by simp [p1GradOnElem_def]

/-- Constant gradient `∇φ_i|_{T_t}` of the `i`-th global `P₁` nodal basis function on element `t`.
-/
def basisGradOnElem (T : Triangulation2D Nn Nt) (t : Fin Nt) (i : Fin Nn) : Vec2 :=
  p1GradOnElem T t (fun k ↦ if T.elemVertices t k = i then (1 : ℝ) else 0)
/-- Definitional unfolding of `basisGradOnElem`. -/
theorem basisGradOnElem_def (T : Triangulation2D Nn Nt) (t : Fin Nt) (i : Fin Nn) :
    basisGradOnElem T t i =
      p1GradOnElem T t (fun k ↦ if T.elemVertices t k = i then (1 : ℝ) else 0) := rfl

/-- Decomposition of `basisGradOnElem T t i` as a sum over local vertices `k : Fin 3`. -/
theorem basisGradOnElem_eq_sum (T : Triangulation2D Nn Nt) (t : Fin Nt) (i : Fin Nn) :
    basisGradOnElem T t i = ∑ k : Fin 3, if T.elemVertices t k = i then
      prodToVec2 (FiniteElement.PlanarTriangle.p1GradBasis (triCoords T t) k) else 0 := by
  rw [basisGradOnElem_def, p1GradOnElem_def,
    FiniteElement.PlanarTriangle.p1Grad_eq_sum_p1GradBasis, prodToVec2_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp

/-- Global basis gradient at a triangle's own `k`-th vertex equals the local `P₁` basis gradient. -/
theorem basisGradOnElem_elemVertices (T : Triangulation2D Nn Nt) (t : Fin Nt) (k : Fin 3) :
    basisGradOnElem T t (T.elemVertices t k) =
      prodToVec2 (FiniteElement.PlanarTriangle.p1GradBasis (triCoords T t) k) := by
  rw [basisGradOnElem_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro _ _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd ((elemVertices_injective T t) h) hne
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- A global nodal basis function `φ_i` has zero gradient on any element `t` not containing `i`.
-/
theorem basisGradOnElem_eq_zero_of_not_mem (T : Triangulation2D Nn Nt) (t : Fin Nt) {i : Fin Nn}
    (hi : ∀ k : Fin 3, T.elemVertices t k ≠ i) : basisGradOnElem T t i = 0 := by
  rw [basisGradOnElem_eq_sum]
  exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hi k)

/-- Global-to-local gradient expansion: `p1GradOnElem` of a global nodal function `u` on `t`
equals `∑ i, u i • basisGradOnElem T t i`. -/
theorem p1GradOnElem_eq_sum_basisGradOnElem (T : Triangulation2D Nn Nt) (t : Fin Nt)
    (u : Fin Nn → ℝ) :
    p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)) =
      ∑ i : Fin Nn, u i • basisGradOnElem T t i := by
  rw [p1GradOnElem_def, FiniteElement.PlanarTriangle.p1Grad_eq_sum_p1GradBasis, prodToVec2_sum]
  simp only [basisGradOnElem_eq_sum, Finset.smul_sum, prodToVec2_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (T.elemVertices t k)]
  · simp
  · intro _ _ hne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- A local nodal function on a nondegenerate element has zero `P₁` gradient iff it is constant. -/
theorem p1GradOnElem_eq_zero_iff (T : Triangulation2D Nn Nt) (t : Fin Nt) (u : Fin 3 → ℝ) :
    p1GradOnElem T t u = 0 ↔ ∀ k₁ k₂ : Fin 3, u k₁ = u k₂ := by
  constructor
  · intro h0 k₁ k₂
    have hdot := FiniteElement.PlanarTriangle.p1Grad_dot_sub_eq (elemNondegenerate T t) u k₁ k₂
    have hf : (FiniteElement.PlanarTriangle.p1Grad (triCoords T t) u).1 = 0 := by
      simpa [p1GradOnElem_def] using congrArg (fun v : Vec2 ↦ v 0) h0
    have hs : (FiniteElement.PlanarTriangle.p1Grad (triCoords T t) u).2 = 0 := by
      simpa [p1GradOnElem_def] using congrArg (fun v : Vec2 ↦ v 1) h0
    rw [hf, hs] at hdot; linarith
  · intro hc; have hu : u = fun _ ↦ u 0 := funext fun k ↦ hc k 0; rw [hu, p1GradOnElem_const]

end TriangulationGeometry

/-! ### 2. Stiffness Matrix, Element Exponents, and Discrete Divergence -/

section StiffnessAndDivergence

variable {Nn Nt : ℕ}

/-- Global `P₁` stiffness matrix `A(i, j) = ∫_Ω ∇φ_i · ∇φ_j dx` assembled by summing constant
elementwise gradient inner products weighted by triangle area. -/
def stiffnessMatrix (T : Triangulation2D Nn Nt) : Matrix (Fin Nn) (Fin Nn) ℝ :=
  Matrix.of fun i j ↦ ∑ t : Fin Nt, triArea T t * ⟪basisGradOnElem T t i, basisGradOnElem T t j⟫_ℝ
/-- Definitional unfolding of `stiffnessMatrix`. -/
theorem stiffnessMatrix_def (T : Triangulation2D Nn Nt) :
    stiffnessMatrix T = Matrix.of fun i j ↦
      ∑ t : Fin Nt, triArea T t * ⟪basisGradOnElem T t i, basisGradOnElem T t j⟫_ℝ := rfl
@[simp, grind =] theorem stiffnessMatrix_apply (T : Triangulation2D Nn Nt) (i j : Fin Nn) :
    stiffnessMatrix T i j =
      ∑ t : Fin Nt, triArea T t * ⟪basisGradOnElem T t i, basisGradOnElem T t j⟫_ℝ := rfl
/-- Coordinate-wise formula for `stiffnessMatrix T i j`. -/
theorem stiffnessMatrix_apply_coords (T : Triangulation2D Nn Nt) (i j : Fin Nn) :
    stiffnessMatrix T i j = ∑ t : Fin Nt, triArea T t *
      (basisGradOnElem T t i 0 * basisGradOnElem T t j 0 +
       basisGradOnElem T t i 1 * basisGradOnElem T t j 1) := by
  simp only [stiffnessMatrix_apply, inner_vec2_eq]

/-- Exact identification with `2 • ellipticStiffnessMatrix` from `FiniteElement.PlanarTriangle`. -/
theorem stiffnessMatrix_eq_two_smul_ellipticStiffnessMatrix (T : Triangulation2D Nn Nt) :
    stiffnessMatrix T = (2 : ℝ) •
      FiniteElement.PlanarTriangle.ellipticStiffnessMatrix T.elemVertices (triCoords T)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext i j
  rw [stiffnessMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    FiniteElement.PlanarTriangle.ellipticStiffnessMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [basisGradOnElem_eq_sum, basisGradOnElem_eq_sum, sum_inner]
  simp_rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  by_cases h1 : T.elemVertices t k₁ = i <;> by_cases h2 : T.elemVertices t k₂ = j
  · simp [h1, h2, FiniteElement.PlanarTriangle.localStiffnessEntry_def,
      FiniteElement.PlanarTriangle.quadForm2_def, triArea_def]; ring
  all_goals simp [h1, h2]

/-- Symmetry of the global `P₁` stiffness matrix `stiffnessMatrix T`. -/
theorem isSymm_stiffnessMatrix (T : Triangulation2D Nn Nt) : (stiffnessMatrix T).IsSymm := by
  rw [stiffnessMatrix_eq_two_smul_ellipticStiffnessMatrix]
  exact (FiniteElement.PlanarTriangle.isSymm_ellipticStiffnessMatrix
    (fun _ ↦ Matrix.isSymm_one)).smul 2
/-- Hermitian property of the real symmetric matrix `stiffnessMatrix T`. -/
theorem isHermitian_stiffnessMatrix (T : Triangulation2D Nn Nt) :
    (stiffnessMatrix T).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_stiffnessMatrix T)

/-- Bilinear energy identity `u ⬝ᵥ (A *ᵥ v) = ∑ t, |T_t| ⟪∇u|_t, ∇v|_t⟫`. -/
theorem dotProduct_stiffnessMatrix_mulVec (T : Triangulation2D Nn Nt) (u v : Fin Nn → ℝ) :
    dotProduct u (stiffnessMatrix T *ᵥ v) = ∑ t : Fin Nt, triArea T t *
      ⟪p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)),
       p1GradOnElem T t (fun k ↦ v (T.elemVertices t k))⟫_ℝ := by
  symm; simp only [p1GradOnElem_eq_sum_basisGradOnElem]
  have hexp : ∀ t : Fin Nt,
      ⟪∑ i : Fin Nn, u i • basisGradOnElem T t i, ∑ j : Fin Nn, v j • basisGradOnElem T t j⟫_ℝ =
      ∑ i : Fin Nn, ∑ j : Fin Nn,
        u i * (v j * ⟪basisGradOnElem T t i, basisGradOnElem T t j⟫_ℝ) := fun t ↦ by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [dotProduct, Matrix.mulVec, stiffnessMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact quadratic-form Dirichlet energy identity
`u ⬝ᵥ (A *ᵥ u) = ∑ t, |T_t| * ‖p1GradOnElem T t (fun k ↦ u (T.elemVertices t k))‖ ^ 2`. -/
theorem dotProduct_stiffnessMatrix_mulVec_self (T : Triangulation2D Nn Nt) (u : Fin Nn → ℝ) :
    dotProduct u (stiffnessMatrix T *ᵥ u) =
      ∑ t : Fin Nt, triArea T t * ‖p1GradOnElem T t (fun k ↦ u (T.elemVertices t k))‖ ^ 2 := by
  rw [dotProduct_stiffnessMatrix_mulVec]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of the global `P₁` stiffness matrix `stiffnessMatrix T`. -/
theorem posSemidef_stiffnessMatrix (T : Triangulation2D Nn Nt) :
    (stiffnessMatrix T).PosSemidef := by
  rw [stiffnessMatrix_eq_two_smul_ellipticStiffnessMatrix]
  exact (FiniteElement.PlanarTriangle.posSemidef_ellipticStiffnessMatrix
    (fun t ↦ (triArea_pos T t).le) (fun _ ↦ Matrix.PosSemidef.one)).smul (by norm_num)
/-- Constant nodal vectors lie in the kernel of `stiffnessMatrix T`. -/
theorem stiffnessMatrix_mulVec_const (T : Triangulation2D Nn Nt) (c : ℝ) :
    stiffnessMatrix T *ᵥ (fun _ ↦ c) = 0 := by
  rw [stiffnessMatrix_eq_two_smul_ellipticStiffnessMatrix, Matrix.smul_mulVec,
    FiniteElement.PlanarTriangle.ellipticStiffnessMatrix_mulVec_const, smul_zero]
/-- A nodal vector has zero stiffness quadratic form iff its `P₁` gradient vanishes on all
elements. -/
theorem dotProduct_stiffnessMatrix_mulVec_eq_zero_iff (T : Triangulation2D Nn Nt) (u : Fin Nn → ℝ) :
    dotProduct u (stiffnessMatrix T *ᵥ u) = 0 ↔
      ∀ t : Fin Nt, p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)) = 0 := by
  rw [dotProduct_stiffnessMatrix_mulVec_self, Finset.sum_eq_zero_iff_of_nonneg
    fun t _ ↦ mul_nonneg (triArea_pos T t).le (sq_nonneg _)]
  simp [triArea_ne_zero T]

/-- Elementwise constant exponent vector obtained by evaluating `p` at element barycenters. -/
def elemExponents (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ) (t : Fin Nt) : ℝ :=
  p (triBarycenter T t)
/-- Definitional unfolding of `elemExponents`. -/
theorem elemExponents_def (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ) (t : Fin Nt) :
    elemExponents T p t = p (triBarycenter T t) := rfl
@[simp, grind =] theorem elemExponents_apply (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ)
    (t : Fin Nt) : elemExponents T p t = p (triBarycenter T t) := rfl

/-- Discrete vector-field divergence pairing `∫_Ω (η - ν) · ∇φ_k dx` on `P₁` elements. -/
def divVector (T : Triangulation2D Nn Nt) (η ν : Fin Nt → Vec2) (k : Fin Nn) : ℝ :=
  ∑ t : Fin Nt, triArea T t * ⟪η t - ν t, basisGradOnElem T t k⟫_ℝ
/-- Definitional unfolding of `divVector`. -/
theorem divVector_def (T : Triangulation2D Nn Nt) (η ν : Fin Nt → Vec2) :
    divVector T η ν =
      fun k ↦ ∑ t : Fin Nt, triArea T t * ⟪η t - ν t, basisGradOnElem T t k⟫_ℝ := rfl
@[simp, grind =] theorem divVector_apply (T : Triangulation2D Nn Nt) (η ν : Fin Nt → Vec2)
    (k : Fin Nn) :
    divVector T η ν k = ∑ t : Fin Nt, triArea T t * ⟪η t - ν t, basisGradOnElem T t k⟫_ℝ := rfl
/-- Coordinate-wise expansion of `divVector T η ν k`. -/
theorem divVector_apply_coords (T : Triangulation2D Nn Nt) (η ν : Fin Nt → Vec2) (k : Fin Nn) :
    divVector T η ν k = ∑ t : Fin Nt, triArea T t *
      ((η t 0 - ν t 0) * basisGradOnElem T t k 0 + (η t 1 - ν t 1) * basisGradOnElem T t k 1) := by
  simp only [divVector_apply, inner_vec2_eq, PiLp.sub_apply]

/-- Weak pairing identity `w ⬝ᵥ divVector T η ν = ∑ t, |T_t| ⟪η t - ν t, ∇w|_t⟫`. -/
theorem dotProduct_divVector (T : Triangulation2D Nn Nt) (η ν : Fin Nt → Vec2) (w : Fin Nn → ℝ) :
    dotProduct w (divVector T η ν) = ∑ t : Fin Nt, triArea T t *
      ⟪η t - ν t, p1GradOnElem T t (fun k ↦ w (T.elemVertices t k))⟫_ℝ := by
  symm; simp only [p1GradOnElem_eq_sum_basisGradOnElem, inner_sum, real_inner_smul_right,
    Finset.mul_sum]; rw [Finset.sum_comm]; simp only [dotProduct, divVector_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

end StiffnessAndDivergence

/-! ### 3. Dirichlet Boundary Imposition and Interior Positive Definiteness -/

section DirichletBoundary

variable {Nn Nt : ℕ}

/-- Subtype of interior (free, non-Dirichlet) vertex indices. -/
abbrev InteriorIdx (T : Triangulation2D Nn Nt) : Type := {i : Fin Nn // i ∉ T.dirichlet}

/-- Extend an interior nodal vector `uInt` by prescribed Dirichlet boundary values `g`. -/
def extendWithDirichlet (T : Triangulation2D Nn Nt) (g : Fin Nn → ℝ)
    (uInt : InteriorIdx T → ℝ) (i : Fin Nn) : ℝ :=
  if h : i ∈ T.dirichlet then g i else uInt ⟨i, h⟩

/-- Restrict a global nodal vector `u : Fin Nn → ℝ` to interior vertices. -/
def restrictInterior (T : Triangulation2D Nn Nt) (u : Fin Nn → ℝ) (i : InteriorIdx T) : ℝ := u i.1

/-- Zero-extension of an interior nodal vector `vInt` by `0` on Dirichlet vertices. -/
def extendZeroDirichlet (T : Triangulation2D Nn Nt) (vInt : InteriorIdx T → ℝ) (i : Fin Nn) : ℝ :=
  extendWithDirichlet T 0 vInt i

@[simp, grind =] theorem extendWithDirichlet_of_mem (T : Triangulation2D Nn Nt) (g : Fin Nn → ℝ)
    (uInt : InteriorIdx T → ℝ) {i : Fin Nn} (hi : i ∈ T.dirichlet) :
    extendWithDirichlet T g uInt i = g i := by simp [extendWithDirichlet, hi]
@[simp, grind =] theorem extendWithDirichlet_of_not_mem (T : Triangulation2D Nn Nt)
    (g : Fin Nn → ℝ) (uInt : InteriorIdx T → ℝ) {i : Fin Nn} (hi : i ∉ T.dirichlet) :
    extendWithDirichlet T g uInt i = uInt ⟨i, hi⟩ := by simp [extendWithDirichlet, hi]
@[simp, grind =] theorem restrictInterior_apply (T : Triangulation2D Nn Nt) (u : Fin Nn → ℝ)
    (i : InteriorIdx T) : restrictInterior T u i = u i.1 := rfl
@[simp] theorem restrictInterior_extendWithDirichlet (T : Triangulation2D Nn Nt) (g : Fin Nn → ℝ)
    (uInt : InteriorIdx T → ℝ) : restrictInterior T (extendWithDirichlet T g uInt) = uInt := by
  ext ⟨i, hi⟩; simp [extendWithDirichlet_of_not_mem T g uInt hi]
@[simp] theorem extendWithDirichlet_restrictInterior (T : Triangulation2D Nn Nt) (g : Fin Nn → ℝ)
    {u : Fin Nn → ℝ} (hu : ∀ i ∈ T.dirichlet, u i = g i) :
    extendWithDirichlet T g (restrictInterior T u) = u := by
  ext i; by_cases hi : i ∈ T.dirichlet
  · rw [extendWithDirichlet_of_mem T g _ hi, hu i hi]
  · rw [extendWithDirichlet_of_not_mem T g _ hi, restrictInterior_apply]

/-- Principal submatrix of `stiffnessMatrix T` indexed by interior vertices. -/
def interiorStiffness (T : Triangulation2D Nn Nt) : Matrix (InteriorIdx T) (InteriorIdx T) ℝ :=
  (stiffnessMatrix T).submatrix Subtype.val Subtype.val
/-- Definitional unfolding of `interiorStiffness`. -/
theorem interiorStiffness_def (T : Triangulation2D Nn Nt) :
    interiorStiffness T = (stiffnessMatrix T).submatrix Subtype.val Subtype.val := rfl
@[simp, grind =] theorem interiorStiffness_apply (T : Triangulation2D Nn Nt)
    (i j : InteriorIdx T) : interiorStiffness T i j = stiffnessMatrix T i.1 j.1 := rfl

/-- Adjusted right-hand side on interior vertices incorporating Dirichlet boundary lifting. -/
def dirichletRhsAdjustment (T : Triangulation2D Nn Nt) (g rhs : Fin Nn → ℝ)
    (i : InteriorIdx T) : ℝ := rhs i.1 - ∑ j ∈ T.dirichlet, stiffnessMatrix T i.1 j * g j
/-- Definitional unfolding of `dirichletRhsAdjustment`. -/
theorem dirichletRhsAdjustment_def (T : Triangulation2D Nn Nt) (g rhs : Fin Nn → ℝ) :
    dirichletRhsAdjustment T g rhs =
      fun i ↦ rhs i.1 - ∑ j ∈ T.dirichlet, stiffnessMatrix T i.1 j * g j := rfl
@[simp, grind =] theorem dirichletRhsAdjustment_apply (T : Triangulation2D Nn Nt)
    (g rhs : Fin Nn → ℝ) (i : InteriorIdx T) :
    dirichletRhsAdjustment T g rhs i =
      rhs i.1 - ∑ j ∈ T.dirichlet, stiffnessMatrix T i.1 j * g j := rfl

private lemma sum_fin_split_dirichlet (T : Triangulation2D Nn Nt) (f : Fin Nn → ℝ) :
    ∑ j : Fin Nn, f j = (∑ j : InteriorIdx T, f j.1) + ∑ j ∈ T.dirichlet, f j := by
  classical
  have hpart : ∑ j : Fin Nn, f j =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ T.dirichlet), f j) +
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ T.dirichlet), f j) := by
    simp only [Finset.sum_filter_not_add_sum_filter]
  have hsub : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ T.dirichlet), f j =
      ∑ j : InteriorIdx T, f j.1 := Finset.sum_subtype _ (fun _ ↦ by simp) f
  rw [hpart, hsub]; exact congrArg (_ + ·) (Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl)

/-- Equivalence between the reduced interior linear system and interior rows of the global system.
-/
theorem interiorStiffness_mulVec_eq_iff (T : Triangulation2D Nn Nt) (g rhs : Fin Nn → ℝ)
    (uInt : InteriorIdx T → ℝ) :
    interiorStiffness T *ᵥ uInt = dirichletRhsAdjustment T g rhs ↔
      ∀ i : Fin Nn, i ∉ T.dirichlet →
        (stiffnessMatrix T *ᵥ extendWithDirichlet T g uInt) i = rhs i := by
  have hrow : ∀ i : InteriorIdx T,
      (stiffnessMatrix T *ᵥ extendWithDirichlet T g uInt) i.1 =
        (interiorStiffness T *ᵥ uInt) i +
          ∑ j ∈ T.dirichlet, stiffnessMatrix T i.1 j * g j := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]; rw [sum_fin_split_dirichlet T]; congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [interiorStiffness_apply, extendWithDirichlet_of_not_mem T g uInt j.2]
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [extendWithDirichlet_of_mem T g uInt hj]
  constructor
  · intro heq i hi; have hi' := congrFun heq ⟨i, hi⟩
    rw [dirichletRhsAdjustment_apply] at hi'; rw [hrow ⟨i, hi⟩, hi', sub_add_cancel]
  · intro hglob; ext i
    rw [dirichletRhsAdjustment_apply, eq_sub_iff_add_eq, ← hrow i]; exact hglob i.1 i.2

/-- Symmetry of the reduced interior stiffness matrix `interiorStiffness T`. -/
theorem isSymm_interiorStiffness (T : Triangulation2D Nn Nt) : (interiorStiffness T).IsSymm :=
  (isSymm_stiffnessMatrix T).submatrix Subtype.val
/-- Positive semidefiniteness of the reduced interior stiffness matrix `interiorStiffness T`. -/
theorem posSemidef_interiorStiffness (T : Triangulation2D Nn Nt) :
    (interiorStiffness T).PosSemidef := (posSemidef_stiffnessMatrix T).submatrix Subtype.val

/-- Quadratic-form identity for `interiorStiffness T` in terms of `extendZeroDirichlet`. -/
theorem dotProduct_interiorStiffness_mulVec (T : Triangulation2D Nn Nt)
    (uInt vInt : InteriorIdx T → ℝ) :
    dotProduct uInt (interiorStiffness T *ᵥ vInt) =
      dotProduct (extendZeroDirichlet T uInt)
        (stiffnessMatrix T *ᵥ extendZeroDirichlet T vInt) := by
  simp only [dotProduct, Matrix.mulVec]; rw [sum_fin_split_dirichlet T]
  have hdir0 : ∑ i ∈ T.dirichlet, extendZeroDirichlet T uInt i *
      ∑ j : Fin Nn, stiffnessMatrix T i j * extendZeroDirichlet T vInt j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [extendZeroDirichlet, hi]
  rw [hdir0, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extendZeroDirichlet, extendWithDirichlet_of_not_mem T 0 uInt i.2, sum_fin_split_dirichlet T]
  have hdir1 : ∑ j ∈ T.dirichlet, stiffnessMatrix T i.1 j * extendZeroDirichlet T vInt j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [extendZeroDirichlet, hj]
  rw [hdir1, add_zero]; exact congrArg (_ * ·) <| Finset.sum_congr rfl fun j _ ↦ by
    rw [interiorStiffness_apply, extendZeroDirichlet, extendWithDirichlet_of_not_mem T 0 vInt j.2]

/-- Dirichlet energy identity for the interior stiffness quadratic form via zero boundary extension.
-/
theorem dotProduct_interiorStiffness_mulVec_self (T : Triangulation2D Nn Nt)
    (vInt : InteriorIdx T → ℝ) :
    dotProduct vInt (interiorStiffness T *ᵥ vInt) =
      ∑ t : Fin Nt, triArea T t *
        ‖p1GradOnElem T t (fun k ↦ extendZeroDirichlet T vInt (T.elemVertices t k))‖ ^ 2 := by
  rw [dotProduct_interiorStiffness_mulVec, dotProduct_stiffnessMatrix_mulVec_self]

/-- Exact characterization of positive definiteness of `interiorStiffness T`. -/
theorem posDef_interiorStiffness_iff_dirichlet_anchors (T : Triangulation2D Nn Nt) :
    (interiorStiffness T).PosDef ↔
      ∀ u : Fin Nn → ℝ, (∀ i ∈ T.dirichlet, u i = 0) →
        (∀ t : Fin Nt, p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)) = 0) → u = 0 := by
  constructor
  · intro hPos u hdir hgrad; let vInt := restrictInterior T u
    have hext : extendZeroDirichlet T vInt = u := extendWithDirichlet_restrictInterior T 0 hdir
    have hdot0 : dotProduct vInt (interiorStiffness T *ᵥ vInt) = 0 := by
      rw [dotProduct_interiorStiffness_mulVec_self, hext]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [hgrad t, norm_zero, sq, mul_zero, mul_zero]
    have hv0 : vInt = 0 := by_contra fun hne ↦ by
      have hpos := hPos.dotProduct_mulVec_pos hne; rw [star_trivial, hdot0] at hpos
      exact lt_irrefl 0 hpos
    rw [← hext, hv0]; ext i; by_cases hi : i ∈ T.dirichlet <;> simp [extendZeroDirichlet, hi]
  · intro hAnchor
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_interiorStiffness T)) fun vInt hv ↦ ?_
    rw [star_trivial]; refine lt_of_le_of_ne
      (by simpa [star_trivial] using (posSemidef_interiorStiffness T).dotProduct_mulVec_nonneg vInt)
      fun h0 ↦ hv ?_
    have hgrad0 := (dotProduct_stiffnessMatrix_mulVec_eq_zero_iff T
      (extendZeroDirichlet T vInt)).mp
      (by rw [← dotProduct_interiorStiffness_mulVec]; exact h0.symm)
    have hdir0 : ∀ i ∈ T.dirichlet, extendZeroDirichlet T vInt i = 0 := fun i hi ↦ by
      simp [extendZeroDirichlet, hi]
    have hu0 := hAnchor (extendZeroDirichlet T vInt) hdir0 hgrad0
    ext i; simpa [extendZeroDirichlet, i.2] using congrFun hu0 i.1

/-- Mesh edge-adjacency relation: vertices `i` and `j` belong to a common triangular element. -/
def ElemAdjacent (T : Triangulation2D Nn Nt) (i j : Fin Nn) : Prop :=
  ∃ (t : Fin Nt) (k₁ k₂ : Fin 3), T.elemVertices t k₁ = i ∧ T.elemVertices t k₂ = j
/-- Definitional unfolding of `ElemAdjacent`. -/
theorem elemAdjacent_def (T : Triangulation2D Nn Nt) (i j : Fin Nn) :
    ElemAdjacent T i j ↔
      ∃ (t : Fin Nt) (k₁ k₂ : Fin 3), T.elemVertices t k₁ = i ∧ T.elemVertices t k₂ = j := Iff.rfl

/-- Sufficient geometric connectedness criterion for `interiorStiffness T` to be symmetric
positive definite: every interior vertex is edge-reachable from a Dirichlet boundary vertex. -/
theorem posDef_interiorStiffness_of_dirichlet_reachable (T : Triangulation2D Nn Nt)
    (hReach : ∀ i : Fin Nn, i ∉ T.dirichlet →
      ∃ d ∈ T.dirichlet, Relation.ReflTransGen (ElemAdjacent T) i d) :
    (interiorStiffness T).PosDef := by
  refine (posDef_interiorStiffness_iff_dirichlet_anchors T).mpr fun u hdir hgrad ↦ ?_
  have hconst_adj : ∀ {a b : Fin Nn}, ElemAdjacent T a b → u a = u b := fun ⟨t, k₁, k₂, h1, h2⟩ ↦
    by subst h1 h2; exact (p1GradOnElem_eq_zero_iff T t _).mp (hgrad t) k₁ k₂
  have hconst_path : ∀ {a b : Fin Nn},
      Relation.ReflTransGen (ElemAdjacent T) a b → u a = u b := fun hab ↦ by
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ ih => exact (hconst_adj hstep).trans ih
  ext i; by_cases hi : i ∈ T.dirichlet
  · exact hdir i hi
  · obtain ⟨d, hd, hpath⟩ := hReach i hi; exact (hconst_path hpath).trans (hdir d hd)

/-- Unique interior solution vector `(interiorStiffness T)⁻¹ *ᵥ rhsInt`. -/
def solveInteriorPoisson (T : Triangulation2D Nn Nt) (rhsInt : InteriorIdx T → ℝ) :
    InteriorIdx T → ℝ := (interiorStiffness T)⁻¹ *ᵥ rhsInt
/-- Invertibility of a positive-definite interior stiffness matrix `interiorStiffness T`. -/
theorem interiorStiffness_isUnit {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) : IsUnit (interiorStiffness T) := hPos.isUnit
/-- Strict positivity of the determinant of a positive-definite `interiorStiffness T`. -/
theorem interiorStiffness_det_pos {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) : 0 < (interiorStiffness T).det := hPos.det_pos
/-- `solveInteriorPoisson T rhsInt` satisfies the reduced interior stiffness system. -/
theorem interiorStiffness_mulVec_solveInteriorPoisson {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) (rhsInt : InteriorIdx T → ℝ) :
    interiorStiffness T *ᵥ solveInteriorPoisson T rhsInt = rhsInt := by
  have hDet : IsUnit (interiorStiffness T).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  rw [solveInteriorPoisson, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
/-- Existence and uniqueness of the solution to the reduced interior linear system. -/
theorem existsUnique_interiorPoisson {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) (rhsInt : InteriorIdx T → ℝ) :
    ∃! uInt : InteriorIdx T → ℝ, interiorStiffness T *ᵥ uInt = rhsInt :=
  ⟨solveInteriorPoisson T rhsInt, interiorStiffness_mulVec_solveInteriorPoisson hPos rhsInt,
    fun _ hu ↦ hPos.mulVec_injective (hu.trans
      (interiorStiffness_mulVec_solveInteriorPoisson hPos rhsInt).symm)⟩

/-- Explicit linear equivalence induced by `interiorStiffness T` when it is positive definite. -/
def interiorStiffnessLinearEquiv {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) : (InteriorIdx T → ℝ) ≃ₗ[ℝ] (InteriorIdx T → ℝ) where
  __ := Matrix.toLin' (interiorStiffness T)
  invFun := ((interiorStiffness T)⁻¹).mulVec
  left_inv _ := hPos.mulVec_injective (interiorStiffness_mulVec_solveInteriorPoisson hPos _)
  right_inv y := interiorStiffness_mulVec_solveInteriorPoisson hPos y

/-- Full global nodal solution of the discrete Dirichlet Poisson problem. -/
def solveDiscretePoisson (T : Triangulation2D Nn Nt) (g rhs : Fin Nn → ℝ) : Fin Nn → ℝ :=
  extendWithDirichlet T g (solveInteriorPoisson T (dirichletRhsAdjustment T g rhs))
/-- `solveDiscretePoisson T g rhs` attains the prescribed Dirichlet values `g` on `T.dirichlet`.
-/
theorem solveDiscretePoisson_dirichlet (T : Triangulation2D Nn Nt) (g rhs : Fin Nn → ℝ)
    {i : Fin Nn} (hi : i ∈ T.dirichlet) :
    solveDiscretePoisson T g rhs i = g i := extendWithDirichlet_of_mem T g _ hi
/-- `solveDiscretePoisson T g rhs` satisfies every interior row of `stiffnessMatrix T *ᵥ u = rhs`.
-/
theorem stiffnessMatrix_mulVec_solveDiscretePoisson {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) (g rhs : Fin Nn → ℝ) {i : Fin Nn} (hi : i ∉ T.dirichlet) :
    (stiffnessMatrix T *ᵥ solveDiscretePoisson T g rhs) i = rhs i :=
  (interiorStiffness_mulVec_eq_iff T g rhs _).mp
    (interiorStiffness_mulVec_solveInteriorPoisson hPos _) i hi
/-- Weak variational identity `w ⬝ᵥ (A *ᵥ u) = w ⬝ᵥ rhs` against any zero-Dirichlet test vector.
-/
theorem dotProduct_stiffnessMatrix_solveDiscretePoisson {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) (g rhs w : Fin Nn → ℝ) (hw : ∀ i ∈ T.dirichlet, w i = 0) :
    dotProduct w (stiffnessMatrix T *ᵥ solveDiscretePoisson T g rhs) = dotProduct w rhs := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i ∈ T.dirichlet
  · rw [hw i hi, zero_mul, zero_mul]
  · rw [stiffnessMatrix_mulVec_solveDiscretePoisson hPos g rhs hi]

/-- Existence and uniqueness of the global discrete Dirichlet Poisson solution when
`interiorStiffness T` is positive definite. -/
theorem existsUnique_discretePoisson {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) (g rhs : Fin Nn → ℝ) :
    ∃! u : Fin Nn → ℝ, (∀ i ∈ T.dirichlet, u i = g i) ∧
      (∀ i : Fin Nn, i ∉ T.dirichlet → (stiffnessMatrix T *ᵥ u) i = rhs i) := by
  refine ⟨solveDiscretePoisson T g rhs,
    ⟨fun i hi ↦ solveDiscretePoisson_dirichlet T g rhs hi,
     fun i hi ↦ stiffnessMatrix_mulVec_solveDiscretePoisson hPos g rhs hi⟩, fun u ⟨hdir, hint⟩ ↦ ?_⟩
  have h1 : interiorStiffness T *ᵥ restrictInterior T u = dirichletRhsAdjustment T g rhs :=
    (interiorStiffness_mulVec_eq_iff T g rhs _).mpr fun i hi ↦ by
      rw [extendWithDirichlet_restrictInterior T g hdir]; exact hint i hi
  have h2 : restrictInterior T u = solveInteriorPoisson T (dirichletRhsAdjustment T g rhs) :=
    (existsUnique_interiorPoisson hPos _).unique h1
      (interiorStiffness_mulVec_solveInteriorPoisson hPos _)
  rw [← extendWithDirichlet_restrictInterior T g hdir, h2]; rfl

end DirichletBoundary

/-! ### 4. Discrete Decomposition–Coordination Iteration and Stopping Criterion -/

section DiscreteIteration

variable {Nn Nt : ℕ}

/-- Equivalent positive-norm branch characterization of `solveAlgVecEq`. -/
theorem solveAlgVecEq_eq_ite_pos (s : ℝ) (w : Vec2) : solveAlgVecEq s w =
    if 0 < ‖w‖ then ((scalarRoot s ‖w‖) ^ (s - 2) + 1)⁻¹ • w else 0 := by
  rw [solveAlgVecEq_def]; by_cases hw : ‖w‖ = 0
  · simp [hw]
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw); simp [hw, hpos]

/-- Approximate pointwise algebraic solver using `k` bisection midpoint steps for the scalar
equation `x ^ (s - 1) + x = ‖w‖`. -/
def solveAlgVecEqBisection (k : ℕ) (s : ℝ) (w : Vec2) : Vec2 :=
  if ‖w‖ = 0 then 0 else ((bisectionMidpoint s ‖w‖ k) ^ (s - 2) + 1)⁻¹ • w
/-- Definitional unfolding of `solveAlgVecEqBisection`. -/
theorem solveAlgVecEqBisection_def (k : ℕ) (s : ℝ) (w : Vec2) :
    solveAlgVecEqBisection k s w =
      if ‖w‖ = 0 then 0 else ((bisectionMidpoint s ‖w‖ k) ^ (s - 2) + 1)⁻¹ • w := rfl

/-- Convergence of `solveAlgVecEqBisection k s w` to `solveAlgVecEq s w` as `k → ∞` for `1 < s`. -/
theorem tendsto_solveAlgVecEqBisection {s : ℝ} (hs : 1 < s) (w : Vec2) :
    Tendsto (fun k ↦ solveAlgVecEqBisection k s w) atTop (𝓝 (solveAlgVecEq s w)) := by
  by_cases hw : ‖w‖ = 0
  · simp [solveAlgVecEqBisection_def, solveAlgVecEq_def, hw]
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hroot_pos : 0 < scalarRoot s ‖w‖ := scalarRoot_pos_of_pos hs hw_pos
    have hcoeff_pos : 0 < (scalarRoot s ‖w‖) ^ (s - 2) + 1 :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg hroot_pos.le _) zero_lt_one
    have hcont : ContinuousAt (fun x : ℝ ↦ (x ^ (s - 2) + 1)⁻¹) (scalarRoot s ‖w‖) :=
      ((continuousAt_id.rpow_const (Or.inl hroot_pos.ne')).add continuousAt_const).inv₀
        hcoeff_pos.ne'
    simpa [solveAlgVecEqBisection_def, solveAlgVecEq_def, hw] using
      (hcont.tendsto.comp (tendsto_bisectionMidpoint hs hw_pos.le)).smul
        (tendsto_const_nhds (x := w))

/-- One iteration of the discrete finite element decomposition–coordination algorithm with exact
scalar algebraic root resolution: returns `(u, ν̄, η̄)`. -/
def femDecompStep (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ)
    (fVec gDirichlet : Fin Nn → ℝ) (η ν : Fin Nt → Vec2) :
    (Fin Nn → ℝ) × (Fin Nt → Vec2) × (Fin Nt → Vec2) :=
  let u := solveDiscretePoisson T gDirichlet (fun i ↦ fVec i - divVector T η ν i)
  let gradU := fun t ↦ p1GradOnElem T t (fun k ↦ u (T.elemVertices t k))
  let νBar := fun t ↦ solveAlgVecEq (elemExponents T p t) (η t + gradU t)
  (u, νBar, fun t ↦ η t + gradU t - νBar t)

/-- One iteration of the discrete finite element decomposition–coordination algorithm using `k`
bisection steps per element to approximate the scalar algebraic root: returns `(u, ν̄_k, η̄_k)`. -/
def femDecompStep_bisection (k : ℕ) (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ)
    (fVec gDirichlet : Fin Nn → ℝ) (η ν : Fin Nt → Vec2) :
    (Fin Nn → ℝ) × (Fin Nt → Vec2) × (Fin Nt → Vec2) :=
  let u := solveDiscretePoisson T gDirichlet (fun i ↦ fVec i - divVector T η ν i)
  let gradU := fun t ↦ p1GradOnElem T t (fun k ↦ u (T.elemVertices t k))
  let νBar := fun t ↦ solveAlgVecEqBisection k (elemExponents T p t) (η t + gradU t)
  (u, νBar, fun t ↦ η t + gradU t - νBar t)

/-- Convergence of `femDecompStep_bisection k` to `femDecompStep` as `k → ∞` for `1 < s_t`. -/
theorem tendsto_femDecompStep_bisection (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ)
    (hp : ∀ t : Fin Nt, 1 < elemExponents T p t) (fVec gDirichlet : Fin Nn → ℝ)
    (η ν : Fin Nt → Vec2) :
    Tendsto (fun k ↦ femDecompStep_bisection k T p fVec gDirichlet η ν)
      atTop (𝓝 (femDecompStep T p fVec gDirichlet η ν)) := by
  refine Tendsto.prodMk_nhds tendsto_const_nhds (Tendsto.prodMk_nhds ?_ ?_)
  · rw [tendsto_pi_nhds]; exact fun t ↦ tendsto_solveAlgVecEqBisection (hp t) _
  · rw [tendsto_pi_nhds]
    exact fun t ↦ tendsto_const_nhds.sub (tendsto_solveAlgVecEqBisection (hp t) _)

/-- The nodal iterate of `femDecompStep` satisfies the Dirichlet boundary data on `T.dirichlet`.
-/
theorem femDecompStep_dirichlet (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ)
    (fVec gDirichlet : Fin Nn → ℝ) (η ν : Fin Nt → Vec2) {i : Fin Nn} (hi : i ∈ T.dirichlet) :
    (femDecompStep T p fVec gDirichlet η ν).1 i = gDirichlet i :=
  solveDiscretePoisson_dirichlet T gDirichlet _ hi
/-- The nodal iterate of `femDecompStep` satisfies the interior stiffness rows with RHS
`fVec - divVector T η ν`. -/
theorem femDecompStep_interiorPoisson {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) (p : ℝ × ℝ → ℝ)
    (fVec gDirichlet : Fin Nn → ℝ) (η ν : Fin Nt → Vec2) {i : Fin Nn} (hi : i ∉ T.dirichlet) :
    (stiffnessMatrix T *ᵥ (femDecompStep T p fVec gDirichlet η ν).1) i =
      fVec i - divVector T η ν i :=
  stiffnessMatrix_mulVec_solveDiscretePoisson hPos gDirichlet _ hi

/-- Discrete weak Poisson equation for `femDecompStep`. -/
theorem femDecompStep_weakPoisson {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) (p : ℝ × ℝ → ℝ)
    (fVec gDirichlet w : Fin Nn → ℝ) (hw : ∀ i ∈ T.dirichlet, w i = 0) (η ν : Fin Nt → Vec2) :
    ∑ t : Fin Nt, triArea T t *
        ⟪p1GradOnElem T t (fun k ↦ (femDecompStep T p fVec gDirichlet η ν).1 (T.elemVertices t k)),
         p1GradOnElem T t (fun k ↦ w (T.elemVertices t k))⟫_ℝ =
      dotProduct w fVec - ∑ t : Fin Nt, triArea T t *
        ⟪η t - ν t, p1GradOnElem T t (fun k ↦ w (T.elemVertices t k))⟫_ℝ := by
  have h1 := dotProduct_stiffnessMatrix_solveDiscretePoisson hPos gDirichlet
    (fun i ↦ fVec i - divVector T η ν i) w hw
  change dotProduct w (stiffnessMatrix T *ᵥ (femDecompStep T p fVec gDirichlet η ν).1) = _ at h1
  rw [dotProduct_stiffnessMatrix_mulVec] at h1
  rw [show (∑ t : Fin Nt, triArea T t *
      ⟪p1GradOnElem T t (fun k ↦ (femDecompStep T p fVec gDirichlet η ν).1 (T.elemVertices t k)),
       p1GradOnElem T t (fun k ↦ w (T.elemVertices t k))⟫_ℝ) =
      ∑ t : Fin Nt, triArea T t * ⟪p1GradOnElem T t (fun k ↦ w (T.elemVertices t k)),
        p1GradOnElem T t (fun k ↦ (femDecompStep T p fVec gDirichlet η ν).1
          (T.elemVertices t k))⟫_ℝ from Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm],
    h1, show dotProduct w (fun i ↦ fVec i - divVector T η ν i) =
      dotProduct w fVec - dotProduct w (divVector T η ν) by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib], dotProduct_divVector]

/-- Exact elementwise nonlinear algebraic equation satisfied by `femDecompStep` when `1 < s_t`. -/
theorem femDecompStep_algEq (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ)
    (hp : ∀ t : Fin Nt, 1 < elemExponents T p t) (fVec gDirichlet : Fin Nn → ℝ)
    (η ν : Fin Nt → Vec2) (t : Fin Nt) :
    let res := femDecompStep T p fVec gDirichlet η ν
    let gradU := p1GradOnElem T t (fun k ↦ res.1 (T.elemVertices t k))
    ‖res.2.1 t‖ ^ (elemExponents T p t - 2) • res.2.1 t + res.2.1 t = η t + gradU :=
  (pLaplaceVec_add_self_eq_iff (hp t)).mpr rfl
/-- Multiplier update identity `η̄_t = η_t + ∇u_t - ν̄_t` for `femDecompStep`. -/
theorem femDecompStep_eta_eq (T : Triangulation2D Nn Nt) (p : ℝ × ℝ → ℝ)
    (fVec gDirichlet : Fin Nn → ℝ) (η ν : Fin Nt → Vec2) (t : Fin Nt) :
    let res := femDecompStep T p fVec gDirichlet η ν
    let gradU := p1GradOnElem T t (fun k ↦ res.1 (T.elemVertices t k))
    res.2.2 t = η t + gradU - res.2.1 t := rfl

/-- Fixed-point characterization of `femDecompStep` as solving the discrete $P_1$ weak
$p(x)$-Laplacian Dirichlet problem. -/
theorem femDecompStep_fixedPoint_iff {T : Triangulation2D Nn Nt}
    (hPos : (interiorStiffness T).PosDef) {p : ℝ × ℝ → ℝ}
    (hp : ∀ t : Fin Nt, 1 < elemExponents T p t) (fVec gDirichlet : Fin Nn → ℝ)
    (η ν : Fin Nt → Vec2) :
    let res := femDecompStep T p fVec gDirichlet η ν
    (res.2.1 = ν ∧ res.2.2 = η) ↔
      (∀ t : Fin Nt,
        let gradU := p1GradOnElem T t (fun k ↦ res.1 (T.elemVertices t k))
        ν t = gradU ∧ η t = ‖gradU‖ ^ (elemExponents T p t - 2) • gradU) ∧
      (∀ w : Fin Nn → ℝ, (∀ i ∈ T.dirichlet, w i = 0) →
        ∑ t : Fin Nt, triArea T t *
          ⟪‖p1GradOnElem T t (fun k ↦ res.1 (T.elemVertices t k))‖ ^
              (elemExponents T p t - 2) •
            p1GradOnElem T t (fun k ↦ res.1 (T.elemVertices t k)),
           p1GradOnElem T t (fun k ↦ w (T.elemVertices t k))⟫_ℝ = dotProduct w fVec) := by
  dsimp only; set res := femDecompStep T p fVec gDirichlet η ν; set u := res.1; constructor
  · rintro ⟨hnu, heta⟩
    have hgrad_nu : ∀ t, ν t = p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)) := fun t ↦ by
      have h1 : res.2.2 t = η t + p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)) - res.2.1 t :=
        rfl
      rw [congrFun heta t, hnu] at h1; exact (add_left_cancel (sub_eq_iff_eq_add.mp h1.symm)).symm
    have heta_eq : ∀ t, η t =
        ‖p1GradOnElem T t (fun k ↦ u (T.elemVertices t k))‖ ^ (elemExponents T p t - 2) •
          p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)) := fun t ↦ by
      have h2 := femDecompStep_algEq T p hp fVec gDirichlet η ν t; dsimp only at h2
      rw [hnu, hgrad_nu t] at h2; exact (add_right_cancel h2).symm
    refine ⟨fun t ↦ ⟨hgrad_nu t, heta_eq t⟩, fun w hw ↦ ?_⟩
    have hweak := femDecompStep_weakPoisson hPos p fVec gDirichlet w hw η ν
    have hsub : ∀ t, ⟪η t - ν t, p1GradOnElem T t (fun k ↦ w (T.elemVertices t k))⟫_ℝ =
        ⟪‖p1GradOnElem T t (fun k ↦ u (T.elemVertices t k))‖ ^ (elemExponents T p t - 2) •
            p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)),
          p1GradOnElem T t (fun k ↦ w (T.elemVertices t k))⟫_ℝ -
        ⟪p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)),
          p1GradOnElem T t (fun k ↦ w (T.elemVertices t k))⟫_ℝ := fun t ↦ by
      rw [heta_eq t, hgrad_nu t, inner_sub_left]
    simp_rw [hsub, mul_sub, Finset.sum_sub_distrib] at hweak; linarith
  · rintro ⟨hpair, _⟩
    have hnu : res.2.1 = ν := funext fun t ↦ by
      have halg : ‖ν t‖ ^ (elemExponents T p t - 2) • ν t + ν t =
          η t + p1GradOnElem T t (fun k ↦ u (T.elemVertices t k)) := by
        rw [(hpair t).1, (hpair t).2, add_comm]
      exact ((pLaplaceVec_add_self_eq_iff (hp t)).mp halg).symm
    exact ⟨hnu, funext fun t ↦ by rw [femDecompStep_eta_eq, hnu, (hpair t).1, add_sub_cancel_right]⟩

/-- Discrete Euclidean relative error `‖u - uBar‖₂ / ‖u‖₂` between consecutive iterates. -/
def relError (u uBar : Fin Nn → ℝ) : ℝ := ‖WithLp.toLp 2 (u - uBar)‖ / ‖WithLp.toLp 2 u‖
/-- Definitional unfolding of `relError`. -/
theorem relError_def (u uBar : Fin Nn → ℝ) :
    relError u uBar = ‖WithLp.toLp 2 (u - uBar)‖ / ‖WithLp.toLp 2 u‖ := rfl
/-- Nonnegativity of the relative error `relError u uBar`. -/
theorem relError_nonneg (u uBar : Fin Nn → ℝ) : 0 ≤ relError u uBar :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- The relative error between identical iterates vanishes. -/
theorem relError_self (u : Fin Nn → ℝ) : relError u u = 0 := by simp [relError_def]
/-- Coordinate square-root formula for `relError u uBar`. -/
theorem relError_eq_sqrt_div (u uBar : Fin Nn → ℝ) : relError u uBar =
    Real.sqrt (∑ i : Fin Nn, (u i - uBar i) ^ 2) / Real.sqrt (∑ i : Fin Nn, (u i) ^ 2) := by
  rw [relError_def, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
/-- For nonzero `u`, `relError u uBar = 0` iff `u = uBar`. -/
theorem relError_eq_zero_iff {u uBar : Fin Nn → ℝ} (hu : u ≠ 0) :
    relError u uBar = 0 ↔ u = uBar := by
  have hu2 : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin Nn)) ≠ 0 :=
    fun h0 ↦ hu (funext fun i ↦ congrFun (congrArg WithLp.ofLp h0) i)
  rw [relError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by subst h; simp)⟩
  rcases h with hdiff | h0
  · exact sub_eq_zero.mp (funext fun i ↦ congrFun (congrArg WithLp.ofLp hdiff) i)
  · exact absurd h0 hu2

/-- Relative-error stopping criterion `u ≠ 0 ∧ relError u uBar < ε`. -/
def IsConverged (ε : ℝ) (u uBar : Fin Nn → ℝ) : Prop := u ≠ 0 ∧ relError u uBar < ε
/-- Definitional unfolding of `IsConverged`. -/
theorem isConverged_def (ε : ℝ) (u uBar : Fin Nn → ℝ) :
    IsConverged ε u uBar ↔ u ≠ 0 ∧ relError u uBar < ε := Iff.rfl
@[simp, grind =] theorem isConverged_iff (ε : ℝ) (u uBar : Fin Nn → ℝ) :
    IsConverged ε u uBar ↔ u ≠ 0 ∧ relError u uBar < ε := Iff.rfl
/-- Any nonzero iterate satisfies `IsConverged ε u u` for `0 < ε`. -/
theorem isConverged_self {ε : ℝ} (hε : 0 < ε) {u : Fin Nn → ℝ} (hu : u ≠ 0) :
    IsConverged ε u u := ⟨hu, by rw [relError_self]; exact hε⟩
/-- Non-triviality and non-vacuity of `IsConverged` and its negation. -/
theorem exists_isConverged_and_not_isConverged :
    (∃ u uBar : Fin 1 → ℝ, IsConverged (1 / 2) u uBar) ∧
      (∃ u uBar : Fin 1 → ℝ, ¬ IsConverged (1 / 2) u uBar) :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ 1, isConverged_self (by norm_num) (fun h ↦ one_ne_zero (congrFun h 0))⟩,
   ⟨0, fun _ ↦ 1, fun h ↦ h.1 rfl⟩⟩

end DiscreteIteration
/-! ### 5. Concrete `2 × 2` Unit-Square Triangulation Witness and Erratum Verification -/
section ConcreteWitness

/-- Vertex coordinates of the `2 × 2` uniform grid on `[0, 1]²` (9 vertices, row-major). -/
def unitSquare2x2Coords : Fin 9 → ℝ × ℝ :=
  ![(0, 0), (1 / 2, 0), (1, 0), (0, 1 / 2), (1 / 2, 1 / 2), (1, 1 / 2), (0, 1), (1 / 2, 1), (1, 1)]
/-- Element vertex connectivity of the `2 × 2` diagonal-split triangulation (8 triangles). -/
def unitSquare2x2Elems : Fin 8 → Fin 3 → Fin 9 :=
  ![![0, 1, 4], ![0, 4, 3], ![1, 2, 5], ![1, 5, 4], ![3, 4, 7], ![3, 7, 6], ![4, 5, 8], ![4, 8, 7]]
/-- Boundary vertex set of `[0, 1]²` (the 8 outer vertices; vertex `4 = (1/2, 1/2)` is interior).
-/
def unitSquare2x2Dirichlet : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7, 8}

/-- Concrete `2 × 2` triangulation of `[0, 1]²` with 9 vertices, 8 positively oriented
triangles, 8 Dirichlet boundary vertices, and 1 interior vertex `(1/2, 1/2)`. -/
def unitSquare2x2Mesh : Triangulation2D 9 8 where
  vertexCoords := unitSquare2x2Coords; elemVertices := unitSquare2x2Elems
  dirichlet := unitSquare2x2Dirichlet
  elemNondegen := fun t ↦ by
    rw [FiniteElement.PlanarTriangle.isPositivelyOriented_iff,
      FiniteElement.PlanarTriangle.signedArea_def]
    fin_cases t <;> norm_num [unitSquare2x2Elems, unitSquare2x2Coords]

@[simp] theorem triArea_unitSquare2x2 (t : Fin 8) : triArea unitSquare2x2Mesh t = 1 / 8 := by
  rw [triArea_def, FiniteElement.PlanarTriangle.signedArea_def]
  fin_cases t <;>
    norm_num [unitSquare2x2Mesh, triCoords_def, unitSquare2x2Elems, unitSquare2x2Coords]

private lemma four_not_mem_unitSquare2x2Dirichlet : (4 : Fin 9) ∉ unitSquare2x2Mesh.dirichlet := by
  decide
private lemma eq_four_of_not_mem_unitSquare2x2Dirichlet {i : Fin 9}
    (hi : i ∉ unitSquare2x2Mesh.dirichlet) : i = 4 := by
  fin_cases i <;> first | exact (hi (by decide)).elim | rfl

/-- The interior stiffness matrix of `unitSquare2x2Mesh` is symmetric positive definite. -/
theorem posDef_interiorStiffness_unitSquare2x2 : (interiorStiffness unitSquare2x2Mesh).PosDef := by
  refine posDef_interiorStiffness_of_dirichlet_reachable unitSquare2x2Mesh fun i hi ↦ ?_
  have hi4 : i = 4 := eq_four_of_not_mem_unitSquare2x2Dirichlet hi; subst hi4
  exact ⟨0, by decide, Relation.ReflTransGen.single ⟨0, 2, 0, rfl, rfl⟩⟩

private lemma unitSquare2x2_basisGrad_four (t : Fin 8) :
    basisGradOnElem unitSquare2x2Mesh t 4 =
      ![prodToVec2 (0, 2), prodToVec2 (2, 0), 0, prodToVec2 (-2, 2),
        prodToVec2 (2, -2), 0, prodToVec2 (-2, 0), prodToVec2 (0, -2)] t := by
  fin_cases t <;> (ext k; fin_cases k <;> norm_num [basisGradOnElem_def, p1GradOnElem_def,
    FiniteElement.PlanarTriangle.p1Grad_def, FiniteElement.PlanarTriangle.unnormalizedP1Grad_def,
    FiniteElement.PlanarTriangle.signedArea_def, FiniteElement.PlanarTriangle.oppositeEdge_apply,
    FiniteElement.PlanarTriangle.rot90_apply, Fin.sum_univ_three, triCoords_def,
    unitSquare2x2Mesh, unitSquare2x2Elems, unitSquare2x2Coords])

private lemma unitSquare2x2_p1Grad_of_dirichlet_zero {u : Fin 9 → ℝ}
    (hu : ∀ i ∈ unitSquare2x2Mesh.dirichlet, u i = 0) (t : Fin 8) :
    p1GradOnElem unitSquare2x2Mesh t (fun k ↦ u (unitSquare2x2Mesh.elemVertices t k)) =
      u 4 • basisGradOnElem unitSquare2x2Mesh t 4 := by
  have hu_eq : u = fun i ↦ if i = 4 then u 4 else 0 := by
    ext i; by_cases hi : i = 4
    · subst hi; simp
    · have hid : i ∈ unitSquare2x2Mesh.dirichlet := by_contra fun hnot ↦
        hi (eq_four_of_not_mem_unitSquare2x2Dirichlet hnot)
      simp [hi, hu i hid]
  rw [p1GradOnElem_eq_sum_basisGradOnElem, hu_eq]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma unitSquare2x2_baryFst (t : Fin 8) : (triBarycenter unitSquare2x2Mesh t).1 =
    ![(1 / 3 : ℝ), 1 / 6, 5 / 6, 2 / 3, 1 / 3, 1 / 6, 5 / 6, 2 / 3] t := by
  fin_cases t <;> norm_num [triBarycenter_fst, Fin.sum_univ_three, triCoords_apply,
    unitSquare2x2Mesh, unitSquare2x2Elems, unitSquare2x2Coords]

/-- Exact diagonal entry `(4, 4)` of the stiffness matrix for `unitSquare2x2Mesh`. -/
theorem stiffnessMatrix_unitSquare2x2_four_four :
    stiffnessMatrix unitSquare2x2Mesh 4 4 = 4 := by
  rw [stiffnessMatrix_apply, Fin.sum_univ_eight]
  simp only [triArea_unitSquare2x2, unitSquare2x2_basisGrad_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, inner_prodToVec2, inner_zero_left]
  norm_num

/-- Non-vacuity witness on `unitSquare2x2Mesh`: running one `femDecompStep` with discontinuous
variable exponent `p(x, y) = 1.5` (`x ≤ 1/2`) and `3` (`x > 1/2`), nonzero source `fVec`,
homogeneous Dirichlet data `g = 0`, and zero initial fields yields `u 4 = 1`, exact element
updates `ν̄ 0 = (0, 1)` and `ν̄ 6 = (-1, 0)`, and satisfies the algebraic equation. -/
theorem exists_nontrivial_femDecompStep_unitSquare2x2 :
    let p : ℝ × ℝ → ℝ := fun xy ↦ if xy.1 ≤ 1 / 2 then (3 / 2 : ℝ) else (3 : ℝ)
    let fVec : Fin 9 → ℝ := fun i ↦ if i = 4 then 4 else 0
    let res := femDecompStep unitSquare2x2Mesh p fVec 0 0 0
    (interiorStiffness unitSquare2x2Mesh).PosDef ∧ res.1 = (fun i ↦ if i = 4 then 1 else 0) ∧
      res.2.1 0 = prodToVec2 (0, 1) ∧ res.2.1 6 = prodToVec2 (-1, 0) ∧
      res.2.2 0 = prodToVec2 (0, 1) ∧ (∀ t : Fin 8, 1 < elemExponents unitSquare2x2Mesh p t) ∧
      (∀ t : Fin 8,
        ‖res.2.1 t‖ ^ (elemExponents unitSquare2x2Mesh p t - 2) • res.2.1 t + res.2.1 t =
          p1GradOnElem unitSquare2x2Mesh t
            (fun k ↦ res.1 (unitSquare2x2Mesh.elemVertices t k))) := by
  intro p fVec res; have hPos := posDef_interiorStiffness_unitSquare2x2
  have hp : ∀ t : Fin 8, 1 < elemExponents unitSquare2x2Mesh p t := fun t ↦ by
    simp only [elemExponents_apply, p, unitSquare2x2_baryFst]; fin_cases t <;> norm_num
  have hu_sol : res.1 = fun i ↦ if i = 4 then (1 : ℝ) else 0 := by
    refine (existsUnique_discretePoisson hPos 0 _).unique
      ⟨fun i hi ↦ femDecompStep_dirichlet _ _ _ _ _ _ hi,
       fun i hi ↦ femDecompStep_interiorPoisson hPos _ _ _ _ _ hi⟩ ⟨?_, ?_⟩
    · intro i hi; have hne : i ≠ 4 := fun h4 ↦ four_not_mem_unitSquare2x2Dirichlet (h4 ▸ hi)
      simp [hne]
    · intro i hi; have hi4 : i = 4 := eq_four_of_not_mem_unitSquare2x2Dirichlet hi; subst hi4
      rw [Matrix.mulVec, dotProduct]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        stiffnessMatrix_unitSquare2x2_four_four, fVec, divVector_apply, sub_self, inner_zero_left,
        Finset.sum_const_zero, sub_zero]
  have hgrad_res : ∀ t : Fin 8, p1GradOnElem unitSquare2x2Mesh t
      (fun k ↦ res.1 (unitSquare2x2Mesh.elemVertices t k)) =
        basisGradOnElem unitSquare2x2Mesh t 4 := fun t ↦ by
    rw [unitSquare2x2_p1Grad_of_dirichlet_zero
      (fun i hi ↦ femDecompStep_dirichlet _ _ _ _ _ _ hi), hu_sol]; simp
  have hnu_unit : ∀ (s : ℝ) (w : ℝ × ℝ), 1 < s → w.1 ^ 2 + w.2 ^ 2 = 1 →
      solveAlgVecEq s (prodToVec2 (2 * w.1, 2 * w.2)) = prodToVec2 w := fun s w hs hw ↦ by
    have hnorm : ‖prodToVec2 w‖ = 1 := by
      have hsq : ‖prodToVec2 w‖ ^ 2 = 1 := by simpa [norm_sq_prodToVec2] using hw
      nlinarith [norm_nonneg (prodToVec2 w)]
    refine ((pLaplaceVec_add_self_eq_iff hs).mp ?_).symm
    rw [hnorm, Real.one_rpow, one_smul, ← prodToVec2_add]; congr 1; ext <;> dsimp <;> ring
  have hnu0 : res.2.1 0 = prodToVec2 (0, 1) := by
    change solveAlgVecEq (elemExponents unitSquare2x2Mesh p 0) (0 + p1GradOnElem unitSquare2x2Mesh 0
      (fun k ↦ res.1 (unitSquare2x2Mesh.elemVertices 0 k))) = _
    rw [zero_add, hgrad_res 0, unitSquare2x2_basisGrad_four]
    simp only [elemExponents_apply, p, unitSquare2x2_baryFst, Matrix.cons_val_zero]
    rw [show (if (1 / 3 : ℝ) ≤ 1 / 2 then (3 / 2 : ℝ) else 3) = 3 / 2 by
      split_ifs with h <;> first | rfl | norm_num at h,
      show prodToVec2 (0, 2) = prodToVec2 (2 * 0, 2 * 1) by norm_num]
    exact hnu_unit (3 / 2) (0, 1) (by norm_num) (by norm_num)
  have hnu6 : res.2.1 6 = prodToVec2 (-1, 0) := by
    change solveAlgVecEq (elemExponents unitSquare2x2Mesh p 6) (0 + p1GradOnElem unitSquare2x2Mesh 6
      (fun k ↦ res.1 (unitSquare2x2Mesh.elemVertices 6 k))) = _
    rw [zero_add, hgrad_res 6, unitSquare2x2_basisGrad_four]
    simp only [elemExponents_apply, p, unitSquare2x2_baryFst, Matrix.cons_val]
    rw [show (if (5 / 6 : ℝ) ≤ 1 / 2 then (3 / 2 : ℝ) else 3) = 3 by
      split_ifs with h <;> first | rfl | norm_num at h,
      show prodToVec2 (-2, 0) = prodToVec2 (2 * (-1), 2 * 0) by norm_num]
    exact hnu_unit 3 (-1, 0) (by norm_num) (by norm_num)
  have heta0 : res.2.2 0 = prodToVec2 (0, 1) := by
    change 0 + p1GradOnElem unitSquare2x2Mesh 0
      (fun k ↦ res.1 (unitSquare2x2Mesh.elemVertices 0 k)) - res.2.1 0 = _
    rw [zero_add, hgrad_res 0, unitSquare2x2_basisGrad_four, hnu0]
    simp only [Matrix.cons_val_zero, ← prodToVec2_sub]; congr 1; ext <;> norm_num
  refine ⟨hPos, hu_sol, hnu0, hnu6, heta0, hp, fun t ↦ ?_⟩
  simpa using femDecompStep_algEq unitSquare2x2Mesh p hp fVec 0 0 0 t

/-- Counterexample on `unitSquare2x2Mesh` for constant exponent `p = 4` showing that the positive
forcing sign `A u = g + f` fails to preserve a true discrete $4$-Laplacian solution
`(u*, ν*, η*)`, whereas the consistent sign `A u = f - g` preserves it. -/
theorem erratum_lines225_229_sign_counterexample :
    let uStar : Fin 9 → ℝ := fun i ↦ if i = 4 then 1 else 0
    let gradU : Fin 8 → Vec2 :=
      fun t ↦ p1GradOnElem unitSquare2x2Mesh t (fun k ↦ uStar (unitSquare2x2Mesh.elemVertices t k))
    let νStar : Fin 8 → Vec2 := gradU
    let ηStar : Fin 8 → Vec2 := fun t ↦ ‖gradU t‖ ^ (4 - 2 : ℝ) • gradU t
    let fVec : Fin 9 → ℝ := fun i ↦ if i = 4 then 24 else 0
    let gDiv := divVector unitSquare2x2Mesh ηStar νStar
    (∀ i ∈ unitSquare2x2Mesh.dirichlet, uStar i = 0) ∧
      (∀ w : Fin 9 → ℝ, (∀ i ∈ unitSquare2x2Mesh.dirichlet, w i = 0) →
        ∑ t : Fin 8, triArea unitSquare2x2Mesh t *
          ⟪ηStar t, p1GradOnElem unitSquare2x2Mesh t
            (fun k ↦ w (unitSquare2x2Mesh.elemVertices t k))⟫_ℝ = dotProduct w fVec) ∧
      (stiffnessMatrix unitSquare2x2Mesh *ᵥ uStar) 4 = fVec 4 - gDiv 4 ∧
      (stiffnessMatrix unitSquare2x2Mesh *ᵥ uStar) 4 ≠ gDiv 4 + fVec 4 := by
  intro uStar gradU νStar ηStar fVec gDiv
  have hdir : ∀ i ∈ unitSquare2x2Mesh.dirichlet, uStar i = 0 := fun i hi ↦ by
    have hne : i ≠ 4 := fun h4 ↦ four_not_mem_unitSquare2x2Dirichlet (h4 ▸ hi); simp [uStar, hne]
  have hgrad : ∀ t : Fin 8, gradU t = basisGradOnElem unitSquare2x2Mesh t 4 := fun t ↦ by
    simpa [uStar] using unitSquare2x2_p1Grad_of_dirichlet_zero hdir t
  have hsum4 : ∑ t : Fin 8, triArea unitSquare2x2Mesh t *
      ‖basisGradOnElem unitSquare2x2Mesh t 4‖ ^ 4 = 24 := by
    rw [Fin.sum_univ_eight]
    simp only [triArea_unitSquare2x2, unitSquare2x2_basisGrad_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, norm_zero, show ∀ p : ℝ × ℝ,
        ‖prodToVec2 p‖ ^ 4 = (p.1 ^ 2 + p.2 ^ 2) ^ 2 from fun p ↦ by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, norm_sq_prodToVec2]]; norm_num
  have hterm : ∀ t : Fin 8, triArea unitSquare2x2Mesh t *
      ⟪ηStar t, basisGradOnElem unitSquare2x2Mesh t 4⟫_ℝ =
      triArea unitSquare2x2Mesh t * ‖basisGradOnElem unitSquare2x2Mesh t 4‖ ^ 4 := fun t ↦ by
    simp only [ηStar, hgrad t, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show (4 - 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hgDiv4 : gDiv 4 = 20 := by
    dsimp [gDiv, divVector]; simp_rw [inner_sub_left, mul_sub, Finset.sum_sub_distrib, hterm]
    simp_rw [νStar, hgrad, real_inner_self_eq_norm_sq, hsum4]
    have hsum2 : ∑ t : Fin 8, triArea unitSquare2x2Mesh t *
        ‖basisGradOnElem unitSquare2x2Mesh t 4‖ ^ 2 = 4 := by
      simpa [stiffnessMatrix_apply, real_inner_self_eq_norm_sq] using
        stiffnessMatrix_unitSquare2x2_four_four
    rw [hsum2]; norm_num
  have hAu4 : (stiffnessMatrix unitSquare2x2Mesh *ᵥ uStar) 4 = 4 := by
    rw [Matrix.mulVec, dotProduct]
    simp only [uStar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      stiffnessMatrix_unitSquare2x2_four_four]
  have hweak : ∀ w : Fin 9 → ℝ, (∀ i ∈ unitSquare2x2Mesh.dirichlet, w i = 0) →
      ∑ t : Fin 8, triArea unitSquare2x2Mesh t * ⟪ηStar t, p1GradOnElem unitSquare2x2Mesh t
        (fun k ↦ w (unitSquare2x2Mesh.elemVertices t k))⟫_ℝ = dotProduct w fVec := by
    intro w hw
    have hsum_eta : ∑ t : Fin 8, triArea unitSquare2x2Mesh t *
        ⟪ηStar t, w 4 • basisGradOnElem unitSquare2x2Mesh t 4⟫_ℝ = w 4 * 24 := by
      simp_rw [real_inner_smul_right, mul_left_comm (triArea unitSquare2x2Mesh _) (w 4),
        ← Finset.mul_sum, hterm, hsum4]
    have hdotw : dotProduct w fVec = w 4 * 24 := by rw [dotProduct]; simp [fVec]
    simpa [unitSquare2x2_p1Grad_of_dirichlet_zero hw] using hsum_eta.trans hdotw.symm
  refine ⟨hdir, hweak, ?_, ?_⟩ <;> (rw [hAu4, hgDiv4]; norm_num [fVec])
end ConcreteWitness
end Papers.arxiv_2204_08054

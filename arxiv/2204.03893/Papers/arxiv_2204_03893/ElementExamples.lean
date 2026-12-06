module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, "On the fast assemblage of
   finite element matrices with application to nonlinear heat transfer problems",
   arXiv:2204.03893, https://arxiv.org/abs/2204.03893, DOI:
   https://doi.org/10.1016/j.amc.2022.127516. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03893.ElementAssembly

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Concrete $\mathbb{P}_1$/$\mathbb{P}_2$ Reference Triangles and Unit-Square Mesh Instantiation

Formalization in Lean 4 under standard Lean axioms of concrete two-dimensional $\mathbb{P}_1$
(3-node) and $\mathbb{P}_2$ (6-node) Lagrange triangular reference elements, the 3-point interior
Gaussian quadrature rule of polynomial exactness degree 2, non-vacuous end-to-end instantiation of
loop-free Khatri–Rao matrix assembly (`alternativeAssemblage`) against the exact variational mass
and conductivity matrices on `(0, 1)^2`, and non-vacuous instantiation of the semi-discrete
Galerkin equivalence (`galerkin_variational_iff_mulVec_eq`) for Courant $\mathbb{P}_1$ hat
functions from Yannis Voet, *On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems* (`arXiv:2204.03893v2`, Sections 3, 4, and 6.1).

## Main declarations

- **Reference triangle, $\mathbb{P}_1$/$\mathbb{P}_2$ Lagrange bases, and quadrature exactness**:
  - `refTri2D`, `refTri2D_def`, `mem_refTri2D_iff`, `isOpen_refTri2D`, `measurableSet_refTri2D`.
  - `p1RefTriNode`, `p1RefTriPoly`, `p1RefTriBasis`, `p1RefTriBasis_eq_eval_poly`,
    `totalDegree_p1RefTriPoly_le`, `p1RefTriBasis_nodal`, `sum_p1RefTriBasis`.
  - `p2RefTriNode`, `p2RefTriPoly`, `p2RefTriBasis`, `p2RefTriBasis_eq_eval_poly`,
    `totalDegree_p2RefTriPoly_le`, `p2RefTriBasis_nodal`, `sum_p2RefTriBasis`.
  - `triQuadNode2`, `triQuadWeight2`, `triQuadNode2_mem_refTri2D`,
    `integral_refTri2D_mvPolynomial_of_totalDegree_le_two`.
- **Concrete 2-triangle $\mathbb{P}_1$ unit-square mesh and end-to-end instantiations**:
  - `unitSqNode`, `unitSqAnchor`, `unitSqJac`, `unitSqElem`, `unitSqDof`, `unitSqP1Basis`,
    `continuous_unitSqP1Basis`, `unitSqP1Basis_nodal`, `sum_unitSqP1Basis`,
    `unitSqElem_ae_eq_rect2D`, `ae_differentiableAt_unitSqP1Basis`, `abs_unitSqP1Basis_le_one`,
    `gradient_unitSqP1Basis_const_on_elem`, `integrableOn_unitSqP1Basis_mass`,
    `integrableOn_unitSqP1Basis_cond`.
  - `alternativeAssemblage_unitSqP1_eq_globalMatrices`,
    `quadLocalConductivityMatrix_p2RefTriBasis_eq_exact`,
    `galerkin_variational_iff_mulVec_eq_unitSqP1`.

## Source correspondence

Corresponds to Y. Voet, *On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems*, `arXiv:2204.03893v2`, Sections 3, 4, and 6.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03893

open Function MeasureTheory
open scoped Matrix

/-! ### 1. Concrete $\mathbb{P}_1$/$\mathbb{P}_2$ Reference Triangles and Unit-Square Mesh -/

section ConcreteP1P2Mesh

/-- Open planar reference triangle `{x ∈ ℝ² | 0 < x₀ ∧ 0 < x₁ ∧ x₀ + x₁ < 1}`. -/
def refTri2D : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}

/-- Definitional unfolding of `refTri2D`. -/
theorem refTri2D_def : refTri2D = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} := by rfl

/-- Membership characterization for `refTri2D`. -/
@[simp, grind =] theorem mem_refTri2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ refTri2D ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := by rfl

/-- `refTri2D` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_refTri2D : IsOpen refTri2D := by
  rw [refTri2D_def]
  exact (isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous).inter <|
    (isOpen_Ioi.preimage (EuclideanSpace.proj 1).continuous).inter <|
      isOpen_Iio.preimage ((EuclideanSpace.proj 0).continuous.add
        (EuclideanSpace.proj 1).continuous)

/-- `refTri2D` is Borel measurable. -/
theorem measurableSet_refTri2D : MeasurableSet refTri2D := isOpen_refTri2D.measurableSet

/-- Three vertex nodes `(0, 0), (1, 0), (0, 1)` of the planar $\mathbb{P}_1$ reference triangle. -/
def p1RefTriNode : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![vec2D 0 0, vec2D 1 0, vec2D 0 1]

/-- Definitional unfolding of `p1RefTriNode`. -/
theorem p1RefTriNode_def : p1RefTriNode = ![vec2D 0 0, vec2D 1 0, vec2D 0 1] := by rfl

/-- Node `0` of `p1RefTriNode` is `(0, 0)`. -/
@[simp, grind =] theorem p1RefTriNode_zero : p1RefTriNode 0 = vec2D 0 0 := by rfl

/-- Node `1` of `p1RefTriNode` is `(1, 0)`. -/
@[simp, grind =] theorem p1RefTriNode_one : p1RefTriNode 1 = vec2D 1 0 := by rfl

/-- Node `2` of `p1RefTriNode` is `(0, 1)`. -/
@[simp, grind =] theorem p1RefTriNode_two : p1RefTriNode 2 = vec2D 0 1 := by rfl

/-- Formal polynomials `1 - X₀ - X₁`, `X₀`, `X₁` for the $\mathbb{P}_1$ reference basis. -/
noncomputable def p1RefTriPoly : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![1 - MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 1]

/-- Definitional unfolding of `p1RefTriPoly`. -/
theorem p1RefTriPoly_def :
    p1RefTriPoly =
      ![1 - MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 1] := by
  rfl

/-- Explicit 3-node $\mathbb{P}_1$ Lagrange basis on the planar reference triangle. -/
def p1RefTriBasis : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ 1 - x 0 - x 1, fun x ↦ x 0, fun x ↦ x 1]

/-- Definitional unfolding of `p1RefTriBasis`. -/
theorem p1RefTriBasis_def :
    p1RefTriBasis = ![fun x ↦ 1 - x 0 - x 1, fun x ↦ x 0, fun x ↦ x 1] := by rfl

/-- Evaluation of `p1RefTriBasis 0` at `x`. -/
@[simp, grind =] theorem p1RefTriBasis_zero (x : EuclideanSpace ℝ (Fin 2)) :
    p1RefTriBasis 0 x = 1 - x 0 - x 1 := by rfl

/-- Evaluation of `p1RefTriBasis 1` at `x`. -/
@[simp, grind =] theorem p1RefTriBasis_one (x : EuclideanSpace ℝ (Fin 2)) :
    p1RefTriBasis 1 x = x 0 := by rfl

/-- Evaluation of `p1RefTriBasis 2` at `x`. -/
@[simp, grind =] theorem p1RefTriBasis_two (x : EuclideanSpace ℝ (Fin 2)) :
    p1RefTriBasis 2 x = x 1 := by rfl

/-- Each $\mathbb{P}_1$ reference basis function agrees everywhere with `p1RefTriPoly`. -/
theorem p1RefTriBasis_eq_eval_poly (p : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    p1RefTriBasis p x = MvPolynomial.eval x.ofLp (p1RefTriPoly p) := by
  fin_cases p <;> simp [p1RefTriPoly_def]

/-- Every polynomial in `p1RefTriPoly` has total degree `≤ 1`. -/
theorem totalDegree_p1RefTriPoly_le (p : Fin 3) : (p1RefTriPoly p).totalDegree ≤ 1 := by
  fin_cases p
  · simp only [p1RefTriPoly_def]
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_sub _ _).trans (by simp)) (by simp))
  · simp [p1RefTriPoly_def]
  · simp [p1RefTriPoly_def]

/-- Kronecker-delta nodal unisolvency of `p1RefTriBasis` at `p1RefTriNode`. -/
theorem p1RefTriBasis_nodal (p q : Fin 3) :
    p1RefTriBasis p (p1RefTriNode q) = if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> norm_num

/-- Partition of unity `∑ p, p1RefTriBasis p x = 1` for the $\mathbb{P}_1$ reference basis. -/
theorem sum_p1RefTriBasis (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ p : Fin 3, p1RefTriBasis p x) = 1 := by
  rw [Fin.sum_univ_three]; simp only [p1RefTriBasis_zero, p1RefTriBasis_one, p1RefTriBasis_two]
  ring

/-- Six Lagrange nodes (vertices and edge midpoints) of the planar $\mathbb{P}_2$ triangle. -/
noncomputable def p2RefTriNode : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![vec2D 0 0, vec2D 1 0, vec2D 0 1, vec2D (1 / 2) 0, vec2D (1 / 2) (1 / 2), vec2D 0 (1 / 2)]

/-- Definitional unfolding of `p2RefTriNode`. -/
theorem p2RefTriNode_def :
    p2RefTriNode =
      ![vec2D 0 0, vec2D 1 0, vec2D 0 1, vec2D (1 / 2) 0, vec2D (1 / 2) (1 / 2),
        vec2D 0 (1 / 2)] := by
  rfl

/-- Formal quadratic polynomials for the 6-node $\mathbb{P}_2$ reference triangle basis. -/
noncomputable def p2RefTriPoly : Fin 6 → MvPolynomial (Fin 2) ℝ :=
  let L0 : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 0 - MvPolynomial.X 1
  let L1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let L2 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  ![L0 * (MvPolynomial.C 2 * L0 - 1), L1 * (MvPolynomial.C 2 * L1 - 1),
    L2 * (MvPolynomial.C 2 * L2 - 1), MvPolynomial.C 4 * L0 * L1,
    MvPolynomial.C 4 * L1 * L2, MvPolynomial.C 4 * L2 * L0]

/-- Definitional unfolding of `p2RefTriPoly`. -/
theorem p2RefTriPoly_def :
    p2RefTriPoly =
      let L0 : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 0 - MvPolynomial.X 1
      let L1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
      let L2 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
      ![L0 * (MvPolynomial.C 2 * L0 - 1), L1 * (MvPolynomial.C 2 * L1 - 1),
        L2 * (MvPolynomial.C 2 * L2 - 1), MvPolynomial.C 4 * L0 * L1,
        MvPolynomial.C 4 * L1 * L2, MvPolynomial.C 4 * L2 * L0] := by
  rfl

/-- Explicit 6-node $\mathbb{P}_2$ Lagrange basis on the planar reference triangle. -/
noncomputable def p2RefTriBasis : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ (1 - x 0 - x 1) * (2 * (1 - x 0 - x 1) - 1), fun x ↦ x 0 * (2 * x 0 - 1),
    fun x ↦ x 1 * (2 * x 1 - 1), fun x ↦ 4 * (1 - x 0 - x 1) * x 0,
    fun x ↦ 4 * x 0 * x 1, fun x ↦ 4 * x 1 * (1 - x 0 - x 1)]

/-- Definitional unfolding of `p2RefTriBasis`. -/
theorem p2RefTriBasis_def :
    p2RefTriBasis =
      ![fun x ↦ (1 - x 0 - x 1) * (2 * (1 - x 0 - x 1) - 1), fun x ↦ x 0 * (2 * x 0 - 1),
        fun x ↦ x 1 * (2 * x 1 - 1), fun x ↦ 4 * (1 - x 0 - x 1) * x 0,
        fun x ↦ 4 * x 0 * x 1, fun x ↦ 4 * x 1 * (1 - x 0 - x 1)] := by
  rfl

/-- Each $\mathbb{P}_2$ reference basis function agrees everywhere with `p2RefTriPoly`. -/
theorem p2RefTriBasis_eq_eval_poly (p : Fin 6) (x : EuclideanSpace ℝ (Fin 2)) :
    p2RefTriBasis p x = MvPolynomial.eval x.ofLp (p2RefTriPoly p) := by
  fin_cases p <;> simp [p2RefTriBasis_def, p2RefTriPoly_def]

/-- Every polynomial in `p2RefTriPoly` has total degree `≤ 2`. -/
theorem totalDegree_p2RefTriPoly_le (p : Fin 6) : (p2RefTriPoly p).totalDegree ≤ 2 := by
  have hL0 : (1 - MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    totalDegree_p1RefTriPoly_le 0
  have hL1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
  have hL2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
  have hlin : ∀ L : MvPolynomial (Fin 2) ℝ, L.totalDegree ≤ 1 →
      (L * (MvPolynomial.C (2 : ℝ) * L - 1)).totalDegree ≤ 2 := fun L hL ↦ by
    have h2L : (MvPolynomial.C (2 : ℝ) * L).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [hL])
    have hsub : (MvPolynomial.C (2 : ℝ) * L - 1).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le h2L (by simp))
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hprod : ∀ A B : MvPolynomial (Fin 2) ℝ, A.totalDegree ≤ 1 → B.totalDegree ≤ 1 →
      (MvPolynomial.C (4 : ℝ) * A * B).totalDegree ≤ 2 := fun A B hA hB ↦ by
    have h4A : (MvPolynomial.C (4 : ℝ) * A).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [hA])
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  fin_cases p <;> simp only [p2RefTriPoly_def]
  · exact hlin _ hL0
  · exact hlin _ hL1
  · exact hlin _ hL2
  · exact hprod _ _ hL0 hL1
  · exact hprod _ _ hL1 hL2
  · exact hprod _ _ hL2 hL0

/-- Kronecker-delta nodal unisolvency of `p2RefTriBasis` at `p2RefTriNode`. -/
theorem p2RefTriBasis_nodal (p q : Fin 6) :
    p2RefTriBasis p (p2RefTriNode q) = if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> norm_num [p2RefTriBasis_def, p2RefTriNode_def]

/-- Partition of unity `∑ p, p2RefTriBasis p x = 1` for the $\mathbb{P}_2$ reference basis. -/
theorem sum_p2RefTriBasis (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ p : Fin 6, p2RefTriBasis p x) = 1 := by
  simp only [Fin.sum_univ_six, p2RefTriBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Three-point interior degree-2 Gaussian quadrature nodes `(1/6, 1/6), (2/3, 1/6), (1/6, 2/3)`. -/
noncomputable def triQuadNode2 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![vec2D (1 / 6) (1 / 6), vec2D (2 / 3) (1 / 6), vec2D (1 / 6) (2 / 3)]

/-- Definitional unfolding of `triQuadNode2`. -/
theorem triQuadNode2_def :
    triQuadNode2 = ![vec2D (1 / 6) (1 / 6), vec2D (2 / 3) (1 / 6), vec2D (1 / 6) (2 / 3)] := by
  rfl

/-- Uniform weights `w_q = 1 / 6` for the 3-point degree-2 quadrature rule on `refTri2D`. -/
noncomputable def triQuadWeight2 : Fin 3 → ℝ := fun _ ↦ 1 / 6

/-- Definitional unfolding of `triQuadWeight2`. -/
theorem triQuadWeight2_def : triQuadWeight2 = fun _ ↦ 1 / 6 := by rfl

/-- Pointwise evaluation of `triQuadWeight2`. -/
@[simp, grind =] theorem triQuadWeight2_apply (q : Fin 3) : triQuadWeight2 q = 1 / 6 := by rfl

/-- Every quadrature node in `triQuadNode2` lies strictly inside `refTri2D`. -/
theorem triQuadNode2_mem_refTri2D (q : Fin 3) : triQuadNode2 q ∈ refTri2D := by
  fin_cases q <;> norm_num [triQuadNode2_def, mem_refTri2D_iff]

private lemma intervalIntegral_cubic (c₀ c₁ c₂ c₃ L : ℝ) :
    (∫ t in (0 : ℝ)..L, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) =
      c₀ * L + c₁ * L ^ 2 / 2 + c₂ * L ^ 3 / 3 + c₃ * L ^ 4 / 4 := by
  have hint : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ ↦ t ^ k) volume 0 L :=
    fun k ↦ (continuous_pow k).intervalIntegrable 0 L
  have hlin : (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) =
      fun t : ℝ ↦ ((c₀ * t ^ 0 + c₁ * t ^ 1) + c₂ * t ^ 2) + c₃ * t ^ 3 := funext fun t ↦ by ring
  rw [hlin, intervalIntegral.integral_add
      ((((hint 0).const_mul c₀).add ((hint 1).const_mul c₁)).add ((hint 2).const_mul c₂))
      ((hint 3).const_mul c₃),
    intervalIntegral.integral_add (((hint 0).const_mul c₀).add ((hint 1).const_mul c₁))
      ((hint 2).const_mul c₂),
    intervalIntegral.integral_add ((hint 0).const_mul c₀) ((hint 1).const_mul c₁),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow]
  ring

private noncomputable def eucl2DEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

private lemma measurePreserving_eucl2DEquiv : MeasurePreserving eucl2DEquiv volume volume := by
  have hfn : (eucl2DEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      (@WithLp.toLp 2 (Fin 2 → ℝ)) ∘ MeasurableEquiv.finTwoArrow.symm := by
    ext p i; fin_cases i <;> rfl
  rw [hfn]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma integral_refTri2D_monomial (a b : ℕ) :
    (∫ y in refTri2D, y 0 ^ a * y 1 ^ b) =
      ∫ x₀ in (0 : ℝ)..1, x₀ ^ a * ((1 - x₀) ^ (b + 1) / (b + 1 : ℝ)) := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hS_open : IsOpen S := (isOpen_Ioi.preimage continuous_fst).inter <|
    (isOpen_Ioi.preimage continuous_snd).inter <|
      isOpen_Iio.preimage (continuous_fst.add continuous_snd)
  have hpre : eucl2DEquiv ⁻¹' refTri2D = S := by
    ext p; have h0 : eucl2DEquiv p 0 = p.1 := by rfl
    have h1 : eucl2DEquiv p 1 = p.2 := by rfl
    simp [S, h0, h1]
  have hsub : S ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := fun p hp ↦
    ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  have hint_ind : IntegrableOn (S.indicator fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
      (((continuous_fst.pow a).mul (continuous_snd.pow b)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    exact (integrableOn_indicator_iff hS_open.measurableSet.nullMeasurableSet).mpr
      (hint_box.mono_set Set.inter_subset_right)
  have hpull : (∫ y in refTri2D, y 0 ^ a * y 1 ^ b) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        S.indicator (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b) p := by
    rw [← measurePreserving_eucl2DEquiv.setIntegral_preimage_emb
      eucl2DEquiv.toHomeomorph.measurableEmbedding (fun y ↦ y 0 ^ a * y 1 ^ b) refTri2D, hpre]
    have hfun : (fun x : ℝ × ℝ ↦ (eucl2DEquiv x) 0 ^ a * (eucl2DEquiv x) 1 ^ b) =
        fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b := funext fun p ↦ by rfl
    rw [hfun, setIntegral_indicator hS_open.measurableSet, Set.inter_comm,
      Set.inter_eq_self_of_subset_left hsub]
  rw [hpull, Measure.volume_eq_prod, setIntegral_prod _ hint_ind]
  have hslice : ∀ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∫ x₁ in Set.Ioo (0 : ℝ) 1, S.indicator (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b) (x₀, x₁)) =
        x₀ ^ a * ((1 - x₀) ^ (b + 1) / (b + 1 : ℝ)) := fun x₀ hx₀ ↦ by
    have hind_eq : ∀ x₁ ∈ Set.Ioo (0 : ℝ) 1,
        S.indicator (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b) (x₀, x₁) =
          (Set.Ioo (0 : ℝ) (1 - x₀)).indicator (fun x₁ ↦ x₀ ^ a * x₁ ^ b) x₁ :=
      fun x₁ hx₁ ↦ by
        by_cases hlt : x₁ < 1 - x₀
        · have hmS : (x₀, x₁) ∈ S := ⟨hx₀.1, hx₁.1, by linarith⟩
          have hmI : x₁ ∈ Set.Ioo (0 : ℝ) (1 - x₀) := ⟨hx₁.1, hlt⟩
          rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmI]
        · have hnmS : (x₀, x₁) ∉ S := fun (h : (x₀, x₁) ∈ S) ↦ hlt (by linarith [h.2.2])
          have hnmI : x₁ ∉ Set.Ioo (0 : ℝ) (1 - x₀) := fun h ↦ hlt h.2
          rw [Set.indicator_of_notMem hnmS, Set.indicator_of_notMem hnmI]
    have hsub1 : Set.Ioo (0 : ℝ) (1 - x₀) ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨ht.1, by linarith [ht.2, hx₀.1]⟩
    have hpow_int : (∫ x₁ in (0 : ℝ)..(1 - x₀), x₁ ^ b) =
        (1 - x₀) ^ (b + 1) / (b + 1 : ℝ) := by rw [integral_pow]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hind_eq,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right hsub1,
      integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hx₀.2]), hpow_int]
  rw [setIntegral_congr_fun measurableSet_Ioo hslice, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Exactness of the 3-point interior Gaussian quadrature rule `(triQuadWeight2, triQuadNode2)` on
`refTri2D` for all bivariate polynomials of total degree `≤ 2`. -/
theorem integral_refTri2D_mvPolynomial_of_totalDegree_le_two
    (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 2) :
    (∫ y in refTri2D, MvPolynomial.eval y.ofLp Q) =
      ∑ q : Fin 3, triQuadWeight2 q * MvPolynomial.eval (triQuadNode2 q).ofLp Q := by
  have hmono_eq : ∀ (m : Fin 2 →₀ ℕ) (y : EuclideanSpace ℝ (Fin 2)),
      MvPolynomial.eval y.ofLp (MvPolynomial.monomial m (Q.coeff m)) =
        Q.coeff m * (y 0 ^ m 0 * y 1 ^ m 1) := fun m y ↦ by
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  have hcont_mono : ∀ m : Fin 2 →₀ ℕ,
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Q.coeff m * (y 0 ^ m 0 * y 1 ^ m 1)) refTri2D := fun m ↦ by
    let K : Set (EuclideanSpace ℝ (Fin 2)) := eucl2DEquiv '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image eucl2DEquiv.continuous
    have hsub : refTri2D ⊆ K := fun y hy ↦ by
      rw [mem_refTri2D_iff] at hy
      exact ⟨(y 0, y 1), ⟨⟨hy.1.le, by linarith [hy.2.1, hy.2.2]⟩,
        ⟨hy.2.1.le, by linarith [hy.1, hy.2.2]⟩⟩, by ext i; fin_cases i <;> rfl⟩
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Q.coeff m * (y 0 ^ m 0 * y 1 ^ m 1)) :=
      continuous_const.mul (((EuclideanSpace.proj 0).continuous.pow (m 0)).mul
        ((EuclideanSpace.proj 1).continuous.pow (m 1)))
    exact (hc.continuousOn.integrableOn_compact hK).mono_set hsub
  conv_lhs => rw [Q.as_sum]
  have heval_sum : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      MvPolynomial.eval y.ofLp (∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m))) =
      fun y ↦ ∑ m ∈ Q.support, Q.coeff m * (y 0 ^ m 0 * y 1 ^ m 1) := by
    ext y; rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ hmono_eq m y
  rw [heval_sum, integral_finsetSum Q.support fun m _ ↦ hcont_mono m]
  conv_rhs => rw [Q.as_sum]; arg 2; ext q; rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m 0 + m 1 ≤ 2 := by
    have hle := (MvPolynomial.le_totalDegree hm).trans hQ
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
  have hm0 : m 0 ≤ 2 := by omega
  have hm1 : m 1 ≤ 2 := by omega
  rw [integral_const_mul, integral_refTri2D_monomial (m 0) (m 1)]
  have hquad_m : (∫ x₀ in (0 : ℝ)..1, x₀ ^ m 0 * ((1 - x₀) ^ (m 1 + 1) / (m 1 + 1 : ℝ))) =
      ∑ q : Fin 3, triQuadWeight2 q * (triQuadNode2 q 0 ^ m 0 * triQuadNode2 q 1 ^ m 1) := by
    interval_cases h0 : m 0 <;> interval_cases h1 : m 1
    · rw [show (fun x₀ : ℝ ↦ x₀ ^ 0 * ((1 - x₀) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ))) =
          fun x₀ ↦ 1 + (-1) * x₀ + 0 * x₀ ^ 2 + 0 * x₀ ^ 3 by ext x₀; norm_num; ring,
        intervalIntegral_cubic]
      norm_num [Fin.sum_univ_three, triQuadWeight2_apply, triQuadNode2_def]
    · rw [show (fun x₀ : ℝ ↦ x₀ ^ 0 * ((1 - x₀) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ))) =
          fun x₀ ↦ (1 / 2) + (-1) * x₀ + (1 / 2) * x₀ ^ 2 + 0 * x₀ ^ 3 by ext x₀; norm_num; ring,
        intervalIntegral_cubic]
      norm_num [Fin.sum_univ_three, triQuadWeight2_apply, triQuadNode2_def]
    · rw [show (fun x₀ : ℝ ↦ x₀ ^ 0 * ((1 - x₀) ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ))) =
          fun x₀ ↦ (1 / 3) + (-1) * x₀ + 1 * x₀ ^ 2 + (-1 / 3) * x₀ ^ 3 by
            ext x₀; norm_num; ring,
        intervalIntegral_cubic]
      norm_num [Fin.sum_univ_three, triQuadWeight2_apply, triQuadNode2_def]
    · rw [show (fun x₀ : ℝ ↦ x₀ ^ 1 * ((1 - x₀) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ))) =
          fun x₀ ↦ 0 + 1 * x₀ + (-1) * x₀ ^ 2 + 0 * x₀ ^ 3 by ext x₀; norm_num; ring,
        intervalIntegral_cubic]
      norm_num [Fin.sum_univ_three, triQuadWeight2_apply, triQuadNode2_def]
    · rw [show (fun x₀ : ℝ ↦ x₀ ^ 1 * ((1 - x₀) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ))) =
          fun x₀ ↦ 0 + (1 / 2) * x₀ + (-1) * x₀ ^ 2 + (1 / 2) * x₀ ^ 3 by ext x₀; norm_num; ring,
        intervalIntegral_cubic]
      norm_num [Fin.sum_univ_three, triQuadWeight2_apply, triQuadNode2_def]
    · omega
    · rw [show (fun x₀ : ℝ ↦ x₀ ^ 2 * ((1 - x₀) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ))) =
          fun x₀ ↦ 0 + 0 * x₀ + 1 * x₀ ^ 2 + (-1) * x₀ ^ 3 by ext x₀; norm_num; ring,
        intervalIntegral_cubic]
      norm_num [Fin.sum_univ_three, triQuadWeight2_apply, triQuadNode2_def]
    · omega
    · omega
  rw [hquad_m, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hmono_eq]; ring

/-- Four global vertices `(0, 0), (1, 0), (0, 1), (1, 1)` of the 2-triangle mesh on `(0, 1)^2`. -/
def unitSqNode : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![vec2D 0 0, vec2D 1 0, vec2D 0 1, vec2D 1 1]

/-- Definitional unfolding of `unitSqNode`. -/
theorem unitSqNode_def : unitSqNode = ![vec2D 0 0, vec2D 1 0, vec2D 0 1, vec2D 1 1] := by rfl

/-- Vertex `0` of `unitSqNode` is `(0, 0)`. -/
@[simp, grind =] theorem unitSqNode_zero : unitSqNode 0 = vec2D 0 0 := by rfl

/-- Vertex `1` of `unitSqNode` is `(1, 0)`. -/
@[simp, grind =] theorem unitSqNode_one : unitSqNode 1 = vec2D 1 0 := by rfl

/-- Vertex `2` of `unitSqNode` is `(0, 1)`. -/
@[simp, grind =] theorem unitSqNode_two : unitSqNode 2 = vec2D 0 1 := by rfl

/-- Vertex `3` of `unitSqNode` is `(1, 1)`. -/
@[simp, grind =] theorem unitSqNode_three : unitSqNode 3 = vec2D 1 1 := by rfl

/-- Anchor vertices `(0, 0)` and `(1, 1)` for the two triangles partitioning `rect2D 0 1 0 1`. -/
def unitSqAnchor : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![vec2D 0 0, vec2D 1 1]

/-- Definitional unfolding of `unitSqAnchor`. -/
theorem unitSqAnchor_def : unitSqAnchor = ![vec2D 0 0, vec2D 1 1] := by rfl

/-- Anchor vertex `0` of `unitSqAnchor` is `(0, 0)`. -/
@[simp, grind =] theorem unitSqAnchor_zero : unitSqAnchor 0 = vec2D 0 0 := by rfl

/-- Anchor vertex `1` of `unitSqAnchor` is `(1, 1)`. -/
@[simp, grind =] theorem unitSqAnchor_one : unitSqAnchor 1 = vec2D 1 1 := by rfl

/-- Edge Jacobian matrices for the lower-left and upper-right triangles of `rect2D 0 1 0 1`. -/
def unitSqJac : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![triangleEdgeMatrix (vec2D 0 0) (vec2D 1 0) (vec2D 0 1),
    triangleEdgeMatrix (vec2D 1 1) (vec2D 0 1) (vec2D 1 0)]

/-- Definitional unfolding of `unitSqJac`. -/
theorem unitSqJac_def :
    unitSqJac =
      ![triangleEdgeMatrix (vec2D 0 0) (vec2D 1 0) (vec2D 0 1),
        triangleEdgeMatrix (vec2D 1 1) (vec2D 0 1) (vec2D 1 0)] := by
  rfl

/-- Edge Jacobian matrix for the lower-left unit-square triangle `e = 0`. -/
@[simp, grind =] theorem unitSqJac_zero :
    unitSqJac 0 = triangleEdgeMatrix (vec2D 0 0) (vec2D 1 0) (vec2D 0 1) := by
  rfl

/-- Edge Jacobian matrix for the upper-right unit-square triangle `e = 1`. -/
@[simp, grind =] theorem unitSqJac_one :
    unitSqJac 1 = triangleEdgeMatrix (vec2D 1 1) (vec2D 0 1) (vec2D 1 0) := by
  rfl

/-- Open triangular elements `T_0, T_1` partitioning `rect2D 0 1 0 1` up to the diagonal. -/
def unitSqElem (e : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  affineElemMap (unitSqAnchor e) (unitSqJac e) '' refTri2D

/-- Definitional unfolding of `unitSqElem`. -/
theorem unitSqElem_def (e : Fin 2) :
    unitSqElem e = affineElemMap (unitSqAnchor e) (unitSqJac e) '' refTri2D := by rfl

/-- Local-to-global connectivity `![0, 1, 2]` and `![3, 2, 1]` for the 2-triangle mesh. -/
def unitSqDof : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![3, 2, 1]]

/-- Definitional unfolding of `unitSqDof`. -/
theorem unitSqDof_def : unitSqDof = ![![0, 1, 2], ![3, 2, 1]] := by rfl

/-- Local-to-global connectivity for element `0` of `unitSqDof`. -/
@[simp, grind =] theorem unitSqDof_zero : unitSqDof 0 = ![0, 1, 2] := by rfl

/-- Local-to-global connectivity for element `1` of `unitSqDof`. -/
@[simp, grind =] theorem unitSqDof_one : unitSqDof 1 = ![3, 2, 1] := by rfl

/-- Global continuous piecewise-linear Courant $\mathbb{P}_1$ hat basis functions on `(0, 1)^2`. -/
def unitSqP1Basis : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ max (1 - x 0 - x 1) 0, fun x ↦ min (x 0) (1 - x 1),
    fun x ↦ min (x 1) (1 - x 0), fun x ↦ max (x 0 + x 1 - 1) 0]

/-- Definitional unfolding of `unitSqP1Basis`. -/
theorem unitSqP1Basis_def :
    unitSqP1Basis =
      ![fun x ↦ max (1 - x 0 - x 1) 0, fun x ↦ min (x 0) (1 - x 1),
        fun x ↦ min (x 1) (1 - x 0), fun x ↦ max (x 0 + x 1 - 1) 0] := by
  rfl

/-- Evaluation of Courant hat function `unitSqP1Basis 0` at `x`. -/
@[simp, grind =] theorem unitSqP1Basis_zero (x : EuclideanSpace ℝ (Fin 2)) :
    unitSqP1Basis 0 x = max (1 - x 0 - x 1) 0 := by rfl

/-- Evaluation of Courant hat function `unitSqP1Basis 1` at `x`. -/
@[simp, grind =] theorem unitSqP1Basis_one (x : EuclideanSpace ℝ (Fin 2)) :
    unitSqP1Basis 1 x = min (x 0) (1 - x 1) := by rfl

/-- Evaluation of Courant hat function `unitSqP1Basis 2` at `x`. -/
@[simp, grind =] theorem unitSqP1Basis_two (x : EuclideanSpace ℝ (Fin 2)) :
    unitSqP1Basis 2 x = min (x 1) (1 - x 0) := by rfl

/-- Evaluation of Courant hat function `unitSqP1Basis 3` at `x`. -/
@[simp, grind =] theorem unitSqP1Basis_three (x : EuclideanSpace ℝ (Fin 2)) :
    unitSqP1Basis 3 x = max (x 0 + x 1 - 1) 0 := by rfl

/-- Every Courant $\mathbb{P}_1$ hat function in `unitSqP1Basis` is globally continuous on `ℝ²`. -/
theorem continuous_unitSqP1Basis (i : Fin 4) : Continuous (unitSqP1Basis i) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := (EuclideanSpace.proj 1).continuous
  fin_cases i <;> simp only [unitSqP1Basis_def]
  · exact ((continuous_const.sub hc0).sub hc1).max continuous_const
  · exact hc0.min (continuous_const.sub hc1)
  · exact hc1.min (continuous_const.sub hc0)
  · exact ((hc0.add hc1).sub continuous_const).max continuous_const

/-- Kronecker-delta nodal interpolation of `unitSqP1Basis` at `unitSqNode`. -/
theorem unitSqP1Basis_nodal (i j : Fin 4) :
    unitSqP1Basis i (unitSqNode j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Global partition of unity `∑ i, unitSqP1Basis i x = 1` for the Courant hat basis. -/
theorem sum_unitSqP1Basis (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ i : Fin 4, unitSqP1Basis i x) = 1 := by
  simp only [Fin.sum_univ_four, unitSqP1Basis_zero, unitSqP1Basis_one, unitSqP1Basis_two,
    unitSqP1Basis_three]
  by_cases h : x 0 + x 1 ≤ 1
  · rw [max_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith)]; ring

/-- The affine element map of the lower-left unit-square triangle `e = 0` is the identity. -/
theorem affineElemMap_unitSq_zero (y : EuclideanSpace ℝ (Fin 2)) :
    affineElemMap (unitSqAnchor 0) (unitSqJac 0) y = y := by
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The affine element map of the upper-right unit-square triangle `e = 1` reflects `(y₀, y₁)` to
`(1 - y₀, 1 - y₁)`. -/
theorem affineElemMap_unitSq_one (y : EuclideanSpace ℝ (Fin 2)) :
    affineElemMap (unitSqAnchor 1) (unitSqJac 1) y = vec2D (1 - y 0) (1 - y 1) := by
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Membership characterization for the lower-left unit-square triangle `unitSqElem 0`. -/
theorem mem_unitSqElem_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSqElem 0 ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := by
  rw [unitSqElem_def]
  simp_rw [affineElemMap_unitSq_zero]
  simp

/-- Membership characterization for the upper-right unit-square triangle `unitSqElem 1`. -/
theorem mem_unitSqElem_one_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSqElem 1 ↔ x 0 < 1 ∧ x 1 < 1 ∧ 1 < x 0 + x 1 := by
  simp only [unitSqElem_def, Set.mem_image, affineElemMap_unitSq_one, mem_refTri2D_iff]
  refine ⟨?_, fun hx ↦ ⟨vec2D (1 - x 0) (1 - x 1),
    ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩,
    by ext r; fin_cases r <;> simp⟩⟩
  rintro ⟨y, ⟨hy0, hy1, hsum⟩, rfl⟩
  simp only [vec2D_zero, vec2D_one]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Both element Jacobian matrices `unitSqJac e` have nonzero determinant. -/
theorem unitSqJac_det_ne_zero (e : Fin 2) : (unitSqJac e).det ≠ 0 := by
  fin_cases e <;> norm_num [Matrix.det_fin_two]

/-- Each unit-square triangle `unitSqElem e` is an open subset of `ℝ²`. -/
theorem isOpen_unitSqElem (e : Fin 2) : IsOpen (unitSqElem e) := by
  rw [unitSqElem_def]
  exact isOpen_image_affineElemMap (unitSqAnchor e) (unitSqJac_det_ne_zero e) isOpen_refTri2D

/-- Each unit-square triangle `unitSqElem e` is Borel measurable. -/
theorem measurableSet_unitSqElem (e : Fin 2) : MeasurableSet (unitSqElem e) :=
  (isOpen_unitSqElem e).measurableSet

/-- The two open triangles `unitSqElem 0` and `unitSqElem 1` are disjoint. -/
theorem disjoint_unitSqElem : Disjoint (unitSqElem 0) (unitSqElem 1) :=
  Set.disjoint_left.mpr fun _ hx₀ hx₁ ↦ by
    have h0 := mem_unitSqElem_zero_iff.mp hx₀
    have h1 := mem_unitSqElem_one_iff.mp hx₁
    linarith

/-- The two triangles `unitSqElem` are pairwise a.e.-disjoint with respect to Lebesgue volume. -/
theorem pairwise_aedisjoint_unitSqElem : Pairwise (AEDisjoint volume on unitSqElem) := by
  intro e₁ e₂ hne
  fin_cases e₁ <;> fin_cases e₂
  exacts [absurd rfl hne, disjoint_unitSqElem.aedisjoint, disjoint_unitSqElem.symm.aedisjoint,
    absurd rfl hne]

/-- Each triangle `unitSqElem e` is contained in the open unit square `rect2D 0 1 0 1`. -/
theorem unitSqElem_subset_rect2D (e : Fin 2) : unitSqElem e ⊆ rect2D 0 1 0 1 := fun x hx ↦ by
  fin_cases e
  · have h0 := mem_unitSqElem_zero_iff.mp hx; rw [mem_rect2D_iff]
    exact ⟨⟨h0.1, by linarith⟩, ⟨h0.2.1, by linarith⟩⟩
  · have h1 := mem_unitSqElem_one_iff.mp hx; rw [mem_rect2D_iff]
    exact ⟨⟨by linarith, h1.1⟩, ⟨by linarith, h1.2.1⟩⟩

/-- The union of `unitSqElem 0` and `unitSqElem 1` agrees a.e. with `rect2D 0 1 0 1`. -/
theorem unitSqElem_ae_eq_rect2D : (⋃ e : Fin 2, unitSqElem e) =ᵐ[volume] rect2D 0 1 0 1 := by
  let Bdeg : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r s ↦ if s = 0 then (if r = 0 then 1 else -1) else 0
  have hdet_deg : Bdeg.det = 0 := by norm_num [Bdeg, Matrix.det_fin_two]
  have hnull_img : volume (affineElemMap (vec2D 0 1) Bdeg '' Set.univ) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ ↦ (hasFDerivAt_affineElemMap (vec2D 0 1) Bdeg x).hasFDerivWithinAt)
      (fun x _ ↦ by rw [det_affineElemLin, hdet_deg])
  have hdiff_sub : rect2D 0 1 0 1 \ (⋃ e : Fin 2, unitSqElem e) ⊆
      affineElemMap (vec2D 0 1) Bdeg '' Set.univ := fun x ⟨hxR, hxU⟩ ↦ by
    rw [mem_rect2D_iff] at hxR
    have hdiag : x 0 + x 1 = 1 := by
      rcases lt_trichotomy (x 0 + x 1) 1 with hlt | heq | hgt
      · exact absurd (Set.mem_iUnion.mpr ⟨0, mem_unitSqElem_zero_iff.mpr
          ⟨hxR.1.1, hxR.2.1, hlt⟩⟩) hxU
      · exact heq
      · exact absurd (Set.mem_iUnion.mpr ⟨1, mem_unitSqElem_one_iff.mpr
          ⟨hxR.1.2, hxR.2.2, hgt⟩⟩) hxU
    refine ⟨vec2D (x 0) 0, Set.mem_univ _, ?_⟩
    ext r; fin_cases r <;> simp [Bdeg, Matrix.mulVec, dotProduct]; linarith
  have hsub_u : (⋃ e : Fin 2, unitSqElem e) \ rect2D 0 1 0 1 = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.iUnion_subset unitSqElem_subset_rect2D)
  exact ae_eq_set.mpr ⟨by rw [hsub_u, measure_empty], measure_mono_null hdiff_sub hnull_img⟩

/-- Each local-to-global connectivity map `unitSqDof e : Fin 3 → Fin 4` is injective. -/
theorem unitSqDof_injective (e : Fin 2) : Function.Injective (unitSqDof e) := fun p₁ p₂ h ↦ by
  fin_cases e <;> fin_cases p₁ <;> fin_cases p₂ <;> simp_all

/-- Each basis function `unitSqP1Basis i` vanishes on `unitSqElem e` whenever `i` is not a local
degree of freedom of element `e`. -/
theorem unitSqP1Basis_eq_zero_of_notMem_range (e : Fin 2) (i : Fin 4)
    (hi : i ∉ Set.range (unitSqDof e)) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ unitSqElem e) :
    unitSqP1Basis i x = 0 := by
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact absurd ⟨0, by simp⟩ hi
    · exact absurd ⟨1, by simp⟩ hi
    · exact absurd ⟨2, by simp⟩ hi
    · have h0 := mem_unitSqElem_zero_iff.mp hx; rw [unitSqP1Basis_three]
      exact max_eq_right (by linarith)
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · have h1 := mem_unitSqElem_one_iff.mp hx; rw [unitSqP1Basis_zero]
      exact max_eq_right (by linarith)
    · exact absurd ⟨2, by simp⟩ hi
    · exact absurd ⟨1, by simp⟩ hi
    · exact absurd ⟨0, by simp⟩ hi

/-- Pulling back `unitSqP1Basis (unitSqDof e p)` along the affine map of element `e` recovers
`p1RefTriBasis p` on `refTri2D`. -/
theorem unitSqP1Basis_pullback (e : Fin 2) (p : Fin 3) (y : EuclideanSpace ℝ (Fin 2))
    (hy : y ∈ refTri2D) :
    unitSqP1Basis (unitSqDof e p) (affineElemMap (unitSqAnchor e) (unitSqJac e) y) =
      p1RefTriBasis p y := by
  rw [mem_refTri2D_iff] at hy
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · rw [affineElemMap_unitSq_zero, unitSqDof_zero]
    obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    · simp; linarith
    · simp; linarith
    · simp; linarith
  · rw [affineElemMap_unitSq_one, unitSqDof_one]
    obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
        unitSqP1Basis_three, vec2D_zero, vec2D_one, p1RefTriBasis_zero]
      rw [max_eq_left (by linarith)]; ring
    · simp; linarith
    · simp; linarith

private def unitSqP1AffCoeffs : Fin 2 → Fin 4 → ℝ × ℝ × ℝ
  | 0, 0 => (-1, -1, 1)
  | 0, 1 => (1, 0, 0)
  | 0, 2 => (0, 1, 0)
  | 0, 3 => (0, 0, 0)
  | 1, 0 => (0, 0, 0)
  | 1, 1 => (0, -1, 1)
  | 1, 2 => (-1, 0, 1)
  | 1, 3 => (1, 1, -1)

private lemma unitSqP1Basis_eq_affine_on_elem (e : Fin 2) (i : Fin 4)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSqElem e) :
    unitSqP1Basis i x =
      (unitSqP1AffCoeffs e i).1 * x 0 + (unitSqP1AffCoeffs e i).2.1 * x 1 +
        (unitSqP1AffCoeffs e i).2.2 := by
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · have := mem_unitSqElem_zero_iff.mp hx
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · rw [unitSqP1Basis_zero, max_eq_left (by linarith)]; dsimp [unitSqP1AffCoeffs]; ring
    · rw [unitSqP1Basis_one, min_eq_left (by linarith)]; dsimp [unitSqP1AffCoeffs]; ring
    · rw [unitSqP1Basis_two, min_eq_left (by linarith)]; dsimp [unitSqP1AffCoeffs]; ring
    · rw [unitSqP1Basis_three, max_eq_right (by linarith)]; dsimp [unitSqP1AffCoeffs]; ring
  · have := mem_unitSqElem_one_iff.mp hx
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · rw [unitSqP1Basis_zero, max_eq_right (by linarith)]; dsimp [unitSqP1AffCoeffs]; ring
    · rw [unitSqP1Basis_one, min_eq_right (by linarith)]; dsimp [unitSqP1AffCoeffs]; ring
    · rw [unitSqP1Basis_two, min_eq_right (by linarith)]; dsimp [unitSqP1AffCoeffs]; ring
    · rw [unitSqP1Basis_three, max_eq_left (by linarith)]; dsimp [unitSqP1AffCoeffs]; ring

private lemma hasFDerivAt_affine2D (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 0 + b * y 1 + c)
      (a • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        b • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
  (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_mul
    a).add ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_mul b)).add_const c

private lemma gradient_affine2D (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 0 + b * y 1 + c) x = vec2D a b := by
  ext r; rw [gradient_eucl_apply, (hasFDerivAt_affine2D a b c x).fderiv]
  fin_cases r <;> simp

/-- Every Courant hat function `unitSqP1Basis i` is differentiable at every point of each open
triangle `unitSqElem e`. -/
theorem differentiableAt_unitSqP1Basis_of_mem_unitSqElem (e : Fin 2) (i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ unitSqElem e) :
    DifferentiableAt ℝ (unitSqP1Basis i) x := by
  have hev : unitSqP1Basis i =ᶠ[nhds x]
      fun y ↦ (unitSqP1AffCoeffs e i).1 * y 0 + (unitSqP1AffCoeffs e i).2.1 * y 1 +
        (unitSqP1AffCoeffs e i).2.2 :=
    Filter.eventuallyEq_of_mem ((isOpen_unitSqElem e).mem_nhds hx)
      (fun _ hz ↦ unitSqP1Basis_eq_affine_on_elem e i hz)
  exact (hasFDerivAt_affine2D _ _ _ x).differentiableAt.congr_of_eventuallyEq hev

/-- Every Courant hat function `unitSqP1Basis i` is almost-everywhere differentiable on
`rect2D 0 1 0 1`. -/
theorem ae_differentiableAt_unitSqP1Basis (i : Fin 4) :
    ∀ᵐ x ∂volume.restrict (rect2D 0 1 0 1), DifferentiableAt ℝ (unitSqP1Basis i) x := by
  have hae_u : ∀ᵐ x ∂volume.restrict (rect2D 0 1 0 1), x ∈ ⋃ e : Fin 2, unitSqElem e := by
    rw [Filter.Eventually, mem_ae_iff, Measure.restrict_apply' (measurableSet_rect2D 0 1 0 1),
      Set.inter_comm]
    exact (ae_eq_set.mp unitSqElem_ae_eq_rect2D.symm).1
  refine hae_u.mono fun x hx ↦ ?_
  rcases Set.mem_iUnion.mp hx with ⟨e, hxe⟩
  exact differentiableAt_unitSqP1Basis_of_mem_unitSqElem e i x hxe

/-- Pointwise bound `|unitSqP1Basis i x| ≤ 1` on `rect2D 0 1 0 1`. -/
theorem abs_unitSqP1Basis_le_one (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ rect2D 0 1 0 1) : |unitSqP1Basis i x| ≤ 1 := by
  rcases mem_rect2D_iff.mp hx with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rw [abs_le]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · rw [unitSqP1Basis_zero]
    exact ⟨by linarith [le_max_right (1 - x 0 - x 1) 0], max_le (by linarith) zero_le_one⟩
  · rw [unitSqP1Basis_one]
    exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩
  · rw [unitSqP1Basis_two]
    exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩
  · rw [unitSqP1Basis_three]
    exact ⟨by linarith [le_max_right (x 0 + x 1 - 1) 0], max_le (by linarith) zero_le_one⟩

/-- Explicit constant Euclidean gradient of `unitSqP1Basis i` on each open triangle `unitSqElem e`.
-/
theorem gradient_unitSqP1Basis_const_on_elem (e : Fin 2) (i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ unitSqElem e) :
    gradient (unitSqP1Basis i) x =
      (![![vec2D (-1) (-1), vec2D 1 0, vec2D 0 1, 0],
         ![0, vec2D 0 (-1), vec2D (-1) 0, vec2D 1 1]] :
        Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) e i := by
  have hev : unitSqP1Basis i =ᶠ[nhds x]
      fun y ↦ (unitSqP1AffCoeffs e i).1 * y 0 + (unitSqP1AffCoeffs e i).2.1 * y 1 +
        (unitSqP1AffCoeffs e i).2.2 :=
    Filter.eventuallyEq_of_mem ((isOpen_unitSqElem e).mem_nhds hx)
      (fun _ hz ↦ unitSqP1Basis_eq_affine_on_elem e i hz)
  have hgrad : gradient (unitSqP1Basis i) x =
      vec2D (unitSqP1AffCoeffs e i).1 (unitSqP1AffCoeffs e i).2.1 := by
    ext r
    rw [gradient_eucl_apply, Filter.EventuallyEq.fderiv_eq hev, ← gradient_eucl_apply,
      gradient_affine2D]
  rw [hgrad]
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals dsimp [unitSqP1AffCoeffs]
  all_goals ext r; fin_cases r <;> simp

/-- Existence of a constant gradient vector for `unitSqP1Basis i` on each open triangle
`unitSqElem e`. -/
theorem exists_gradient_unitSqP1Basis_const_on_elem (e : Fin 2) (i : Fin 4) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ∀ x ∈ unitSqElem e, gradient (unitSqP1Basis i) x = v :=
  ⟨_, gradient_unitSqP1Basis_const_on_elem e i⟩

private noncomputable def unitSqCompactBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  eucl2DEquiv '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

private lemma isCompact_unitSqCompactBox : IsCompact unitSqCompactBox :=
  (isCompact_Icc.prod isCompact_Icc).image eucl2DEquiv.continuous

private lemma rect2D_unitSq_subset_compactBox : rect2D 0 1 0 1 ⊆ unitSqCompactBox := fun x hx ↦ by
  rw [mem_rect2D_iff] at hx
  exact ⟨(x 0, x 1), ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩,
    by ext r; fin_cases r <;> rfl⟩

/-- Integrability of the weighted Courant basis product `m₀ * unitSqP1Basis j * unitSqP1Basis i`
on `rect2D 0 1 0 1`. -/
theorem integrableOn_unitSqP1Basis_mass (m₀ : ℝ) (i j : Fin 4) :
    IntegrableOn (fun x ↦ m₀ * unitSqP1Basis j x * unitSqP1Basis i x) (rect2D 0 1 0 1) :=
  (((continuous_const.mul (continuous_unitSqP1Basis j)).mul
    (continuous_unitSqP1Basis i)).continuousOn.integrableOn_compact
      isCompact_unitSqCompactBox).mono_set rect2D_unitSq_subset_compactBox

/-- Integrability of the weighted Courant gradient inner product
`c₀ * (∇(unitSqP1Basis j) · ∇(unitSqP1Basis i))` on `rect2D 0 1 0 1`. -/
theorem integrableOn_unitSqP1Basis_cond (c₀ : ℝ) (i j : Fin 4) :
    IntegrableOn (fun x ↦ c₀ * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _
      (gradient (unitSqP1Basis j) x) (gradient (unitSqP1Basis i) x)) (rect2D 0 1 0 1) := by
  have hrect_lt_top : volume (rect2D 0 1 0 1) < ⊤ :=
    (measure_mono rect2D_unitSq_subset_compactBox).trans_lt
      isCompact_unitSqCompactBox.measure_lt_top
  refine (integrableOn_finite_iUnion.mpr fun e : Fin 2 ↦ ?_).congr_set_ae
    unitSqElem_ae_eq_rect2D.symm
  obtain ⟨vi, hvi⟩ := exists_gradient_unitSqP1Basis_const_on_elem e i
  obtain ⟨vj, hvj⟩ := exists_gradient_unitSqP1Basis_const_on_elem e j
  have hlt : volume (unitSqElem e) < ⊤ :=
    (measure_mono (unitSqElem_subset_rect2D e)).trans_lt hrect_lt_top
  exact (integrableOn_const (C := c₀ * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ vj vi)
    hlt.ne).congr_fun (fun x hx ↦ by rw [hvj x hx, hvi x hx]) (measurableSet_unitSqElem e)

/-- **Concrete Intended-Domain Non-Vacuity on `rect2D 0 1 0 1`**: all hypotheses of
`alternativeAssemblage_eq_globalMatrices_of_const_exact` hold simultaneously for the 2-triangle
Courant $\mathbb{P}_1$ mesh and the 3-point Gaussian quadrature rule `(triQuadWeight2,
triQuadNode2)`, so Algorithm 2 computes `(globalMassMatrix, globalConductivityMatrix)` on
`(0, 1)^2` with zero approximation error. -/
theorem alternativeAssemblage_unitSqP1_eq_globalMatrices (m₀ c₀ : ℝ) :
    alternativeAssemblage unitSqDof triQuadWeight2 triQuadWeight2
        (fun q p ↦ p1RefTriBasis p (triQuadNode2 q))
        (fun q ↦ basisJacobian p1RefTriBasis (triQuadNode2 q))
        (coeffSampleMatrix (fun _ ↦ m₀) unitSqAnchor unitSqJac triQuadNode2)
        (coeffSampleMatrix (fun _ ↦ c₀) unitSqAnchor unitSqJac triQuadNode2)
        unitSqJac =
      (globalMassMatrix (rect2D 0 1 0 1) (fun _ ↦ m₀) unitSqP1Basis,
       globalConductivityMatrix (rect2D 0 1 0 1) (fun _ ↦ c₀) unitSqP1Basis) :=
  alternativeAssemblage_eq_globalMatrices_of_const_exact (k := 1) le_rfl isOpen_refTri2D
    unitSqJac_det_ne_zero (fun _ ↦ by rfl) pairwise_aedisjoint_unitSqElem unitSqElem_ae_eq_rect2D
    unitSqDof_injective (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    unitSqP1Basis_eq_zero_of_notMem_range unitSqP1Basis_pullback
    totalDegree_p1RefTriPoly_le (fun p y _ ↦ p1RefTriBasis_eq_eval_poly p y)
    triQuadNode2_mem_refTri2D
    (fun Q hQ ↦ integral_refTri2D_mvPolynomial_of_totalDegree_le_two Q hQ)
    triQuadNode2_mem_refTri2D
    (fun Q hQ ↦ integral_refTri2D_mvPolynomial_of_totalDegree_le_two Q (hQ.trans (by omega)))
    (integrableOn_unitSqP1Basis_mass m₀) (integrableOn_unitSqP1Basis_cond c₀)

/-- **Exactness of 3-point degree-2 quadrature for 6-node $\mathbb{P}_2$ local conductivity**:
because `2 * (2 - 1) = 2`, `(triQuadWeight2, triQuadNode2)` integrates the 6-node quadratic
`p2RefTriBasis` conductivity matrix on any non-degenerate affine triangle with constant `c₀` with
zero quadrature error. -/
theorem quadLocalConductivityMatrix_p2RefTriBasis_eq_exact
    (a_e : EuclideanSpace ℝ (Fin 2)) {B_e : Matrix (Fin 2) (Fin 2) ℝ} (hB : B_e.det ≠ 0)
    (c₀ : ℝ) {φ : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ∀ p : Fin 6, ∀ y ∈ refTri2D, φ p (affineElemMap a_e B_e y) = p2RefTriBasis p y) :
    quadLocalConductivityMatrix triQuadWeight2 (fun _ ↦ c₀)
        (fun q ↦ basisJacobian p2RefTriBasis (triQuadNode2 q)) B_e =
      exactLocalConductivityMatrix (fun _ : Unit ↦ affineElemMap a_e B_e '' refTri2D)
        (fun _ ↦ c₀) φ (fun _ p ↦ p) () := by
  have hJ : (fun q ↦ basisJacobian p2RefTriBasis (triQuadNode2 q)) =
      fun q ↦ basisJacobian (fun p ↦ φ p ∘ affineElemMap a_e B_e) (triQuadNode2 q) := by
    ext q p r; simp only [basisJacobian_apply, gradient_eucl_apply]
    have hev : p2RefTriBasis p =ᶠ[nhds (triQuadNode2 q)] (φ p ∘ affineElemMap a_e B_e) :=
      Filter.eventuallyEq_of_mem (isOpen_refTri2D.mem_nhds (triQuadNode2_mem_refTri2D q))
        fun y hy ↦ (hφ p y hy).symm
    rw [Filter.EventuallyEq.fderiv_eq hev]
  rw [hJ]
  exact quadLocalConductivityMatrix_eq_exactLocalConductivityMatrix_of_poly_exact
    (T := fun _ : Unit ↦ affineElemMap a_e B_e '' refTri2D) (c₀ := c₀)
    (ι := fun _ p ↦ p) (a := fun _ ↦ a_e) (B := fun _ ↦ B_e) (e := ()) (k := 2)
    (by omega) isOpen_refTri2D hB rfl (fun _ _ ↦ rfl) totalDegree_p2RefTriPoly_le
    (fun p y hy ↦ (hφ p y hy).trans (p2RefTriBasis_eq_eval_poly p y))
    triQuadNode2_mem_refTri2D
    (fun Q hQ ↦ integral_refTri2D_mvPolynomial_of_totalDegree_le_two Q hQ)

/-- **Concrete Intended-Domain Non-Vacuity of `galerkin_variational_iff_mulVec_eq` on
`unitSqP1Basis`**: the a.e.-differentiability hypothesis of `galerkin_variational_iff_mulVec_eq`
genuinely accommodates the non-`C¹` piecewise-linear Courant $\mathbb{P}_1$ hat functions on the
2-triangle mesh of `rect2D 0 1 0 1`. -/
theorem galerkin_variational_iff_mulVec_eq_unitSqP1 (m₀ c₀ a₀ : ℝ)
    {u : Fin 4 → ℝ → ℝ} {uDot : Fin 4 → ℝ} {t : ℝ}
    (hu : ∀ j : Fin 4, HasDerivAt (u j) (uDot j) t) :
    (∀ v_h ∈ Submodule.span ℝ (Set.range unitSqP1Basis),
      weakParabolicEq (rect2D 0 1 0 1) 0 (fun _ ↦ m₀) (fun _ ↦ c₀) (fun _ ↦ a₀) 0 0
        (fun x ↦ deriv (fun s ↦ galerkinFun unitSqP1Basis (fun j ↦ u j s) x) t)
        (galerkinFun unitSqP1Basis (fun j ↦ u j t)) v_h) ↔
      globalMassMatrix (rect2D 0 1 0 1) (fun _ ↦ m₀) unitSqP1Basis *ᵥ uDot +
        globalStiffnessMatrix (rect2D 0 1 0 1) (fun _ ↦ c₀) (fun _ ↦ a₀) unitSqP1Basis *ᵥ
          (fun j ↦ u j t) =
        globalLoadVec (rect2D 0 1 0 1) 0 0 0 unitSqP1Basis :=
  galerkin_variational_iff_mulVec_eq (measurableSet_rect2D 0 1 0 1) 0 hu
    ae_differentiableAt_unitSqP1Basis
    (integrableOn_unitSqP1Basis_mass m₀)
    (integrableOn_unitSqP1Basis_cond c₀)
    (integrableOn_unitSqP1Basis_mass a₀)
    (fun _ ↦ by simp)
    (fun _ ↦ integrable_zero_measure)

end ConcreteP1P2Mesh

attribute [nolint defsWithUnderscore]
  refTri2D p1RefTriNode p1RefTriBasis p1RefTriPoly p2RefTriNode p2RefTriBasis p2RefTriPoly
  triQuadNode2 triQuadWeight2 unitSqNode unitSqElem unitSqDof unitSqAnchor unitSqJac
  unitSqP1Basis

end Papers.arxiv_2204_03893

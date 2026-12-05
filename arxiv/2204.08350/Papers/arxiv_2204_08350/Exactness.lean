module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08350.Equivalences
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinate Jacobian Matrices, Poincaré's Lemma, and Exact Simplicial Couplings

Formalization of coordinate Jacobian matrices (`JF`), symmetry of the Fréchet derivative,
Poincaré's lemma characterizing exact (`∇Φ = F`) `C¹` vector fields on real Hilbert spaces by
pointwise symmetry of `DF(x)`, algebraic equivalence of Jacobian symmetry for upper and lower
simplicial couplings and their canonical representatives, and the general characterization that
`G_d = G_d^↓ + G_d^↑` is exact if and only if both canonical representatives
`P_{d + 1} F_d^↑ P_{d + 1}` and `Q_{d - 1} F_d^↓ Q_{d - 1}` are exact (Section 4 of
`arXiv:2204.08350v1`). All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace

universe u

/-! ### 1. Coordinate Jacobian matrices -/

section JacobianMatrices

/-- Jacobian matrix `(JF(x))_{i, j} = ⟪b_i, DF(x)(b_j)⟫` of a vector field with respect to an
orthonormal basis `b`. -/
def jacobianMatrixOfBasis {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (F : E → E) (x : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪b i, fderiv ℝ F x (b j)⟫_ℝ

/-- Definitional unfolding of `jacobianMatrixOfBasis`. -/
theorem jacobianMatrixOfBasis_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (F : E → E) (x : E) :
    jacobianMatrixOfBasis b F x = Matrix.of fun i j ↦ ⟪b i, fderiv ℝ F x (b j)⟫_ℝ := by rfl

/-- Entry formula for `jacobianMatrixOfBasis`. -/
@[simp, grind =] theorem jacobianMatrixOfBasis_apply {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (F : E → E) (x : E)
    (i j : ι) : jacobianMatrixOfBasis b F x i j = ⟪b i, fderiv ℝ F x (b j)⟫_ℝ := by rfl

/-- The Jacobian matrix in an orthonormal basis is symmetric iff `fderiv ℝ F x` is symmetric. -/
theorem isSymm_jacobianMatrixOfBasis_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (F : E → E) (x : E) :
    (jacobianMatrixOfBasis b F x).IsSymm ↔ (fderiv ℝ F x).toLinearMap.IsSymmetric := by
  constructor
  · intro hsym u v
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [ContinuousLinearMap.coe_coe, map_sum, map_smul]
    rw [sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := congrFun (congrFun hsym.eq i) j
    simp only [Matrix.transpose_apply, jacobianMatrixOfBasis_apply] at h
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (b j) (fderiv ℝ F x (b i)), h]
  · intro hsym
    ext i j
    simp only [Matrix.transpose_apply, jacobianMatrixOfBasis_apply]
    rw [real_inner_comm]
    exact hsym (b i) (b j)

/-- Coordinate Jacobian matrix `(JF(x))_{i, j} = ∂F_i/∂x_j (x)` on `EuclideanSpace ℝ (Fin n)`. -/
def jacobianMatrix {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMatrixOfBasis (EuclideanSpace.basisFun (Fin n) ℝ) F x

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F x = jacobianMatrixOfBasis (EuclideanSpace.basisFun (Fin n) ℝ) F x := by rfl

/-- Entry formula for `jacobianMatrix`. -/
@[simp, grind =] theorem jacobianMatrix_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    jacobianMatrix F x i j =
      ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
  simp [jacobianMatrix_def, EuclideanSpace.basisFun_apply]

/-- Partial-derivative formula `(JF(x))_{i, j} = ∂F_i/∂x_j (x)` at a point of differentiability. -/
theorem jacobianMatrix_apply_eq_deriv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (i j : Fin n) :
    jacobianMatrix F x i j =
      deriv (fun t : ℝ ↦ F (x + t • EuclideanSpace.single j (1 : ℝ)) i) 0 := by
  let ev : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact hF.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single j (1 : ℝ)))
      (fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))) 0 :=
    hF0.comp_hasDerivAt 0 hγ
  have hcomp : HasDerivAt (fun t : ℝ ↦ ev (F (x + t • EuclideanSpace.single j (1 : ℝ))))
      (ev (fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ)))) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 h1
  have hev : ∀ u : EuclideanSpace ℝ (Fin n), ev u = u i := fun u ↦ by
    simpa [ev, EuclideanSpace.basisFun_apply] using EuclideanSpace.basisFun_inner (Fin n) ℝ u i
  rw [jacobianMatrix_apply, ← innerSL_apply_apply ℝ, ← hcomp.deriv]
  congr 1; ext t; exact hev _

/-- Symmetry of `jacobianMatrix F x` is equivalent to symmetry of `fderiv ℝ F x`. -/
theorem isSymm_jacobianMatrix_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix F x).IsSymm ↔ (fderiv ℝ F x).toLinearMap.IsSymmetric :=
  isSymm_jacobianMatrixOfBasis_iff (EuclideanSpace.basisFun (Fin n) ℝ) F x

/-- Coordinate Jacobian matrix of a vector field on `K.HilbertChain d` in the canonical cell
basis `K.hilbertBasis d`. -/
def simplicialJacobianMatrix {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (d : ℕ) (F : K.HilbertChain d → K.HilbertChain d) (x : K.HilbertChain d) :
    Matrix (K.RealizationCell d) (K.RealizationCell d) ℝ :=
  Matrix.of fun i j ↦ ⟪K.hilbertBasis d i, fderiv ℝ F x (K.hilbertBasis d j)⟫_ℝ

/-- Definitional unfolding of `simplicialJacobianMatrix`. -/
theorem simplicialJacobianMatrix_def {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ)
    (F : K.HilbertChain d → K.HilbertChain d) (x : K.HilbertChain d) :
    simplicialJacobianMatrix K d F x =
      Matrix.of fun i j ↦ ⟪K.hilbertBasis d i, fderiv ℝ F x (K.hilbertBasis d j)⟫_ℝ := by rfl

/-- Entry formula for `simplicialJacobianMatrix`. -/
@[simp, grind =] theorem simplicialJacobianMatrix_apply {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ)
    (F : K.HilbertChain d → K.HilbertChain d) (x : K.HilbertChain d)
    (i j : K.RealizationCell d) :
    simplicialJacobianMatrix K d F x i j =
      ⟪K.hilbertBasis d i, fderiv ℝ F x (K.hilbertBasis d j)⟫_ℝ := by rfl

/-- Symmetry of `simplicialJacobianMatrix K d F x` is equivalent to symmetry of
`fderiv ℝ F x`. -/
theorem isSymm_simplicialJacobianMatrix_iff {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (d : ℕ)
    (F : K.HilbertChain d → K.HilbertChain d) (x : K.HilbertChain d) :
    (simplicialJacobianMatrix K d F x).IsSymm ↔ (fderiv ℝ F x).toLinearMap.IsSymmetric := by
  let := Fintype.ofFinite (K.RealizationCell d)
  have horth : Orthonormal ℝ (K.hilbertBasis d) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [K.inner_hilbertBasis_left]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hsp : (Submodule.span ℝ (Set.range (K.hilbertBasis d)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; ext i
    have h := (Submodule.mem_orthogonal _ _).mp hu (K.hilbertBasis d i)
      (Submodule.subset_span ⟨i, rfl⟩)
    simpa [K.inner_hilbertBasis_left] using h
  let b : OrthonormalBasis (K.RealizationCell d) ℝ (K.HilbertChain d) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth hsp
  have hb : ∀ i, b i = K.hilbertBasis d i := fun i ↦ by simp [b]
  have hmat : simplicialJacobianMatrix K d F x = jacobianMatrixOfBasis b F x := by
    ext i j; simp [hb]
  rw [hmat, isSymm_jacobianMatrixOfBasis_iff]

end JacobianMatrices

/-! ### 2. Exact vector fields, Poincaré's lemma, and exactness of simplicial couplings -/

section PoincareAndExactness

/-- A vector field `F : E → E` on a real Hilbert space is exact (a gradient field) if there exists
a scalar potential `Φ : E → ℝ` with `∇ Φ = F` everywhere. -/
def IsExactVectorField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : E → E) : Prop :=
  ∃ Φ : E → ℝ, ∀ x : E, HasGradientAt Φ (F x) x

/-- Definitional unfolding of `IsExactVectorField`. -/
theorem isExactVectorField_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → E) :
    IsExactVectorField F ↔ ∃ Φ : E → ℝ, ∀ x : E, HasGradientAt Φ (F x) x := Iff.rfl

/-- Characterization of `IsExactVectorField`. -/
@[simp, grind =] theorem isExactVectorField_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → E} :
    IsExactVectorField F ↔ ∃ Φ : E → ℝ, ∀ x : E, HasGradientAt Φ (F x) x := Iff.rfl

/-- Chain rule for gradients composed with a continuous linear map:
`∇ (Ψ ∘ T)(x) = T^* (∇ Ψ (T x))`. -/
theorem hasGradientAt_comp_clm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ψ : F → ℝ} {v : F} {x : E} (T : E →L[ℝ] F) (hΨ : HasGradientAt Ψ v (T x)) :
    HasGradientAt (fun y ↦ Ψ (T y)) (ContinuousLinearMap.adjoint T v) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hΨ ⊢
  have hcomp := hΨ.comp x T.hasFDerivAt
  have heq : (InnerProductSpace.toDual ℝ F v).comp T =
      InnerProductSpace.toDual ℝ E (ContinuousLinearMap.adjoint T v) := by
    ext w
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rwa [heq] at hcomp

/-- Gradient of a sum of scalar potentials is the sum of their gradients. -/
theorem hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Φ₁ Φ₂ : E → ℝ} {v₁ v₂ x : E}
    (h₁ : HasGradientAt Φ₁ v₁ x) (h₂ : HasGradientAt Φ₂ v₂ x) :
    HasGradientAt (fun y ↦ Φ₁ y + Φ₂ y) (v₁ + v₂) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero] at h₁ h₂ ⊢
  have hsum := h₁.add h₂
  refine hsum.congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  simp only [inner_add_left]
  ring

/-- Poincaré's lemma for `C¹` vector fields on a real Hilbert space: `F` is exact iff its
Fréchet derivative `DF(x)` is symmetric at every point `x`. -/
theorem isExactVectorField_iff_isSymmetric_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → E} (hF : ContDiff ℝ 1 F) :
    IsExactVectorField F ↔ ∀ x : E, (fderiv ℝ F x).toLinearMap.IsSymmetric := by
  constructor
  · rintro ⟨Φ, hΦ⟩ x v w
    have hΦ' : ∀ y, HasFDerivAt Φ (innerSL ℝ (F y)) y :=
      fun y ↦ (hasGradientAt_iff_hasFDerivAt).mp (hΦ y)
    have hF' : HasFDerivAt (fun y ↦ innerSL ℝ (F y))
        ((innerSL ℝ).comp (fderiv ℝ F x)) x :=
      (innerSL ℝ).hasFDerivAt.comp x (hF.differentiable one_ne_zero x).hasFDerivAt
    have hsym := second_derivative_symmetric hΦ' hF' v w
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hsym
    simpa only [ContinuousLinearMap.coe_coe, real_inner_comm (fderiv ℝ F x w) v] using hsym
  · intro hsym
    let Φ : E → ℝ := fun x ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ⟪F (t • x), x⟫_ℝ
    refine ⟨Φ, fun x ↦ ?_⟩
    rw [hasGradientAt_iff_hasFDerivAt]
    let g : E → ℝ → ℝ := fun y t ↦ ⟪F (t • y), y⟫_ℝ
    have hg_cd : ContDiff ℝ 1 g.uncurry := by
      change ContDiff ℝ 1 (fun p : E × ℝ ↦ ⟪F (p.2 • p.1), p.1⟫_ℝ)
      exact (hF.comp (contDiff_snd.smul contDiff_fst)).inner ℝ contDiff_fst
    have hfd_int := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (f := g) (x₀ := x) (u := Set.univ) Filter.univ_mem
      (k := Set.Icc (0 : ℝ) 1) (s := Set.Ioc (0 : ℝ) 1)
      isCompact_Icc (by simp) Set.Ioc_subset_Icc_self hg_cd.contDiffOn
    have hL_eq : (∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun y ↦ g y t) x) =
        InnerProductSpace.toDual ℝ E (F x) := by
      have heq : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ g y t) x) =
          (fun t : ℝ ↦ innerSL ℝ (F (t • x)) +
            t • (innerSL ℝ x).comp (fderiv ℝ F (t • x))) := funext fun t ↦ by
        have hft : HasFDerivAt (fun y ↦ F (t • y))
            ((fderiv ℝ F (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
          (hF.differentiable one_ne_zero (t • x)).hasFDerivAt.comp x
            ((hasFDerivAt_id x).const_smul t)
        have hid : HasFDerivAt (fun y : E ↦ y) (ContinuousLinearMap.id ℝ E) x :=
          hasFDerivAt_id x
        have hgt : HasFDerivAt (fun y ↦ g y t)
            (innerSL ℝ (F (t • x)) + t • (innerSL ℝ x).comp (fderiv ℝ F (t • x))) x :=
          (hft.inner ℝ hid).congr_fderiv (by
            ext v; simp [fderivInnerCLM_apply, real_inner_comm, real_inner_smul_right])
        exact hgt.fderiv
      have hint_L : MeasureTheory.IntegrableOn (fun t : ℝ ↦ fderiv ℝ (fun y ↦ g y t) x)
          (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume := by
        have hcont : Continuous fun t : ℝ ↦ fderiv ℝ (fun y ↦ g y t) x := by
          rw [heq]
          have hcontF : Continuous F := hF.continuous
          have hcontDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
          have h1' : Continuous fun t : ℝ ↦ innerSL ℝ (F (t • x)) :=
            (innerSL ℝ).continuous.comp (hcontF.comp (continuous_id.smul continuous_const))
          have h2' : Continuous fun t : ℝ ↦ (innerSL ℝ x).comp (fderiv ℝ F (t • x)) :=
            (ContinuousLinearMap.compL ℝ E E ℝ (innerSL ℝ x)).continuous.comp
              (hcontDF.comp (continuous_id.smul continuous_const))
          exact h1'.add (continuous_id.smul h2')
        exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      ext v
      have happ := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_L
      change (ContinuousLinearMap.apply ℝ ℝ v)
          (∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun y ↦ g y t) x) =
        InnerProductSpace.toDual ℝ E (F x) v
      rw [← happ, InnerProductSpace.toDual_apply_apply]
      have hpoint : ∀ t : ℝ, fderiv ℝ (fun y ↦ g y t) x v =
          ⟪F (t • x), v⟫_ℝ + t * ⟪fderiv ℝ F (t • x) x, v⟫_ℝ := fun t ↦ by
        rw [congrFun heq t]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          smul_eq_mul]
        have hsymt := hsym (t • x) x v
        simp only [ContinuousLinearMap.coe_coe] at hsymt
        rw [← hsymt]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s * ⟪F (s • x), v⟫_ℝ)
            (⟪F (t • x), v⟫_ℝ + t * ⟪fderiv ℝ F (t • x) x, v⟫_ℝ) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • x) x t :=
          ((hasDerivAt_id' t).smul_const x).congr_deriv (one_smul ℝ x)
        have h2 : HasDerivAt (fun s : ℝ ↦ F (s • x)) (fderiv ℝ F (t • x) x) t :=
          (hF.differentiable one_ne_zero (t • x)).hasFDerivAt.comp_hasDerivAt t h1
        have h3 : HasDerivAt (fun s : ℝ ↦ ⟪F (s • x), v⟫_ℝ) ⟪fderiv ℝ F (t • x) x, v⟫_ℝ t :=
          (h2.inner ℝ (hasDerivAt_const t v)).congr_deriv (by simp)
        exact ((hasDerivAt_id' t).fun_mul h3).congr_deriv (by simp)
      have hint_deriv : IntervalIntegrable
          (fun t : ℝ ↦ ⟪F (t • x), v⟫_ℝ + t * ⟪fderiv ℝ F (t • x) x, v⟫_ℝ)
          MeasureTheory.volume 0 1 := by
        have hcontF : Continuous F := hF.continuous
        have hcontDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
        have hcont : Continuous
            (fun t : ℝ ↦ ⟪F (t • x), v⟫_ℝ + t * ⟪fderiv ℝ F (t • x) x, v⟫_ℝ) := by
          refine ((hcontF.comp (continuous_id.smul continuous_const)).inner continuous_const).add ?_
          refine continuous_id.mul ?_
          have hDFx : Continuous fun t : ℝ ↦ fderiv ℝ F (t • x) x :=
            (ContinuousLinearMap.apply ℝ E x).continuous.comp
              (hcontDF.comp (continuous_id.smul continuous_const))
          exact hDFx.inner continuous_const
        exact hcont.intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
      rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hftc
      have hcongr : (∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun y ↦ g y t) x v) =
          ∫ t in Set.Ioc (0 : ℝ) 1, (⟪F (t • x), v⟫_ℝ + t * ⟪fderiv ℝ F (t • x) x, v⟫_ℝ) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)
      change (∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun y ↦ g y t) x v) = ⟪F x, v⟫_ℝ
      rw [hcongr, hftc]; simp
    rwa [hL_eq] at hfd_int

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Exactness characterization of simplicial couplings (with zero smoothness assumptions):
`G_d = G_d^↓ + G_d^↑` is exact iff both canonical representatives `P_{d + 1} F_d^↑ P_{d + 1}` and
`Q_{d - 1} F_d^↓ Q_{d - 1}` are exact. -/
theorem isExactVectorField_simplicialCoupling_iff (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    IsExactVectorField (simplicialCoupling K d fDown fUp) ↔
      IsExactVectorField (upCanonicalRep K (d + 1) fUp) ∧
        IsExactVectorField (downCanonicalPrevRep K d fDown) := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    constructor
    · let Lup : K.HilbertChain d →L[ℝ] K.HilbertChain (d + 1) :=
        ContinuousLinearMap.adjoint (boundaryUp K d)
      have hcl : IsClosed (Lup.range : Set (K.HilbertChain (d + 1))) :=
        Submodule.isClosed_of_finiteDimensional _
      let Mup : K.HilbertChain (d + 1) →L[ℝ] K.HilbertChain d := Lup.moorePenrose hcl
      have hLM : Lup ∘L Mup = projDown K (d + 1) := by
        rw [ContinuousLinearMap.comp_moorePenrose_eq_starProjection_range,
          projDown_succ_eq_starProjection]
      have hM_adj_Bup : Mup.adjoint ∘L boundaryUp K d = projDown K (d + 1) := by
        have h1 : (Lup ∘L Mup).adjoint = (projDown K (d + 1)).adjoint := congrArg _ hLM
        rw [ContinuousLinearMap.adjoint_comp,
          (isSelfAdjoint_projDown K (d + 1)).adjoint_eq] at h1
        simpa only [Lup, ContinuousLinearMap.adjoint_adjoint] using h1
      have hBdown_M : boundaryDown K d ∘L Mup = 0 := by
        refine ContinuousLinearMap.ext fun y ↦ ?_
        have hmem : Mup y ∈ LinearMap.range (boundaryUp K d).toLinearMap := by
          have hmem' := Lup.moorePenrose_apply_mem_ker_orthogonal hcl y
          have hker_orth : Lup.kerᗮ = LinearMap.range (boundaryUp K d).toLinearMap := by
            change (LinearMap.ker Lup.toLinearMap)ᗮ = _
            rw [ContinuousLinearMap.orthogonal_ker,
              (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]
            simp only [Lup, ContinuousLinearMap.adjoint_adjoint]
          exact hker_orth ▸ hmem'
        obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hmem
        change boundaryDown K d (Mup y) = 0; rw [← hu]
        exact DFunLike.congr_fun (boundaryDown_comp_boundaryUp K d) u
      have hM_adj_Bdown : Mup.adjoint ∘L ContinuousLinearMap.adjoint (boundaryDown K d) = 0 := by
        rw [← ContinuousLinearMap.adjoint_comp, hBdown_M, map_zero]
      refine ⟨fun y ↦ Φ (Mup y), fun y ↦ ?_⟩
      have hgrad := hasGradientAt_comp_clm Mup (hΦ (Mup y))
      have heq : Mup.adjoint (simplicialCoupling K d fDown fUp (Mup y)) =
          upCanonicalRep K (d + 1) fUp y := by
        rw [simplicialCoupling_apply, map_add, downCoupling_apply, upCoupling_apply,
          upCanonicalRep_apply]
        have h0 : Mup.adjoint (ContinuousLinearMap.adjoint (boundaryDown K d)
            (fDown (boundaryDown K d (Mup y)))) = 0 := by
          simpa using DFunLike.congr_fun hM_adj_Bdown (fDown (boundaryDown K d (Mup y)))
        have h1 : Mup.adjoint (boundaryUp K d (fUp (Lup (Mup y)))) =
            projDown K (d + 1) (fUp (projDown K (d + 1) y)) := by
          have ha := DFunLike.congr_fun hLM y
          have hb := DFunLike.congr_fun hM_adj_Bup (fUp (projDown K (d + 1) y))
          simp only [ContinuousLinearMap.comp_apply] at ha hb
          rw [ha, hb]
        rw [h0, zero_add]; exact h1
      rwa [heq] at hgrad
    · let Ldn : K.HilbertChain d →L[ℝ] K.PrevHilbertChain d := boundaryDown K d
      have hcl : IsClosed (Ldn.range : Set (K.PrevHilbertChain d)) :=
        Submodule.isClosed_of_finiteDimensional _
      let Mdn : K.PrevHilbertChain d →L[ℝ] K.HilbertChain d := Ldn.moorePenrose hcl
      have hLM : Ldn ∘L Mdn = projUpPrev K d := by
        rw [ContinuousLinearMap.comp_moorePenrose_eq_starProjection_range,
          projUpPrev_eq_starProjection]
      have hM_adj_Bdn : Mdn.adjoint ∘L ContinuousLinearMap.adjoint (boundaryDown K d) =
          projUpPrev K d := by
        have h1 : (Ldn ∘L Mdn).adjoint = (projUpPrev K d).adjoint := congrArg _ hLM
        rw [ContinuousLinearMap.adjoint_comp,
          (isSelfAdjoint_projUpPrev K d).adjoint_eq] at h1
        exact h1
      have hBup_adj_M : ContinuousLinearMap.adjoint (boundaryUp K d) ∘L Mdn = 0 := by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        have hmem : Mdn z ∈
            LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap := by
          have hmem' := Ldn.moorePenrose_apply_mem_ker_orthogonal hcl z
          have hker_orth : Ldn.kerᗮ =
              LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap := by
            change (LinearMap.ker Ldn.toLinearMap)ᗮ = _
            rw [ContinuousLinearMap.orthogonal_ker,
              (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]
          exact hker_orth ▸ hmem'
        obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hmem
        change ContinuousLinearMap.adjoint (boundaryUp K d) (Mdn z) = 0; rw [← hu]
        exact DFunLike.congr_fun (adjoint_boundaryUp_comp_adjoint_boundaryDown K d) u
      have hM_adj_Bup : Mdn.adjoint ∘L boundaryUp K d = 0 := by
        have h1 : (ContinuousLinearMap.adjoint (boundaryUp K d) ∘L Mdn).adjoint = 0 := by
          rw [hBup_adj_M, map_zero]
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at h1
        exact h1
      refine ⟨fun z ↦ Φ (Mdn z), fun z ↦ ?_⟩
      have hgrad := hasGradientAt_comp_clm Mdn (hΦ (Mdn z))
      have heq : Mdn.adjoint (simplicialCoupling K d fDown fUp (Mdn z)) =
          downCanonicalPrevRep K d fDown z := by
        rw [simplicialCoupling_apply, map_add, downCoupling_apply, upCoupling_apply,
          downCanonicalPrevRep_apply]
        have h0 : Mdn.adjoint (boundaryUp K d
            (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) (Mdn z)))) = 0 := by
          simpa using DFunLike.congr_fun hM_adj_Bup
            (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) (Mdn z)))
        have h1 : Mdn.adjoint (ContinuousLinearMap.adjoint (boundaryDown K d)
            (fDown (Ldn (Mdn z)))) = projUpPrev K d (fDown (projUpPrev K d z)) := by
          have ha := DFunLike.congr_fun hLM z
          have hb := DFunLike.congr_fun hM_adj_Bdn (fDown (projUpPrev K d z))
          simp only [ContinuousLinearMap.comp_apply] at ha hb
          rw [ha, hb]
        rw [h0, add_zero]; exact h1
      rwa [heq] at hgrad
  · rintro ⟨⟨Ψup, hΨup⟩, ⟨Ψdn, hΨdn⟩⟩
    refine ⟨fun θ ↦ Ψdn (boundaryDown K d θ) +
      Ψup (ContinuousLinearMap.adjoint (boundaryUp K d) θ), fun θ ↦ ?_⟩
    have h1 : HasGradientAt (fun x ↦ Ψdn (boundaryDown K d x)) (downCoupling K d fDown θ) θ := by
      have hg := hasGradientAt_comp_clm (boundaryDown K d) (hΨdn (boundaryDown K d θ))
      have heq : ContinuousLinearMap.adjoint (boundaryDown K d)
          (downCanonicalPrevRep K d fDown (boundaryDown K d θ)) = downCoupling K d fDown θ := by
        have ha := DFunLike.congr_fun (projUpPrev_comp_boundaryDown K d) θ
        have hb := DFunLike.congr_fun (adjoint_boundaryDown_comp_projUpPrev K d)
          (fDown (boundaryDown K d θ))
        simp only [ContinuousLinearMap.comp_apply] at ha hb
        simp only [downCanonicalPrevRep_apply, downCoupling_apply, ha, hb]
      rwa [heq] at hg
    have h2 : HasGradientAt (fun x ↦ Ψup (ContinuousLinearMap.adjoint (boundaryUp K d) x))
        (upCoupling K d fUp θ) θ := by
      have hg := hasGradientAt_comp_clm (ContinuousLinearMap.adjoint (boundaryUp K d))
        (hΨup (ContinuousLinearMap.adjoint (boundaryUp K d) θ))
      have heq : (ContinuousLinearMap.adjoint (boundaryUp K d)).adjoint
          (upCanonicalRep K (d + 1) fUp (ContinuousLinearMap.adjoint (boundaryUp K d) θ)) =
          upCoupling K d fUp θ := by
        rw [ContinuousLinearMap.adjoint_adjoint]
        have ha := DFunLike.congr_fun (projDown_succ_comp_adjoint_boundaryUp K d) θ
        have hb := DFunLike.congr_fun (boundaryUp_comp_projDown_succ K d)
          (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) θ))
        simp only [ContinuousLinearMap.comp_apply] at ha hb
        simp only [upCanonicalRep_apply, upCoupling_apply, ha, hb]
      rwa [heq] at hg
    have hsum := hasGradientAt_add h1 h2
    rwa [← simplicialCoupling_apply] at hsum

/-- Algebraic Jacobian-symmetry characterization for upper coupling: for differentiable `fUp`,
`DG_d^↑` is everywhere symmetric iff `D(P_{d + 1} F_d^↑ P_{d + 1})` is everywhere symmetric. -/
theorem isSymmetric_fderiv_upCoupling_iff (d : ℕ)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} (hfUp : Differentiable ℝ fUp) :
    (∀ θ, (fderiv ℝ (upCoupling K d fUp) θ).toLinearMap.IsSymmetric) ↔
      (∀ y, (fderiv ℝ (upCanonicalRep K (d + 1) fUp) y).toLinearMap.IsSymmetric) := by
  let B := boundaryUp K d
  let P := projDown K (d + 1)
  have hfd_up : ∀ θ, fderiv ℝ (upCoupling K d fUp) θ =
      B ∘L fderiv ℝ fUp (B.adjoint θ) ∘L B.adjoint := fun θ ↦ by
    rw [upCoupling_def]
    exact (B.hasFDerivAt.comp θ
      ((hfUp (B.adjoint θ)).hasFDerivAt.comp θ B.adjoint.hasFDerivAt)).fderiv
  have hfd_rep : ∀ y, fderiv ℝ (upCanonicalRep K (d + 1) fUp) y =
      P ∘L fderiv ℝ fUp (P y) ∘L P := fun y ↦ by
    rw [upCanonicalRep_def]
    exact (P.hasFDerivAt.comp y ((hfUp (P y)).hasFDerivAt.comp y P.hasFDerivAt)).fderiv
  have hPsym : ∀ a b, ⟪P a, b⟫_ℝ = ⟪a, P b⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_projDown K (d + 1))
  constructor
  · intro hsym y u v
    obtain ⟨θ, hθ⟩ := LinearMap.mem_range.mp (projDown_succ_mem_range K d y)
    obtain ⟨α, hα⟩ := LinearMap.mem_range.mp (projDown_succ_mem_range K d u)
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp (projDown_succ_mem_range K d v)
    change B.adjoint θ = P y at hθ; change B.adjoint α = P u at hα; change B.adjoint β = P v at hβ
    have hθ' := hsym θ α β
    rw [hfd_up θ] at hθ'
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at hθ'
    have hlhs : ⟪B (fderiv ℝ fUp (B.adjoint θ) (B.adjoint α)), β⟫_ℝ =
        ⟪fderiv ℝ fUp (P y) (P u), P v⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right B, hθ, hα, hβ]
    have hrhs : ⟪α, B (fderiv ℝ fUp (B.adjoint θ) (B.adjoint β))⟫_ℝ =
        ⟪P u, fderiv ℝ fUp (P y) (P v)⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left B, hθ, hα, hβ]
    rw [hlhs, hrhs] at hθ'
    rw [hfd_rep y]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [hPsym (fderiv ℝ fUp (P y) (P u)) v, ← hPsym u (fderiv ℝ fUp (P y) (P v))]
    exact hθ'
  · intro hsym θ α β
    have hPB : P (B.adjoint θ) = B.adjoint θ :=
      DFunLike.congr_fun (projDown_succ_comp_adjoint_boundaryUp K d) θ
    have hPα : P (B.adjoint α) = B.adjoint α :=
      DFunLike.congr_fun (projDown_succ_comp_adjoint_boundaryUp K d) α
    have hPβ : P (B.adjoint β) = B.adjoint β :=
      DFunLike.congr_fun (projDown_succ_comp_adjoint_boundaryUp K d) β
    have hy := hsym (B.adjoint θ) (B.adjoint α) (B.adjoint β)
    rw [hfd_rep (B.adjoint θ)] at hy
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hPB, hPα, hPβ] at hy
    rw [hPsym _ (B.adjoint β), ← hPsym (B.adjoint α) _, hPα, hPβ] at hy
    rw [hfd_up θ]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right B, ← ContinuousLinearMap.adjoint_inner_left B]
    exact hy

/-- Algebraic Jacobian-symmetry characterization for lower coupling: for differentiable `fDown`,
`DG_d^↓` is everywhere symmetric iff `D(Q_{d - 1} F_d^↓ Q_{d - 1})` is everywhere symmetric. -/
theorem isSymmetric_fderiv_downCoupling_iff (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d} (hfDown : Differentiable ℝ fDown) :
    (∀ θ, (fderiv ℝ (downCoupling K d fDown) θ).toLinearMap.IsSymmetric) ↔
      (∀ z, (fderiv ℝ (downCanonicalPrevRep K d fDown) z).toLinearMap.IsSymmetric) := by
  let B := boundaryDown K d
  let Q := projUpPrev K d
  have hfd_dn : ∀ θ, fderiv ℝ (downCoupling K d fDown) θ =
      B.adjoint ∘L fderiv ℝ fDown (B θ) ∘L B := fun θ ↦ by
    rw [downCoupling_def]
    exact (B.adjoint.hasFDerivAt.comp θ ((hfDown (B θ)).hasFDerivAt.comp θ B.hasFDerivAt)).fderiv
  have hfd_rep : ∀ z, fderiv ℝ (downCanonicalPrevRep K d fDown) z =
      Q ∘L fderiv ℝ fDown (Q z) ∘L Q := fun z ↦ by
    rw [downCanonicalPrevRep_def]
    exact (Q.hasFDerivAt.comp z ((hfDown (Q z)).hasFDerivAt.comp z Q.hasFDerivAt)).fderiv
  have hQsym : ∀ a b, ⟪Q a, b⟫_ℝ = ⟪a, Q b⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_projUpPrev K d)
  constructor
  · intro hsym z u v
    obtain ⟨θ, hθ⟩ := LinearMap.mem_range.mp (projUpPrev_mem_range K d z)
    obtain ⟨α, hα⟩ := LinearMap.mem_range.mp (projUpPrev_mem_range K d u)
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp (projUpPrev_mem_range K d v)
    change B θ = Q z at hθ; change B α = Q u at hα; change B β = Q v at hβ
    have hθ' := hsym θ α β
    rw [hfd_dn θ] at hθ'
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at hθ'
    have hlhs : ⟪B.adjoint (fderiv ℝ fDown (B θ) (B α)), β⟫_ℝ =
        ⟪fderiv ℝ fDown (Q z) (Q u), Q v⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left B, hθ, hα, hβ]
    have hrhs : ⟪α, B.adjoint (fderiv ℝ fDown (B θ) (B β))⟫_ℝ =
        ⟪Q u, fderiv ℝ fDown (Q z) (Q v)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right B, hθ, hα, hβ]
    rw [hlhs, hrhs] at hθ'
    rw [hfd_rep z]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [hQsym (fderiv ℝ fDown (Q z) (Q u)) v, ← hQsym u (fderiv ℝ fDown (Q z) (Q v))]
    exact hθ'
  · intro hsym θ α β
    have hQB : Q (B θ) = B θ := DFunLike.congr_fun (projUpPrev_comp_boundaryDown K d) θ
    have hQα : Q (B α) = B α := DFunLike.congr_fun (projUpPrev_comp_boundaryDown K d) α
    have hQβ : Q (B β) = B β := DFunLike.congr_fun (projUpPrev_comp_boundaryDown K d) β
    have hz := hsym (B θ) (B α) (B β)
    rw [hfd_rep (B θ)] at hz
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hQB, hQα, hQβ] at hz
    rw [hQsym _ (B β), ← hQsym (B α) _, hQα, hQβ] at hz
    rw [hfd_dn θ]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left B, ContinuousLinearMap.adjoint_inner_right B]
    exact hz

/-- Jacobian-symmetry characterization of exactness for `C¹` simplicial couplings: the Fréchet
derivative of `G_d` is everywhere symmetric iff the Fréchet derivatives of both canonical
representatives `P_{d + 1} F_d^↑ P_{d + 1}` and `Q_{d - 1} F_d^↓ Q_{d - 1}` are everywhere
symmetric. -/
theorem isSymmetric_fderiv_simplicialCoupling_iff (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hfDown : ContDiff ℝ 1 fDown) (hfUp : ContDiff ℝ 1 fUp) :
    (∀ θ, (fderiv ℝ (simplicialCoupling K d fDown fUp) θ).toLinearMap.IsSymmetric) ↔
      (∀ y, (fderiv ℝ (upCanonicalRep K (d + 1) fUp) y).toLinearMap.IsSymmetric) ∧
        (∀ z, (fderiv ℝ (downCanonicalPrevRep K d fDown) z).toLinearMap.IsSymmetric) := by
  have hcdG : ContDiff ℝ 1 (simplicialCoupling K d fDown fUp) := by
    rw [simplicialCoupling_def]
    exact (contDiff_downCoupling K d hfDown).add (contDiff_upCoupling K d hfUp)
  have hcdUp : ContDiff ℝ 1 (upCanonicalRep K (d + 1) fUp) :=
    contDiff_upCanonicalRep K (d + 1) hfUp
  have hcdDn : ContDiff ℝ 1 (downCanonicalPrevRep K d fDown) :=
    contDiff_downCanonicalPrevRep K d hfDown
  rw [← isExactVectorField_iff_isSymmetric_fderiv hcdG,
    ← isExactVectorField_iff_isSymmetric_fderiv hcdUp,
    ← isExactVectorField_iff_isSymmetric_fderiv hcdDn]
  exact isExactVectorField_simplicialCoupling_iff K d fDown fUp

/-- Matrix-symmetry characterization of exactness for `C¹` simplicial couplings in the cell
basis `K.hilbertBasis d`. -/
theorem isExactVectorField_simplicialCoupling_iff_isSymm_jacobian (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hfDown : ContDiff ℝ 1 fDown) (hfUp : ContDiff ℝ 1 fUp) :
    IsExactVectorField (simplicialCoupling K d fDown fUp) ↔
      ∀ θ, (simplicialJacobianMatrix K d (simplicialCoupling K d fDown fUp) θ).IsSymm := by
  have hcdG : ContDiff ℝ 1 (simplicialCoupling K d fDown fUp) := by
    rw [simplicialCoupling_def]
    exact (contDiff_downCoupling K d hfDown).add (contDiff_upCoupling K d hfUp)
  rw [isExactVectorField_iff_isSymmetric_fderiv hcdG]
  exact forall_congr' fun θ ↦ (isSymm_simplicialJacobianMatrix_iff K d _ θ).symm

end PoincareAndExactness

end Papers.arxiv_2204_08350

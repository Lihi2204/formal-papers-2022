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

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge

/-!
# Simplicial Dynamical Systems: General Model and Triple Decomposition

Formalization of the simplicial dynamical system model, incidence signs, boundary operators,
componentwise coupling functions, and orthogonal triple decomposition of real simplicial chain
spaces, built on `PaperLib.AlgebraicTopology.SimplicialComplex.Hodge`.

## Main declarations

- **Componentwise and odd maps**: `IsComponentwiseMap`, `IsComponentwiseOddMap`,
  `IsUniformOddComponentwiseMap`, `IsCoordComponentwise`, `IsCoordComponentwiseOdd`.
- **Orthogonal triple decomposition**: `range_adjoint_sup_ker_eq_top`,
  `starProjection_range_adjoint_comp_adjoint`, `comp_starProjection_range_adjoint`,
  `comp_adjoint_eq_iff_starProjection`, `ker_eq_range_sup_inf_ker`,
  `ker_adjoint_eq_range_adjoint_sup_inf_ker`, `triple_decomp_sup_eq_top`,
  `existsUnique_triple_decomp`, `starProjection_triple_sum_eq_one`.
- **Simplicial adjacency, boundary operators, and incidence signs**: `UpperAdjacent`,
  `LowerAdjacent`, `finrank_hilbertChain`, `incSign`, `incSignPrev`, `boundaryUp`,
  `boundaryDown`, `inner_hilbertBasis_boundaryUp_hilbertBasis`,
  `inner_single_boundaryDown_hilbertBasis`, `boundaryUp_hilbertBasis_eq_sum_incSign`,
  `boundaryUp_hilbertBasis_eq_finsum_incSign`.
- **Simplicial coupling maps and ODE flow**: `upCoupling`, `downCoupling`,
  `simplicialCoupling`, `simplicialFlow`, `IsSimplicialODESolution`.
- **Simplicial triple decomposition and projections**: `harmonicSpace`, `projDown`, `projUp`,
  `projHarmonic`, `projUpPrev`, `one_sub_projDown_eq_starProjection_ker`,
  `one_sub_projDown_eq_add`, `one_sub_projUp_eq_starProjection_ker_adjoint`,
  `one_sub_projUp_eq_add`, `upCoupling_eq_projDown`, `downCoupling_eq_projUpPrev`.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace

universe u

/-! ### 1. Componentwise and odd maps -/

section ComponentwiseMaps
variable {ι : Type*}

/-- A map `f : ℓ²(ι; ℝ) → ℓ²(ι; ℝ)` is componentwise if `(f x) i` depends only on `x i`. -/
def IsComponentwiseMap (f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2) : Prop :=
  ∀ x y i, x i = y i → f x i = f y i

/-- Definitional unfolding of `IsComponentwiseMap`. -/
theorem isComponentwiseMap_def (f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2) :
    IsComponentwiseMap f ↔ ∀ x y i, x i = y i → f x i = f y i := Iff.rfl

/-- Characterization of `IsComponentwiseMap`. -/
@[simp, grind =] theorem isComponentwiseMap_iff
    {f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2} :
    IsComponentwiseMap f ↔ ∀ x y i, x i = y i → f x i = f y i := Iff.rfl

/-- On finite index sets, componentwise maps on `ℓ²` arise from coordinatewise scalar maps. -/
theorem isComponentwiseMap_iff_exists_coord [Finite ι]
    (f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2) :
    IsComponentwiseMap f ↔ ∃ φ : ι → ℝ → ℝ, ∀ x i, f x i = φ i (x i) := by
  classical
  refine ⟨fun hf ↦ ⟨fun i r ↦ f ⟨fun j ↦ if j = i then r else 0, Memℓp.all _⟩ i, fun x i ↦
    hf x ⟨fun j ↦ if j = i then x i else 0, Memℓp.all _⟩ i (by simp)⟩, ?_⟩
  rintro ⟨φ, hφ⟩ x y i hxy; rw [hφ x i, hφ y i, hxy]

/-- A map `f : ℓ²(ι; ℝ) → ℓ²(ι; ℝ)` is componentwise odd if it is componentwise and odd. -/
def IsComponentwiseOddMap (f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2) : Prop :=
  IsComponentwiseMap f ∧ ∀ x i, f (-x) i = -f x i

/-- Definitional unfolding of `IsComponentwiseOddMap`. -/
theorem isComponentwiseOddMap_def (f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2) :
    IsComponentwiseOddMap f ↔ IsComponentwiseMap f ∧ ∀ x i, f (-x) i = -f x i := Iff.rfl

/-- Characterization of `IsComponentwiseOddMap`. -/
@[simp, grind =] theorem isComponentwiseOddMap_iff
    {f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2} :
    IsComponentwiseOddMap f ↔ IsComponentwiseMap f ∧ ∀ x i, f (-x) i = -f x i := Iff.rfl

/-- Every componentwise odd map is componentwise. -/
theorem IsComponentwiseOddMap.isComponentwiseMap
    {f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2} (hf : IsComponentwiseOddMap f) :
    IsComponentwiseMap f := hf.1

/-- On finite index sets, componentwise odd maps arise from odd coordinatewise scalar maps. -/
theorem isComponentwiseOddMap_iff_exists_coord [Finite ι]
    (f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2) :
    IsComponentwiseOddMap f ↔
      ∃ φ : ι → ℝ → ℝ, (∀ i, Function.Odd (φ i)) ∧ ∀ x i, f x i = φ i (x i) := by
  classical
  refine ⟨fun ⟨hf, hodd⟩ ↦ ?_, fun ⟨φ, hodd, hφ⟩ ↦ ⟨(isComponentwiseMap_iff_exists_coord f).mpr
    ⟨φ, hφ⟩, fun x i ↦ by rw [hφ (-x) i, hφ x i, lp.coeFn_neg, Pi.neg_apply, hodd i (x i)]⟩⟩
  obtain ⟨φ, hφ⟩ := (isComponentwiseMap_iff_exists_coord f).mp hf
  refine ⟨φ, fun i r ↦ ?_, hφ⟩
  let v : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun j ↦ if j = i then r else 0, Memℓp.all _⟩
  have hvi : v i = r := by simp [v]
  rw [← show (-v) i = -r by rw [lp.coeFn_neg, Pi.neg_apply, hvi], ← hφ (-v) i, hodd v i,
    hφ v i, hvi]

/-- A map `f : ℓ²(ι; ℝ) → ℓ²(ι; ℝ)` is uniformly odd componentwise if one odd scalar `φ` acts
on all coordinates. -/
def IsUniformOddComponentwiseMap (f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2) : Prop :=
  ∃ φ : ℝ → ℝ, Function.Odd φ ∧ ∀ x i, f x i = φ (x i)

/-- Definitional unfolding of `IsUniformOddComponentwiseMap`. -/
theorem isUniformOddComponentwiseMap_def (f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2) :
    IsUniformOddComponentwiseMap f ↔
      ∃ φ : ℝ → ℝ, Function.Odd φ ∧ ∀ x i, f x i = φ (x i) := Iff.rfl

/-- Characterization of `IsUniformOddComponentwiseMap`. -/
@[simp, grind =] theorem isUniformOddComponentwiseMap_iff
    {f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2} :
    IsUniformOddComponentwiseMap f ↔
      ∃ φ : ℝ → ℝ, Function.Odd φ ∧ ∀ x i, f x i = φ (x i) := Iff.rfl

/-- Every uniformly odd componentwise map is componentwise odd. -/
theorem IsUniformOddComponentwiseMap.isComponentwiseOddMap
    {f : lp (fun _ : ι ↦ ℝ) 2 → lp (fun _ : ι ↦ ℝ) 2} (hf : IsUniformOddComponentwiseMap f) :
    IsComponentwiseOddMap f := by
  obtain ⟨φ, hodd, hφ⟩ := hf
  exact ⟨fun x y i hxy ↦ by rw [hφ x i, hφ y i, hxy],
    fun x i ↦ by rw [hφ (-x) i, hφ x i, lp.coeFn_neg, Pi.neg_apply, hodd (x i)]⟩

/-- A map `f : (ι → ℝ) → (ι → ℝ)` is coordinatewise componentwise if `(f x) i` depends only on
`x i`. -/
def IsCoordComponentwise (f : (ι → ℝ) → (ι → ℝ)) : Prop := ∀ x y i, x i = y i → f x i = f y i

/-- Definitional unfolding of `IsCoordComponentwise`. -/
theorem isCoordComponentwise_def (f : (ι → ℝ) → (ι → ℝ)) :
    IsCoordComponentwise f ↔ ∀ x y i, x i = y i → f x i = f y i := Iff.rfl

/-- Characterization of `IsCoordComponentwise`. -/
@[simp, grind =] theorem isCoordComponentwise_iff {f : (ι → ℝ) → (ι → ℝ)} :
    IsCoordComponentwise f ↔ ∀ x y i, x i = y i → f x i = f y i := Iff.rfl

/-- Coordinatewise componentwise maps arise from families of scalar functions. -/
theorem isCoordComponentwise_iff_exists_coord (f : (ι → ℝ) → (ι → ℝ)) :
    IsCoordComponentwise f ↔ ∃ φ : ι → ℝ → ℝ, ∀ x i, f x i = φ i (x i) := by
  classical
  refine ⟨fun hf ↦ ⟨fun i r ↦ f (Function.update 0 i r) i, fun x i ↦
    hf x (Function.update 0 i (x i)) i (by simp)⟩, ?_⟩
  rintro ⟨φ, hφ⟩ x y i hxy; rw [hφ x i, hφ y i, hxy]

/-- A map `f : (ι → ℝ) → (ι → ℝ)` is coordinatewise componentwise odd if componentwise and odd. -/
def IsCoordComponentwiseOdd (f : (ι → ℝ) → (ι → ℝ)) : Prop :=
  IsCoordComponentwise f ∧ ∀ x i, f (-x) i = -f x i

/-- Definitional unfolding of `IsCoordComponentwiseOdd`. -/
theorem isCoordComponentwiseOdd_def (f : (ι → ℝ) → (ι → ℝ)) :
    IsCoordComponentwiseOdd f ↔ IsCoordComponentwise f ∧ ∀ x i, f (-x) i = -f x i := Iff.rfl

/-- Characterization of `IsCoordComponentwiseOdd`. -/
@[simp, grind =] theorem isCoordComponentwiseOdd_iff {f : (ι → ℝ) → (ι → ℝ)} :
    IsCoordComponentwiseOdd f ↔ IsCoordComponentwise f ∧ ∀ x i, f (-x) i = -f x i := Iff.rfl

/-- Coordinatewise componentwise odd maps arise from families of odd scalar functions. -/
theorem isCoordComponentwiseOdd_iff_exists_coord (f : (ι → ℝ) → (ι → ℝ)) :
    IsCoordComponentwiseOdd f ↔
      ∃ φ : ι → ℝ → ℝ, (∀ i, Function.Odd (φ i)) ∧ ∀ x i, f x i = φ i (x i) := by
  classical
  refine ⟨fun ⟨hf, hodd⟩ ↦ ?_, fun ⟨φ, hodd, hφ⟩ ↦ ⟨(isCoordComponentwise_iff_exists_coord f).mpr
    ⟨φ, hφ⟩, fun x i ↦ by rw [hφ (-x) i, hφ x i, Pi.neg_apply, hodd i (x i)]⟩⟩
  obtain ⟨φ, hφ⟩ := (isCoordComponentwise_iff_exists_coord f).mp hf
  refine ⟨φ, fun i r ↦ ?_, hφ⟩
  let v : ι → ℝ := Function.update 0 i r; have hvi : v i = r := by simp [v]
  rw [← show (-v) i = -r by rw [Pi.neg_apply, hvi], ← hφ (-v) i, hodd v i, hφ v i, hvi]

end ComponentwiseMaps

/-! ### 2. General finite-dimensional orthogonal triple decomposition -/

section GeneralTripleDecomposition

private theorem range_le_ker_of_comp_eq_zero {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B₁ : E →L[ℝ] D} {B₂ : F →L[ℝ] E}
    (hcomp : B₁ ∘L B₂ = 0) : LinearMap.range B₂.toLinearMap ≤ LinearMap.ker B₁.toLinearMap := by
  rintro _ ⟨u, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply, hcomp, zero_apply]

section LeftOrthogonal
variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem orthogonal_ker_eq_range_adjoint (B₁ : E →L[ℝ] D) :
    (LinearMap.ker B₁.toLinearMap)ᗮ =
      LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap := by
  rw [ContinuousLinearMap.orthogonal_ker,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]

private theorem orthogonal_range_adjoint_eq_ker (B₁ : E →L[ℝ] D) :
    (LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap)ᗮ =
      LinearMap.ker B₁.toLinearMap := by
  rw [← orthogonal_ker_eq_range_adjoint, Submodule.orthogonal_orthogonal]

private theorem isOrtho_range_adjoint_ker (B₁ : E →L[ℝ] D) :
    LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap ⟂
      LinearMap.ker B₁.toLinearMap := by
  rw [Submodule.isOrtho_iff_le, orthogonal_ker_eq_range_adjoint]

/-- Orthogonal decomposition `range B₁† ⊔ ker B₁ = ⊤`. -/
theorem range_adjoint_sup_ker_eq_top (B₁ : E →L[ℝ] D) :
    LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap ⊔
      LinearMap.ker B₁.toLinearMap = ⊤ := by
  rw [← orthogonal_ker_eq_range_adjoint, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Composing `(range T†).starProjection` on the left with `T†` leaves `T†` unchanged. -/
theorem starProjection_range_adjoint_comp_adjoint (T : E →L[ℝ] D) :
    (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection ∘L
      ContinuousLinearMap.adjoint T = ContinuousLinearMap.adjoint T :=
  ContinuousLinearMap.ext fun x ↦
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)

/-- Composing `T` on the right with `(range T†).starProjection` leaves `T` unchanged. -/
theorem comp_starProjection_range_adjoint (T : E →L[ℝ] D) :
    T ∘L (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection = T := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hker : x -
      (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection x ∈
      LinearMap.ker T.toLinearMap := by
    rw [← orthogonal_range_adjoint_eq_ker]; exact Submodule.sub_starProjection_mem_orthogonal x
  rw [ContinuousLinearMap.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub]
  exact LinearMap.mem_ker.mp hker

/-- For `T : E →L[ℝ] D` (`FiniteDimensional ℝ E`) and `P := (range T†).starProjection`,
`T ∘ A ∘ T† = T ∘ B ∘ T†` iff `P ∘ A ∘ P = P ∘ B ∘ P`. -/
theorem comp_adjoint_eq_iff_starProjection (T : E →L[ℝ] D) (A B : E → E) :
    (fun x ↦ T (A (ContinuousLinearMap.adjoint T x))) =
      (fun x ↦ T (B (ContinuousLinearMap.adjoint T x))) ↔
      (fun y ↦ (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection
        (A ((LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection y))) =
      (fun y ↦ (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection
        (B ((LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection y))) := by
  let P := (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection
  have hTP : ∀ z, T (P z) = T z := fun z ↦
    DFunLike.congr_fun (comp_starProjection_range_adjoint T) z
  have hPT : ∀ x, P (ContinuousLinearMap.adjoint T x) = ContinuousLinearMap.adjoint T x :=
    fun x ↦ DFunLike.congr_fun (starProjection_range_adjoint_comp_adjoint T) x
  refine ⟨fun h ↦ funext fun y ↦ ?_, fun h ↦ funext fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.mp
      (Submodule.starProjection_apply_mem
        (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap) y)
    have hker : P (A (P y)) - P (B (P y)) ∈ LinearMap.ker T.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hTP, hTP, ← hx]
      exact sub_eq_zero.mpr (congrFun h x)
    have hrng : P (A (P y)) - P (B (P y)) ∈
        LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap :=
      Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
        (Submodule.starProjection_apply_mem _ _)
    exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp
      ((isOrtho_range_adjoint_ker T).disjoint.le_bot ⟨hrng, hker⟩))
  · calc T (A (ContinuousLinearMap.adjoint T x))
        = T (P (A (P (ContinuousLinearMap.adjoint T x)))) := by rw [hPT, hTP]
      _ = T (P (B (P (ContinuousLinearMap.adjoint T x)))) := by
          rw [congrFun h (ContinuousLinearMap.adjoint T x)]
      _ = T (B (ContinuousLinearMap.adjoint T x)) := by rw [hPT, hTP]

end LeftOrthogonal

section RightOrthogonal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem isOrtho_range_ker_adjoint (B₂ : F →L[ℝ] E) :
    LinearMap.range B₂.toLinearMap ⟂
      LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← ContinuousLinearMap.orthogonal_range]
  exact Submodule.le_orthogonal_orthogonal _

private theorem range_sup_ker_adjoint_eq_top (B₂ : F →L[ℝ] E) :
    LinearMap.range B₂.toLinearMap ⊔
      LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap = ⊤ := by
  rw [← ContinuousLinearMap.orthogonal_range]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

end RightOrthogonal

section TripleDecomposition

/-- Orthogonality `range B₁† ⟂ range B₂` when `B₁ ∘L B₂ = 0`. -/
theorem isOrtho_range_adjoint_range {D E F : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B₁ : E →L[ℝ] D} {B₂ : F →L[ℝ] E} (hcomp : B₁ ∘L B₂ = 0) :
    LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap ⟂
      LinearMap.range B₂.toLinearMap :=
  (isOrtho_range_adjoint_ker B₁).mono_right (range_le_ker_of_comp_eq_zero hcomp)

/-- Orthogonality `range B₁† ⟂ (ker B₁ ⊓ ker B₂†)`. -/
theorem isOrtho_range_adjoint_inf_ker {D E F : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (B₁ : E →L[ℝ] D) (B₂ : F →L[ℝ] E) :
    LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap ⟂
      (LinearMap.ker B₁.toLinearMap ⊓ LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap) :=
  (isOrtho_range_adjoint_ker B₁).mono_right inf_le_left

/-- Orthogonality `range B₂ ⟂ (ker B₁ ⊓ ker B₂†)`. -/
theorem isOrtho_range_inf_ker {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (B₁ : E →L[ℝ] D) (B₂ : F →L[ℝ] E) :
    LinearMap.range B₂.toLinearMap ⟂
      (LinearMap.ker B₁.toLinearMap ⊓ LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap) :=
  (isOrtho_range_ker_adjoint B₂).mono_right inf_le_right

/-- Sub-splitting `ker B₁ = range B₂ ⊔ (ker B₁ ⊓ ker B₂†)` for `B₁ ∘L B₂ = 0`. -/
theorem ker_eq_range_sup_inf_ker {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {B₁ : E →L[ℝ] D} {B₂ : F →L[ℝ] E} (hcomp : B₁ ∘L B₂ = 0) :
    LinearMap.ker B₁.toLinearMap = LinearMap.range B₂.toLinearMap ⊔
      (LinearMap.ker B₁.toLinearMap ⊓
        LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap) := by
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (range_le_ker_of_comp_eq_zero hcomp)
  rw [ContinuousLinearMap.orthogonal_range, inf_comm] at h; exact h.symm

variable {D E F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Sub-splitting `ker B₂† = range B₁† ⊔ (ker B₁ ⊓ ker B₂†)` for `B₁ ∘L B₂ = 0`. -/
theorem ker_adjoint_eq_range_adjoint_sup_inf_ker {B₁ : E →L[ℝ] D} {B₂ : F →L[ℝ] E}
    (hcomp : B₁ ∘L B₂ = 0) :
    LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap =
      LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap ⊔
        (LinearMap.ker B₁.toLinearMap ⊓
          LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap) := by
  have hle : LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap ≤
      LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap :=
    range_le_ker_of_comp_eq_zero (by rw [← ContinuousLinearMap.adjoint_comp, hcomp, map_zero])
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  rw [orthogonal_range_adjoint_eq_ker] at h; exact h.symm

/-- Three-way orthogonal span `range B₁† ⊔ range B₂ ⊔ (ker B₁ ⊓ ker B₂†) = ⊤`. -/
theorem triple_decomp_sup_eq_top {B₁ : E →L[ℝ] D} {B₂ : F →L[ℝ] E} (hcomp : B₁ ∘L B₂ = 0) :
    LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap ⊔ LinearMap.range B₂.toLinearMap ⊔
      (LinearMap.ker B₁.toLinearMap ⊓
        LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap) = ⊤ := by
  rw [sup_assoc, ← ker_eq_range_sup_inf_ker hcomp, range_adjoint_sup_ker_eq_top]

/-- Unique three-way orthogonal decomposition `x = u + v + w`. -/
theorem existsUnique_triple_decomp {B₁ : E →L[ℝ] D} {B₂ : F →L[ℝ] E} (hcomp : B₁ ∘L B₂ = 0)
    (x : E) :
    ∃! uvw :
      ↥(LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap) ×
        ↥(LinearMap.range B₂.toLinearMap) ×
        ↥(LinearMap.ker B₁.toLinearMap ⊓
          LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap),
      x = (uvw.1 : E) + (uvw.2.1 : E) + (uvw.2.2 : E) := by
  let U := LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap
  let V := LinearMap.range B₂.toLinearMap
  let W := LinearMap.ker B₁.toLinearMap ⊓
    LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap
  have hUV_W : (U ⊔ V) ⟂ W := Submodule.isOrtho_sup_left.mpr
    ⟨isOrtho_range_adjoint_inf_ker B₁ B₂, isOrtho_range_inf_ker B₁ B₂⟩
  have hUV : U ⟂ V := isOrtho_range_adjoint_range hcomp
  obtain ⟨uv, huv, w, hw, hx_eq⟩ := Submodule.mem_sup.mp
    ((triple_decomp_sup_eq_top hcomp) ▸ Submodule.mem_top (x := x))
  obtain ⟨u, hu, v, hv, huv_eq⟩ := Submodule.mem_sup.mp huv
  refine ⟨(⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩), by dsimp only; rw [huv_eq, hx_eq], ?_⟩
  rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩, ⟨w', hw'⟩⟩ hsum'
  dsimp only at hsum'
  have hsub_W : (u + v) - (u' + v') = w' - w := by
    calc (u + v) - (u' + v') = (u + v + w) - (u' + v' + w) := by abel
      _ = w' - w := by rw [huv_eq, hx_eq, hsum']; abel
  have hzero_W : (u + v) - (u' + v') = 0 := (Submodule.mem_bot ℝ).mp (hUV_W.disjoint.le_bot
    ⟨Submodule.sub_mem _ (Submodule.add_mem_sup hu hv) (Submodule.add_mem_sup hu' hv'),
      hsub_W ▸ Submodule.sub_mem _ hw' hw⟩)
  have hsub_UV : u - u' = v' - v := by
    calc u - u' = (u + v) - (u' + v) := by abel
      _ = v' - v := by rw [sub_eq_zero.mp hzero_W]; abel
  have hzero_UV : u - u' = 0 := (Submodule.mem_bot ℝ).mp (hUV.disjoint.le_bot
    ⟨Submodule.sub_mem _ hu hu', hsub_UV ▸ Submodule.sub_mem _ hv' hv⟩)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero_UV).symm)
    (Prod.ext (Subtype.ext (sub_eq_zero.mp (hsub_UV.symm.trans hzero_UV)))
      (Subtype.ext (sub_eq_zero.mp (hsub_W.symm.trans hzero_W))))

/-- Orthogonal projections onto `range B₁†`, `range B₂`, and `ker B₁ ⊓ ker B₂†` sum to `1`. -/
theorem starProjection_triple_sum_eq_one {B₁ : E →L[ℝ] D} {B₂ : F →L[ℝ] E}
    (hcomp : B₁ ∘L B₂ = 0) :
    (LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap).starProjection +
      (LinearMap.range B₂.toLinearMap).starProjection +
      (LinearMap.ker B₁.toLinearMap ⊓
        LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap).starProjection = 1 := by
  let U := LinearMap.range (ContinuousLinearMap.adjoint B₁).toLinearMap
  let V := LinearMap.range B₂.toLinearMap
  let W := LinearMap.ker B₁.toLinearMap ⊓
    LinearMap.ker (ContinuousLinearMap.adjoint B₂).toLinearMap
  have hUV := isOrtho_range_adjoint_range hcomp; have hUW := isOrtho_range_adjoint_inf_ker B₁ B₂
  have hVW := isOrtho_range_inf_ker B₁ B₂
  refine ContinuousLinearMap.ext fun x ↦ ?_
  obtain ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩, hx, -⟩ := existsUnique_triple_decomp hcomp x
  dsimp only at hx
  rw [add_apply, add_apply, one_apply_eq_self, hx, map_add, map_add, map_add, map_add,
    map_add, map_add, U.starProjection_eq_self_iff.mpr hu,
    U.starProjection_apply_eq_zero_iff.mpr (hUV.symm hv),
    U.starProjection_apply_eq_zero_iff.mpr (hUW.symm hw),
    V.starProjection_apply_eq_zero_iff.mpr (hUV hu), V.starProjection_eq_self_iff.mpr hv,
    V.starProjection_apply_eq_zero_iff.mpr (hVW.symm hw),
    W.starProjection_apply_eq_zero_iff.mpr (hUW hu),
    W.starProjection_apply_eq_zero_iff.mpr (hVW hv), W.starProjection_eq_self_iff.mpr hw]
  abel

end TripleDecomposition

end GeneralTripleDecomposition

/-! ### 3. Simplicial adjacency, boundary operators, and incidence signs -/

section Adjacency
variable {ι : Type u}

/-- Two `d`-cells are upper-adjacent (`F₁ ⌢ F₂`) iff both lie in a common `(d + 1)`-simplex. -/
def UpperAdjacent (K : AbstractSimplicialComplex ι) (d : ℕ)
    (F₁ F₂ : K.RealizationCell d) : Prop :=
  ∃ T : K.RealizationCell (d + 1), F₁.1.1 ⊆ T.1.1 ∧ F₂.1.1 ⊆ T.1.1

/-- Definitional unfolding of `UpperAdjacent`. -/
theorem upperAdjacent_def (K : AbstractSimplicialComplex ι) (d : ℕ)
    (F₁ F₂ : K.RealizationCell d) : UpperAdjacent K d F₁ F₂ ↔
      ∃ T : K.RealizationCell (d + 1), F₁.1.1 ⊆ T.1.1 ∧ F₂.1.1 ⊆ T.1.1 := Iff.rfl

/-- Characterization of `UpperAdjacent`. -/
@[simp, grind =] theorem upperAdjacent_iff {K : AbstractSimplicialComplex ι} {d : ℕ}
    {F₁ F₂ : K.RealizationCell d} : UpperAdjacent K d F₁ F₂ ↔
      ∃ T : K.RealizationCell (d + 1), F₁.1.1 ⊆ T.1.1 ∧ F₂.1.1 ⊆ T.1.1 := Iff.rfl

/-- Symmetry of upper adjacency. -/
theorem UpperAdjacent.symm {K : AbstractSimplicialComplex ι} {d : ℕ}
    {F₁ F₂ : K.RealizationCell d} (h : UpperAdjacent K d F₁ F₂) : UpperAdjacent K d F₂ F₁ :=
  let ⟨T, h₁, h₂⟩ := h; ⟨T, h₂, h₁⟩

/-- Two `d`-cells are lower-adjacent (`F₁ ⌣ F₂`) iff `1 ≤ d` and they share a `(d - 1)`-face. -/
def LowerAdjacent (K : AbstractSimplicialComplex ι) (d : ℕ)
    (F₁ F₂ : K.RealizationCell d) : Prop :=
  1 ≤ d ∧ ∃ E : K.RealizationCell (d - 1), E.1.1 ⊆ F₁.1.1 ∧ E.1.1 ⊆ F₂.1.1

/-- Definitional unfolding of `LowerAdjacent`. -/
theorem lowerAdjacent_def (K : AbstractSimplicialComplex ι) (d : ℕ)
    (F₁ F₂ : K.RealizationCell d) : LowerAdjacent K d F₁ F₂ ↔
      1 ≤ d ∧ ∃ E : K.RealizationCell (d - 1), E.1.1 ⊆ F₁.1.1 ∧ E.1.1 ⊆ F₂.1.1 := Iff.rfl

/-- Characterization of `LowerAdjacent`. -/
@[simp, grind =] theorem lowerAdjacent_iff {K : AbstractSimplicialComplex ι} {d : ℕ}
    {F₁ F₂ : K.RealizationCell d} : LowerAdjacent K d F₁ F₂ ↔
      1 ≤ d ∧ ∃ E : K.RealizationCell (d - 1), E.1.1 ⊆ F₁.1.1 ∧ E.1.1 ⊆ F₂.1.1 := Iff.rfl

/-- Symmetry of lower adjacency. -/
theorem LowerAdjacent.symm {K : AbstractSimplicialComplex ι} {d : ℕ}
    {F₁ F₂ : K.RealizationCell d} (h : LowerAdjacent K d F₁ F₂) : LowerAdjacent K d F₂ F₁ :=
  ⟨h.1, let ⟨E, h₁, h₂⟩ := h.2; ⟨E, h₂, h₁⟩⟩

/-- No two `0`-cells are lower-adjacent. -/
theorem not_lowerAdjacent_zero (K : AbstractSimplicialComplex ι)
    (F₁ F₂ : K.RealizationCell 0) : ¬ LowerAdjacent K 0 F₁ F₂ := by rintro ⟨h, -⟩; omega

end Adjacency

section ChainDim
variable {ι : Type u} (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]

/-- Dimension of `K.HilbertChain n`: `finrank ℝ (K.HilbertChain n) = K.faceCount n`. -/
theorem finrank_hilbertChain (n : ℕ) : Module.finrank ℝ (K.HilbertChain n) = K.faceCount n :=
  (K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight n).finrank_eq.trans
    (K.finrank_orderedSimplicialChain ℝ n)

end ChainDim

section BoundaryMaps
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Induced incidence sign `I_e^t ∈ {-1, 0, 1}` of `e ∈ X_d` in `∂_{d + 1} t`. -/
def incSign (d : ℕ) (e : K.RealizationCell d) (t : K.RealizationCell (d + 1)) : ℤ :=
  TauCeti.OrderedSimplicialChain.boundaryCell ℤ t e

/-- Definitional unfolding of `incSign`. -/
theorem incSign_def (d : ℕ) (e : K.RealizationCell d) (t : K.RealizationCell (d + 1)) :
    incSign K d e t = TauCeti.OrderedSimplicialChain.boundaryCell ℤ t e := by rfl

/-- Incidence sign on the `j`-th codimension-one face of `t`. -/
@[simp, grind =] theorem incSign_face (d : ℕ) (t : K.RealizationCell (d + 1)) (j : Fin (d + 2)) :
    incSign K d (t.face j) t = (-1 : ℤ) ^ (j : ℕ) :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_face ℤ t j

/-- Incidence sign vanishes when `e` is not a face of `t`. -/
theorem incSign_eq_zero_of_not_subset (d : ℕ) (e : K.RealizationCell d)
    (t : K.RealizationCell (d + 1)) (h : ¬ e.1.1 ⊆ t.1.1) : incSign K d e t = 0 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ t e h

/-- Incidence sign is nonzero iff `e` is a face of `t`. -/
@[simp, grind =] theorem incSign_ne_zero_iff (d : ℕ) (e : K.RealizationCell d)
    (t : K.RealizationCell (d + 1)) : incSign K d e t ≠ 0 ↔ e.1.1 ⊆ t.1.1 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff ℤ t e

/-- Every incidence sign lies in `{-1, 0, 1}`. -/
theorem incSign_mem_neg_one_zero_one (d : ℕ) (e : K.RealizationCell d)
    (t : K.RealizationCell (d + 1)) :
    incSign K d e t = -1 ∨ incSign K d e t = 0 ∨ incSign K d e t = 1 := by
  by_cases h : e.1.1 ⊆ t.1.1
  · obtain ⟨j, rfl⟩ := (t.exists_face_eq_iff_subset e).mpr h
    rw [incSign_face]
    rcases Nat.even_or_odd (j : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · right; right; rw [hk, ← two_mul, pow_mul]; norm_num
    · left; rw [hk, pow_succ, pow_mul]; norm_num
  · right; left; exact incSign_eq_zero_of_not_subset K d e t h

/-- Outgoing incidence sign `I_v^e ∈ {-1, 0, 1}` between `K.OrderedPrevCell d` and
`K.RealizationCell d` (vacuous at `d = 0` and equal to `incSign K m v e` at `d = m + 1`). -/
def incSignPrev : (d : ℕ) → K.OrderedPrevCell d → K.RealizationCell d → ℤ
  | 0, v, _ => PEmpty.elim v
  | m + 1, v, e => incSign K m v e

/-- Definitional unfolding of `incSignPrev`. -/
theorem incSignPrev_def (d : ℕ) (v : K.OrderedPrevCell d) (e : K.RealizationCell d) :
    incSignPrev K d v e = match d with | 0 => PEmpty.elim v | m + 1 => incSign K m v e := by rfl

/-- Reduction of `incSignPrev` at positive degree `m + 1` to `incSign`. -/
@[simp, grind =] theorem incSignPrev_succ (m : ℕ) (v : K.RealizationCell m)
    (e : K.RealizationCell (m + 1)) :
    incSignPrev K (m + 1) v e = incSign K m v e := by rfl

/-- Every outgoing incidence sign lies in `{-1, 0, 1}`. -/
theorem incSignPrev_mem_neg_one_zero_one (d : ℕ) (v : K.OrderedPrevCell d)
    (e : K.RealizationCell d) :
    incSignPrev K d v e = -1 ∨ incSignPrev K d v e = 0 ∨ incSignPrev K d v e = 1 := by
  cases d with
  | zero => exact PEmpty.elim v
  | succ m => exact incSign_mem_neg_one_zero_one K m v e

variable [Finite (TauCeti.SetLike.Face K)]

/-- Unit-weight simplicial boundary operator `B_{d + 1} : ℋ_{d + 1}(K) →L[ℝ] ℋ_d(K)`. -/
def boundaryUp (d : ℕ) : K.HilbertChain (d + 1) →L[ℝ] K.HilbertChain d :=
  K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d

/-- Definitional unfolding of `boundaryUp`. -/
theorem boundaryUp_def (d : ℕ) :
    boundaryUp K d = K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d := by
  rfl

/-- Unit-weight outgoing simplicial boundary `B_d : ℋ_d(K) →L[ℝ] ℋ_d^{\mathrm{prev}}(K)`. -/
def boundaryDown (d : ℕ) : K.HilbertChain d →L[ℝ] K.PrevHilbertChain d :=
  K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d

/-- Definitional unfolding of `boundaryDown`. -/
theorem boundaryDown_def (d : ℕ) : boundaryDown K d =
    K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d := by rfl

/-- Outgoing boundary vanishes in degree `0`. -/
@[simp, grind =] theorem boundaryDown_zero : boundaryDown K 0 = 0 := by
  rw [boundaryDown_def, weightedOutBoundary_zero]

/-- Outgoing boundary in positive degree `d + 1` agrees with `boundaryUp K d`. -/
@[simp, grind =] theorem boundaryDown_succ (d : ℕ) : boundaryDown K (d + 1) = boundaryUp K d := by
  rw [boundaryDown_def, weightedOutBoundary_succ, boundaryUp_def]

/-- Action of `boundaryUp K d` on a Hilbert basis element. -/
@[simp, grind =] theorem boundaryUp_hilbertBasis (d : ℕ) (t : K.RealizationCell (d + 1)) :
    boundaryUp K d (K.hilbertBasis (d + 1) t) =
      ∑ j : Fin (d + 2), (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis d (t.face j) := by
  rw [boundaryUp_def, K.weightedBoundary_hilbertBasis]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Chain complex identity `B_{d + 1} ∘ B_{d + 2} = 0`. -/
@[simp, grind =] theorem boundaryUp_comp_boundaryUp (d : ℕ) :
    (boundaryUp K d).comp (boundaryUp K (d + 1)) = 0 :=
  K.weightedBoundary_comp_weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d

/-- Chain complex identity `B_d ∘ B_{d + 1} = 0`. -/
@[simp, grind =] theorem boundaryDown_comp_boundaryUp (d : ℕ) :
    (boundaryDown K d).comp (boundaryUp K d) = 0 :=
  K.weightedOutBoundary_comp_weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d

/-- Cochain complex identity `B_{d + 1}^* ∘ B_d^* = 0`. -/
@[simp, grind =] theorem adjoint_boundaryUp_comp_adjoint_boundaryDown (d : ℕ) :
    (ContinuousLinearMap.adjoint (boundaryUp K d)).comp
        (ContinuousLinearMap.adjoint (boundaryDown K d)) = 0 := by
  rw [← ContinuousLinearMap.adjoint_comp, boundaryDown_comp_boundaryUp K d, map_zero]

/-- Matrix entry identity `⟪e_e, B_{d + 1} e_t⟫ = I_e^t`. -/
theorem inner_hilbertBasis_boundaryUp_hilbertBasis (d : ℕ) (e : K.RealizationCell d)
    (t : K.RealizationCell (d + 1)) :
    ⟪K.hilbertBasis d e, boundaryUp K d (K.hilbertBasis (d + 1) t)⟫_ℝ =
      (incSign K d e t : ℝ) := by
  classical
  rw [inner_hilbertBasis_left, boundaryUp_hilbertBasis, lp.coeFn_sum, Finset.sum_apply]
  by_cases h : e.1.1 ⊆ t.1.1
  · obtain ⟨j, rfl⟩ := (t.exists_face_eq_iff_subset e).mpr h
    rw [incSign_face, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : t.face j ≠ t.face i := fun heq ↦ hij (t.face_injective heq.symm)
      simp [hne]
    · simp
  · rw [incSign_eq_zero_of_not_subset K d e t h, Int.cast_zero, Finset.sum_eq_zero]
    intro j _
    have hne : e ≠ t.face j := fun heq ↦ h (heq ▸ t.face_val_subset j)
    simp [hne]

/-- Outgoing boundary matrix entry identity `⟪e_v, B_d e_e⟫ = I_v^e`. -/
theorem inner_single_boundaryDown_hilbertBasis (d : ℕ) [inst : DecidableEq (K.OrderedPrevCell d)]
    (v : K.OrderedPrevCell d) (e : K.RealizationCell d) :
    ⟪(lp.single 2 v 1 : K.PrevHilbertChain d), boundaryDown K d (K.hilbertBasis d e)⟫_ℝ =
      (incSignPrev K d v e : ℝ) := by
  cases d with
  | zero => exact PEmpty.elim v
  | succ m =>
    have hinst : inst = (inferInstance : DecidableEq (K.RealizationCell m)) := Subsingleton.elim _ _
    subst hinst
    let v' : K.RealizationCell m := v
    change ⟪(lp.single 2 v' 1 : K.HilbertChain m),
      boundaryDown K (m + 1) (K.hilbertBasis (m + 1) e)⟫_ℝ =
      (incSignPrev K (m + 1) v' e : ℝ)
    rw [boundaryDown_succ, incSignPrev_succ, ← inner_hilbertBasis_boundaryUp_hilbertBasis K m v' e,
      K.hilbertBasis_def m v']; rfl

/-- Incidence-sign expansion of `B_{d + 1} e_t` over all `d`-cells `e`. -/
theorem boundaryUp_hilbertBasis_eq_sum_incSign (d : ℕ) [Fintype (K.RealizationCell d)]
    (t : K.RealizationCell (d + 1)) :
    boundaryUp K d (K.hilbertBasis (d + 1) t) =
      ∑ e : K.RealizationCell d, (incSign K d e t : ℝ) • K.hilbertBasis d e := by
  classical
  ext e
  rw [← K.inner_hilbertBasis_left d e, inner_hilbertBasis_boundaryUp_hilbertBasis K d e t,
    lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single e]
  · simp
  · intro e' _ he'; simp [he'.symm]
  · simp

/-- `finsum` incidence-sign expansion of `B_{d + 1} e_t`. -/
theorem boundaryUp_hilbertBasis_eq_finsum_incSign (d : ℕ) (t : K.RealizationCell (d + 1)) :
    boundaryUp K d (K.hilbertBasis (d + 1) t) =
      ∑ᶠ e : K.RealizationCell d, (incSign K d e t : ℝ) • K.hilbertBasis d e := by
  let := Fintype.ofFinite (K.RealizationCell d)
  rw [finsum_eq_sum_of_fintype, boundaryUp_hilbertBasis_eq_sum_incSign K d t]

end BoundaryMaps

/-! ### 4. Simplicial coupling maps and ODE flow -/

section SimplicialFlow
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Up-coupling term `G_d^↑(θ) = B_{d + 1}(F_d^↑(B_{d + 1}^* θ))`. -/
def upCoupling (d : ℕ) (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (x : K.HilbertChain d) : K.HilbertChain d :=
  boundaryUp K d (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) x))

/-- Definitional unfolding of `upCoupling`. -/
theorem upCoupling_def (d : ℕ) (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    upCoupling K d fUp =
      fun x ↦ boundaryUp K d (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) x)) := by rfl

/-- Evaluation of `upCoupling` on a `d`-chain `x`. -/
@[simp, grind =] theorem upCoupling_apply (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    upCoupling K d fUp x =
      boundaryUp K d (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) x)) := by rfl

/-- Up-coupling vanishes identically when there are no `(d + 1)`-cells. -/
theorem upCoupling_eq_zero_of_isEmpty (d : ℕ) [IsEmpty (K.RealizationCell (d + 1))]
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) : upCoupling K d fUp = 0 := by
  refine funext fun x ↦ ?_
  have hsub : fUp (ContinuousLinearMap.adjoint (boundaryUp K d) x) = 0 := Subsingleton.elim _ _
  rw [upCoupling_apply, hsub, map_zero, Pi.zero_apply]

/-- Down-coupling term `G_d^↓(θ) = B_d^*(F_d^↓(B_d θ))`. -/
def downCoupling (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (x : K.HilbertChain d) : K.HilbertChain d :=
  ContinuousLinearMap.adjoint (boundaryDown K d) (fDown (boundaryDown K d x))

/-- Definitional unfolding of `downCoupling`. -/
theorem downCoupling_def (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    downCoupling K d fDown =
      fun x ↦ ContinuousLinearMap.adjoint (boundaryDown K d) (fDown (boundaryDown K d x)) := by
  rfl

/-- Evaluation of `downCoupling` on a `d`-chain `x`. -/
@[simp, grind =] theorem downCoupling_apply (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) (x : K.HilbertChain d) :
    downCoupling K d fDown x =
      ContinuousLinearMap.adjoint (boundaryDown K d) (fDown (boundaryDown K d x)) := by rfl

/-- Down-coupling vanishes identically in degree `0`. -/
@[simp, grind =] theorem downCoupling_zero (fDown : K.PrevHilbertChain 0 → K.PrevHilbertChain 0) :
    downCoupling K 0 fDown = 0 := by ext x e; simp

/-- Combined simplicial coupling `G_d = G_d^↓ + G_d^↑`. -/
def simplicialCoupling (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    K.HilbertChain d := downCoupling K d fDown x + upCoupling K d fUp x

/-- Definitional unfolding of `simplicialCoupling`. -/
theorem simplicialCoupling_def (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    simplicialCoupling K d fDown fUp =
      fun x ↦ downCoupling K d fDown x + upCoupling K d fUp x := by rfl

/-- Evaluation of `simplicialCoupling` on a `d`-chain `x`. -/
@[simp, grind =] theorem simplicialCoupling_apply (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    simplicialCoupling K d fDown fUp x = downCoupling K d fDown x + upCoupling K d fUp x := by rfl

/-- Combined coupling reduces to down-coupling when there are no `(d + 1)`-cells. -/
theorem simplicialCoupling_eq_downCoupling_of_isEmpty (d : ℕ)
    [IsEmpty (K.RealizationCell (d + 1))]
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    simplicialCoupling K d fDown fUp = downCoupling K d fDown := funext fun x ↦ by
  rw [simplicialCoupling_apply, upCoupling_eq_zero_of_isEmpty K d fUp, Pi.zero_apply, add_zero]

/-- Full vector field `G_d^0 + G_d^↓ + G_d^↑` on `K.HilbertChain d`. -/
def simplicialFlow (d : ℕ) (g0 : K.HilbertChain d → K.HilbertChain d)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    K.HilbertChain d := g0 x + simplicialCoupling K d fDown fUp x

/-- Definitional unfolding of `simplicialFlow`. -/
theorem simplicialFlow_def (d : ℕ) (g0 : K.HilbertChain d → K.HilbertChain d)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    simplicialFlow K d g0 fDown fUp = fun x ↦ g0 x + simplicialCoupling K d fDown fUp x := by rfl

/-- Evaluation of `simplicialFlow` on a `d`-chain `x`. -/
@[simp, grind =] theorem simplicialFlow_apply (d : ℕ) (g0 : K.HilbertChain d → K.HilbertChain d)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    simplicialFlow K d g0 fDown fUp x = g0 x + simplicialCoupling K d fDown fUp x := by rfl

/-- Expanded three-term form of `simplicialFlow`. -/
theorem simplicialFlow_eq_add (d : ℕ) (g0 : K.HilbertChain d → K.HilbertChain d)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    simplicialFlow K d g0 fDown fUp x =
      g0 x + downCoupling K d fDown x + upCoupling K d fUp x := by simp [add_assoc]

/-- Predicate that `θ : ℝ → K.HilbertChain d` solves the simplicial differential equation. -/
def IsSimplicialODESolution (d : ℕ) (g0 : K.HilbertChain d → K.HilbertChain d)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (θ : ℝ → K.HilbertChain d) : Prop :=
  ∀ t : ℝ, HasDerivAt θ (simplicialFlow K d g0 fDown fUp (θ t)) t

/-- Definitional unfolding of `IsSimplicialODESolution`. -/
theorem isSimplicialODESolution_def (d : ℕ) (g0 : K.HilbertChain d → K.HilbertChain d)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (θ : ℝ → K.HilbertChain d) :
    IsSimplicialODESolution K d g0 fDown fUp θ ↔
      ∀ t : ℝ, HasDerivAt θ (simplicialFlow K d g0 fDown fUp (θ t)) t := Iff.rfl

/-- Characterization of `IsSimplicialODESolution`. -/
@[simp, grind =] theorem isSimplicialODESolution_iff {d : ℕ}
    {g0 : K.HilbertChain d → K.HilbertChain d}
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} {θ : ℝ → K.HilbertChain d} :
    IsSimplicialODESolution K d g0 fDown fUp θ ↔
      ∀ t : ℝ, HasDerivAt θ (simplicialFlow K d g0 fDown fUp (θ t)) t := Iff.rfl

/-- Smoothness preservation for `upCoupling`. -/
theorem contDiff_upCoupling {n : WithTop ℕ∞} (d : ℕ)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)} (hf : ContDiff ℝ n fUp) :
    ContDiff ℝ n (upCoupling K d fUp) :=
  (boundaryUp K d).contDiff.comp (hf.comp (ContinuousLinearMap.adjoint (boundaryUp K d)).contDiff)

/-- Smoothness preservation for `downCoupling`. -/
theorem contDiff_downCoupling {n : WithTop ℕ∞} (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d} (hf : ContDiff ℝ n fDown) :
    ContDiff ℝ n (downCoupling K d fDown) :=
  (ContinuousLinearMap.adjoint (boundaryDown K d)).contDiff.comp
    (hf.comp (boundaryDown K d).contDiff)

end SimplicialFlow

/-! ### 5. Simplicial triple decomposition and projections -/

section SimplicialTripleDecomposition
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

private instance instSubsingletonPrevHilbertChainZero : Subsingleton (K.PrevHilbertChain 0) :=
  ⟨fun x y ↦ by ext c; exact PEmpty.elim c⟩

private theorem starProjection_eq_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S₁ S₂ : Submodule ℝ E} [S₁.HasOrthogonalProjection] [S₂.HasOrthogonalProjection]
    (h : S₁ = S₂) : S₁.starProjection = S₂.starProjection := by
  subst h; rfl

/-- Harmonic subspace `W_d = \mathrm{ker}\,B_d ∩ \mathrm{ker}\,B_{d + 1}^* ≤ ℋ_d(K)`. -/
def harmonicSpace (d : ℕ) : Submodule ℝ (K.HilbertChain d) :=
  LinearMap.ker (boundaryDown K d).toLinearMap ⊓
    LinearMap.ker (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap

/-- Definitional unfolding of `harmonicSpace`. -/
theorem harmonicSpace_def (d : ℕ) :
    harmonicSpace K d = LinearMap.ker (boundaryDown K d).toLinearMap ⊓
      LinearMap.ker (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap := by rfl

/-- Membership characterization for `harmonicSpace`. -/
@[simp, grind =] theorem mem_harmonicSpace_iff (d : ℕ) {x : K.HilbertChain d} :
    x ∈ harmonicSpace K d ↔
      boundaryDown K d x = 0 ∧ ContinuousLinearMap.adjoint (boundaryUp K d) x = 0 := by
  simp [harmonicSpace_def]

/-- Coincidence of `harmonicSpace` with the unit-weight `harmonicSubspace`. -/
theorem harmonicSpace_eq_harmonicSubspace (d : ℕ) :
    harmonicSpace K d = K.harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight d := by
  rw [harmonicSpace_def,
    K.harmonicSubspace_eq_inf_ker K.isPositiveSimplicialWeight_unitSimplicialWeight d, inf_comm]
  rfl

/-- Orthogonality of `range B_d^*` and `range B_{d + 1}`. -/
theorem isOrtho_range_adjoint_boundaryDown_range_boundaryUp (d : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap ⟂
      LinearMap.range (boundaryUp K d).toLinearMap :=
  isOrtho_range_adjoint_range (boundaryDown_comp_boundaryUp K d)

/-- Orthogonality of `range B_d^*` and `harmonicSpace K d`. -/
theorem isOrtho_range_adjoint_boundaryDown_harmonicSpace (d : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap ⟂
      harmonicSpace K d :=
  isOrtho_range_adjoint_inf_ker (boundaryDown K d) (boundaryUp K d)

/-- Orthogonality of `range B_{d + 1}` and `harmonicSpace K d`. -/
theorem isOrtho_range_boundaryUp_harmonicSpace (d : ℕ) :
    LinearMap.range (boundaryUp K d).toLinearMap ⟂ harmonicSpace K d :=
  isOrtho_range_inf_ker (boundaryDown K d) (boundaryUp K d)

/-- Orthogonal decomposition `ker B_d = range B_{d + 1} ⊔ W_d`. -/
theorem ker_boundaryDown_eq_sup (d : ℕ) : LinearMap.ker (boundaryDown K d).toLinearMap =
    LinearMap.range (boundaryUp K d).toLinearMap ⊔ harmonicSpace K d :=
  ker_eq_range_sup_inf_ker (boundaryDown_comp_boundaryUp K d)

/-- Orthogonal decomposition `ker B_{d + 1}^* = range B_d^* ⊔ W_d`. -/
theorem ker_adjoint_boundaryUp_eq_sup (d : ℕ) :
    LinearMap.ker (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap =
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap ⊔
        harmonicSpace K d :=
  ker_adjoint_eq_range_adjoint_sup_inf_ker (boundaryDown_comp_boundaryUp K d)

/-- Orthogonal decomposition `range B_d^* ⊔ ker B_d = ⊤`. -/
theorem range_adjoint_boundaryDown_sup_ker_boundaryDown_eq_top (d : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap ⊔
      LinearMap.ker (boundaryDown K d).toLinearMap = ⊤ :=
  range_adjoint_sup_ker_eq_top (boundaryDown K d)

/-- Orthogonal decomposition `range B_{d + 1} ⊔ ker B_{d + 1}^* = ⊤`. -/
theorem range_boundaryUp_sup_ker_adjoint_boundaryUp_eq_top (d : ℕ) :
    LinearMap.range (boundaryUp K d).toLinearMap ⊔
      LinearMap.ker (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap = ⊤ :=
  range_sup_ker_adjoint_eq_top (boundaryUp K d)

/-- Three-way Hodge span `range B_d^* ⊔ range B_{d + 1} ⊔ W_d = ⊤`. -/
theorem sup_triple_subspaces_eq_top (d : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap ⊔
      LinearMap.range (boundaryUp K d).toLinearMap ⊔ harmonicSpace K d = ⊤ :=
  triple_decomp_sup_eq_top (boundaryDown_comp_boundaryUp K d)

/-- Unique three-way orthogonal decomposition in `K.HilbertChain d`. -/
theorem existsUnique_triple_decomposition (d : ℕ) (x : K.HilbertChain d) :
    ∃! uvw :
      ↥(LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) ×
        ↥(LinearMap.range (boundaryUp K d).toLinearMap) × ↥(harmonicSpace K d),
      x = (uvw.1 : K.HilbertChain d) + (uvw.2.1 : K.HilbertChain d) +
        (uvw.2.2 : K.HilbertChain d) :=
  existsUnique_triple_decomp (boundaryDown_comp_boundaryUp K d) x

/-- Orthogonal projection `P_d` onto `\mathrm{im}\,B_d^*`. -/
def projDown (d : ℕ) : K.HilbertChain d →L[ℝ] K.HilbertChain d :=
  (LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap).starProjection

/-- Definitional unfolding of `projDown`. -/
theorem projDown_def (d : ℕ) : projDown K d = (LinearMap.range
    (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap).starProjection := by rfl

/-- Orthogonal projection `Q_d` onto `\mathrm{im}\,B_{d + 1}`. -/
def projUp (d : ℕ) : K.HilbertChain d →L[ℝ] K.HilbertChain d :=
  (LinearMap.range (boundaryUp K d).toLinearMap).starProjection

/-- Definitional unfolding of `projUp`. -/
theorem projUp_def (d : ℕ) :
    projUp K d = (LinearMap.range (boundaryUp K d).toLinearMap).starProjection := by rfl

/-- Orthogonal projection `R_d` onto `W_d`. -/
def projHarmonic (d : ℕ) : K.HilbertChain d →L[ℝ] K.HilbertChain d :=
  (harmonicSpace K d).starProjection

/-- Definitional unfolding of `projHarmonic`. -/
theorem projHarmonic_def (d : ℕ) : projHarmonic K d = (harmonicSpace K d).starProjection := by rfl

/-- Orthogonal projection `Q_{d - 1}` on `K.PrevHilbertChain d`. -/
def projUpPrev : (d : ℕ) → K.PrevHilbertChain d →L[ℝ] K.PrevHilbertChain d
  | 0 => 0
  | m + 1 => projUp K m

/-- Definitional unfolding of `projUpPrev`. -/
theorem projUpPrev_def (d : ℕ) :
    projUpPrev K d = match d with | 0 => 0 | m + 1 => projUp K m := by rfl

/-- Outgoing upper projection vanishes in degree `0`. -/
@[simp, grind =] theorem projUpPrev_zero : projUpPrev K 0 = 0 := by rfl

/-- Outgoing upper projection in degree `m + 1` equals `projUp K m`. -/
@[simp, grind =] theorem projUpPrev_succ (m : ℕ) : projUpPrev K (m + 1) = projUp K m := by rfl

/-- Orthogonal projection onto `range B_d` equals `projUpPrev K d`. -/
theorem projUpPrev_eq_starProjection (d : ℕ) :
    projUpPrev K d = (LinearMap.range (boundaryDown K d).toLinearMap).starProjection := by
  cases d with
  | zero => exact ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
  | succ m =>
    refine ContinuousLinearMap.ext fun (x : K.HilbertChain m) ↦ ?_
    change projUp K m x = (LinearMap.range (boundaryDown K (m + 1)).toLinearMap).starProjection x
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · obtain ⟨y, hy⟩ := LinearMap.mem_range.mp
        (Submodule.starProjection_apply_mem (LinearMap.range (boundaryUp K m).toLinearMap) x)
      exact LinearMap.mem_range.mpr ⟨y, hy⟩
    · intro z hz; obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hz
      exact (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal
          (K := LinearMap.range (boundaryUp K m).toLinearMap) x)
        (boundaryUp K m y) (LinearMap.mem_range_self (boundaryUp K m).toLinearMap y)

/-- Orthogonal projection onto `range B_{d + 1}^*` equals `projDown K (d + 1)`. -/
theorem projDown_succ_eq_starProjection (d : ℕ) :
    projDown K (d + 1) =
      (LinearMap.range
        (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap).starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_; rw [projDown_def]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · have hm := Submodule.starProjection_apply_mem
      (LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K (d + 1))).toLinearMap) x
    rwa [boundaryDown_succ] at hm
  · have ho := Submodule.sub_starProjection_mem_orthogonal
      (K := LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K (d + 1))).toLinearMap) x
    rwa [boundaryDown_succ] at ho

/-- Complementary projection `1 - P_d` projects orthogonally onto `\mathrm{ker}\,B_d`. -/
theorem one_sub_projDown_eq_starProjection_ker (d : ℕ) :
    1 - projDown K d = (LinearMap.ker (boundaryDown K d).toLinearMap).starProjection := by
  have horth : (LinearMap.ker (boundaryDown K d).toLinearMap)ᗮ.starProjection =
      1 - (LinearMap.ker (boundaryDown K d).toLinearMap).starProjection :=
    Submodule.starProjection_orthogonal' (LinearMap.ker (boundaryDown K d).toLinearMap)
  have hproj : (LinearMap.ker (boundaryDown K d).toLinearMap)ᗮ.starProjection = projDown K d := by
    rw [projDown_def]
    exact starProjection_eq_of_eq (orthogonal_ker_eq_range_adjoint (boundaryDown K d))
  rw [hproj] at horth; rw [horth, sub_sub_cancel]

/-- Complementary projection `1 - Q_d` projects orthogonally onto `\mathrm{ker}\,B_{d + 1}^*`. -/
theorem one_sub_projUp_eq_starProjection_ker_adjoint (d : ℕ) :
    1 - projUp K d =
      (LinearMap.ker
        (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap).starProjection := by
  have hker :
      (LinearMap.ker (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap).starProjection =
        (LinearMap.range (boundaryUp K d).toLinearMap)ᗮ.starProjection :=
    starProjection_eq_of_eq (ContinuousLinearMap.orthogonal_range (boundaryUp K d)).symm
  rw [hker, Submodule.starProjection_orthogonal', ← projUp_def]

/-- Self-adjointness of `projDown K d`. -/
theorem isSelfAdjoint_projDown (d : ℕ) : IsSelfAdjoint (projDown K d) :=
  isSelfAdjoint_starProjection _

/-- Self-adjointness of `projUp K d`. -/
theorem isSelfAdjoint_projUp (d : ℕ) : IsSelfAdjoint (projUp K d) :=
  isSelfAdjoint_starProjection _

/-- Self-adjointness of `projHarmonic K d`. -/
theorem isSelfAdjoint_projHarmonic (d : ℕ) : IsSelfAdjoint (projHarmonic K d) :=
  isSelfAdjoint_starProjection _

/-- Self-adjointness of `projUpPrev K d`. -/
theorem isSelfAdjoint_projUpPrev (d : ℕ) : IsSelfAdjoint (projUpPrev K d) := by
  rw [projUpPrev_eq_starProjection]; exact isSelfAdjoint_starProjection _

/-- Idempotence `P_d ∘ P_d = P_d`. -/
@[simp, grind =] theorem projDown_comp_projDown (d : ℕ) :
    projDown K d ∘L projDown K d = projDown K d := (Submodule.isIdempotentElem_starProjection _).eq

/-- Pointwise idempotence `P_d (P_d x) = P_d x`. -/
@[simp, grind =] theorem projDown_apply_projDown (d : ℕ) (x : K.HilbertChain d) :
    projDown K d (projDown K d x) = projDown K d x :=
  DFunLike.congr_fun (projDown_comp_projDown K d) x

/-- Idempotence `Q_d ∘ Q_d = Q_d`. -/
@[simp, grind =] theorem projUp_comp_projUp (d : ℕ) : projUp K d ∘L projUp K d = projUp K d :=
  (Submodule.isIdempotentElem_starProjection _).eq

/-- Pointwise idempotence `Q_d (Q_d x) = Q_d x`. -/
@[simp, grind =] theorem projUp_apply_projUp (d : ℕ) (x : K.HilbertChain d) :
    projUp K d (projUp K d x) = projUp K d x :=
  DFunLike.congr_fun (projUp_comp_projUp K d) x

/-- Idempotence `R_d ∘ R_d = R_d`. -/
@[simp, grind =] theorem projHarmonic_comp_projHarmonic (d : ℕ) :
    projHarmonic K d ∘L projHarmonic K d = projHarmonic K d :=
  (Submodule.isIdempotentElem_starProjection _).eq

/-- Idempotence `Q_{d - 1} ∘ Q_{d - 1} = Q_{d - 1}`. -/
@[simp, grind =] theorem projUpPrev_comp_projUpPrev (d : ℕ) :
    projUpPrev K d ∘L projUpPrev K d = projUpPrev K d := by
  rw [projUpPrev_eq_starProjection]; exact (Submodule.isIdempotentElem_starProjection _).eq

/-- Pointwise idempotence `Q_{d - 1} (Q_{d - 1} x) = Q_{d - 1} x`. -/
@[simp, grind =] theorem projUpPrev_apply_projUpPrev (d : ℕ) (x : K.PrevHilbertChain d) :
    projUpPrev K d (projUpPrev K d x) = projUpPrev K d x :=
  DFunLike.congr_fun (projUpPrev_comp_projUpPrev K d) x

/-- Orthogonality `P_d ∘ Q_d = 0`. -/
@[simp, grind =] theorem projDown_comp_projUp (d : ℕ) : projDown K d ∘L projUp K d = 0 :=
  (isOrtho_range_adjoint_boundaryDown_range_boundaryUp K d).starProjection_comp_starProjection

/-- Orthogonality `Q_d ∘ P_d = 0`. -/
@[simp, grind =] theorem projUp_comp_projDown (d : ℕ) : projUp K d ∘L projDown K d = 0 :=
  (isOrtho_range_adjoint_boundaryDown_range_boundaryUp K d).symm.starProjection_comp_starProjection

/-- Orthogonality `P_d ∘ R_d = 0`. -/
@[simp, grind =] theorem projDown_comp_projHarmonic (d : ℕ) :
    projDown K d ∘L projHarmonic K d = 0 :=
  (isOrtho_range_adjoint_boundaryDown_harmonicSpace K d).starProjection_comp_starProjection

/-- Orthogonality `R_d ∘ P_d = 0`. -/
@[simp, grind =] theorem projHarmonic_comp_projDown (d : ℕ) :
    projHarmonic K d ∘L projDown K d = 0 :=
  (isOrtho_range_adjoint_boundaryDown_harmonicSpace K d).symm.starProjection_comp_starProjection

/-- Orthogonality `Q_d ∘ R_d = 0`. -/
@[simp, grind =] theorem projUp_comp_projHarmonic (d : ℕ) : projUp K d ∘L projHarmonic K d = 0 :=
  (isOrtho_range_boundaryUp_harmonicSpace K d).starProjection_comp_starProjection

/-- Orthogonality `R_d ∘ Q_d = 0`. -/
@[simp, grind =] theorem projHarmonic_comp_projUp (d : ℕ) : projHarmonic K d ∘L projUp K d = 0 :=
  (isOrtho_range_boundaryUp_harmonicSpace K d).symm.starProjection_comp_starProjection

/-- Resolution of the identity `P_d + Q_d + R_d = 1`. -/
@[simp, grind =] theorem projDown_add_projUp_add_projHarmonic (d : ℕ) :
    projDown K d + projUp K d + projHarmonic K d = 1 :=
  starProjection_triple_sum_eq_one (boundaryDown_comp_boundaryUp K d)

/-- Complementary projection identity `1 - P_d = Q_d + R_d`. -/
theorem one_sub_projDown_eq_add (d : ℕ) :
    1 - projDown K d = projUp K d + projHarmonic K d := by
  rw [← projDown_add_projUp_add_projHarmonic K d]; abel

/-- Complementary projection identity `1 - Q_d = P_d + R_d`. -/
theorem one_sub_projUp_eq_add (d : ℕ) :
    1 - projUp K d = projDown K d + projHarmonic K d := by
  rw [← projDown_add_projUp_add_projHarmonic K d]; abel

/-- Absorption `P_d ∘ B_d^* = B_d^*`. -/
@[simp, grind =] theorem projDown_comp_adjoint_boundaryDown (d : ℕ) :
    projDown K d ∘L ContinuousLinearMap.adjoint (boundaryDown K d) =
      ContinuousLinearMap.adjoint (boundaryDown K d) :=
  starProjection_range_adjoint_comp_adjoint (boundaryDown K d)

/-- Absorption `B_d ∘ P_d = B_d`. -/
@[simp, grind =] theorem boundaryDown_comp_projDown (d : ℕ) :
    boundaryDown K d ∘L projDown K d = boundaryDown K d :=
  comp_starProjection_range_adjoint (boundaryDown K d)

/-- Absorption `Q_d ∘ B_{d + 1} = B_{d + 1}`. -/
@[simp, grind =] theorem projUp_comp_boundaryUp (d : ℕ) :
    projUp K d ∘L boundaryUp K d = boundaryUp K d := ContinuousLinearMap.ext fun x ↦
  Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self (boundaryUp K d).toLinearMap x)

/-- Absorption `B_{d + 1}^* ∘ Q_d = B_{d + 1}^*`. -/
@[simp, grind =] theorem adjoint_boundaryUp_comp_projUp (d : ℕ) :
    ContinuousLinearMap.adjoint (boundaryUp K d) ∘L projUp K d =
      ContinuousLinearMap.adjoint (boundaryUp K d) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hker : x - projUp K d x ∈
      LinearMap.ker (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap := by
    rw [← ContinuousLinearMap.orthogonal_range]; exact Submodule.sub_starProjection_mem_orthogonal x
  rw [ContinuousLinearMap.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub]
  exact LinearMap.mem_ker.mp hker

/-- Absorption `P_{d + 1} ∘ B_{d + 1}^* = B_{d + 1}^*`. -/
@[simp, grind =] theorem projDown_succ_comp_adjoint_boundaryUp (d : ℕ) :
    projDown K (d + 1) ∘L ContinuousLinearMap.adjoint (boundaryUp K d) =
      ContinuousLinearMap.adjoint (boundaryUp K d) := by
  rw [projDown_succ_eq_starProjection]
  exact starProjection_range_adjoint_comp_adjoint (boundaryUp K d)

/-- Absorption `B_{d + 1} ∘ P_{d + 1} = B_{d + 1}`. -/
@[simp, grind =] theorem boundaryUp_comp_projDown_succ (d : ℕ) :
    boundaryUp K d ∘L projDown K (d + 1) = boundaryUp K d := by
  rw [projDown_succ_eq_starProjection]
  exact comp_starProjection_range_adjoint (boundaryUp K d)

/-- Absorption `Q_{d - 1} ∘ B_d = B_d`. -/
@[simp, grind =] theorem projUpPrev_comp_boundaryDown (d : ℕ) :
    projUpPrev K d ∘L boundaryDown K d = boundaryDown K d := by
  cases d with
  | zero => exact ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
  | succ m =>
    exact ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun (projUp_comp_boundaryUp K m) x

/-- Absorption `B_d^* ∘ Q_{d - 1} = B_d^*`. -/
@[simp, grind =] theorem adjoint_boundaryDown_comp_projUpPrev (d : ℕ) :
    ContinuousLinearMap.adjoint (boundaryDown K d) ∘L projUpPrev K d =
      ContinuousLinearMap.adjoint (boundaryDown K d) := by
  cases d with
  | zero => simp
  | succ m =>
    exact ContinuousLinearMap.ext fun x ↦
      DFunLike.congr_fun (adjoint_boundaryUp_comp_projUp K m) x

/-- Projection invariance
`B_{d + 1} ∘ F_d^↑ ∘ B_{d + 1}^* = B_{d + 1} ∘ (P_{d + 1} F_d^↑ P_{d + 1}) ∘ B_{d + 1}^*`. -/
theorem upCoupling_eq_projDown (d : ℕ) (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    upCoupling K d fUp =
      upCoupling K d (fun y ↦ projDown K (d + 1) (fUp (projDown K (d + 1) y))) := by
  refine funext fun x ↦ ?_
  have h1 := DFunLike.congr_fun (projDown_succ_comp_adjoint_boundaryUp K d) x
  have h2 := DFunLike.congr_fun (boundaryUp_comp_projDown_succ K d)
    (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) x))
  simp only [ContinuousLinearMap.comp_apply] at h1 h2; simp only [upCoupling_apply, h1, h2]

/-- Projection invariance `B_d^* ∘ F_d^↓ ∘ B_d = B_d^* ∘ (Q_{d - 1} F_d^↓ Q_{d - 1}) ∘ B_d`. -/
theorem downCoupling_eq_projUpPrev (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    downCoupling K d fDown =
      downCoupling K d (fun y ↦ projUpPrev K d (fDown (projUpPrev K d y))) := by
  refine funext fun x ↦ ?_
  have h1 := DFunLike.congr_fun (projUpPrev_comp_boundaryDown K d) x
  have h2 := DFunLike.congr_fun (adjoint_boundaryDown_comp_projUpPrev K d)
    (fDown (boundaryDown K d x))
  simp only [ContinuousLinearMap.comp_apply] at h1 h2; simp only [downCoupling_apply, h1, h2]

end SimplicialTripleDecomposition

end Papers.arxiv_2204_08350

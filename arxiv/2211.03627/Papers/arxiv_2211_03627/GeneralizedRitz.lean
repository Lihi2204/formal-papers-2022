module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v1), https://arxiv.org/abs/2211.03627v1, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Papers.arxiv_2211_03627.DirichletSpaces1D
public import Papers.arxiv_2211_03627.DoubleRitz

/-!
# Generalized Ritz Methods: Traditional and Strong Formulations

Formalization of Section 2.4(a)–(b) and the strong and weak
cases of Example 1 of Carlos Uriarte, David Pardo, Ignacio Muga, and
Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for solving Partial Differential Equations
using Neural Networks* (`arXiv:2211.03627v1`, `main.tex`, lines
254–262 and 273–283):

1. **Traditional Ritz Method (Section 2.4(a))**: `innerSL ℝ` satisfies `SatisfiesInfSupWith 1`,
   `IsAdjointNondegenerate`, `IsCoercive`, `trialToTest = id`, `genRitzFunctional = ritzFunctional`,
   and `pgSolution = (rieszOp U).symm`. For any symmetric coercive bilinear form `b`, we construct
   the energy Hilbert space `BilinEnergySpace`, relate it to `dirichletEnergy` and
   `solutionOfFunctional`, prove equivalence under `⟪v₁, v₂⟫ = b v₁ v₂`, and instantiate on
   `DirichletH10` and `TauCeti.W1p0.dirichletForm`.
2. **Strong Formulation (Section 2.4(b))**: `strongBilin A u v := ⟪A u, v⟫_ℝ` yields
   `trialToTest = A` and `genRitzFunctional l u = (1 / 2) * ‖A u‖ ^ 2 - l (A u)`, well-posed under
   `γ * ‖u‖ ≤ ‖A u‖` and `DenseRange A`, instantiated on the closed-operator graph Hilbert space
   `OperatorGraphHilbert`, `DirichletH2`, and `DirichletH2OpGraph`.

## Main declarations

- **Section 2.4(a)**: `isCoercive_innerSL`, `satisfiesInfSupWith_innerSL`,
  `isAdjointNondegenerate_innerSL`, `trialToTest_innerSL`, `pgSolution_innerSL`,
  `BilinEnergySpace`, `bilinEnergyEquiv`, `pgSolution_bilinEnergyForm_toSpace`,
  `weakPoisson_solution_eq_dirichletH2ToH10L`.
- **Section 2.4(b)**: `strongBilin`, `trialToTest_strongBilin`, `apply_pgSolution_strongBilin`,
  `OperatorGraphHilbert`, `DirichletH2OpGraph`, `dirichletH2OpGraphIsoOperatorGraph`,
  `strongPoisson_pgSolution_eq`, `strongPoissonOpGraph_pgSolution_eq`.

## Source correspondence

- `main.tex`, Section 2.4(a)–(b) (lines 254–262) and Example 1(1)–(2)
  (lines 273–283).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma completeSpace_of_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (e : E ≃L[ℝ] F) :
    CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e.symm v, ?_⟩
  have hfn : (fun n ↦ e.symm (e (u n))) = u := by ext1 n; exact e.symm_apply_apply (u n)
  rw [← hfn]; exact (e.symm.continuous.tendsto v).comp hv

/-! ### 1. Traditional Ritz Method (Section 2.4(a)) -/

section TraditionalRitzMethod
section InnerSL
variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
/-- `innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ` is coercive with constant `1`. -/
theorem isCoercive_innerSL : IsCoercive (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) :=
  ⟨1, zero_lt_one, fun u ↦ by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, mul_assoc, ← sq, one_mul]⟩
/-- `innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ` satisfies `SatisfiesInfSupWith 1`. -/
theorem satisfiesInfSupWith_innerSL : (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).SatisfiesInfSupWith 1 :=
  ContinuousLinearMap.satisfiesInfSupWith_iff.mpr
    ⟨zero_lt_one, fun u ↦ by rw [one_mul, innerSL_apply_norm]⟩
/-- `innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ` is adjoint-nondegenerate. -/
theorem isAdjointNondegenerate_innerSL :
    (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).IsAdjointNondegenerate :=
  ContinuousLinearMap.isAdjointNondegenerate_iff.mpr fun v hv ↦ by
    have h0 := hv v; rw [innerSL_apply_apply] at h0; exact inner_self_eq_zero.mp h0
variable [CompleteSpace U]
/-- For `b = innerSL ℝ`, `trialToTest` equals `ContinuousLinearMap.id ℝ U`. -/
theorem trialToTest_innerSL :
    trialToTest (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ U := by
  ext u; exact (eq_trialToTest_of_inner fun _ ↦ rfl).symm
/-- For `b = innerSL ℝ`, `trialToTestForm (innerSL ℝ)` equals `innerSL ℝ`. -/
theorem trialToTestForm_innerSL :
    trialToTestForm (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) = innerSL ℝ := by
  ext u₁ u₂; rw [trialToTestForm_apply, trialToTest_innerSL, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply]
end InnerSL

section InnerSLHilbert
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
@[grind =] lemma trialToTest_innerSL_apply (u : U) :
    trialToTest (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) u = u := by
  rw [trialToTest_innerSL, ContinuousLinearMap.id_apply]
@[grind =] lemma genRitzFunctional_innerSL (l : StrongDual ℝ U) (u : U) :
    genRitzFunctional (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) l u = ritzFunctional l u := by
  rw [genRitzFunctional_def, trialToTest_innerSL_apply]
/-- For `b = innerSL ℝ`, `pgSolution` equals `(rieszOp U).symm l`. -/
theorem pgSolution_innerSL {γ : ℝ} (hγ : (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).SatisfiesInfSupWith γ)
    (hnd : (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).IsAdjointNondegenerate) (l : StrongDual ℝ U) :
    pgSolution (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) hγ hnd l = (rieszOp U).symm l :=
  (eq_pgSolution hγ hnd (by ext v; rw [innerSL_apply_apply, rieszOp_symm_inner])).symm
/-- `pgSolution (innerSL ℝ) hγ hnd l` uniquely solves `∀ v : U, ⟪u*, v⟫_ℝ = l v`. -/
theorem pgSolution_innerSL_variational {γ : ℝ}
    (hγ : (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).SatisfiesInfSupWith γ)
    (hnd : (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).IsAdjointNondegenerate) (l : StrongDual ℝ U) :
    (∀ v : U, ⟪pgSolution (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) hγ hnd l, v⟫_ℝ = l v) ∧
      ∀ u : U, (∀ v : U, ⟪u, v⟫_ℝ = l v) →
        u = pgSolution (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) hγ hnd l :=
  ⟨fun v ↦ apply_pgSolution_apply (innerSL ℝ) hγ hnd l v,
    fun _ hu ↦ eq_pgSolution_of_forall hγ hnd hu⟩
/-- Global minimizer characterization of `(rieszOp U).symm l` for `ritzFunctional l`. -/
theorem isMinOn_ritzFunctional_iff (l : StrongDual ℝ U) (u : U) :
    IsMinOn (ritzFunctional l) Set.univ u ↔ u = (rieszOp U).symm l := by
  rw [← (funext (genRitzFunctional_innerSL l) : genRitzFunctional (innerSL ℝ) l = _),
    isMinOn_genRitzFunctional_iff (satisfiesInfSupWith_innerSL U)
      (isAdjointNondegenerate_innerSL U), pgSolution_innerSL]
/-- Global minimizer characterization of `pgSolution (innerSL ℝ) hγ hnd l`. -/
theorem isMinOn_ritzFunctional_pgSolution_iff {γ : ℝ}
    (hγ : (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).SatisfiesInfSupWith γ)
    (hnd : (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ).IsAdjointNondegenerate) (l : StrongDual ℝ U) (u : U) :
    IsMinOn (ritzFunctional l) Set.univ u ↔
      u = pgSolution (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) hγ hnd l := by
  rw [isMinOn_ritzFunctional_iff, pgSolution_innerSL]
/-- Existence and uniqueness of the global minimizer of `ritzFunctional l` over `U`. -/
theorem existsUnique_isMinOn_ritzFunctional (l : StrongDual ℝ U) :
    ∃! u : U, IsMinOn (ritzFunctional l) Set.univ u :=
  ⟨(rieszOp U).symm l, (isMinOn_ritzFunctional_iff l _).mpr rfl,
    fun _ hu ↦ (isMinOn_ritzFunctional_iff l _).mp hu⟩
end InnerSLHilbert
section SymmetricCoercive
section NormedCoercive
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
/-- Any bilinear form with `α * ‖u‖ ^ 2 ≤ b u u` (`0 < α`) satisfies `SatisfiesInfSupWith α`. -/
theorem satisfiesInfSupWith_of_isCoercive {b : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u : U, α * ‖u‖ ^ 2 ≤ b u u) : b.SatisfiesInfSupWith α := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨hα, fun u ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · rw [← hu0, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (calc α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
      _ ≤ b u u := hcoer u
      _ ≤ ‖b u u‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖b u‖ * ‖u‖ := (b u).le_opNorm u) hupos
/-- Every coercive continuous bilinear form on a normed space is adjoint-nondegenerate. -/
theorem isAdjointNondegenerate_of_isCoercive {b : U →L[ℝ] U →L[ℝ] ℝ} (hb : IsCoercive b) :
    b.IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]; obtain ⟨α, hα, hcoer⟩ := hb; intro v hv
  have hle : α * ‖v‖ ^ 2 ≤ 0 := by simpa only [hv v, mul_assoc, ← sq] using hcoer v
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (le_of_mul_le_mul_left (by simpa only [mul_zero] using hle) hα) (sq_nonneg _)))
end NormedCoercive

section HilbertCoercive
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
/-- If the Hilbert inner product on `U` equals `b`, then `b = innerSL ℝ`. -/
theorem eq_innerSL_of_inner_eq_bilin {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hinner : ∀ v₁ v₂ : U, ⟪v₁, v₂⟫_ℝ = b v₁ v₂) : b = innerSL ℝ := by
  ext v₁ v₂; exact (hinner v₁ v₂).symm
variable [CompleteSpace U]
/-- When `⟪v₁, v₂⟫_ℝ = b v₁ v₂`, `trialToTest`, `genRitzFunctional`, and `pgSolution` for `b` agree
with the Hilbert Ritz objects `(id, b.dirichletEnergy, ritzFunctional, (rieszOp U).symm,
hb.solutionOfFunctional)`. -/
theorem traditionalRitz_of_inner_eq_bilin {b : U →L[ℝ] U →L[ℝ] ℝ} (hb : IsCoercive b)
    (hinner : ∀ v₁ v₂ : U, ⟪v₁, v₂⟫_ℝ = b v₁ v₂) :
    trialToTest b = ContinuousLinearMap.id ℝ U ∧
      (∀ (l : StrongDual ℝ U) (u : U),
        genRitzFunctional b l u = b.dirichletEnergy l u ∧
          genRitzFunctional b l u = ritzFunctional l u) ∧
      ∀ {γ : ℝ} (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
        (l : StrongDual ℝ U), pgSolution b hγ hnd l = (rieszOp U).symm l ∧
          pgSolution b hγ hnd l = hb.solutionOfFunctional l := by
  have hbeq := eq_innerSL_of_inner_eq_bilin hinner
  refine ⟨by rw [hbeq, trialToTest_innerSL], fun l u ↦
      ⟨by rw [hbeq, genRitzFunctional_innerSL, ritzFunctional_eq_dirichletEnergy],
       by rw [hbeq, genRitzFunctional_innerSL]⟩,
    fun hγ hnd l ↦ ⟨(eq_pgSolution hγ hnd (by ext v; rw [← hinner, rieszOp_symm_inner])).symm,
      (eq_pgSolution_of_forall hγ hnd (fun v ↦ hb.apply_solutionOfFunctional_eq l v)).symm⟩⟩
/-- For coercive `b` on a real Hilbert space `U`, `pgSolution b hγ hnd l` equals
`hb.solutionOfFunctional l`. -/
theorem pgSolution_eq_solutionOfFunctional {b : U →L[ℝ] U →L[ℝ] ℝ} (hb : IsCoercive b)
    {γ : ℝ} (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ U) :
    pgSolution b hγ hnd l = hb.solutionOfFunctional l :=
  (eq_pgSolution_of_forall hγ hnd (fun v ↦ hb.apply_solutionOfFunctional_eq l v)).symm
/-- Global minimizer characterization of `hb.solutionOfFunctional l` for `b.dirichletEnergy l`. -/
theorem isMinOn_dirichletEnergy_iff_of_symm {b : U →L[ℝ] U →L[ℝ] ℝ} (hb : IsCoercive b)
    (hsymm : ∀ x y : U, b x y = b y x) (l : StrongDual ℝ U) (u : U) :
    IsMinOn (b.dirichletEnergy l) Set.univ u ↔ u = hb.solutionOfFunctional l := by
  have hcomplete : CompleteSpace (⊤ : Submodule ℝ U) := isClosed_univ.completeSpace_coe
  have heq : (hb.galerkinSolution (⊤ : Submodule ℝ U) l : U) = hb.solutionOfFunctional l :=
    hb.eq_solutionOfFunctional fun _ ↦
      hb.apply_galerkinSolution_eq (⊤ : Submodule ℝ U) l Submodule.mem_top
  constructor
  · intro hmin; have hle := hmin (Set.mem_univ (hb.solutionOfFunctional l))
    have hmin_gal := hb.dirichletEnergy_galerkinSolution_le (⊤ : Submodule ℝ U) hsymm l
      (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ U))
    rw [heq] at hmin_gal; rw [← heq]
    exact (hb.dirichletEnergy_eq_galerkinSolution_iff (⊤ : Submodule ℝ U) hsymm l
      Submodule.mem_top).mp (by rw [heq]; exact le_antisymm hle hmin_gal)
  · rintro rfl w -; rw [← heq]
    exact hb.dirichletEnergy_galerkinSolution_le (⊤ : Submodule ℝ U) hsymm l Submodule.mem_top
end HilbertCoercive

/-- The `b`-energy Hilbert space of a symmetric coercive form `b : U →L[ℝ] U →L[ℝ] ℝ`. -/
@[ext] structure BilinEnergySpace {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (b : U →L[ℝ] U →L[ℝ] ℝ) (hb : IsCoercive b) (hsymm : ∀ x y : U, b x y = b y x) where
  /-- The underlying element of `U`. -/
  toSpace : U

namespace BilinEnergySpace
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {b : U →L[ℝ] U →L[ℝ] ℝ} {hb : IsCoercive b} {hsymm : ∀ x y : U, b x y = b y x}
instance : Zero (BilinEnergySpace b hb hsymm) := ⟨⟨0⟩⟩
instance : Add (BilinEnergySpace b hb hsymm) := ⟨fun x y ↦ ⟨x.toSpace + y.toSpace⟩⟩
instance : Neg (BilinEnergySpace b hb hsymm) := ⟨fun x ↦ ⟨-x.toSpace⟩⟩
instance : Sub (BilinEnergySpace b hb hsymm) := ⟨fun x y ↦ ⟨x.toSpace - y.toSpace⟩⟩
instance : SMul ℕ (BilinEnergySpace b hb hsymm) := ⟨fun n x ↦ ⟨n • x.toSpace⟩⟩
instance : SMul ℤ (BilinEnergySpace b hb hsymm) := ⟨fun n x ↦ ⟨n • x.toSpace⟩⟩
instance : SMul ℝ (BilinEnergySpace b hb hsymm) := ⟨fun c x ↦ ⟨c • x.toSpace⟩⟩
@[simp] theorem toSpace_zero : (0 : BilinEnergySpace b hb hsymm).toSpace = 0 := by rfl
@[simp] theorem toSpace_add (x y : BilinEnergySpace b hb hsymm) :
    (x + y).toSpace = x.toSpace + y.toSpace := by rfl
@[simp] theorem toSpace_neg (x : BilinEnergySpace b hb hsymm) : (-x).toSpace = -x.toSpace := by rfl
@[simp] theorem toSpace_sub (x y : BilinEnergySpace b hb hsymm) :
    (x - y).toSpace = x.toSpace - y.toSpace := by rfl
@[simp] theorem toSpace_smul (c : ℝ) (x : BilinEnergySpace b hb hsymm) :
    (c • x).toSpace = c • x.toSpace := by rfl
/-- Injectivity of `BilinEnergySpace.toSpace`. -/
theorem toSpace_injective : Function.Injective (BilinEnergySpace.toSpace (b := b) (hb := hb)
    (hsymm := hsymm)) := fun _ _ h ↦ BilinEnergySpace.ext h
instance instAddCommGroup : AddCommGroup (BilinEnergySpace b hb hsymm) :=
  fast_instance% toSpace_injective.addCommGroup _ toSpace_zero toSpace_add toSpace_neg toSpace_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleReal : Module ℝ (BilinEnergySpace b hb hsymm) :=
  fast_instance% toSpace_injective.module ℝ
    { toFun := toSpace, map_zero' := toSpace_zero, map_add' := toSpace_add } toSpace_smul
/-- Inner-product core on `BilinEnergySpace b hb hsymm` induced by `b`. -/
@[instance_reducible, expose] def innerCore :
    InnerProductSpace.Core ℝ (BilinEnergySpace b hb hsymm) where
  inner x y := b x.toSpace y.toSpace
  conj_inner_symm _ _ := by simp only [conj_trivial, hsymm]
  re_inner_nonneg x := by rw [RCLike.re_to_real]; exact hb.apply_self_nonneg x.toSpace
  definite x hx := by
    obtain ⟨α, hα, hcoer⟩ := hb; have h0 : b x.toSpace x.toSpace = 0 := hx
    have hle : α * ‖x.toSpace‖ ^ 2 ≤ 0 := by simpa only [h0, mul_assoc, ← sq] using hcoer x.toSpace
    exact toSpace_injective (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (le_of_mul_le_mul_left (by simpa only [mul_zero] using hle) hα) (sq_nonneg _))))
  add_left x y z := by change b (x.toSpace + y.toSpace) z.toSpace = _; simp [add_apply]
  smul_left x y r := by change b (r • x.toSpace) y.toSpace = _; simp [smul_apply, smul_eq_mul]
instance instNormedAddCommGroup : NormedAddCommGroup (BilinEnergySpace b hb hsymm) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)
instance instInnerProductSpace : InnerProductSpace ℝ (BilinEnergySpace b hb hsymm) :=
  InnerProductSpace.ofCore innerCore.toCore
/-- Exact inner-product identity `⟪x, y⟫_ℝ = b x.toSpace y.toSpace` on `BilinEnergySpace`. -/
theorem inner_eq (x y : BilinEnergySpace b hb hsymm) : ⟪x, y⟫_ℝ = b x.toSpace y.toSpace := by rfl
/-- Squared energy norm `‖x‖ ^ 2 = b x.toSpace x.toSpace`. -/
theorem norm_sq_eq (x : BilinEnergySpace b hb hsymm) : ‖x‖ ^ 2 = b x.toSpace x.toSpace := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
/-- Continuity upper bound `‖x‖ ≤ √‖b‖ * ‖x.toSpace‖`. -/
theorem norm_le_sqrt_opNorm_mul (x : BilinEnergySpace b hb hsymm) :
    ‖x‖ ≤ Real.sqrt ‖b‖ * ‖x.toSpace‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq, mul_pow, Real.sq_sqrt (norm_nonneg b)]
  calc b x.toSpace x.toSpace ≤ ‖b x.toSpace x.toSpace‖ := by
        rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖b‖ * ‖x.toSpace‖ * ‖x.toSpace‖ := b.le_opNorm₂ x.toSpace x.toSpace
    _ = ‖b‖ * ‖x.toSpace‖ ^ 2 := by ring
/-- Coercive lower comparison `‖x.toSpace‖ ≤ (√α)⁻¹ * ‖x‖`. -/
theorem norm_toSpace_le_inv_sqrt_mul {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u : U, α * ‖u‖ * ‖u‖ ≤ b u u) (x : BilinEnergySpace b hb hsymm) :
    ‖x.toSpace‖ ≤ (Real.sqrt α)⁻¹ * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt hα.le, norm_sq_eq, inv_mul_eq_div, le_div_iff₀ hα, mul_comm]
  simpa only [mul_assoc, ← sq] using hcoer x.toSpace
end BilinEnergySpace

section EnergyEquiv
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
/-- Continuous linear equivalence between `BilinEnergySpace b hb hsymm` and `U`. -/
def bilinEnergyEquiv (b : U →L[ℝ] U →L[ℝ] ℝ) (hb : IsCoercive b)
    (hsymm : ∀ x y : U, b x y = b y x) : BilinEnergySpace b hb hsymm ≃L[ℝ] U :=
  let toL : BilinEnergySpace b hb hsymm →L[ℝ] U := LinearMap.mkContinuous
    { toFun := BilinEnergySpace.toSpace, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt hb.choose)⁻¹
    (BilinEnergySpace.norm_toSpace_le_inv_sqrt_mul hb.choose_spec.1 hb.choose_spec.2)
  let invL : U →L[ℝ] BilinEnergySpace b hb hsymm := LinearMap.mkContinuous
    { toFun := BilinEnergySpace.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt ‖b‖) fun u ↦ by
      change ‖(⟨u⟩ : BilinEnergySpace b hb hsymm)‖ ≤ Real.sqrt ‖b‖ * ‖u‖
      exact BilinEnergySpace.norm_le_sqrt_opNorm_mul ⟨u⟩
  ContinuousLinearEquiv.equivOfInverse toL invL (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp, grind =] theorem bilinEnergyEquiv_apply {b : U →L[ℝ] U →L[ℝ] ℝ} {hb : IsCoercive b}
    {hsymm : ∀ x y : U, b x y = b y x} (x : BilinEnergySpace b hb hsymm) :
    bilinEnergyEquiv b hb hsymm x = x.toSpace := by rfl
@[simp, grind =] theorem bilinEnergyEquiv_symm_apply {b : U →L[ℝ] U →L[ℝ] ℝ} {hb : IsCoercive b}
    {hsymm : ∀ x y : U, b x y = b y x} (u : U) :
    (bilinEnergyEquiv b hb hsymm).symm u = ⟨u⟩ := by rfl
instance BilinEnergySpace.instCompleteSpace [CompleteSpace U] {b : U →L[ℝ] U →L[ℝ] ℝ}
    {hb : IsCoercive b} {hsymm : ∀ x y : U, b x y = b y x} :
    CompleteSpace (BilinEnergySpace b hb hsymm) :=
  completeSpace_of_cle (bilinEnergyEquiv b hb hsymm)
instance BilinEnergySpace.instNontrivial [Nontrivial U] {b : U →L[ℝ] U →L[ℝ] ℝ}
    {hb : IsCoercive b} {hsymm : ∀ x y : U, b x y = b y x} :
    Nontrivial (BilinEnergySpace b hb hsymm) :=
  (bilinEnergyEquiv b hb hsymm).symm.injective.nontrivial
/-- The bilinear form `b` transported onto `BilinEnergySpace b hb hsymm`. -/
def bilinEnergyForm (b : U →L[ℝ] U →L[ℝ] ℝ) (hb : IsCoercive b)
    (hsymm : ∀ x y : U, b x y = b y x) :
    BilinEnergySpace b hb hsymm →L[ℝ] BilinEnergySpace b hb hsymm →L[ℝ] ℝ :=
  b.bilinearComp (bilinEnergyEquiv b hb hsymm).toContinuousLinearMap
    (bilinEnergyEquiv b hb hsymm).toContinuousLinearMap
@[simp, grind =] theorem bilinEnergyForm_apply {b : U →L[ℝ] U →L[ℝ] ℝ} {hb : IsCoercive b}
    {hsymm : ∀ x y : U, b x y = b y x} (x y : BilinEnergySpace b hb hsymm) :
    bilinEnergyForm b hb hsymm x y = b x.toSpace y.toSpace := by
  change b (bilinEnergyEquiv b hb hsymm x) (bilinEnergyEquiv b hb hsymm y) = _
  rw [bilinEnergyEquiv_apply, bilinEnergyEquiv_apply]
/-- Transported onto `BilinEnergySpace b hb hsymm`, `bilinEnergyForm` equals `innerSL ℝ`. -/
theorem bilinEnergyForm_eq_innerSL (b : U →L[ℝ] U →L[ℝ] ℝ) (hb : IsCoercive b)
    (hsymm : ∀ x y : U, b x y = b y x) : bilinEnergyForm b hb hsymm = innerSL ℝ := by
  ext x y; rw [bilinEnergyForm_apply, innerSL_apply_apply, BilinEnergySpace.inner_eq]
/-- In `BilinEnergySpace b hb hsymm`, `trialToTest` equals the identity. -/
theorem trialToTest_bilinEnergyForm [CompleteSpace U] (b : U →L[ℝ] U →L[ℝ] ℝ)
    (hb : IsCoercive b) (hsymm : ∀ x y : U, b x y = b y x) :
    trialToTest (bilinEnergyForm b hb hsymm) =
      ContinuousLinearMap.id ℝ (BilinEnergySpace b hb hsymm) := by
  rw [bilinEnergyForm_eq_innerSL, trialToTest_innerSL]
/-- In `BilinEnergySpace b hb hsymm`, `genRitzFunctional` agrees with `b.dirichletEnergy` and
`ritzFunctional`. -/
theorem genRitzFunctional_bilinEnergyForm [CompleteSpace U] (b : U →L[ℝ] U →L[ℝ] ℝ)
    (hb : IsCoercive b) (hsymm : ∀ x y : U, b x y = b y x) (l : StrongDual ℝ U)
    (x : BilinEnergySpace b hb hsymm) :
    genRitzFunctional (bilinEnergyForm b hb hsymm)
        (l.comp (bilinEnergyEquiv b hb hsymm).toContinuousLinearMap) x =
      b.dirichletEnergy l x.toSpace ∧
      genRitzFunctional (bilinEnergyForm b hb hsymm)
          (l.comp (bilinEnergyEquiv b hb hsymm).toContinuousLinearMap) x =
        ritzFunctional (l.comp (bilinEnergyEquiv b hb hsymm).toContinuousLinearMap) x := by
  rw [bilinEnergyForm_eq_innerSL, genRitzFunctional_innerSL, ritzFunctional_def,
    BilinEnergySpace.norm_sq_eq, ContinuousLinearMap.dirichletEnergy_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, bilinEnergyEquiv_apply]
  exact ⟨rfl, rfl⟩
end EnergyEquiv
section EnergyEquivHilbert
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
/-- Solving in `BilinEnergySpace b hb hsymm` recovers `hb.solutionOfFunctional l` in `U`. -/
theorem pgSolution_bilinEnergyForm_toSpace (b : U →L[ℝ] U →L[ℝ] ℝ) (hb : IsCoercive b)
    (hsymm : ∀ x y : U, b x y = b y x) {γ : ℝ}
    (hγ : (bilinEnergyForm b hb hsymm).SatisfiesInfSupWith γ)
    (hnd : (bilinEnergyForm b hb hsymm).IsAdjointNondegenerate) (l : StrongDual ℝ U) :
    (pgSolution (bilinEnergyForm b hb hsymm) hγ hnd
      (l.comp (bilinEnergyEquiv b hb hsymm).toContinuousLinearMap)).toSpace =
      hb.solutionOfFunctional l := hb.eq_solutionOfFunctional fun v ↦ by
  simpa only [bilinEnergyForm_apply, bilinEnergyEquiv_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, bilinEnergyEquiv_apply] using
    apply_pgSolution_apply (bilinEnergyForm b hb hsymm) hγ hnd
      (l.comp (bilinEnergyEquiv b hb hsymm).toContinuousLinearMap)
      ((bilinEnergyEquiv b hb hsymm).symm v)
end EnergyEquivHilbert
end SymmetricCoercive

section Poisson1DWeak
/-- Symmetry of the 1D Dirichlet gradient form `TauCeti.W1p0.dirichletForm volume Ω₁`. -/
theorem dirichletForm_symm (u v : TauCeti.W1p0 volume Ω₁ 2) :
    TauCeti.W1p0.dirichletForm volume Ω₁ u v = TauCeti.W1p0.dirichletForm volume Ω₁ v u := by
  rw [TauCeti.W1p0.dirichletForm_apply, TauCeti.W1p0.dirichletForm_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
/-- Linear isometric equivalence between the `dirichletForm`-energy space and `DirichletH10`. -/
def bilinEnergySpaceDirichletFormIso :
    BilinEnergySpace (TauCeti.W1p0.dirichletForm volume Ω₁) isCoercive_dirichletForm
      dirichletForm_symm ≃ₗᵢ[ℝ] DirichletH10 where
  toFun x := ⟨x.toSpace⟩; invFun u := ⟨u.toW1p0⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), BilinEnergySpace.norm_sq_eq,
      DirichletH10.norm_sq_eq]
    exact (TauCeti.W1p0.dirichletForm_apply_self x.toSpace).symm
@[simp, grind =] theorem bilinEnergySpaceDirichletFormIso_apply (x : BilinEnergySpace
    (TauCeti.W1p0.dirichletForm volume Ω₁) isCoercive_dirichletForm dirichletForm_symm) :
    bilinEnergySpaceDirichletFormIso x = ⟨x.toSpace⟩ := by rfl
/-- On `DirichletH10` with forcing `dirichletH10Forcing f`, the Traditional Ritz solution equals
`dirichletH2ToH10L (negSecondDerivCLE.symm f)` and minimizes `ritzFunctional`. -/
theorem weakPoisson_solution_eq_dirichletH2ToH10L (f : UnitIntervalL2) :
    let uStar := pgSolution (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
      (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
      (dirichletH10Forcing f)
    uStar = dirichletH2ToH10L (negSecondDerivCLE.symm f) ∧
      IsMinOn (ritzFunctional (dirichletH10Forcing f)) Set.univ uStar :=
  ⟨(eq_pgSolution_of_forall _ _ fun v ↦ by
      rw [innerSL_apply_apply, ← inner_negSecondDerivL_value_eq_inner_dirichletH10 _ v,
        negSecondDerivL_negSecondDerivCLE_symm f, dirichletH10Forcing_apply]).symm,
    (isMinOn_ritzFunctional_pgSolution_iff _ _ (dirichletH10Forcing f) _).mpr rfl⟩
/-- Even for `diracHalfH10 ∉ L²(0, 1)`, the Traditional Ritz solution on `DirichletH10` exists
uniquely and minimizes `ritzFunctional diracHalfH10`. -/
theorem weakPoisson_diracHalf_solution :
    ∃! uStar : DirichletH10, (∀ v : DirichletH10, ⟪uStar, v⟫_ℝ = diracHalfH10 v) ∧
      IsMinOn (ritzFunctional diracHalfH10) Set.univ uStar :=
  ⟨pgSolution (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
      (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
      diracHalfH10,
    ⟨fun v ↦ apply_pgSolution_apply (innerSL ℝ) _ _ diracHalfH10 v,
      (isMinOn_ritzFunctional_pgSolution_iff _ _ diracHalfH10 _).mpr rfl⟩,
    fun _ hu ↦ eq_pgSolution_of_forall _ _ hu.1⟩
end Poisson1DWeak
end TraditionalRitzMethod

/-! ### 2. Strong Formulation (Section 2.4(b)) -/

section StrongFormulation
section StrongBilinBasic
variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- The strong variational bilinear form `b(u, v) := ⟪A u, v⟫_ℝ` for `A : U →L[ℝ] V`. -/
def strongBilin (A : U →L[ℝ] V) : U →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
lemma strongBilin_def (A : U →L[ℝ] V) : strongBilin A = (innerSL ℝ).comp A := by rfl
@[simp, grind =] lemma strongBilin_apply (A : U →L[ℝ] V) (u : U) (v : V) :
    strongBilin A u v = ⟪A u, v⟫_ℝ := by rfl
@[simp, grind =] theorem norm_strongBilin_apply (A : U →L[ℝ] V) (u : U) :
    ‖strongBilin A u‖ = ‖A u‖ := by
  rw [strongBilin_def, ContinuousLinearMap.comp_apply, innerSL_apply_norm]
/-- Density of the range of `A` implies adjoint nondegeneracy of `strongBilin A`. -/
theorem isAdjointNondegenerate_strongBilin_of_denseRange {A : U →L[ℝ] V}
    (hdense : DenseRange A) : (strongBilin A).IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]; intro v hv
  have hzero : (fun y : V ↦ ⟪y, v⟫_ℝ) = (fun _ : V ↦ (0 : ℝ)) := hdense.equalizer
    ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).flip v).continuous continuous_const (by ext u; exact hv u)
  exact inner_self_eq_zero.mp (congrFun hzero v)
/-- Surjectivity of `A` implies adjoint nondegeneracy of `strongBilin A`. -/
theorem isAdjointNondegenerate_strongBilin_of_surjective {A : U →L[ℝ] V}
    (hsurj : Function.Surjective A) : (strongBilin A).IsAdjointNondegenerate :=
  isAdjointNondegenerate_strongBilin_of_denseRange hsurj.denseRange
variable [CompleteSpace V]
/-- Unconditionally, `trialToTest (strongBilin A) = A`. -/
theorem trialToTest_strongBilin (A : U →L[ℝ] V) : trialToTest (strongBilin A) = A := by
  ext u; exact (eq_trialToTest_of_inner fun _ ↦ rfl).symm
@[grind =] lemma trialToTest_strongBilin_apply (A : U →L[ℝ] V) (u : U) :
    trialToTest (strongBilin A) u = A u := by rw [trialToTest_strongBilin]
@[grind =] theorem trialToTestForm_strongBilin_apply (A : U →L[ℝ] V) (u₁ u₂ : U) :
    trialToTestForm (strongBilin A) u₁ u₂ = ⟪A u₁, A u₂⟫_ℝ := by
  rw [trialToTestForm_apply, trialToTest_strongBilin_apply, trialToTest_strongBilin_apply]
@[grind =] theorem genRitzFunctional_strongBilin (A : U →L[ℝ] V) (l : StrongDual ℝ V)
    (u : U) : genRitzFunctional (strongBilin A) l u = (1 / 2 : ℝ) * ‖A u‖ ^ 2 - l (A u) := by
  rw [genRitzFunctional_apply, trialToTest_strongBilin_apply]
/-- On a Hilbert codomain `V`, `(strongBilin A).IsAdjointNondegenerate ↔ DenseRange A`. -/
theorem isAdjointNondegenerate_strongBilin_iff_denseRange (A : U →L[ℝ] V) :
    (strongBilin A).IsAdjointNondegenerate ↔ DenseRange A := by
  refine ⟨fun hnd ↦ ?_, isAdjointNondegenerate_strongBilin_of_denseRange⟩
  have horth : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    exact (ContinuousLinearMap.isAdjointNondegenerate_iff.mp hnd) v fun u ↦
      (Submodule.mem_orthogonal (LinearMap.range A.toLinearMap) v).mp hv (A u) ⟨u, rfl⟩
  rw [DenseRange, show Set.range A = (LinearMap.range A.toLinearMap : Set V) from rfl]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    ((Submodule.topologicalClosure_eq_top_iff).mpr horth)
end StrongBilinBasic

section StrongBilinWellPosed
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Equivalence `(strongBilin A).SatisfiesInfSupWith γ ↔ 0 < γ ∧ ∀ u, γ * ‖u‖ ≤ ‖A u‖`. -/
theorem satisfiesInfSupWith_strongBilin_iff {A : U →L[ℝ] V} {γ : ℝ} :
    (strongBilin A).SatisfiesInfSupWith γ ↔ 0 < γ ∧ ∀ u : U, γ * ‖u‖ ≤ ‖A u‖ := by
  simp only [ContinuousLinearMap.satisfiesInfSupWith_iff, norm_strongBilin_apply]
/-- Trial inf–sup stability of `strongBilin A` from `∀ u, γ * ‖u‖ ≤ ‖A u‖` (`0 < γ`). -/
theorem satisfiesInfSupWith_strongBilin {A : U →L[ℝ] V} {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ u : U, γ * ‖u‖ ≤ ‖A u‖) : (strongBilin A).SatisfiesInfSupWith γ :=
  satisfiesInfSupWith_strongBilin_iff.mpr ⟨hγ, hbound⟩
end StrongBilinWellPosed

section HilbertStrong
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
/-- Under `γ * ‖u‖ ≤ ‖A u‖` and `DenseRange A`, `A (pgSolution (strongBilin A) ... l) =
(rieszOp V).symm l`. -/
theorem apply_pgSolution_strongBilin {A : U →L[ℝ] V} {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ u : U, γ * ‖u‖ ≤ ‖A u‖) (hdense : DenseRange A) (l : StrongDual ℝ V) :
    A (pgSolution (strongBilin A) (satisfiesInfSupWith_strongBilin hγ hbound)
      (isAdjointNondegenerate_strongBilin_of_denseRange hdense) l) = (rieszOp V).symm l := by
  apply (rieszOp V).injective; ext v
  rw [rieszOp_apply_apply, LinearIsometryEquiv.apply_symm_apply, ← strongBilin_apply]
  exact apply_pgSolution_apply (strongBilin A) _ _ l v
/-- Unique solvability of `∀ v : V, ⟪A u, v⟫_ℝ = l v` under bounded-below `γ * ‖u‖ ≤ ‖A u‖` and
`DenseRange A`. -/
theorem existsUnique_strong_pg {A : U →L[ℝ] V} {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ u : U, γ * ‖u‖ ≤ ‖A u‖) (hdense : DenseRange A) (l : StrongDual ℝ V) :
    ∃! u : U, ∀ v : V, ⟪A u, v⟫_ℝ = l v :=
  existsUnique_pg_variational (strongBilin A) (satisfiesInfSupWith_strongBilin hγ hbound)
    (isAdjointNondegenerate_strongBilin_of_denseRange hdense) l
/-- Global minimizer characterization of `pgSolution` for `u ↦ (1 / 2) * ‖A u‖ ^ 2 - l (A u)`. -/
theorem isMinOn_genRitzFunctional_strongBilin_iff {A : U →L[ℝ] V} {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ u : U, γ * ‖u‖ ≤ ‖A u‖) (hdense : DenseRange A) (l : StrongDual ℝ V) (u : U) :
    IsMinOn (fun w : U ↦ (1 / 2 : ℝ) * ‖A w‖ ^ 2 - l (A w)) Set.univ u ↔
      u = pgSolution (strongBilin A) (satisfiesInfSupWith_strongBilin hγ hbound)
        (isAdjointNondegenerate_strongBilin_of_denseRange hdense) l := by
  rw [show (fun w : U ↦ (1 / 2 : ℝ) * ‖A w‖ ^ 2 - l (A w)) = genRitzFunctional (strongBilin A) l
    from (funext (genRitzFunctional_strongBilin A l)).symm]
  exact isMinOn_genRitzFunctional_iff (satisfiesInfSupWith_strongBilin hγ hbound)
    (isAdjointNondegenerate_strongBilin_of_denseRange hdense)
/-- Existence and uniqueness of the global minimizer of `u ↦ (1 / 2) * ‖A u‖ ^ 2 - l (A u)`. -/
theorem existsUnique_isMinOn_genRitzFunctional_strongBilin {A : U →L[ℝ] V} {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ u : U, γ * ‖u‖ ≤ ‖A u‖) (hdense : DenseRange A) (l : StrongDual ℝ V) :
    ∃! u : U, IsMinOn (fun w : U ↦ (1 / 2 : ℝ) * ‖A w‖ ^ 2 - l (A w)) Set.univ u := by
  rw [show (fun w : U ↦ (1 / 2 : ℝ) * ‖A w‖ ^ 2 - l (A w)) = genRitzFunctional (strongBilin A) l
    from (funext (genRitzFunctional_strongBilin A l)).symm]
  exact existsUnique_isMinOn_genRitzFunctional (strongBilin A)
    (satisfiesInfSupWith_strongBilin hγ hbound)
    (isAdjointNondegenerate_strongBilin_of_denseRange hdense) l
end HilbertStrong

section OperatorGraphSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- The closed graph submodule of `A : H →ₗ.[ℝ] V` in `WithLp 2 (H × V)`. -/
def operatorGraphSubmodule (A : H →ₗ.[ℝ] V) : ClosedSubmodule ℝ (WithLp 2 (H × V)) :=
  let s := A.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℝ H V).toLinearMap
  ⟨s.topologicalClosure, s.isClosed_topologicalClosure⟩
/-- Characterization of `operatorGraphSubmodule A` as a topological closure. -/
theorem operatorGraphSubmodule_coe (A : H →ₗ.[ℝ] V) :
    ((operatorGraphSubmodule A : Submodule ℝ (WithLp 2 (H × V))) : Set (WithLp 2 (H × V))) =
      closure (A.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℝ H V).toLinearMap :
        Set (WithLp 2 (H × V))) := Submodule.topologicalClosure_coe _
/-- The Hilbert graph space of `A : H →ₗ.[ℝ] V`, realized inside `WithLp 2 (H × V)`. -/
@[ext] structure OperatorGraphHilbert (A : H →ₗ.[ℝ] V) where
  /-- The underlying pair in `WithLp 2 (H × V)`. -/
  toWithLp : WithLp 2 (H × V)
  /-- Membership in the closed graph submodule. -/
  mem_graphClosure : toWithLp ∈ operatorGraphSubmodule A
namespace OperatorGraphHilbert
variable {A : H →ₗ.[ℝ] V}
instance : Zero (OperatorGraphHilbert A) := ⟨⟨0, (operatorGraphSubmodule A).zero_mem⟩⟩
instance : Add (OperatorGraphHilbert A) := ⟨fun x y ↦ ⟨x.toWithLp + y.toWithLp,
  (operatorGraphSubmodule A).add_mem x.mem_graphClosure y.mem_graphClosure⟩⟩
instance : Neg (OperatorGraphHilbert A) :=
  ⟨fun x ↦ ⟨-x.toWithLp, (operatorGraphSubmodule A).neg_mem x.mem_graphClosure⟩⟩
instance : Sub (OperatorGraphHilbert A) := ⟨fun x y ↦ ⟨x.toWithLp - y.toWithLp,
  (operatorGraphSubmodule A).sub_mem x.mem_graphClosure y.mem_graphClosure⟩⟩
instance : SMul ℕ (OperatorGraphHilbert A) := ⟨fun n x ↦ ⟨n • x.toWithLp,
  (operatorGraphSubmodule A).toAddSubmonoid.nsmul_mem x.mem_graphClosure n⟩⟩
instance : SMul ℤ (OperatorGraphHilbert A) := ⟨fun n x ↦ ⟨n • x.toWithLp,
  (operatorGraphSubmodule A).toAddSubgroup.zsmul_mem x.mem_graphClosure n⟩⟩
instance : SMul ℝ (OperatorGraphHilbert A) :=
  ⟨fun c x ↦ ⟨c • x.toWithLp, (operatorGraphSubmodule A).smul_mem c x.mem_graphClosure⟩⟩
@[simp] theorem toWithLp_zero : (0 : OperatorGraphHilbert A).toWithLp = 0 := by rfl
@[simp] theorem toWithLp_add (x y : OperatorGraphHilbert A) :
    (x + y).toWithLp = x.toWithLp + y.toWithLp := by rfl
@[simp] theorem toWithLp_neg (x : OperatorGraphHilbert A) : (-x).toWithLp = -x.toWithLp := by rfl
@[simp] theorem toWithLp_sub (x y : OperatorGraphHilbert A) :
    (x - y).toWithLp = x.toWithLp - y.toWithLp := by rfl
@[simp] theorem toWithLp_smul (c : ℝ) (x : OperatorGraphHilbert A) :
    (c • x).toWithLp = c • x.toWithLp := by rfl
/-- Injectivity of `OperatorGraphHilbert.toWithLp`. -/
theorem toWithLp_injective : Function.Injective (OperatorGraphHilbert.toWithLp (A := A)) :=
  fun _ _ h ↦ OperatorGraphHilbert.ext h
instance instAddCommGroup : AddCommGroup (OperatorGraphHilbert A) :=
  fast_instance% toWithLp_injective.addCommGroup _ toWithLp_zero toWithLp_add toWithLp_neg
    toWithLp_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleReal : Module ℝ (OperatorGraphHilbert A) :=
  fast_instance% toWithLp_injective.module ℝ
    { toFun := toWithLp, map_zero' := toWithLp_zero, map_add' := toWithLp_add } toWithLp_smul
/-- Inner-product core on `OperatorGraphHilbert A` inherited from `WithLp 2 (H × V)`. -/
@[instance_reducible, expose] def innerCore :
    InnerProductSpace.Core ℝ (OperatorGraphHilbert A) where
  inner x y := ⟪x.toWithLp, y.toWithLp⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by rw [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite _ hx := toWithLp_injective (inner_self_eq_zero.mp hx)
  add_left x y z := by change ⟪x.toWithLp + y.toWithLp, z.toWithLp⟫_ℝ = _; rw [inner_add_left]
  smul_left x y r := by
    change ⟪r • x.toWithLp, y.toWithLp⟫_ℝ = _; rw [real_inner_smul_left, conj_trivial]
instance instNormedAddCommGroup : NormedAddCommGroup (OperatorGraphHilbert A) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)
instance instInnerProductSpace : InnerProductSpace ℝ (OperatorGraphHilbert A) :=
  InnerProductSpace.ofCore innerCore.toCore
/-- Exact norm equality `‖x.toWithLp‖ = ‖x‖` in `WithLp 2 (H × V)`. -/
theorem norm_toWithLp (x : OperatorGraphHilbert A) : ‖x.toWithLp‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
instance instCompleteSpace [CompleteSpace H] [CompleteSpace V] :
    CompleteSpace (OperatorGraphHilbert A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hsub : CompleteSpace (operatorGraphSubmodule A).toSubmodule :=
    (operatorGraphSubmodule A).isClosed.completeSpace_coe
  have hiso : Isometry (fun z : OperatorGraphHilbert A ↦
      (⟨z.toWithLp, z.mem_graphClosure⟩ : (operatorGraphSubmodule A).toSubmodule)) :=
    Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub]
      change ‖a.toWithLp - b.toWithLp‖ = ‖a - b‖; rw [← toWithLp_sub, norm_toWithLp]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hx)
  refine ⟨⟨v.1, v.2⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
  exact ⟨N, fun n hn ↦ by
    have hdist := hN n hn; rw [dist_eq_norm] at hdist ⊢
    change ‖(x n - ⟨v.1, v.2⟩).toWithLp‖ < ε at hdist; rwa [norm_toWithLp] at hdist⟩
/-- Continuous domain-value projection `OperatorGraphHilbert A →L[ℝ] H`. -/
def valL (A : H →ₗ.[ℝ] V) : OperatorGraphHilbert A →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (WithLp.ofLp x.toWithLp).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul, ← norm_toWithLp]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))
/-- Continuous operator-output projection `OperatorGraphHilbert A →L[ℝ] V`. -/
def opL (A : H →ₗ.[ℝ] V) : OperatorGraphHilbert A →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (WithLp.ofLp x.toWithLp).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul, ← norm_toWithLp]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _))
@[simp, grind =] theorem valL_apply (A : H →ₗ.[ℝ] V) (x : OperatorGraphHilbert A) :
    valL A x = (WithLp.ofLp x.toWithLp).1 := by rfl
@[simp, grind =] theorem opL_apply (A : H →ₗ.[ℝ] V) (x : OperatorGraphHilbert A) :
    opL A x = (WithLp.ofLp x.toWithLp).2 := by rfl
/-- Exact inner-product decomposition `⟪x, y⟫_ℝ = ⟪valL A x, valL A y⟫_ℝ + ⟪opL A x, opL A y⟫_ℝ`.
-/
theorem inner_eq (x y : OperatorGraphHilbert A) :
    ⟪x, y⟫_ℝ = ⟪valL A x, valL A y⟫_ℝ + ⟪opL A x, opL A y⟫_ℝ := by
  change ⟪x.toWithLp, y.toWithLp⟫_ℝ = _
  rw [WithLp.prod_inner_apply, valL_apply, valL_apply, opL_apply, opL_apply]
/-- Squared graph norm `‖x‖ ^ 2 = ‖valL A x‖ ^ 2 + ‖opL A x‖ ^ 2`. -/
theorem norm_sq_eq (x : OperatorGraphHilbert A) : ‖x‖ ^ 2 = ‖valL A x‖ ^ 2 + ‖opL A x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
/-- Canonical inclusion of `u : A.domain` into `OperatorGraphHilbert A` as `(u, A u)`. -/
def ofDomain (A : H →ₗ.[ℝ] V) (u : A.domain) : OperatorGraphHilbert A :=
  ⟨WithLp.toLp 2 ((u : H), A u), Submodule.le_topologicalClosure _ (by
    rw [Submodule.mem_comap]
    change (WithLp.prodContinuousLinearEquiv 2 ℝ H V) (WithLp.toLp 2 ((u : H), A u)) ∈ A.graph
    rw [WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_toLp]; exact A.mem_graph u)⟩
@[grind =] theorem valL_ofDomain (A : H →ₗ.[ℝ] V) (u : A.domain) :
    valL A (ofDomain A u) = (u : H) := by rfl
@[grind =] theorem opL_ofDomain (A : H →ₗ.[ℝ] V) (u : A.domain) :
    opL A (ofDomain A u) = A u := by rfl
private lemma mem_closure_graph_of_mem_graphClosure {p : WithLp 2 (H × V)}
    (hp : p ∈ operatorGraphSubmodule A) :
    p ∈ closure (A.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℝ H V).toLinearMap :
      Set (WithLp 2 (H × V))) := by rw [← operatorGraphSubmodule_coe A]; exact hp
/-- When `A` is closed, every element of `OperatorGraphHilbert A` comes from `A.domain`. -/
theorem exists_domain_of_isClosed (hA : A.IsClosed) (x : OperatorGraphHilbert A) :
    ∃ u : A.domain, x = ofDomain A u := by
  have hxcl := mem_closure_graph_of_mem_graphClosure x.mem_graphClosure
  have hclosed : IsClosed (A.graph.comap
      (WithLp.prodContinuousLinearEquiv 2 ℝ H V).toLinearMap : Set (WithLp 2 (H × V))) :=
    hA.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ H V).continuous
  rw [hclosed.closure_eq, SetLike.mem_coe, Submodule.mem_comap] at hxcl
  change (WithLp.prodContinuousLinearEquiv 2 ℝ H V) x.toWithLp ∈ A.graph at hxcl
  rw [WithLp.prodContinuousLinearEquiv_apply, A.mem_graph_iff] at hxcl
  obtain ⟨u, hu1, hu2⟩ := hxcl
  exact ⟨u, OperatorGraphHilbert.ext (WithLp.ofLp_injective 2 (Prod.ext hu1.symm hu2.symm))⟩
/-- Bounded-below estimates on `A.domain` pass to the closure `OperatorGraphHilbert A`. -/
theorem norm_valL_le_of_bounded_below {γ : ℝ}
    (hbound : ∀ u : A.domain, γ * ‖(u : H)‖ ≤ ‖A u‖) (x : OperatorGraphHilbert A) :
    γ * ‖valL A x‖ ≤ ‖opL A x‖ := by
  let S : Set (WithLp 2 (H × V)) := {p | γ * ‖(WithLp.ofLp p).1‖ ≤ ‖(WithLp.ofLp p).2‖}
  have hS : IsClosed S := by
    rw [show S = (fun p : WithLp 2 (H × V) ↦
        ‖(WithLp.ofLp p).2‖ - γ * ‖(WithLp.ofLp p).1‖) ⁻¹' Set.Ici 0 by ext p; simp [S, sub_nonneg]]
    exact isClosed_Ici.preimage ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H
      V).continuous).norm.sub (continuous_const.mul (continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H V).continuous).norm))
  simpa only [S, Set.mem_ofPred_eq, valL_apply, opL_apply] using
    (hS.closure_subset_iff.mpr fun p hp ↦ by
      rw [SetLike.mem_coe, Submodule.mem_comap] at hp
      change (WithLp.prodContinuousLinearEquiv 2 ℝ H V) p ∈ A.graph at hp
      rw [WithLp.prodContinuousLinearEquiv_apply, A.mem_graph_iff] at hp
      obtain ⟨u, hu1, hu2⟩ := hp
      change γ * ‖(WithLp.ofLp p).1‖ ≤ ‖(WithLp.ofLp p).2‖; rw [← hu1, ← hu2]; exact hbound u)
    (mem_closure_graph_of_mem_graphClosure x.mem_graphClosure)
/-- Inf–sup stability of `strongBilin (opL A)` on `OperatorGraphHilbert A`. -/
theorem satisfiesInfSupWith_strongBilin_opL {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ u : A.domain, γ * ‖(u : H)‖ ≤ ‖A u‖) :
    (strongBilin (opL A)).SatisfiesInfSupWith (γ / Real.sqrt (1 + γ ^ 2)) := by
  have hpos : 0 < γ / Real.sqrt (1 + γ ^ 2) := div_pos hγ (Real.sqrt_pos.mpr (by positivity))
  refine satisfiesInfSupWith_strongBilin hpos fun x ↦
    (sq_le_sq₀ (mul_nonneg hpos.le (norm_nonneg x)) (norm_nonneg _)).mp ?_
  have hxsq : γ ^ 2 * ‖valL A x‖ ^ 2 ≤ ‖opL A x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _))
      (norm_valL_le_of_bounded_below hbound x) 2
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), norm_sq_eq, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]; linarith
/-- Dense range of `A.toFun` implies dense range of `opL A`. -/
theorem denseRange_opL (hdense : Dense (LinearMap.range A.toFun : Set V)) : DenseRange (opL A) :=
  hdense.mono (by rintro _ ⟨u, rfl⟩; exact ⟨ofDomain A u, opL_ofDomain A u⟩)
/-- Adjoint nondegeneracy of `strongBilin (opL A)` from dense range of `A`. -/
theorem isAdjointNondegenerate_strongBilin_opL (hdense : Dense (LinearMap.range A.toFun : Set V)) :
    (strongBilin (opL A)).IsAdjointNondegenerate :=
  isAdjointNondegenerate_strongBilin_of_denseRange (denseRange_opL hdense)
/-- Well-posedness and unique minimization of the strong Ritz functional on
`OperatorGraphHilbert A`. -/
theorem existsUnique_isMinOn_strong_opL [CompleteSpace H] [CompleteSpace V] {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ u : A.domain, γ * ‖(u : H)‖ ≤ ‖A u‖)
    (hdense : Dense (LinearMap.range A.toFun : Set V)) (l : StrongDual ℝ V) :
    ∃! x : OperatorGraphHilbert A,
      IsMinOn (fun z : OperatorGraphHilbert A ↦ (1 / 2 : ℝ) * ‖opL A z‖ ^ 2 - l (opL A z))
        Set.univ x ∧ opL A x = (rieszOp V).symm l := by
  let hinf := satisfiesInfSupWith_strongBilin_opL hγ hbound
  let xStar := pgSolution (strongBilin (opL A)) hinf (isAdjointNondegenerate_strongBilin_opL hdense)
    l
  have hb := (satisfiesInfSupWith_strongBilin_iff.mp hinf).2
  exact ⟨xStar, ⟨(isMinOn_genRitzFunctional_strongBilin_iff hinf.pos hb (denseRange_opL hdense) l
      xStar).mpr rfl, apply_pgSolution_strongBilin hinf.pos hb (denseRange_opL hdense) l⟩,
    fun _ hx ↦ (isMinOn_genRitzFunctional_strongBilin_iff hinf.pos hb (denseRange_opL hdense) l
      _).mp hx.1⟩
end OperatorGraphHilbert
end OperatorGraphSpace

section Poisson1DStrong
/-- `H²(0, 1) ∩ H¹₀(0, 1)` equipped with `⟪u, v⟫_G = ⟪u, v⟫_{L²} + ⟪-u'', -v''⟫_{L²}`. -/
@[ext] structure DirichletH2OpGraph where
  /-- The underlying `DirichletH2` Sobolev element. -/
  toDirichletH2 : DirichletH2
namespace DirichletH2OpGraph
instance : Zero DirichletH2OpGraph := ⟨⟨0⟩⟩
instance : Add DirichletH2OpGraph := ⟨fun u v ↦ ⟨u.toDirichletH2 + v.toDirichletH2⟩⟩
instance : Neg DirichletH2OpGraph := ⟨fun u ↦ ⟨-u.toDirichletH2⟩⟩
instance : Sub DirichletH2OpGraph := ⟨fun u v ↦ ⟨u.toDirichletH2 - v.toDirichletH2⟩⟩
instance : SMul ℕ DirichletH2OpGraph := ⟨fun n u ↦ ⟨n • u.toDirichletH2⟩⟩
instance : SMul ℤ DirichletH2OpGraph := ⟨fun n u ↦ ⟨n • u.toDirichletH2⟩⟩
instance : SMul ℝ DirichletH2OpGraph := ⟨fun c u ↦ ⟨c • u.toDirichletH2⟩⟩
@[simp] theorem toDirichletH2_zero : (0 : DirichletH2OpGraph).toDirichletH2 = 0 := by rfl
@[simp] theorem toDirichletH2_add (u v : DirichletH2OpGraph) :
    (u + v).toDirichletH2 = u.toDirichletH2 + v.toDirichletH2 := by rfl
@[simp] theorem toDirichletH2_neg (u : DirichletH2OpGraph) :
    (-u).toDirichletH2 = -u.toDirichletH2 := by rfl
@[simp] theorem toDirichletH2_sub (u v : DirichletH2OpGraph) :
    (u - v).toDirichletH2 = u.toDirichletH2 - v.toDirichletH2 := by rfl
@[simp] theorem toDirichletH2_smul (c : ℝ) (u : DirichletH2OpGraph) :
    (c • u).toDirichletH2 = c • u.toDirichletH2 := by rfl
/-- Injectivity of `DirichletH2OpGraph.toDirichletH2`. -/
theorem toDirichletH2_injective : Function.Injective DirichletH2OpGraph.toDirichletH2 :=
  fun _ _ h ↦ DirichletH2OpGraph.ext h
instance instAddCommGroup : AddCommGroup DirichletH2OpGraph :=
  fast_instance% toDirichletH2_injective.addCommGroup _ toDirichletH2_zero toDirichletH2_add
    toDirichletH2_neg toDirichletH2_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleReal : Module ℝ DirichletH2OpGraph :=
  fast_instance% toDirichletH2_injective.module ℝ
    { toFun := toDirichletH2, map_zero' := toDirichletH2_zero, map_add' := toDirichletH2_add }
    toDirichletH2_smul
/-- Inner-product core on `DirichletH2OpGraph`: `⟪u, v⟫_{L²} + ⟪-u'', -v''⟫_{L²}`. -/
@[instance_reducible, expose] def innerCore :
    InnerProductSpace.Core ℝ DirichletH2OpGraph where
  inner u v := ⟪h2ValueL u.toDirichletH2, h2ValueL v.toDirichletH2⟫_ℝ +
    ⟪negSecondDerivL u.toDirichletH2, negSecondDerivL v.toDirichletH2⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by
    rw [RCLike.re_to_real]; exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite u hu := by
    have h0 : ⟪negSecondDerivL u.toDirichletH2, negSecondDerivL u.toDirichletH2⟫_ℝ = 0 := by
      have hsum : ⟪h2ValueL u.toDirichletH2, h2ValueL u.toDirichletH2⟫_ℝ +
          ⟪negSecondDerivL u.toDirichletH2, negSecondDerivL u.toDirichletH2⟫_ℝ = 0 := hu
      linarith [real_inner_self_nonneg (x := h2ValueL u.toDirichletH2),
        real_inner_self_nonneg (x := negSecondDerivL u.toDirichletH2)]
    apply toDirichletH2_injective; apply negSecondDerivCLE.injective
    rw [negSecondDerivCLE_apply, inner_self_eq_zero.mp h0, toDirichletH2_zero, map_zero]
  add_left u v w := by
    change ⟪h2ValueL (u.toDirichletH2 + v.toDirichletH2), h2ValueL w.toDirichletH2⟫_ℝ +
      ⟪negSecondDerivL (u.toDirichletH2 + v.toDirichletH2),
        negSecondDerivL w.toDirichletH2⟫_ℝ = _; simp only [map_add, inner_add_left]; ring
  smul_left u v r := by
    change ⟪h2ValueL (r • u.toDirichletH2), h2ValueL v.toDirichletH2⟫_ℝ +
      ⟪negSecondDerivL (r • u.toDirichletH2), negSecondDerivL v.toDirichletH2⟫_ℝ = _
    simp only [map_smul, real_inner_smul_left, conj_trivial]; ring
instance instNormedAddCommGroup : NormedAddCommGroup DirichletH2OpGraph :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)
instance instInnerProductSpace : InnerProductSpace ℝ DirichletH2OpGraph :=
  InnerProductSpace.ofCore innerCore.toCore
/-- Exact inner-product identity on `DirichletH2OpGraph`. -/
theorem inner_eq (u v : DirichletH2OpGraph) : ⟪u, v⟫_ℝ =
    ⟪h2ValueL u.toDirichletH2, h2ValueL v.toDirichletH2⟫_ℝ +
      ⟪negSecondDerivL u.toDirichletH2, negSecondDerivL v.toDirichletH2⟫_ℝ := by rfl
/-- Squared operator graph norm `‖u‖ ^ 2 = ‖u‖_{L²} ^ 2 + ‖-u''‖_{L²} ^ 2`. -/
theorem norm_sq_eq (u : DirichletH2OpGraph) :
    ‖u‖ ^ 2 = ‖h2ValueL u.toDirichletH2‖ ^ 2 + ‖negSecondDerivL u.toDirichletH2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
end DirichletH2OpGraph

/-- Continuous linear equivalence between `DirichletH2` and `DirichletH2OpGraph`. -/
def dirichletH2EquivDirichletH2OpGraph : DirichletH2 ≃L[ℝ] DirichletH2OpGraph :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := DirichletH2OpGraph.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun u ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
        rw [one_mul]; change ‖(⟨u⟩ : DirichletH2OpGraph)‖ ^ 2 ≤ ‖u‖ ^ 2
        rw [DirichletH2OpGraph.norm_sq_eq, ← real_inner_self_eq_norm_sq (x := u),
          DirichletH2.inner_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, negSecondDerivL_apply, norm_neg]
        linarith [sq_nonneg ‖firstDerivL u‖]))
    (LinearMap.mkContinuous
      { toFun := DirichletH2OpGraph.toDirichletH2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (Real.sqrt 17) fun u ↦
      (norm_le_sqrt17_mul_norm_negSecondDerivL u.toDirichletH2).trans
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [DirichletH2OpGraph.norm_sq_eq]; linarith [sq_nonneg ‖h2ValueL u.toDirichletH2‖]))
          (Real.sqrt_nonneg _)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp, grind =] theorem dirichletH2EquivDirichletH2OpGraph_apply (u : DirichletH2) :
    dirichletH2EquivDirichletH2OpGraph u = ⟨u⟩ := by rfl
@[simp, grind =] theorem dirichletH2EquivDirichletH2OpGraph_symm_apply (u : DirichletH2OpGraph) :
    dirichletH2EquivDirichletH2OpGraph.symm u = u.toDirichletH2 := by rfl
instance DirichletH2OpGraph.instCompleteSpace : CompleteSpace DirichletH2OpGraph :=
  completeSpace_of_cle dirichletH2EquivDirichletH2OpGraph.symm
instance DirichletH2OpGraph.instNontrivial : Nontrivial DirichletH2OpGraph :=
  dirichletH2EquivDirichletH2OpGraph.injective.nontrivial
/-- Continuous negative second derivative `u ↦ -u''` on `DirichletH2OpGraph`. -/
def negSecondDerivOpGraphL : DirichletH2OpGraph →L[ℝ] UnitIntervalL2 :=
  negSecondDerivL.comp dirichletH2EquivDirichletH2OpGraph.symm.toContinuousLinearMap
@[simp, grind =] theorem negSecondDerivOpGraphL_apply (u : DirichletH2OpGraph) :
    negSecondDerivOpGraphL u = negSecondDerivL u.toDirichletH2 := by
  change negSecondDerivL (dirichletH2EquivDirichletH2OpGraph.symm u) = _
  rw [dirichletH2EquivDirichletH2OpGraph_symm_apply]
/-- Coercive comparison `‖u‖ ≤ √18 ‖-u''‖_{L²}` on `DirichletH2OpGraph`. -/
theorem norm_le_sqrt18_mul_norm_negSecondDerivOpGraphL (u : DirichletH2OpGraph) :
    ‖u‖ ≤ Real.sqrt 18 * ‖negSecondDerivOpGraphL u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hval_sq : ‖h2ValueL u.toDirichletH2‖ ^ 2 ≤ 17 * ‖negSecondDerivL u.toDirichletH2‖ ^ 2 := by
    calc ‖h2ValueL u.toDirichletH2‖ ^ 2 ≤ ‖u.toDirichletH2‖ ^ 2 := pow_le_pow_left₀
          (norm_nonneg _) (by rw [h2ValueL_apply, ← DirichletH2.norm_toWkp]
                              exact TauCeti.Wkp.norm_value_le 2 _) 2
      _ ≤ (Real.sqrt 17 * ‖negSecondDerivL u.toDirichletH2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_sqrt17_mul_norm_negSecondDerivL _) 2
      _ = 17 * ‖negSecondDerivL u.toDirichletH2‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [DirichletH2OpGraph.norm_sq_eq, negSecondDerivOpGraphL_apply, mul_pow,
    Real.sq_sqrt (by norm_num)]; linarith
/-- Bounded-below estimate `(√18)⁻¹ ‖u‖ ≤ ‖negSecondDerivOpGraphL u‖` on `DirichletH2OpGraph`. -/
theorem inv_sqrt18_mul_norm_le_norm_negSecondDerivOpGraphL (u : DirichletH2OpGraph) :
    (Real.sqrt 18)⁻¹ * ‖u‖ ≤ ‖negSecondDerivOpGraphL u‖ := by
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  exact norm_le_sqrt18_mul_norm_negSecondDerivOpGraphL u
/-- Continuous linear equivalence `-d²/dx² : DirichletH2OpGraph ≃L[ℝ] UnitIntervalL2`. -/
def negSecondDerivOpGraphCLE : DirichletH2OpGraph ≃L[ℝ] UnitIntervalL2 :=
  dirichletH2EquivDirichletH2OpGraph.symm.trans negSecondDerivCLE
@[simp, grind =] theorem negSecondDerivOpGraphCLE_apply (u : DirichletH2OpGraph) :
    negSecondDerivOpGraphCLE u = negSecondDerivOpGraphL u := by
  change negSecondDerivCLE (dirichletH2EquivDirichletH2OpGraph.symm u) = _
  rw [dirichletH2EquivDirichletH2OpGraph_symm_apply, negSecondDerivCLE_apply,
    negSecondDerivOpGraphL_apply]
@[grind =] theorem negSecondDerivOpGraphCLE_symm_apply (f : UnitIntervalL2) :
    negSecondDerivOpGraphCLE.symm f = ⟨negSecondDerivCLE.symm f⟩ := by
  apply DirichletH2OpGraph.toDirichletH2_injective
  change (dirichletH2EquivDirichletH2OpGraph (negSecondDerivCLE.symm f)).toDirichletH2 = _
  rw [dirichletH2EquivDirichletH2OpGraph_apply]
/-- Injectivity of `h2ValueL : DirichletH2 →L[ℝ] UnitIntervalL2`. -/
theorem h2ValueL_injective : Function.Injective h2ValueL := fun _ _ huv ↦ by
  rw [h2ValueL_apply, h2ValueL_apply] at huv
  exact DirichletH2.toWkp_injective (TauCeti.Wkp.ext 2 huv)
/-- The unbounded 1D Dirichlet Laplacian `u ↦ -u''` as a partial linear operator
`UnitIntervalL2 →ₗ.[ℝ] UnitIntervalL2` with domain `H²(0, 1) ∩ H¹₀(0, 1)`. -/
def negSecondDerivPMap : UnitIntervalL2 →ₗ.[ℝ] UnitIntervalL2 :=
  let e : DirichletH2 ≃ₗ[ℝ] LinearMap.range h2ValueL.toLinearMap :=
    LinearEquiv.ofInjective h2ValueL.toLinearMap h2ValueL_injective
  { domain := LinearMap.range h2ValueL.toLinearMap
    toFun := negSecondDerivL.toLinearMap.comp e.symm.toLinearMap }
@[simp, grind =] theorem mem_negSecondDerivPMap_domain_iff {f : UnitIntervalL2} :
    f ∈ negSecondDerivPMap.domain ↔ ∃ u : DirichletH2, h2ValueL u = f := by
  change f ∈ LinearMap.range h2ValueL.toLinearMap ↔ _; rw [LinearMap.mem_range]; rfl
@[grind =] theorem negSecondDerivPMap_apply (u : DirichletH2)
    (hu : h2ValueL u ∈ negSecondDerivPMap.domain) :
    negSecondDerivPMap ⟨h2ValueL u, hu⟩ = negSecondDerivL u := by
  change negSecondDerivL ((LinearEquiv.ofInjective h2ValueL.toLinearMap h2ValueL_injective).symm
    ⟨h2ValueL u, hu⟩) = negSecondDerivL u
  congr 1; exact h2ValueL_injective (congrArg Subtype.val ((LinearEquiv.ofInjective
    h2ValueL.toLinearMap h2ValueL_injective).apply_symm_apply ⟨h2ValueL u, hu⟩))
/-- `negSecondDerivPMap` is a closed operator in `UnitIntervalL2 × UnitIntervalL2`. -/
theorem isClosed_negSecondDerivPMap : negSecondDerivPMap.IsClosed := by
  change IsClosed (negSecondDerivPMap.graph : Set (UnitIntervalL2 × UnitIntervalL2))
  let φ : UnitIntervalL2 × UnitIntervalL2 → UnitIntervalL2 :=
    fun p ↦ p.1 - h2ValueL (negSecondDerivCLE.symm p.2)
  rw [show (negSecondDerivPMap.graph : Set (UnitIntervalL2 × UnitIntervalL2)) = φ ⁻¹' {0} by
    ext p; rw [SetLike.mem_coe, negSecondDerivPMap.mem_graph_iff, Set.mem_preimage,
      Set.mem_singleton_iff, show φ p = 0 ↔ p.1 = h2ValueL (negSecondDerivCLE.symm p.2)
        from sub_eq_zero]
    refine ⟨fun ⟨⟨_, hy⟩, hy1, hy2⟩ ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := mem_negSecondDerivPMap_domain_iff.mp hy; change h2ValueL u = p.1 at hy1
      rw [← hy1, ← hy2, negSecondDerivPMap_apply u hy, ← negSecondDerivCLE_apply u,
        negSecondDerivCLE.symm_apply_apply]
    · let u := negSecondDerivCLE.symm p.2; have hu := mem_negSecondDerivPMap_domain_iff.mpr ⟨u, rfl⟩
      exact ⟨⟨h2ValueL u, hu⟩, hp.symm, by
        rw [negSecondDerivPMap_apply u hu, ← negSecondDerivCLE_apply u,
          negSecondDerivCLE.apply_symm_apply]⟩]
  exact isClosed_singleton.preimage (continuous_fst.sub
    (h2ValueL.continuous.comp (negSecondDerivCLE.symm.continuous.comp continuous_snd)))
/-- Linear isometric equivalence identifying `DirichletH2OpGraph` with
`OperatorGraphHilbert negSecondDerivPMap`. -/
def dirichletH2OpGraphIsoOperatorGraph :
    DirichletH2OpGraph ≃ₗᵢ[ℝ] OperatorGraphHilbert negSecondDerivPMap where
  toFun u := OperatorGraphHilbert.ofDomain negSecondDerivPMap
    ⟨h2ValueL u.toDirichletH2, mem_negSecondDerivPMap_domain_iff.mpr ⟨u.toDirichletH2, rfl⟩⟩
  invFun x := ⟨negSecondDerivCLE.symm (OperatorGraphHilbert.opL negSecondDerivPMap x)⟩
  left_inv u := DirichletH2OpGraph.toDirichletH2_injective (by
    dsimp only; rw [OperatorGraphHilbert.opL_ofDomain, negSecondDerivPMap_apply,
      ← negSecondDerivCLE_apply, negSecondDerivCLE.symm_apply_apply])
  right_inv x := by
    obtain ⟨⟨_, hx⟩, rfl⟩ :=
      OperatorGraphHilbert.exists_domain_of_isClosed isClosed_negSecondDerivPMap x
    obtain ⟨u, rfl⟩ := mem_negSecondDerivPMap_domain_iff.mp hx
    have hinv : negSecondDerivCLE.symm (OperatorGraphHilbert.opL negSecondDerivPMap
        (OperatorGraphHilbert.ofDomain negSecondDerivPMap ⟨h2ValueL u, hx⟩)) = u := by
      rw [OperatorGraphHilbert.opL_ofDomain, negSecondDerivPMap_apply u hx,
        ← negSecondDerivCLE_apply u, negSecondDerivCLE.symm_apply_apply]
    exact OperatorGraphHilbert.ext (WithLp.ofLp_injective 2 (Prod.ext
      (by change h2ValueL (negSecondDerivCLE.symm _) = h2ValueL u; rw [hinv])
      (by change negSecondDerivPMap ⟨h2ValueL (negSecondDerivCLE.symm _), _⟩ =
            negSecondDerivPMap ⟨h2ValueL u, hx⟩; simp_rw [hinv])))
  map_add' u₁ u₂ := OperatorGraphHilbert.ext (WithLp.ofLp_injective 2 (Prod.ext
    (map_add h2ValueL _ _) (by
      change negSecondDerivPMap ⟨h2ValueL _, _⟩ = negSecondDerivPMap ⟨h2ValueL _, _⟩ +
        negSecondDerivPMap ⟨h2ValueL _, _⟩
      rw [negSecondDerivPMap_apply, negSecondDerivPMap_apply, negSecondDerivPMap_apply,
        DirichletH2OpGraph.toDirichletH2_add, map_add])))
  map_smul' c u := OperatorGraphHilbert.ext (WithLp.ofLp_injective 2 (Prod.ext
    (map_smul h2ValueL c _) (by
      change negSecondDerivPMap ⟨h2ValueL _, _⟩ = c • negSecondDerivPMap ⟨h2ValueL _, _⟩
      rw [negSecondDerivPMap_apply, negSecondDerivPMap_apply,
        DirichletH2OpGraph.toDirichletH2_smul, map_smul])))
  norm_map' u := by
    change ‖OperatorGraphHilbert.ofDomain negSecondDerivPMap ⟨h2ValueL u.toDirichletH2, _⟩‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), OperatorGraphHilbert.norm_sq_eq,
      DirichletH2OpGraph.norm_sq_eq, OperatorGraphHilbert.valL_ofDomain,
      OperatorGraphHilbert.opL_ofDomain, negSecondDerivPMap_apply]
/-- Surjectivity of `negSecondDerivL : DirichletH2 →L[ℝ] UnitIntervalL2`. -/
theorem surjective_negSecondDerivL : Function.Surjective negSecondDerivL := fun f ↦
  ⟨negSecondDerivCLE.symm f, negSecondDerivL_negSecondDerivCLE_symm f⟩
/-- Surjectivity of `negSecondDerivOpGraphL : DirichletH2OpGraph →L[ℝ] UnitIntervalL2`. -/
theorem surjective_negSecondDerivOpGraphL : Function.Surjective negSecondDerivOpGraphL := fun f ↦
  ⟨negSecondDerivOpGraphCLE.symm f, by
    rw [negSecondDerivOpGraphL_apply, negSecondDerivOpGraphCLE_symm_apply,
      negSecondDerivL_negSecondDerivCLE_symm]⟩
/-- Strong formulation instantiation on `DirichletH2` with `A = negSecondDerivL`. -/
theorem strongPoisson_pgSolution_eq (f : UnitIntervalL2) :
    let hγ := satisfiesInfSupWith_strongBilin (inv_pos.mpr (Real.sqrt_pos.mpr
      (by norm_num : (0 : ℝ) < 17))) inv_sqrt17_mul_norm_le_norm_negSecondDerivL
    let hnd := isAdjointNondegenerate_strongBilin_of_surjective surjective_negSecondDerivL
    let uStar := pgSolution (strongBilin negSecondDerivL) hγ hnd (innerSL ℝ f)
    uStar = negSecondDerivCLE.symm f ∧ negSecondDerivL uStar = f ∧ IsMinOn (fun u : DirichletH2 ↦
      (1 / 2 : ℝ) * ‖negSecondDerivL u‖ ^ 2 - ⟪f, negSecondDerivL u⟫_ℝ) Set.univ uStar := by
  intro hγ hnd uStar
  have h1 : uStar = negSecondDerivCLE.symm f := (eq_pgSolution_of_forall hγ hnd fun v ↦ by
    rw [strongBilin_apply, negSecondDerivL_negSecondDerivCLE_symm, innerSL_apply_apply]).symm
  simpa only [innerSL_apply_apply] using ⟨h1, by rw [h1, negSecondDerivL_negSecondDerivCLE_symm],
    (isMinOn_genRitzFunctional_strongBilin_iff hγ.pos inv_sqrt17_mul_norm_le_norm_negSecondDerivL
      surjective_negSecondDerivL.denseRange (innerSL ℝ f) uStar).mpr rfl⟩
/-- Strong formulation instantiation on `DirichletH2OpGraph` with `A = negSecondDerivOpGraphL`. -/
theorem strongPoissonOpGraph_pgSolution_eq (f : UnitIntervalL2) :
    let hγ := satisfiesInfSupWith_strongBilin (inv_pos.mpr (Real.sqrt_pos.mpr
      (by norm_num : (0 : ℝ) < 18))) inv_sqrt18_mul_norm_le_norm_negSecondDerivOpGraphL
    let hnd := isAdjointNondegenerate_strongBilin_of_surjective surjective_negSecondDerivOpGraphL
    let uStar := pgSolution (strongBilin negSecondDerivOpGraphL) hγ hnd (innerSL ℝ f)
    uStar = negSecondDerivOpGraphCLE.symm f ∧ negSecondDerivOpGraphL uStar = f ∧
      IsMinOn (fun u : DirichletH2OpGraph ↦ (1 / 2 : ℝ) * ‖negSecondDerivOpGraphL u‖ ^ 2 -
        ⟪f, negSecondDerivOpGraphL u⟫_ℝ) Set.univ uStar := by
  intro hγ hnd uStar
  have h1 : uStar = negSecondDerivOpGraphCLE.symm f := (eq_pgSolution_of_forall hγ hnd fun v ↦ by
    rw [strongBilin_apply, negSecondDerivOpGraphL_apply, negSecondDerivOpGraphCLE_symm_apply,
      negSecondDerivL_negSecondDerivCLE_symm, innerSL_apply_apply]).symm
  simpa only [innerSL_apply_apply] using ⟨h1, by rw [h1, negSecondDerivOpGraphL_apply,
    negSecondDerivOpGraphCLE_symm_apply, negSecondDerivL_negSecondDerivCLE_symm],
    (isMinOn_genRitzFunctional_strongBilin_iff hγ.pos
      inv_sqrt18_mul_norm_le_norm_negSecondDerivOpGraphL
      surjective_negSecondDerivOpGraphL.denseRange (innerSL ℝ f) uStar).mpr rfl⟩
end Poisson1DStrong
end StrongFormulation


end Papers.arxiv_2211_03627
end

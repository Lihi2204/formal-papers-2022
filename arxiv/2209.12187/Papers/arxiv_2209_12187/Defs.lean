module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Rong, "The dynamic behavior of
   conjugate multipliers on some reflexive Banach spaces of analytic functions",
   arXiv:2209.12187, https://arxiv.org/abs/2209.12187. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.HardyMultiplier
public import PaperLib.Dynamics.LinearDynamics.Chaos.Devaney
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Core Definitions for Conjugate Multipliers on Analytic Function Spaces

Core definitions and interfaces for Zhen Rong, *The dynamic behavior of conjugate multipliers on
some reflexive Banach spaces of analytic functions* (`arXiv:2209.12187v2`, 1 June 2023).
-/

public section

namespace Papers.arxiv_2209_12187

/-! ### Section 1 Dynamical Properties -/

/-- A continuous linear operator `T` on a topological `𝕜`-module `X` is hypercyclic if some vector
in `X` has a dense orbit `{ (T ^ n) x | n : ℕ }`. -/
abbrev IsHypercyclic {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) : Prop :=
  Dynamics.IsHypercyclic T

/-- A self-map `f : X → X` on a topological space is topologically transitive if for any nonempty
open sets `U, V ⊆ X`, some iterate `f^[n] '' U` meets `V`. -/
abbrev IsTopologicallyTransitive {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  Dynamics.IsTopologicallyTransitive f

/-- A self-map `f : X → X` on a topological space is topologically mixing if for any nonempty open
sets `U, V ⊆ X`, `f^[n] '' U` meets `V` for all sufficiently large `n`. -/
abbrev IsTopologicallyMixing {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  Dynamics.IsTopologicallyMixing f

/-- A self-map `f : X → X` on a topological space is Devaney chaotic if it is topologically
transitive and has a dense set of periodic points. -/
abbrev IsDevaneyChaotic {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  Dynamics.IsDevaneyChaotic f

/-! ### Definition 2.1: Set Annihilators and Preannihilators -/

section Annihilators

section ExplicitScalar

variable (𝕜 : Type*) {X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- The continuous set annihilator `A^⊥ ⊆ StrongDual 𝕜 X` of a subset `A ⊆ X`. -/
@[expose]
def setAnnihilator (A : Set X) : Set (StrongDual 𝕜 X) :=
  {x' : StrongDual 𝕜 X | ∀ x ∈ A, x' x = 0}

lemma setAnnihilator_def (A : Set X) :
    setAnnihilator 𝕜 A = {x' : StrongDual 𝕜 X | ∀ x ∈ A, x' x = 0} :=
  rfl

end ExplicitScalar

section SeminormedRing

variable {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

@[simp, grind =]
lemma mem_setAnnihilator_iff {A : Set X} {x' : StrongDual 𝕜 X} :
    x' ∈ setAnnihilator 𝕜 A ↔ ∀ x ∈ A, x' x = 0 :=
  Iff.rfl

/-- The set preannihilator `F^⊥ ⊆ X` of a subset `F ⊆ StrongDual 𝕜 X`. -/
@[expose]
def setPreannihilator (F : Set (StrongDual 𝕜 X)) : Set X :=
  {x : X | ∀ x' ∈ F, x' x = 0}

lemma setPreannihilator_def (F : Set (StrongDual 𝕜 X)) :
    setPreannihilator F = {x : X | ∀ x' ∈ F, x' x = 0} :=
  rfl

@[simp, grind =]
lemma mem_setPreannihilator_iff {F : Set (StrongDual 𝕜 X)} {x : X} :
    x ∈ setPreannihilator F ↔ ∀ x' ∈ F, x' x = 0 :=
  Iff.rfl

/-- The double set annihilator `F^{⊥⊥} = (F^⊥)^⊥ ⊆ StrongDual 𝕜 X`. -/
@[expose]
def doubleSetAnnihilator (F : Set (StrongDual 𝕜 X)) : Set (StrongDual 𝕜 X) :=
  setAnnihilator 𝕜 (setPreannihilator F)

lemma doubleSetAnnihilator_def (F : Set (StrongDual 𝕜 X)) :
    doubleSetAnnihilator F = setAnnihilator 𝕜 (setPreannihilator F) :=
  rfl

@[simp, grind =]
lemma mem_doubleSetAnnihilator_iff {F : Set (StrongDual 𝕜 X)} {x' : StrongDual 𝕜 X} :
    x' ∈ doubleSetAnnihilator F ↔ ∀ x : X, (∀ y' ∈ F, y' x = 0) → x' x = 0 :=
  Iff.rfl

end SeminormedRing

end Annihilators

/-! ### Spaces of Analytic Functions, Point Evaluations, and Analytic Multipliers -/

/-- Mixin predicate asserting that a `ℂ`-module `X` equipped with `FunLike X ℂ ℂ` consists of
complex-differentiable functions on `Ω ⊆ ℂ` whose module operations act pointwise on `Ω` and whose
elements are uniquely determined by their values on `Ω`. -/
class IsAnalyticFunctionSpace (X : Type*) (Ω : Set ℂ)
    [AddCommMonoid X] [Module ℂ X] [FunLike X ℂ ℂ] : Prop where
  /-- Every element of `X` is complex-differentiable on `Ω`. -/
  differentiableOn (f : X) : DifferentiableOn ℂ (⇑f) Ω
  /-- Addition in `X` acts pointwise at every point of `Ω`. -/
  add_apply (f g : X) {z : ℂ} (hz : z ∈ Ω) : (f + g) z = f z + g z
  /-- Scalar multiplication by `ℂ` in `X` acts pointwise at every point of `Ω`. -/
  smul_apply (c : ℂ) (f : X) {z : ℂ} (hz : z ∈ Ω) : (c • f) z = c * f z
  /-- Two elements of `X` agreeing at every point of `Ω` are equal. -/
  ext_on ⦃f g : X⦄ (h : ∀ z ∈ Ω, f z = g z) : f = g

section PointEvalAndMultiplier

variable {X : Type*} {Ω : Set ℂ} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
  [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω]

/-- The continuous linear point-evaluation functional `k_z : StrongDual ℂ X` sending `f : X` to
`f z` at `z ∈ Ω`. -/
@[expose]
def pointEvalCLM {z : ℂ} (hz : z ∈ Ω) (hc : Continuous (fun f : X ↦ f z)) : StrongDual ℂ X where
  toFun f := f z
  map_add' f g := IsAnalyticFunctionSpace.add_apply f g hz
  map_smul' c f := by
    simpa only [RingHom.id_apply, smul_eq_mul] using
      IsAnalyticFunctionSpace.smul_apply c f hz
  cont := hc

lemma pointEvalCLM_def {z : ℂ} (hz : z ∈ Ω) (hc : Continuous (fun f : X ↦ f z)) :
    pointEvalCLM hz hc =
      { toFun := fun f ↦ f z
        map_add' := fun f g ↦ IsAnalyticFunctionSpace.add_apply f g hz
        map_smul' := fun c f ↦ by
          simpa only [RingHom.id_apply, smul_eq_mul] using
            IsAnalyticFunctionSpace.smul_apply c f hz
        cont := hc } :=
  rfl

@[simp, grind =]
theorem pointEvalCLM_apply {z : ℂ} (hz : z ∈ Ω) (hc : Continuous (fun f : X ↦ f z)) (f : X) :
    pointEvalCLM hz hc f = f z :=
  rfl

end PointEvalAndMultiplier

section AnalyticMulCLM

variable {X : Type*} {Ω : Set ℂ} [SeminormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]

/-- Canonical bounded `ℂ`-linear multiplication operator `M_ψ : X →L[ℂ] X` extracted from the
bounded analytic multiplier hypothesis `hmul`. -/
@[expose]
noncomputable def analyticMulCLM
    (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
      ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ Ω)
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Ω)) :
    X →L[ℂ] X :=
  (hmul ψ hψ_diff hψ_bdd).choose

lemma analyticMulCLM_def
    (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
      ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ Ω)
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Ω)) :
    analyticMulCLM hmul hψ_diff hψ_bdd = (hmul ψ hψ_diff hψ_bdd).choose :=
  rfl

@[simp, grind =]
theorem analyticMulCLM_apply
    (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
      ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ Ω)
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Ω))
    (f : X) {z : ℂ} (hz : z ∈ Ω) :
    analyticMulCLM hmul hψ_diff hψ_bdd f z = ψ z * f z :=
  (hmul ψ hψ_diff hψ_bdd).choose_spec.1 f z hz

/-- Operator norm bound `‖M_ψ‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω)` for `analyticMulCLM`. -/
theorem norm_analyticMulCLM_le
    (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
      ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ Ω)
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Ω)) :
    ‖analyticMulCLM hmul hψ_diff hψ_bdd‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω) :=
  (hmul ψ hψ_diff hψ_bdd).choose_spec.2

end AnalyticMulCLM

/-! ### Concrete Multiplier Symbols on the Open Unit Disc -/

namespace DiskHardySpace

/-- Scoped `Fact (1 ≤ (3 : ℝ))` instance so `Complex.DiskHardySpace 3` inherits its Banach-space
API when `Papers.«arxiv-2209.12187»` is opened, without polluting the global typeclass cache. -/
scoped instance instFactOneLeThreeReal : Fact (1 ≤ (3 : ℝ)) := ⟨by norm_num⟩

/-- Multiplier symbol `z ↦ 2 * z` on `Metric.ball (0 : ℂ) 1`. -/
@[expose]
def twoMulSymbol (z : ℂ) : ℂ := 2 * z

lemma twoMulSymbol_def : twoMulSymbol = fun z : ℂ ↦ 2 * z := rfl

@[simp, grind =]
lemma twoMulSymbol_apply (z : ℂ) : twoMulSymbol z = 2 * z := rfl

/-- Multiplier symbol `z ↦ z + 1 / 2` on `Metric.ball (0 : ℂ) 1`. -/
@[expose]
noncomputable def addHalfSymbol (z : ℂ) : ℂ := z + 1 / 2

lemma addHalfSymbol_def : addHalfSymbol = fun z : ℂ ↦ z + 1 / 2 := rfl

@[simp, grind =]
lemma addHalfSymbol_apply (z : ℂ) : addHalfSymbol z = z + 1 / 2 := rfl

/-- Multiplier symbol `z ↦ (1 / 2) * z` on `Metric.ball (0 : ℂ) 1`. -/
@[expose]
noncomputable def halfMulSymbol (z : ℂ) : ℂ := (1 / 2 : ℂ) * z

lemma halfMulSymbol_def : halfMulSymbol = fun z : ℂ ↦ (1 / 2 : ℂ) * z := rfl

@[simp, grind =]
lemma halfMulSymbol_apply (z : ℂ) : halfMulSymbol z = (1 / 2 : ℂ) * z := rfl

/-- Multiplier symbol `z ↦ z + 3` on `Metric.ball (0 : ℂ) 1`. -/
@[expose]
def addThreeSymbol (z : ℂ) : ℂ := z + 3

lemma addThreeSymbol_def : addThreeSymbol = fun z : ℂ ↦ z + 3 := rfl

@[simp, grind =]
lemma addThreeSymbol_apply (z : ℂ) : addThreeSymbol z = z + 3 := rfl

end DiskHardySpace

end Papers.arxiv_2209_12187

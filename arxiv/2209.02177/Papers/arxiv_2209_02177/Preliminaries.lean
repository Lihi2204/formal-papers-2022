module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Hung Tran, Ewa Bednarczuk, "Duality for
   Composite Optimization Problem within the Framework of Abstract Convexity", arXiv:2209.02177v1,
   https://arxiv.org/abs/2209.02177v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AbstractConvexity.Basic
public import PaperLib.Analysis.AbstractConvexity.Conjugate
public import PaperLib.Analysis.AbstractConvexity.Variational
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.EReal.Operations

/-!
# Preliminaries and Construction of the Conjugate Dual (`arXiv:2209.02177`, Sections 2--3)

Formalizes Sections 2 and 3 of The Hung Tran and Ewa Bednarczuk, *Duality for Composite
Optimization Problem within the Framework of Abstract Convexity* (`arXiv:2209.02177`), on top of
the shared abstract-convexity carriers in `PaperLib.Analysis.AbstractConvexity`.

## Main declarations

* Section 2: `moreau_phiConvex_iff`, `mem_phiEpsSubdiff_iff_fenchel`,
  `effectiveDomain_phiConjugate_eq_iInter_phiEpsSubdiff`, `phiConv`, `phiQuad`, `phiQuadHom`,
  `phiQuadNeg`, `IsWeaklyConvex`, `isWeaklyConvex_iff_secant_hilbert`,
  `isWeaklyConvex_of_isPhiConvex_phiQuad`.
* Section 3: `primalVal`, `perturbFun`, `coupling`, `couplingConjugate`, `dualVal`,
  `primalVal_eq_neg_phiConjugate_zero`, `couplingConjugate_eq_add`,
  `neg_couplingConjugate_zero_eq`, `dualVal_eq_neg_iInf`, `dualVal_eq_of_neg_comp`,
  `dualVal_ge_of_comp_isPhiConvex`, `neg_comp_mem_phiConv_and_dualVal`, `phiConjugate_quad_comp_eq`.

## Source correspondence

Corresponds to `paper3_main.tex` (`arXiv:2209.02177`):
* `\label{def:phi-convex}`--`\label{thm:Moreau}`: `moreau_phiConvex_iff`.
* `\label{example1}`, `\label{eq:Phi conv set}`: `phiConv`, `isPhiConvex_phiConv_iff`.
* `\label{example3}`, `\label{eq:Phi a set}`, `\label{eq:Phi quadratic set}`:
  `phiQuad`, `phiQuadHom`, `phiQuadNeg`, `isWeaklyConvex_of_isPhiConvex_phiQuad`.
* `\label{def:weak convex}`: `IsWeaklyConvex`, `isWeaklyConvex_zero_iff`,
  `isWeaklyConvex_iff_secant_hilbert`.
* `\label{def:phi-sub}`, `\label{prop1}`, `\label{prop1:Fenchel}`:
  `mem_phiEpsSubdiff_iff_fenchel`, `effectiveDomain_phiConjugate_eq_iInter_phiEpsSubdiff`.
* `\label{prob:CP}`, `\label{eq:beta-CP}`, `\label{eq:coupling func}`, `\label{eq:beta-conj}`,
  `\label{prob:DCP-form}`, `\label{eq:beta coupling}`, `\label{prob:DCP}`:
  `primalVal`, `perturbFun`, `coupling`, `couplingConjugate`, `dualVal`,
  `couplingConjugate_eq_add`, `neg_couplingConjugate_zero_eq`, `dualVal_eq_neg_iInf`.
* `\label{rmk:Phi and Psi}`, `\label{ex:3.2}`: `dualVal_eq_of_neg_comp`,
  `dualVal_ge_of_comp_isPhiConvex`, `neg_comp_mem_phiConv_and_dualVal`, `phiConjugate_quad_comp_eq`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2209_02177

/-! ### Section 2: Preliminaries -/

section Section2

variable {X : Type*}

/-- **Theorem 2.3 (`\label{thm:Moreau}`)**: for a class `Φ` closed under addition of constants and
`f : X → EReal` never taking `⊥`, `f` is `Φ`-convex if and only if `f x = f^{**}_Φ x` for all
`x : X`. -/
theorem moreau_phiConvex_iff {Φ : Set (X → ℝ)} (hΦ : Convex.IsClosedUnderAddConst Φ)
    {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    Convex.IsPhiConvex Φ f ↔ ∀ x, f x = Convex.phiBiconjugate Φ f x :=
  Convex.isPhiConvex_iff_phiBiconjugate_eq hΦ hbot

/-- **Proposition 2.8(i) (`\label{prop1}`, `\label{prop1:Fenchel}`)**: for `x ∈ dom f` and
`φ ∈ Φ`, `φ ∈ ∂_{ε, Φ} f(x)` if and only if `f x + f^* (φ) ≤ φ x + ε`. -/
theorem mem_phiEpsSubdiff_iff_fenchel {Φ : Set (X → ℝ)} {f : X → EReal} {ε : ℝ} {x : X}
    {φ : X → ℝ} (hx : x ∈ Convex.effectiveDomain f) (hφ : φ ∈ Φ) :
    φ ∈ Convex.phiEpsSubdiff Φ f ε x ↔
      f x + Convex.phiConjugate f φ ≤ (φ x : EReal) + (ε : EReal) :=
  Convex.mem_phiEpsSubdiff_iff_add_phiConjugate_le hx hφ

/-- **Proposition 2.8(ii) (`\label{prop1}`)**: the effective domain of `f^*` within `Φ` equals the
intersection over all `ε > 0` of `∂_{ε, Φ} f(X)`. -/
theorem effectiveDomain_phiConjugate_eq_iInter_phiEpsSubdiff (Φ : Set (X → ℝ))
    {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    {φ ∈ Φ | φ ∈ Convex.effectiveDomain (Convex.phiConjugate f)} =
      ⋂ (ε : ℝ) (_ : 0 < ε), Convex.phiEpsSubdiffImage Φ f ε :=
  Convex.effectiveDomain_phiConjugate_inter_eq_iInter_phiEpsSubdiffImage Φ hbot

/-- The class `Φ_conv` of continuous affine functionals `x ↦ u x + c` on a normed space `X`
(Example 2.4, `\label{eq:Phi conv set}`). -/
def phiConv (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Set (X → ℝ) :=
  {φ | ∃ (u : StrongDual ℝ X) (c : ℝ), φ = fun x ↦ u x + c}

/-- Definitional expansion of `phiConv`. -/
theorem phiConv_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    phiConv X = {φ | ∃ (u : StrongDual ℝ X) (c : ℝ), φ = fun x ↦ u x + c} := by
  unfold phiConv; rfl

@[simp, grind =]
theorem mem_phiConv_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {φ : X → ℝ} :
    φ ∈ phiConv X ↔ ∃ (u : StrongDual ℝ X) (c : ℝ), φ = fun x ↦ u x + c := by
  rw [phiConv_def]; rfl

/-- `phiConv X` is closed under addition of constants. -/
theorem isClosedUnderAddConst_phiConv (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Convex.IsClosedUnderAddConst (phiConv X) := by
  rw [Convex.isClosedUnderAddConst_def]
  intro φ hφ d
  rcases mem_phiConv_iff.1 hφ with ⟨u, c, rfl⟩
  exact mem_phiConv_iff.2 ⟨u, c + d, by ext x; ring⟩

/-- `0 ∈ phiConv X`. -/
theorem zero_mem_phiConv (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    (0 : X → ℝ) ∈ phiConv X :=
  mem_phiConv_iff.2 ⟨0, 0, by ext x; simp⟩

/-- `phiConv X` is convex as a subset of `X → ℝ`. -/
theorem convex_phiConv (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Convex ℝ (phiConv X) := by
  intro φ₁ h₁ φ₂ h₂ a b _ _ _
  rcases mem_phiConv_iff.1 h₁ with ⟨u₁, c₁, rfl⟩
  rcases mem_phiConv_iff.1 h₂ with ⟨u₂, c₂, rfl⟩
  refine mem_phiConv_iff.2 ⟨a • u₁ + b • u₂, a * c₁ + b * c₂, ?_⟩
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply, smul_apply]
  ring

/-- Bridge between `phiConv X` and `Convex.continuousAffineERealSet X`. -/
theorem image_coe_phiConv_eq_continuousAffineERealSet (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    (fun φ : X → ℝ ↦ fun x ↦ (φ x : EReal)) '' phiConv X =
      Convex.continuousAffineERealSet X := by
  ext h
  rw [Convex.mem_continuousAffineERealSet_iff]
  simp only [mem_image, mem_phiConv_iff]
  constructor
  · rintro ⟨φ, ⟨u, c, rfl⟩, rfl⟩
    refine ⟨u.toContinuousAffineMap + ContinuousAffineMap.const ℝ X c, ?_⟩
    ext x
    simp
  · rintro ⟨a, rfl⟩
    refine ⟨fun x ↦ a x, ⟨a.contLinear, a 0, ?_⟩, rfl⟩
    ext x
    have hmap := a.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at hmap
    exact hmap

/-- **Example 2.4 (`\label{example1}`)**: on a normed space `X`, a function `f : X → EReal` with
`∀ x, f x ≠ ⊥` is `Φ_conv`-convex if and only if `f` is lower semicontinuous and has a convex
epigraph. -/
theorem isPhiConvex_phiConv_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    Convex.IsPhiConvex (phiConv X) f ↔ LowerSemicontinuous f ∧ Convex ℝ (Convex.epigraph f) := by
  rw [Convex.isPhiConvex_iff_isAbstractConvex hbot, image_coe_phiConv_eq_continuousAffineERealSet,
    Convex.isAbstractConvex_continuousAffineERealSet_iff hbot]

/-- The class `Φ_{Q, a}` of quadratic elementary functions `x ↦ a * ‖x‖^2 + ⟪u, x⟫ + c` on a real
inner product space `X` (Example 2.5, `\label{eq:Phi a set}`). -/
def phiQuad (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a : ℝ) : Set (X → ℝ) :=
  {φ | ∃ (u : X) (c : ℝ), φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫ + c}

/-- Definitional expansion of `phiQuad`. -/
theorem phiQuad_def (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a : ℝ) :
    phiQuad X a = {φ | ∃ (u : X) (c : ℝ), φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫ + c} := by
  unfold phiQuad; rfl

@[simp, grind =]
theorem mem_phiQuad_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {a : ℝ}
    {φ : X → ℝ} :
    φ ∈ phiQuad X a ↔ ∃ (u : X) (c : ℝ), φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫ + c := by
  rw [phiQuad_def]; rfl

/-- `phiQuad X a` is closed under addition of constants. -/
theorem isClosedUnderAddConst_phiQuad (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (a : ℝ) : Convex.IsClosedUnderAddConst (phiQuad X a) := by
  rw [Convex.isClosedUnderAddConst_def]
  intro φ hφ d
  rcases mem_phiQuad_iff.1 hφ with ⟨u, c, rfl⟩
  exact mem_phiQuad_iff.2 ⟨u, c + d, by ext x; ring⟩

/-- The constant-free quadratic class `Φ_{Q, a}^0` with `c = 0` (used in Section 4.1,
`\label{eq:class weak f}`, `\label{eq:class weak g}`). -/
def phiQuadHom (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a : ℝ) : Set (X → ℝ) :=
  {φ | ∃ u : X, φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫}

/-- Definitional expansion of `phiQuadHom`. -/
theorem phiQuadHom_def (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a : ℝ) :
    phiQuadHom X a = {φ | ∃ u : X, φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫} := by
  unfold phiQuadHom; rfl

@[simp, grind =]
theorem mem_phiQuadHom_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {a : ℝ}
    {φ : X → ℝ} :
    φ ∈ phiQuadHom X a ↔ ∃ u : X, φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫ := by
  rw [phiQuadHom_def]; rfl

/-- The class `Φ_Q` of concave quadratic functions `x ↦ a * ‖x‖^2 + ⟪u, x⟫ + c` with `a ≤ 0`
(`\label{eq:Phi quadratic set}`). -/
def phiQuadNeg (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Set (X → ℝ) :=
  {φ | ∃ (a : ℝ) (u : X) (c : ℝ), a ≤ 0 ∧ φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫ + c}

/-- Definitional expansion of `phiQuadNeg`. -/
theorem phiQuadNeg_def (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    phiQuadNeg X =
      {φ | ∃ (a : ℝ) (u : X) (c : ℝ), a ≤ 0 ∧ φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫ + c} := by
  unfold phiQuadNeg; rfl

@[simp, grind =]
theorem mem_phiQuadNeg_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {φ : X → ℝ} :
    φ ∈ phiQuadNeg X ↔
      ∃ (a : ℝ) (u : X) (c : ℝ), a ≤ 0 ∧ φ = fun x ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫ + c := by
  rw [phiQuadNeg_def]; rfl

/-- `phiQuadNeg X` is convex as a subset of `X → ℝ`. -/
theorem convex_phiQuadNeg (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Convex ℝ (phiQuadNeg X) := by
  intro φ₁ h₁ φ₂ h₂ s t hs ht _
  rcases mem_phiQuadNeg_iff.1 h₁ with ⟨a₁, u₁, c₁, ha₁, rfl⟩
  rcases mem_phiQuadNeg_iff.1 h₂ with ⟨a₂, u₂, c₂, ha₂, rfl⟩
  refine mem_phiQuadNeg_iff.2 ⟨s * a₁ + t * a₂, s • u₁ + t • u₂, s * c₁ + t * c₂,
    by nlinarith, ?_⟩
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
  ring

/-- **Definition 2.6 (`\label{def:weak convex}`)**: a function `f : X → EReal` on a normed space
`X` is `ρ`-weakly convex (with modulus `ρ ≥ 0`) if `x ↦ f x + ρ * ‖x‖^2` has a convex epigraph. -/
def IsWeaklyConvex {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (ρ : ℝ)
    (f : X → EReal) : Prop :=
  0 ≤ ρ ∧ Convex ℝ (Convex.epigraph (fun x ↦ f x + ((ρ * ‖x‖ ^ 2 : ℝ) : EReal)))

/-- Definitional expansion of `IsWeaklyConvex`. -/
theorem isWeaklyConvex_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (ρ : ℝ)
    (f : X → EReal) :
    IsWeaklyConvex ρ f ↔
      0 ≤ ρ ∧ Convex ℝ (Convex.epigraph (fun x ↦ f x + ((ρ * ‖x‖ ^ 2 : ℝ) : EReal))) := Iff.rfl

/-- A `0`-weakly convex function is precisely a function with convex epigraph. -/
theorem isWeaklyConvex_zero_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) :
    IsWeaklyConvex 0 f ↔ Convex ℝ (Convex.epigraph f) := by
  simp [isWeaklyConvex_def]

/-- Norm-squared convex-combination identity in a real inner product space:
`‖t • x₁ + (1 - t) • x₂‖^2 = t * ‖x₁‖^2 + (1 - t) * ‖x₂‖^2 - t * (1 - t) * ‖x₁ - x₂‖^2`. -/
theorem norm_convexComb_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x₁ x₂ : X) (t : ℝ) :
    ‖t • x₁ + (1 - t) • x₂‖ ^ 2 =
      t * ‖x₁‖ ^ 2 + (1 - t) * ‖x₂‖ ^ 2 - t * (1 - t) * ‖x₁ - x₂‖ ^ 2 := by
  have h1 : ‖t • x₁ + (1 - t) • x₂‖ ^ 2 =
      ‖t • x₁‖ ^ 2 + 2 * ⟪t • x₁, (1 - t) • x₂⟫ + ‖(1 - t) • x₂‖ ^ 2 :=
    norm_add_sq_real (t • x₁) ((1 - t) • x₂)
  have h2 : ‖x₁ - x₂‖ ^ 2 = ‖x₁‖ ^ 2 - 2 * ⟪x₁, x₂⟫ + ‖x₂‖ ^ 2 := norm_sub_sq_real x₁ x₂
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right] at h1
  rw [h1, h2]
  ring

/-- Helper: convex epigraph is equivalent to the extended-real Jensen inequality for functions
never taking `⊥`. -/
theorem convex_epigraph_iff_jensen {X : Type*} [AddCommMonoid X] [Module ℝ X] {h : X → EReal}
    (hbot : ∀ x, h x ≠ ⊥) :
    Convex ℝ (Convex.epigraph h) ↔
      ∀ (x₁ x₂ : X) {t : ℝ}, 0 ≤ t → t ≤ 1 →
        h (t • x₁ + (1 - t) • x₂) ≤ (t : EReal) * h x₁ + ((1 - t : ℝ) : EReal) * h x₂ := by
  constructor
  · intro hconv x₁ x₂ t ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simp
    have h1t : 0 < 1 - t := sub_pos.2 ht1'
    cases hx1 : h x₁ with
    | bot => exact absurd hx1 (hbot x₁)
    | top =>
      rw [EReal.coe_mul_top_of_pos ht0']
      have hne : ((1 - t : ℝ) : EReal) * h x₂ ≠ ⊥ := by
        cases hx2 : h x₂ with
        | bot => exact absurd hx2 (hbot x₂)
        | top => rw [EReal.coe_mul_top_of_pos h1t]; exact top_ne_bot
        | coe r₂ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
      rw [EReal.top_add_of_ne_bot hne]
      exact le_top
    | coe r₁ =>
      cases hx2 : h x₂ with
      | bot => exact absurd hx2 (hbot x₂)
      | top =>
        rw [EReal.coe_mul_top_of_pos h1t, ← EReal.coe_mul,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      | coe r₂ =>
        have hp1 : (x₁, r₁) ∈ Convex.epigraph h := by rw [Convex.mem_epigraph_iff, hx1]
        have hp2 : (x₂, r₂) ∈ Convex.epigraph h := by rw [Convex.mem_epigraph_iff, hx2]
        have hmem := hconv hp1 hp2 ht0 h1t.le (add_sub_cancel t 1)
        rw [Convex.mem_epigraph_iff] at hmem
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_add, EReal.coe_mul] using hmem
  · intro hjensen p₁ hp₁ p₂ hp₂ a b ha hb hab
    rw [Convex.mem_epigraph_iff] at hp₁ hp₂ ⊢
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    have hstep := hjensen p₁.1 p₂.1 ha ha1
    have hmul1 : (a : EReal) * h p₁.1 ≤ (a : EReal) * (p₁.2 : EReal) := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp
      · exact (EReal.coe_mul_le_coe_mul_iff ha' _ _).2 hp₁
    have hmul2 : ((1 - a : ℝ) : EReal) * h p₂.1 ≤ ((1 - a : ℝ) : EReal) * (p₂.2 : EReal) := by
      rcases eq_or_lt_of_le hb with h0 | hb'
      · have : 1 - a = 0 := h0.symm
        simp [this]
      · exact (EReal.coe_mul_le_coe_mul_iff hb' _ _).2 hp₂
    refine hstep.trans ((add_le_add hmul1 hmul2).trans ?_)
    simp [Prod.smul_snd, smul_eq_mul, EReal.coe_add, EReal.coe_mul]

/-- Characterization of `ρ`-weak convexity on an inner product space via the quadratic secant
inequality (used in Proposition 4.5, line 806). -/
theorem isWeaklyConvex_iff_secant_hilbert {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {ρ : ℝ} {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsWeaklyConvex ρ f ↔
      0 ≤ ρ ∧ ∀ (x₁ x₂ : X) {t : ℝ}, 0 ≤ t → t ≤ 1 →
        f (t • x₁ + (1 - t) • x₂) ≤
          (t : EReal) * f x₁ + ((1 - t : ℝ) : EReal) * f x₂ +
            ((ρ * t * (1 - t) * ‖x₁ - x₂‖ ^ 2 : ℝ) : EReal) := by
  have hbot' : ∀ x : X, f x + ((ρ * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.2 ⟨hbot x, EReal.coe_ne_bot _⟩
  rw [isWeaklyConvex_def, convex_epigraph_iff_jensen hbot']
  refine and_congr_right fun _ ↦ forall_congr' fun x₁ ↦ forall_congr' fun x₂ ↦
    forall_congr' fun t ↦ forall_congr' fun ht0 ↦ forall_congr' fun ht1 ↦ ?_
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have h1t : 0 < 1 - t := sub_pos.2 ht1'
  have hnsq := norm_convexComb_sq x₁ x₂ t
  cases hx1 : f x₁ with
  | bot => exact absurd hx1 (hbot x₁)
  | top =>
    have hne : ((1 - t : ℝ) : EReal) * f x₂ ≠ ⊥ := by
      cases hx2 : f x₂ with
      | bot => exact absurd hx2 (hbot x₂)
      | top => rw [EReal.coe_mul_top_of_pos h1t]; exact top_ne_bot
      | coe r₂ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    have hne' : ((1 - t : ℝ) : EReal) * (f x₂ + ((ρ * ‖x₂‖ ^ 2 : ℝ) : EReal)) ≠ ⊥ := by
      cases hx2 : f x₂ with
      | bot => exact absurd hx2 (hbot x₂)
      | top =>
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos h1t]
        exact top_ne_bot
      | coe r₂ => rw [← EReal.coe_add, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos ht0',
      EReal.top_add_of_ne_bot hne', EReal.top_add_of_ne_bot hne,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp
  | coe r₁ =>
    cases hx2 : f x₂ with
    | bot => exact absurd hx2 (hbot x₂)
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos h1t,
        ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      simp
    | coe r₂ =>
      cases hxm : f (t • x₁ + (1 - t) • x₂) with
      | bot => exact absurd hxm (hbot _)
      | top =>
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        simp only [← EReal.coe_add, ← EReal.coe_mul]
        exact iff_of_false (not_le_of_gt (EReal.coe_lt_top _)) (not_le_of_gt (EReal.coe_lt_top _))
      | coe rm =>
        simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        constructor <;> intro h <;> nlinarith [hnsq]

/-- **Example 2.5 (`\label{example3}`)**: if `a ≤ 0` and `f : X → EReal` is `Φ_{Q, a}`-convex on
an inner product space `X`, then `f` is `(-a)`-weakly convex and lower semicontinuous. -/
theorem isWeaklyConvex_of_isPhiConvex_phiQuad {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {a : ℝ} (ha : a ≤ 0) {f : X → EReal}
    (hf : Convex.IsPhiConvex (phiQuad X a) f) :
    IsWeaklyConvex (-a) f ∧ LowerSemicontinuous f := by
  have hf' : ∀ x, f x = ⨆ φ ∈ Convex.phiSupport (phiQuad X a) f, (φ x : EReal) :=
    (Convex.isPhiConvex_def (phiQuad X a) f).1 hf
  have hlsc : LowerSemicontinuous f := by
    have heq : f = fun x ↦ ⨆ φ ∈ Convex.phiSupport (phiQuad X a) f, (φ x : EReal) :=
      funext hf'
    rw [heq]
    refine lowerSemicontinuous_iSup fun φ ↦ lowerSemicontinuous_iSup fun hφ ↦ ?_
    rcases mem_phiQuad_iff.1 (Convex.mem_phiSupport_iff.1 hφ).1 with ⟨u, c, rfl⟩
    have hcont : Continuous (fun x : X ↦ a * ‖x‖ ^ 2 + ⟪u, x⟫ + c) :=
      ((continuous_const.mul (continuous_norm.pow 2)).add
        (continuous_const.inner continuous_id)).add continuous_const
    exact (EReal.continuous_coe_iff.2 hcont).lowerSemicontinuous
  refine ⟨⟨by linarith, ?_⟩, hlsc⟩
  intro p₁ hp₁ p₂ hp₂ s t hs ht hst
  rw [Convex.mem_epigraph_iff] at hp₁ hp₂ ⊢
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rw [hf' (s • p₁.1 + t • p₂.1)]
  have hsup : (⨆ φ ∈ Convex.phiSupport (phiQuad X a) f, (φ (s • p₁.1 + t • p₂.1) : EReal)) +
      ((-a * ‖s • p₁.1 + t • p₂.1‖ ^ 2 : ℝ) : EReal) ≤
      ((s * p₁.2 + t * p₂.2 : ℝ) : EReal) := by
    have hstep : ∀ φ ∈ Convex.phiSupport (phiQuad X a) f,
        ((φ (s • p₁.1 + t • p₂.1) + (-a) * ‖s • p₁.1 + t • p₂.1‖ ^ 2 : ℝ) : EReal) ≤
          ((s * p₁.2 + t * p₂.2 : ℝ) : EReal) := by
      intro φ hφ
      have hφ' := Convex.mem_phiSupport_iff.1 hφ
      rcases mem_phiQuad_iff.1 hφ'.1 with ⟨u, c, rfl⟩
      have h1 : ((⟪u, p₁.1⟫ + c : ℝ) : EReal) ≤ (p₁.2 : EReal) := by
        have hle := add_le_add (hφ'.2 p₁.1) (le_refl ((-a * ‖p₁.1‖ ^ 2 : ℝ) : EReal))
        refine le_trans ?_ (hle.trans hp₁)
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        ring_nf; rfl
      have h2 : ((⟪u, p₂.1⟫ + c : ℝ) : EReal) ≤ (p₂.2 : EReal) := by
        have hle := add_le_add (hφ'.2 p₂.1) (le_refl ((-a * ‖p₂.1‖ ^ 2 : ℝ) : EReal))
        refine le_trans ?_ (hle.trans hp₂)
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        ring_nf; rfl
      rw [EReal.coe_le_coe_iff] at h1 h2 ⊢
      simp only [inner_add_right, real_inner_smul_right]
      have hcancel : a * ‖s • p₁.1 + t • p₂.1‖ ^ 2 + (s * ⟪u, p₁.1⟫ + t * ⟪u, p₂.1⟫) + c +
          -a * ‖s • p₁.1 + t • p₂.1‖ ^ 2 = s * (⟪u, p₁.1⟫ + c) + t * (⟪u, p₂.1⟫ + c) := by
        linear_combination -c * hst
      rw [hcancel]
      nlinarith
    have hmove : (⨆ φ ∈ Convex.phiSupport (phiQuad X a) f, (φ (s • p₁.1 + t • p₂.1) : EReal)) +
        ((-a * ‖s • p₁.1 + t • p₂.1‖ ^ 2 : ℝ) : EReal) =
        ⨆ φ ∈ Convex.phiSupport (phiQuad X a) f,
          ((φ (s • p₁.1 + t • p₂.1) + (-a) * ‖s • p₁.1 + t • p₂.1‖ ^ 2 : ℝ) : EReal) := by
      have hadd_sub (x : EReal) (r : ℝ) : x + (r : EReal) = x - ((-r : ℝ) : EReal) := by
        cases x with
        | bot => simp [sub_eq_add_neg]
        | top => simp [sub_eq_add_neg]
        | coe q => norm_cast; ring
      rw [hadd_sub, ← EReal.iSup_sub_coe]
      congr 1
      ext φ
      rw [← EReal.iSup_sub_coe]
      congr 1
      ext _
      rw [← hadd_sub, ← EReal.coe_add]
    rw [hmove]
    exact iSup₂_le hstep
  exact hsup

end Section2

/-! ### Section 3: Construction of the Conjugate Dual -/

section Section3

variable {X Y : Type*}

/-- Primal optimal value `val(CP) = ⨅ x, (f x + g (L x))` of the composite minimization problem
(`\label{prob:CP}`). -/
def primalVal (f : X → EReal) (g : Y → EReal) (L : X → Y) : EReal :=
  ⨅ x : X, (f x + g (L x))

/-- Definitional expansion of `primalVal`. -/
theorem primalVal_def (f : X → EReal) (g : Y → EReal) (L : X → Y) :
    primalVal f g L = ⨅ x : X, (f x + g (L x)) := by
  unfold primalVal; rfl

/-- Primal value in conjugate form: `val(CP) = -(f + g ∘ L)^*(0)` (Section 4, line 508). -/
theorem primalVal_eq_neg_phiConjugate_zero (f : X → EReal) (g : Y → EReal) (L : X → Y) :
    primalVal f g L = -Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 := by
  rw [primalVal_def, Convex.phiConjugate_zero, neg_neg]

/-- Perturbation function `β(x, y) = f x + g (L x + y)` (`\label{eq:beta-CP}`). -/
def perturbFun [Add Y] (f : X → EReal) (g : Y → EReal) (L : X → Y) (x : X) (y : Y) : EReal :=
  f x + g (L x + y)

/-- Definitional expansion of `perturbFun`. -/
theorem perturbFun_def [Add Y] (f : X → EReal) (g : Y → EReal) (L : X → Y) (x : X) (y : Y) :
    perturbFun f g L x y = f x + g (L x + y) := by
  unfold perturbFun; rfl

/-- Coupling function `c(φ, ψ, x, y) = φ x + ψ (L x + y) - ψ (L x)` (`\label{eq:coupling func}`). -/
def coupling [Add Y] (L : X → Y) (φ : X → ℝ) (ψ : Y → ℝ) (x : X) (y : Y) : ℝ :=
  φ x + ψ (L x + y) - ψ (L x)

/-- Definitional expansion of `coupling`. -/
theorem coupling_def [Add Y] (L : X → Y) (φ : X → ℝ) (ψ : Y → ℝ) (x : X) (y : Y) :
    coupling L φ ψ x y = φ x + ψ (L x + y) - ψ (L x) := by
  unfold coupling; rfl

/-- The `c`-conjugate `β^c(φ, ψ) = ⨆ x, ⨆ y, (c(φ, ψ, x, y) - β(x, y))`
(`\label{eq:beta-conj}`). -/
def couplingConjugate [Add Y] (f : X → EReal) (g : Y → EReal) (L : X → Y)
    (φ : X → ℝ) (ψ : Y → ℝ) : EReal :=
  ⨆ x : X, ⨆ y : Y, ((coupling L φ ψ x y : EReal) - perturbFun f g L x y)

/-- Definitional expansion of `couplingConjugate`. -/
theorem couplingConjugate_def [Add Y] (f : X → EReal) (g : Y → EReal) (L : X → Y)
    (φ : X → ℝ) (ψ : Y → ℝ) :
    couplingConjugate f g L φ ψ =
      ⨆ x : X, ⨆ y : Y, ((coupling L φ ψ x y : EReal) - perturbFun f g L x y) := by
  unfold couplingConjugate; rfl

/-- Conjugate dual optimal value `val(DCP) = ⨆ ψ ∈ Ψ, -β^c(0, ψ)` (`\label{prob:DCP-form}`). -/
def dualVal [Add Y] (f : X → EReal) (g : Y → EReal) (L : X → Y) (Ψ : Set (Y → ℝ)) : EReal :=
  ⨆ ψ ∈ Ψ, -couplingConjugate f g L 0 ψ

/-- Definitional expansion of `dualVal`. -/
theorem dualVal_def [Add Y] (f : X → EReal) (g : Y → EReal) (L : X → Y) (Ψ : Set (Y → ℝ)) :
    dualVal f g L Ψ = ⨆ ψ ∈ Ψ, -couplingConjugate f g L 0 ψ := by
  unfold dualVal; rfl

/-- Helper: adding a non-top constant `a ≠ ⊤` distributes over `⨆` in `EReal`. -/
private theorem ereal_iSup_add_of_ne_top {ι : Sort*} (h : ι → EReal) {a : EReal}
    (ha : a ≠ ⊤) : (⨆ i, (h i + a)) = (⨆ i, h i) + a := by
  cases a with
  | top => exact absurd rfl ha
  | bot => simp
  | coe r =>
    have hsub : ∀ i, h i + (r : EReal) = h i - ((-r : ℝ) : EReal) := fun i ↦ by
      cases h i with
      | bot => simp [sub_eq_add_neg]
      | top => simp [sub_eq_add_neg]
      | coe s => norm_cast; ring
    simp_rw [hsub]
    rw [EReal.iSup_sub_coe, EReal.coe_neg, sub_eq_add_neg, neg_neg]

/-- Helper: adding any `a : EReal` distributes over `⨆ i, (h i + a)` when `a = ⊤` implies some
`h i ≠ ⊥`. -/
private theorem ereal_iSup_add_right {ι : Sort*} (h : ι → EReal) (a : EReal)
    (hne : a = ⊤ → ∃ i, h i ≠ ⊥) : (⨆ i, (h i + a)) = (⨆ i, h i) + a := by
  cases a with
  | bot => simp
  | coe r => exact ereal_iSup_add_of_ne_top h (EReal.coe_ne_top r)
  | top =>
    obtain ⟨i₀, hi₀⟩ := hne rfl
    have hsup_ne : (⨆ i, h i) ≠ ⊥ := fun hbot ↦ hi₀ (le_bot_iff.1 (hbot ▸ le_iSup h i₀))
    rw [EReal.add_top_of_ne_bot hsup_ne]
    refine le_antisymm le_top ?_
    calc (⊤ : EReal) = h i₀ + ⊤ := (EReal.add_top_of_ne_bot hi₀).symm
      _ ≤ ⨆ i, (h i + ⊤) := le_iSup (fun i ↦ h i + ⊤) i₀

/-- Explicit decomposition of `β^c(φ, ψ)` on an additive group `Y` (Section 3,
`\label{eq:beta coupling}`): `β^c(φ, ψ) = (f + ψ ∘ L)^*(φ) + g^*(ψ)`. -/
theorem couplingConjugate_eq_add [AddCommGroup Y] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (φ : X → ℝ) (ψ : Y → ℝ) :
    couplingConjugate f g L φ ψ =
      Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ + Convex.phiConjugate g ψ := by
  rw [couplingConjugate_def]
  have hinner : ∀ x : X,
      (⨆ y : Y, ((coupling L φ ψ x y : EReal) - perturbFun f g L x y)) =
        (((φ x : EReal) - (f x + (ψ (L x) : EReal))) + Convex.phiConjugate g ψ) := by
    intro x
    have hbij : (⨆ y : Y, ((coupling L φ ψ x y : EReal) - perturbFun f g L x y)) =
        ⨆ z : Y, ((((φ x : EReal) - (f x + (ψ (L x) : EReal))) + ((ψ z : EReal) - g z))) := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun y ↦ ?_
        refine le_trans ?_ (le_iSup (fun z : Y ↦
          ((φ x : EReal) - (f x + (ψ (L x) : EReal))) + ((ψ z : EReal) - g z)) (L x + y))
        rw [coupling_def, perturbFun_def]
        cases hfx : f x with
        | bot => exact absurd hfx (hf_bot x)
        | top =>
          rw [EReal.top_add_of_ne_bot (hg_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          simp [sub_eq_add_neg]
        | coe rf =>
          cases hgz : g (L x + y) with
          | bot => exact absurd hgz (hg_bot _)
          | top => simp [sub_eq_add_neg]
          | coe rg =>
            norm_cast
            linarith
      · refine iSup_le fun z ↦ ?_
        refine le_trans ?_ (le_iSup (fun y : Y ↦
          (coupling L φ ψ x y : EReal) - perturbFun f g L x y) (z - L x))
        rw [coupling_def, perturbFun_def, add_sub_cancel]
        cases hfx : f x with
        | bot => exact absurd hfx (hf_bot x)
        | top =>
          rw [EReal.top_add_of_ne_bot (hg_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          simp [sub_eq_add_neg]
        | coe rf =>
          cases hgz : g z with
          | bot => exact absurd hgz (hg_bot _)
          | top => simp [sub_eq_add_neg]
          | coe rg =>
            norm_cast
            linarith
    rw [hbij, Convex.phiConjugate_def]
    have hnetop : (φ x : EReal) - (f x + (ψ (L x) : EReal)) ≠ ⊤ := by
      cases hfx : f x with
      | bot => exact absurd hfx (hf_bot x)
      | top => simp [sub_eq_add_neg]
      | coe rf => rw [← EReal.coe_add, ← EReal.coe_sub]; exact EReal.coe_ne_top _
    have hcomm := ereal_iSup_add_of_ne_top (fun z : Y ↦ (ψ z : EReal) - g z) hnetop
    simpa only [add_comm] using hcomm
  simp_rw [hinner]
  by_cases hdom : ∃ x : X, f x ≠ ⊤
  · obtain ⟨x₀, hx₀⟩ := hdom
    rw [ereal_iSup_add_right _ _ (fun _ ↦ ⟨x₀, by
      cases hfx : f x₀ with
      | bot => exact absurd hfx (hf_bot x₀)
      | top => exact absurd hfx hx₀
      | coe rf => rw [← EReal.coe_add, ← EReal.coe_sub]; exact EReal.coe_ne_bot _⟩)]
    rw [← Convex.phiConjugate_def]
  · push Not at hdom
    have hbot_eq : ∀ x : X, (φ x : EReal) - (f x + (ψ (L x) : EReal)) = ⊥ := fun x ↦ by
      simp [hdom x, sub_eq_add_neg]
    have hconj_bot : Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ = ⊥ := by
      rw [Convex.phiConjugate_def]
      simp [hbot_eq]
    simp [hbot_eq, hconj_bot]

/-- Explicit dual objective formula (`\label{eq:beta coupling}`): when `f` and `g` are proper and
never take `⊥`, `-β^c(0, ψ) = -(f + ψ ∘ L)^*(0) - g^*(ψ)`. -/
theorem neg_couplingConjugate_zero_eq [AddCommGroup Y] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_prop : Convex.IsProper f) (hg_prop : Convex.IsProper g)
    (L : X → Y) (ψ : Y → ℝ) :
    -couplingConjugate f g L 0 ψ =
      -Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 - Convex.phiConjugate g ψ := by
  rw [couplingConjugate_eq_add hf_bot hg_bot L 0 ψ]
  have hf_ne : Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 ≠ ⊥ := by
    obtain ⟨x₀, hx₀⟩ := hf_prop
    exact Convex.phiConjugate_ne_bot_of_ne_top (x := x₀)
      (EReal.add_ne_top hx₀.2 (EReal.coe_ne_top _)) 0
  have hg_ne : Convex.phiConjugate g ψ ≠ ⊥ := hg_prop.phiConjugate_ne_bot ψ
  cases ha : Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 with
  | bot => exact absurd ha hf_ne
  | top =>
    rw [EReal.top_add_of_ne_bot hg_ne, EReal.neg_top, sub_eq_add_neg, EReal.bot_add]
  | coe a =>
    cases hb : Convex.phiConjugate g ψ with
    | bot => exact absurd hb hg_ne
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot a), EReal.neg_top, sub_eq_add_neg,
        EReal.neg_top, EReal.add_bot]
    | coe b =>
      norm_cast
      ring

/-- General conjugate-dual value representation (`\label{prob:DCP-general}`):
`val(DCP) = - ⨅ ψ ∈ Ψ, ((f + ψ ∘ L)^*(0) + g^*(ψ))`. -/
theorem dualVal_eq_neg_iInf [AddCommGroup Y] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (Ψ : Set (Y → ℝ)) :
    dualVal f g L Ψ =
      -(⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
        Convex.phiConjugate g ψ)) := by
  rw [dualVal_def]
  simp_rw [couplingConjugate_eq_add hf_bot hg_bot L 0]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ψ hψ ↦ ?_
    exact EReal.neg_le_neg_iff.2 (biInf_le (fun ψ : Y → ℝ ↦
      Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 + Convex.phiConjugate g ψ) hψ)
  · rw [EReal.neg_le]
    refine le_iInf₂ fun ψ hψ ↦ ?_
    rw [EReal.neg_le]
    exact le_biSup (fun ψ : Y → ℝ ↦
      -(Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 + Convex.phiConjugate g ψ)) hψ

/-- **Example 3.1 (first bullet, `\label{eq:dual-v2}`)**: rewriting `val(DCP)` in terms of
`f^*(-ψ ∘ L)` and `g^*(ψ)`. -/
theorem dualVal_eq_of_neg_comp [AddCommGroup Y] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_prop : Convex.IsProper f) (hg_prop : Convex.IsProper g)
    (L : X → Y) (Ψ : Set (Y → ℝ)) :
    dualVal f g L Ψ =
      ⨆ ψ ∈ Ψ, (-Convex.phiConjugate f (fun x ↦ -ψ (L x)) - Convex.phiConjugate g ψ) := by
  rw [dualVal_def]
  refine iSup_congr fun ψ ↦ iSup_congr fun _ ↦ ?_
  rw [neg_couplingConjugate_zero_eq hf_bot hg_bot hf_prop hg_prop L ψ, Convex.phiConjugate_add_coe]
  simp

/-- **Example 3.1 (second bullet, `\label{eq:dual-v3}`)**: when every `ψ ∘ L` is `Φ`-convex, the
dual value dominates `⨆ ψ ∈ Ψ, ⨆ φ ∈ supp_Φ(ψ ∘ L), (-f^*(-φ) - g^*(ψ))`. -/
theorem dualVal_ge_of_comp_isPhiConvex [AddCommGroup Y] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_prop : Convex.IsProper f) (hg_prop : Convex.IsProper g)
    (L : X → Y) (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ)) :
    (⨆ ψ ∈ Ψ, ⨆ φ ∈ Convex.phiSupport Φ (fun x ↦ (ψ (L x) : EReal)),
        (-Convex.phiConjugate f (fun x ↦ -φ x) - Convex.phiConjugate g ψ)) ≤
      dualVal f g L Ψ := by
  rw [dualVal_eq_of_neg_comp hf_bot hg_bot hf_prop hg_prop L Ψ]
  refine iSup₂_le fun ψ hψ ↦ iSup₂_le fun φ hφ ↦ ?_
  have hφ' := Convex.mem_phiSupport_iff.1 hφ
  have hle : Convex.phiConjugate f (fun x ↦ -ψ (L x)) ≤ Convex.phiConjugate f (fun x ↦ -φ x) :=
    Convex.phiConjugate_mono_elem f fun x ↦ neg_le_neg (EReal.coe_le_coe_iff.1 (hφ'.2 x))
  have hsub : -Convex.phiConjugate f (fun x ↦ -φ x) - Convex.phiConjugate g ψ ≤
      -Convex.phiConjugate f (fun x ↦ -ψ (L x)) - Convex.phiConjugate g ψ :=
    EReal.sub_le_sub (EReal.neg_le_neg_iff.2 hle) (le_refl _)
  exact hsub.trans (le_biSup (fun ψ' : Y → ℝ ↦
    -Convex.phiConjugate f (fun x ↦ -ψ' (L x)) - Convex.phiConjugate g ψ') hψ)

/-- **Example 3.2(1) (`\label{eq:example dual 1}`)**: for continuous linear `L : X →L[ℝ] Y` between
normed spaces and `Φ_conv`, `Ψ_conv`, every `-ψ ∘ L` belongs to `Φ_conv` and the conjugate dual
takes the Fenchel form `⨆ ψ ∈ Ψ_conv, (-f^*(-ψ ∘ L) - g^*(ψ))`. -/
theorem neg_comp_mem_phiConv_and_dualVal {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    {f : X → EReal} {g : Y → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_prop : Convex.IsProper f) (hg_prop : Convex.IsProper g) :
    (∀ ψ ∈ phiConv Y, (fun x ↦ -ψ (L x)) ∈ phiConv X) ∧
      dualVal f g L (phiConv Y) =
        ⨆ ψ ∈ phiConv Y, (-Convex.phiConjugate f (fun x ↦ -ψ (L x)) - Convex.phiConjugate g ψ) := by
  refine ⟨fun ψ hψ ↦ ?_, dualVal_eq_of_neg_comp hf_bot hg_bot hf_prop hg_prop L (phiConv Y)⟩
  rcases mem_phiConv_iff.1 hψ with ⟨v, d, rfl⟩
  refine mem_phiConv_iff.2 ⟨-(v.comp L), -d, ?_⟩
  ext x
  simp only [neg_apply, ContinuousLinearMap.comp_apply]
  ring

/-- **Example 3.2(2) (`\label{eq:example dual 2}`)**: on Hilbert spaces `X, Y` with continuous
linear `L : X →L[ℝ] Y` and quadratic elementary functions `ψ(y) = b * ‖y‖^2 + ⟪v, y⟫ + d`,
`(f + ψ ∘ L)^*(0) = (f + b * ‖L ·‖^2)^*(-⟪L^* v, ·⟫ - d)`. -/
theorem phiConjugate_quad_comp_eq {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (f : X → EReal) (b : ℝ) (v : Y) (d : ℝ) :
    Convex.phiConjugate (fun x ↦ f x + ((b * ‖L x‖ ^ 2 + ⟪v, L x⟫ + d : ℝ) : EReal)) 0 =
      Convex.phiConjugate (fun x ↦ f x + ((b * ‖L x‖ ^ 2 : ℝ) : EReal))
        (fun x ↦ -⟪ContinuousLinearMap.adjoint L v, x⟫ - d) := by
  rw [Convex.phiConjugate_add_coe, Convex.phiConjugate_add_coe]
  congr 1
  ext x
  have hadj : ⟪v, L x⟫ = ⟪ContinuousLinearMap.adjoint L v, x⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [Pi.zero_apply, hadj]
  ring

end Section3

end Papers.arxiv_2209_02177

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Pavel Gumenyuk, "Shearing
   maps and a Runge map of the unit ball which does not embed into a Loewner chain with range
   $\mathbb C^n$", arXiv:2202.00483, https://arxiv.org/abs/2202.00483. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import PaperLib.Analysis.Complex.CasoratiWeierstrass
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Holomorphic Ball Mappings, Loewner Chains, and Subclasses of $S(\mathbb{B}^n)$

This module formalizes under standard Lean axioms the foundational function-space carriers,
subclasses of normalized univalent holomorphic mappings on the Euclidean unit ball, Loewner chain
notions, Runge and starshapelike domains, and introductory structural properties from the work of
Filippo Bracci and Pavel Gumenyuk (`arXiv:2202.00483v1`) on shearing maps and the Loewner embedding
problem on $\mathbb{B}^n$.

## Main declarations

* `Papers.arxiv_2202_00483.unitBall`, `Papers.arxiv_2202_00483.originBall`,
  `Papers.arxiv_2202_00483.pair2`, `Papers.arxiv_2202_00483.proj2Zero`,
  `Papers.arxiv_2202_00483.proj2One`: the open Euclidean unit ball
  $\mathbb{B}^n \subset \mathbb{C}^n$ and explicit coordinate constructors and continuous linear
  projections on $\mathbb{C}^2$.
* `Papers.arxiv_2202_00483.HolomorphicBallMap`,
  `Papers.arxiv_2202_00483.IsNormalFamily`,
  `Papers.arxiv_2202_00483.IsNormalFamily.exists_norm_le_on_isCompact`: the space
  $H(\mathbb{B}^n)$ of holomorphic mappings $\mathbb{B}^n \to \mathbb{C}^n$ endowed with the
  topology of uniform convergence on compacta, complex vector space structure, Fréchet
  differentials, entire left-composition, and normal families with uniform compact bounds.
* `Papers.arxiv_2202_00483.IsNormalized`, `Papers.arxiv_2202_00483.classS`,
  `Papers.arxiv_2202_00483.classU0`, `Papers.arxiv_2202_00483.classA0`,
  `Papers.arxiv_2202_00483.entireCompSet`: normalized holomorphic mappings, the univalent class
  $S(\mathbb{B}^n)$, normalized univalent entire maps $U_0(\mathbb{C}^n)$, normalized entire
  automorphisms $A_0(\mathbb{C}^n)$, and post-composition families $\Phi \circ \mathcal{F}$.
* `Papers.arxiv_2202_00483.IsLoewnerChain`, `Papers.arxiv_2202_00483.IsNormalLoewnerChain`,
  `Papers.arxiv_2202_00483.loewnerRange`, `Papers.arxiv_2202_00483.EmbedsIntoLoewnerChain`,
  `Papers.arxiv_2202_00483.classS0`, `Papers.arxiv_2202_00483.classS1`,
  `Papers.arxiv_2202_00483.IsRungeDomain`, `Papers.arxiv_2202_00483.classSR`,
  `Papers.arxiv_2202_00483.classSStar`, `Papers.arxiv_2202_00483.IsHolomorphicAutomorphism`,
  `Papers.arxiv_2202_00483.IsStarshapelikeDomain`,
  `Papers.arxiv_2202_00483.IsStarshapelikeMap`: Loewner chains, normal Loewner chains, Loewner
  range, and the subclasses $S^0(\mathbb{B}^n)$, $S^1(\mathbb{B}^n)$, $S_R(\mathbb{B}^n)$,
  $S^*(\mathbb{B}^n)$, and starshapelike mappings.
* `Papers.arxiv_2202_00483.entireCompSet_classU0_classS`,
  `Papers.arxiv_2202_00483.entireCompSet_classA0_classS`,
  `Papers.arxiv_2202_00483.classU0_one_eq_singleton_id`,
  `Papers.arxiv_2202_00483.classA0_one_eq_singleton_id`,
  `Papers.arxiv_2202_00483.not_isCompact_classS`,
  `Papers.arxiv_2202_00483.classSStar_subset_classS0`,
  `Papers.arxiv_2202_00483.entireCompSet_classU0_isLoewnerChain`: introductory structural
  identities, one-dimensional rigidity $A_0(\mathbb{C}) = U_0(\mathbb{C}) = \{\mathrm{Id}\}$,
  higher-dimensional non-compactness of $S(\mathbb{B}^n)$ ($n \ge 2$), starlike embedding
  $S^*(\mathbb{B}^n) \subseteq S^0(\mathbb{B}^n)$, and invariance of Loewner chains under left
  composition with $U_0(\mathbb{C}^n)$.

## Source correspondence

* Section 1 (`main.tex`, lines 74–141): `unitBall`, `HolomorphicBallMap`, `IsNormalFamily`,
  `IsNormalized`, `classS`, `classU0`, `classA0`, `entireCompSet`,
  `entireCompSet_classA0_classS`, `classU0_one_eq_singleton_id`, `classA0_one_eq_singleton_id`,
  `not_isCompact_classS`, `IsLoewnerChain` (`Definition 1.2`), `IsNormalLoewnerChain`,
  `loewnerRange`, `EmbedsIntoLoewnerChain`, `classS0`, `classS1`, `IsRungeDomain`, `classSR`,
  `classSStar_subset_classS0`, `entireCompSet_classU0_isLoewnerChain`.
* Section 2 (`main.tex`, lines 253, 307–314): `classSStar`, `IsHolomorphicAutomorphism`,
  `IsStarshapelikeDomain` (`Definition 2.5`), `IsStarshapelikeMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_00483

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace NNReal Polynomial

/-! ### 1. Euclidean Unit Ball and $\mathbb{C}^2$ Coordinate API -/

/-- The open Euclidean unit ball $\mathbb{B}^n = \{z \in \mathbb{C}^n : \|z\| < 1\}$ in
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def unitBall (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  Metric.ball 0 1

/-- Definitional unfolding of `unitBall`. -/
theorem unitBall_def (n : ℕ) : unitBall n = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := rfl

/-- Membership in `unitBall n` is equivalent to `‖z‖ < 1`. -/
@[simp, grind =]
theorem mem_unitBall_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ unitBall n ↔ ‖z‖ < 1 := by simp [unitBall]

/-- The origin belongs to `unitBall n` for every `n : ℕ`. -/
theorem zero_mem_unitBall (n : ℕ) : (0 : EuclideanSpace ℂ (Fin n)) ∈ unitBall n := by
  simp [unitBall]

/-- `unitBall n` is an open subset of `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_unitBall (n : ℕ) : IsOpen (unitBall n) := Metric.isOpen_ball

/-- `unitBall n` is convex over `ℝ`. -/
theorem convex_unitBall (n : ℕ) : Convex ℝ (unitBall n) := convex_ball 0 1

/-- `unitBall n` is preconnected. -/
theorem isPreconnected_unitBall (n : ℕ) : IsPreconnected (unitBall n) :=
  (convex_unitBall n).isPreconnected

/-- `unitBall n` is connected. -/
theorem isConnected_unitBall (n : ℕ) : IsConnected (unitBall n) :=
  ⟨⟨0, zero_mem_unitBall n⟩, isPreconnected_unitBall n⟩

/-- The origin `0` bundled as a point of `unitBall n`. -/
def originBall (n : ℕ) : unitBall n := ⟨0, zero_mem_unitBall n⟩

/-- Underlying vector of `originBall n`. -/
@[simp]
theorem coe_originBall (n : ℕ) : ((originBall n : unitBall n) : EuclideanSpace ℂ (Fin n)) = 0 :=
  rfl

/-- First coordinate continuous `ℂ`-linear projection `EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ`. -/
noncomputable abbrev proj2Zero : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  EuclideanSpace.proj (0 : Fin 2)

/-- Second coordinate continuous `ℂ`-linear projection `EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ`. -/
noncomputable abbrev proj2One : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  EuclideanSpace.proj (1 : Fin 2)

/-- Explicit pair constructor `(z₁, z₂) ∈ ℂ²` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def pair2 (z₁ z₂ : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![z₁, z₂]

/-- Definitional unfolding of `pair2`. -/
theorem pair2_def (z₁ z₂ : ℂ) : pair2 z₁ z₂ = WithLp.toLp 2 ![z₁, z₂] := rfl

/-- First coordinate of `pair2 z₁ z₂`. -/
@[simp]
theorem pair2_apply_zero (z₁ z₂ : ℂ) : pair2 z₁ z₂ 0 = z₁ := rfl

/-- Second coordinate of `pair2 z₁ z₂`. -/
@[simp]
theorem pair2_apply_one (z₁ z₂ : ℂ) : pair2 z₁ z₂ 1 = z₂ := rfl

/-- Eta-expansion of any vector `z : EuclideanSpace ℂ (Fin 2)` as `pair2 (z 0) (z 1)`. -/
@[simp]
theorem pair2_eta (z : EuclideanSpace ℂ (Fin 2)) : pair2 (z 0) (z 1) = z := by
  ext i; fin_cases i <;> rfl

/-- `pair2 0 0` is the zero vector in `EuclideanSpace ℂ (Fin 2)`. -/
@[simp]
theorem pair2_zero : pair2 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Coordinatewise addition for `pair2`. -/
theorem pair2_add (z₁ z₂ w₁ w₂ : ℂ) :
    pair2 (z₁ + w₁) (z₂ + w₂) = pair2 z₁ z₂ + pair2 w₁ w₂ := by ext i; fin_cases i <;> rfl

/-- Coordinatewise subtraction for `pair2`. -/
theorem pair2_sub (z₁ z₂ w₁ w₂ : ℂ) :
    pair2 (z₁ - w₁) (z₂ - w₂) = pair2 z₁ z₂ - pair2 w₁ w₂ := by ext i; fin_cases i <;> rfl

/-- Coordinatewise negation for `pair2`. -/
theorem pair2_neg (z₁ z₂ : ℂ) : pair2 (-z₁) (-z₂) = -pair2 z₁ z₂ := by
  ext i; fin_cases i <;> rfl

/-- Scalar multiplication on `pair2` over any scalar type acting on `ℂ`. -/
theorem pair2_smul {R : Type*} [SMul R ℂ] (c : R) (z₁ z₂ : ℂ) :
    pair2 (c • z₁) (c • z₂) = c • pair2 z₁ z₂ := by ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm of `pair2 z₁ z₂`. -/
theorem norm_pair2_sq (z₁ z₂ : ℂ) : ‖pair2 z₁ z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

/-- `pair2 z₁ z₂` lies in `unitBall 2` if and only if `‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 < 1`. -/
@[grind =]
theorem pair2_mem_unitBall_iff {z₁ z₂ : ℂ} :
    pair2 z₁ z₂ ∈ unitBall 2 ↔ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 < 1 := by
  rw [mem_unitBall_iff, ← norm_pair2_sq z₁ z₂]
  have h0 : 0 ≤ ‖pair2 z₁ z₂‖ := norm_nonneg _
  constructor <;> intro h <;> nlinarith

/-- Complex inner product of two `pair2` vectors in `EuclideanSpace ℂ (Fin 2)`. -/
theorem inner_pair2 (z₁ z₂ w₁ w₂ : ℂ) :
    ⟪pair2 z₁ z₂, pair2 w₁ w₂⟫_ℂ = conj z₁ * w₁ + conj z₂ * w₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Decomposition of `pair2 z₁ z₂` along the standard basis vectors `EuclideanSpace.single`. -/
theorem pair2_eq_smul_single (z₁ z₂ : ℂ) :
    pair2 z₁ z₂ = z₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
      z₂ • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Fréchet derivative of `x ↦ pair2 (f₁ x) (f₂ x)`. -/
theorem hasFDerivAt_pair2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f₁ f₂ : E → ℂ} {f₁' f₂' : E →L[ℂ] ℂ} {x : E}
    (hf₁ : HasFDerivAt f₁ f₁' x) (hf₂ : HasFDerivAt f₂ f₂' x) :
    HasFDerivAt (fun y ↦ pair2 (f₁ y) (f₂ y))
      (f₁'.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
        f₂'.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) x := by
  have hfun : (fun y ↦ pair2 (f₁ y) (f₂ y)) =
      fun y ↦ f₁ y • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        f₂ y • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) :=
    funext fun y ↦ pair2_eq_smul_single (f₁ y) (f₂ y)
  rw [hfun]
  exact (hf₁.smul_const _).add (hf₂.smul_const _)

/-- Complex differentiability at `x` of `y ↦ pair2 (f₁ y) (f₂ y)`. -/
theorem differentiableAt_pair2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f₁ f₂ : E → ℂ} {x : E}
    (hf₁ : DifferentiableAt ℂ f₁ x) (hf₂ : DifferentiableAt ℂ f₂ x) :
    DifferentiableAt ℂ (fun y ↦ pair2 (f₁ y) (f₂ y)) x :=
  (hasFDerivAt_pair2 hf₁.hasFDerivAt hf₂.hasFDerivAt).differentiableAt

/-! ### 2. Space $H(\mathbb{B}^n)$ (`HolomorphicBallMap n`) and Compact-Open Topology -/

/-- Bundled holomorphic mapping $f : \mathbb{B}^n \to \mathbb{C}^n$ on the open Euclidean unit ball,
represented by its underlying continuous map `toContinuousMap` whose extension by zero outside
`unitBall n` is complex differentiable on `unitBall n`. -/
structure HolomorphicBallMap (n : ℕ) where
  /-- Underlying continuous map `unitBall n → EuclideanSpace ℂ (Fin n)`. -/
  toContinuousMap : C(unitBall n, EuclideanSpace ℂ (Fin n))
  /-- Complex differentiability on `unitBall n` of the zero-extension to `ℂ^n`. -/
  differentiableOn_extend :
    DifferentiableOn ℂ (Function.extend Subtype.val toContinuousMap 0) (unitBall n)

namespace HolomorphicBallMap

section Basic

variable {n : ℕ}

/-- Underlying function coercion `unitBall n → EuclideanSpace ℂ (Fin n)` of a
`HolomorphicBallMap`. -/
@[coe]
def toFun' (f : HolomorphicBallMap n) : unitBall n → EuclideanSpace ℂ (Fin n) :=
  f.toContinuousMap

instance instCoeFun : CoeFun (HolomorphicBallMap n)
    (fun _ ↦ unitBall n → EuclideanSpace ℂ (Fin n)) := ⟨toFun'⟩

theorem toContinuousMap_injective :
    Function.Injective (HolomorphicBallMap.toContinuousMap (n := n)) := by
  intro f g h; cases f; cases g; congr

/-- Two holomorphic ball maps are equal if they agree at every point of `unitBall n`. -/
@[ext]
theorem ext {f g : HolomorphicBallMap n} (h : ∀ z : unitBall n, f z = g z) : f = g :=
  toContinuousMap_injective (ContinuousMap.ext h)

@[simp]
theorem coe_toContinuousMap (f : HolomorphicBallMap n) : ⇑f.toContinuousMap = ⇑f := rfl

@[simp]
theorem toContinuousMap_apply (f : HolomorphicBallMap n) (z : unitBall n) :
    f.toContinuousMap z = f z := rfl

@[simp]
theorem mk_apply (F : C(unitBall n, EuclideanSpace ℂ (Fin n)))
    (hF : DifferentiableOn ℂ (Function.extend Subtype.val F 0) (unitBall n)) (z : unitBall n) :
    (HolomorphicBallMap.mk F hF) z = F z := rfl

/-- Ambient extension `EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)` of `f ∈ H(𝔹^n)`
obtained by extending `f` by `0` outside `unitBall n`. -/
noncomputable def extend (f : HolomorphicBallMap n) :
    EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
  Function.extend Subtype.val f.toContinuousMap 0

/-- Definitional unfolding of `HolomorphicBallMap.extend`. -/
theorem extend_def (f : HolomorphicBallMap n) :
    f.extend = Function.extend Subtype.val f.toContinuousMap 0 := rfl

/-- Evaluating `f.extend` at a subtype element `z : unitBall n` recovers `f z`. -/
@[simp]
theorem extend_coe (f : HolomorphicBallMap n) (z : unitBall n) :
    f.extend z.1 = f z :=
  Subtype.val_injective.extend_apply f.toContinuousMap 0 z

/-- Evaluating `f.extend` at `z ∈ unitBall n` agrees with `f ⟨z, hz⟩`. -/
theorem extend_of_mem (f : HolomorphicBallMap n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) : f.extend z = f ⟨z, hz⟩ :=
  f.extend_coe ⟨z, hz⟩

/-- Outside `unitBall n`, `f.extend` vanishes. -/
@[simp]
theorem extend_of_not_mem (f : HolomorphicBallMap n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∉ unitBall n) : f.extend z = 0 := by
  rw [extend_def, Function.extend_apply']
  · rfl
  · rintro ⟨w, rfl⟩; exact hz w.2

/-- `f.extend` is complex differentiable on `unitBall n`. -/
theorem differentiableOn_extend' (f : HolomorphicBallMap n) :
    DifferentiableOn ℂ f.extend (unitBall n) :=
  f.differentiableOn_extend

/-- `f.extend` is complex differentiable at every point `z ∈ unitBall n`. -/
theorem differentiableAt_extend (f : HolomorphicBallMap n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) : DifferentiableAt ℂ f.extend z :=
  (f.differentiableOn_extend' z hz).differentiableAt ((isOpen_unitBall n).mem_nhds hz)

/-- The range of `f : HolomorphicBallMap n` equals `f.extend '' unitBall n`. -/
theorem range_eq_image_extend (f : HolomorphicBallMap n) :
    Set.range f = f.extend '' unitBall n := by
  ext w; constructor
  · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, f.extend_coe z⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (f.extend_of_mem hz).symm⟩

/-- `f.extend` is injective on `unitBall n` if and only if `f` is injective. -/
@[simp, grind =]
theorem injOn_extend_iff_injective (f : HolomorphicBallMap n) :
    Set.InjOn f.extend (unitBall n) ↔ Function.Injective f := by
  constructor
  · intro hinj z w hzw
    apply Subtype.ext
    exact hinj z.2 w.2 (by rw [f.extend_coe, f.extend_coe, hzw])
  · intro hinj z hz w hw hzw
    have h : f ⟨z, hz⟩ = f ⟨w, hw⟩ := by rw [← f.extend_of_mem hz, ← f.extend_of_mem hw, hzw]
    exact congrArg Subtype.val (hinj h)

/-- Construct a `HolomorphicBallMap n` from an ambient map
`F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)` that is complex differentiable on
`unitBall n`. -/
noncomputable def ofDifferentiableOn
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hF : DifferentiableOn ℂ F (unitBall n)) : HolomorphicBallMap n where
  toContinuousMap := ⟨(unitBall n).domRestrict F, hF.continuousOn.domRestrict⟩
  differentiableOn_extend := by
    exact DifferentiableOn.congr hF fun z hz ↦
      Subtype.val_injective.extend_apply (⟨(unitBall n).domRestrict F,
        hF.continuousOn.domRestrict⟩ : C(unitBall n, EuclideanSpace ℂ (Fin n))) 0 ⟨z, hz⟩

/-- Pointwise evaluation of `ofDifferentiableOn F hF`. -/
@[simp]
theorem ofDifferentiableOn_apply
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hF : DifferentiableOn ℂ F (unitBall n)) (z : unitBall n) :
    ofDifferentiableOn F hF z = F z.1 := rfl

/-- `extend` of `ofDifferentiableOn F hF` agrees with `F` on `unitBall n`. -/
theorem eqOn_extend_ofDifferentiableOn
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hF : DifferentiableOn ℂ F (unitBall n)) :
    Set.EqOn (ofDifferentiableOn F hF).extend F (unitBall n) := fun _ hz ↦
  (ofDifferentiableOn F hF).extend_of_mem hz

/-- Complex Fréchet differential $df(z)$ of `f : HolomorphicBallMap n` at
`z : EuclideanSpace ℂ (Fin n)`. -/
noncomputable def differential (f : HolomorphicBallMap n) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  fderiv ℂ f.extend z

/-- Definitional unfolding of `HolomorphicBallMap.differential`. -/
theorem differential_def (f : HolomorphicBallMap n) (z : EuclideanSpace ℂ (Fin n)) :
    f.differential z = fderiv ℂ f.extend z := rfl

/-- `f.extend` has complex Fréchet derivative `f.differential z` at every `z ∈ unitBall n`. -/
theorem hasFDerivAt_extend (f : HolomorphicBallMap n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) : HasFDerivAt f.extend (f.differential z) z :=
  (f.differentiableAt_extend hz).hasFDerivAt

/-- At any `z ∈ unitBall n`, the differential of `ofDifferentiableOn F hF` equals `fderiv ℂ F z`. -/
@[simp]
theorem differential_ofDifferentiableOn
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : DifferentiableOn ℂ F (unitBall n)) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) :
    (ofDifferentiableOn F hF).differential z = fderiv ℂ F z := by
  rw [differential_def]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_unitBall n).mem_nhds hz] with w hw
  exact eqOn_extend_ofDifferentiableOn F hF hw

end Basic

section AlgebraAndComposition

variable {n : ℕ}

noncomputable instance instZero : Zero (HolomorphicBallMap n) where
  zero := ⟨0, by
    exact DifferentiableOn.congr (differentiableOn_const (0 : EuclideanSpace ℂ (Fin n)))
      fun z hz ↦ Subtype.val_injective.extend_apply
        (0 : C(unitBall n, EuclideanSpace ℂ (Fin n))) (0 : EuclideanSpace ℂ (Fin n) → _) ⟨z, hz⟩⟩

noncomputable instance instAdd : Add (HolomorphicBallMap n) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, by
    refine DifferentiableOn.congr
      (DifferentiableOn.add f.differentiableOn_extend' g.differentiableOn_extend')
      fun z hz ↦ ?_
    rw [Subtype.val_injective.extend_apply
      (f.toContinuousMap + g.toContinuousMap) (0 : EuclideanSpace ℂ (Fin n) → _) ⟨z, hz⟩,
      ContinuousMap.add_apply, Pi.add_apply, f.extend_of_mem hz, g.extend_of_mem hz]
    rfl⟩

noncomputable instance instNeg : Neg (HolomorphicBallMap n) where
  neg f := ⟨-f.toContinuousMap, by
    refine DifferentiableOn.congr (DifferentiableOn.neg f.differentiableOn_extend') fun z hz ↦ ?_
    rw [Subtype.val_injective.extend_apply
      (-f.toContinuousMap) (0 : EuclideanSpace ℂ (Fin n) → _) ⟨z, hz⟩,
      ContinuousMap.neg_apply, Pi.neg_apply, f.extend_of_mem hz]
    rfl⟩

noncomputable instance instSub : Sub (HolomorphicBallMap n) where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap, by
    refine DifferentiableOn.congr
      (DifferentiableOn.sub f.differentiableOn_extend' g.differentiableOn_extend')
      fun z hz ↦ ?_
    rw [Subtype.val_injective.extend_apply
      (f.toContinuousMap - g.toContinuousMap) (0 : EuclideanSpace ℂ (Fin n) → _) ⟨z, hz⟩,
      ContinuousMap.sub_apply, Pi.sub_apply, f.extend_of_mem hz, g.extend_of_mem hz]
    rfl⟩

noncomputable instance instSMulComplex : SMul ℂ (HolomorphicBallMap n) where
  smul c f := ⟨c • f.toContinuousMap, by
    refine DifferentiableOn.congr (DifferentiableOn.const_smul f.differentiableOn_extend' c)
      fun z hz ↦ ?_
    rw [Subtype.val_injective.extend_apply
      (c • f.toContinuousMap) (0 : EuclideanSpace ℂ (Fin n) → _) ⟨z, hz⟩,
      ContinuousMap.smul_apply, Pi.smul_apply, f.extend_of_mem hz]
    rfl⟩

noncomputable instance instSMulReal : SMul ℝ (HolomorphicBallMap n) where
  smul r f := (r : ℂ) • f

noncomputable instance instSMulNat : SMul ℕ (HolomorphicBallMap n) where
  smul k f := (k : ℂ) • f

noncomputable instance instSMulInt : SMul ℤ (HolomorphicBallMap n) where
  smul k f := (k : ℂ) • f

@[simp] theorem toContinuousMap_zero : (0 : HolomorphicBallMap n).toContinuousMap = 0 := rfl

@[simp] theorem toContinuousMap_add (f g : HolomorphicBallMap n) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

@[simp] theorem toContinuousMap_neg (f : HolomorphicBallMap n) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

@[simp] theorem toContinuousMap_sub (f g : HolomorphicBallMap n) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

@[simp] theorem toContinuousMap_smul_complex (c : ℂ) (f : HolomorphicBallMap n) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

@[simp] theorem zero_apply (z : unitBall n) : (0 : HolomorphicBallMap n) z = 0 := rfl

@[simp] theorem add_apply (f g : HolomorphicBallMap n) (z : unitBall n) :
    (f + g) z = f z + g z := rfl

@[simp] theorem neg_apply (f : HolomorphicBallMap n) (z : unitBall n) : (-f) z = -f z := rfl

@[simp] theorem sub_apply (f g : HolomorphicBallMap n) (z : unitBall n) :
    (f - g) z = f z - g z := rfl

@[simp] theorem smul_complex_apply (c : ℂ) (f : HolomorphicBallMap n) (z : unitBall n) :
    (c • f) z = c • f z := rfl

@[simp] theorem smul_real_apply (r : ℝ) (f : HolomorphicBallMap n) (z : unitBall n) :
    (r • f) z = r • f z := by
  change (r : ℂ) • f z = r • f z
  ext i
  exact Complex.real_smul.symm

noncomputable instance instAddCommGroup : AddCommGroup (HolomorphicBallMap n) where
  add_assoc f g h := ext fun z ↦ add_assoc (f z) (g z) (h z)
  zero_add f := ext fun z ↦ zero_add (f z)
  add_zero f := ext fun z ↦ add_zero (f z)
  nsmul k f := k • f
  nsmul_zero f := ext fun z ↦ by
    change ((0 : ℕ) : ℂ) • f z = 0
    rw [Nat.cast_zero, zero_smul]
  nsmul_succ k f := ext fun z ↦ by
    change ((k + 1 : ℕ) : ℂ) • f z = (k : ℂ) • f z + f z
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  zsmul k f := k • f
  zsmul_zero' f := ext fun z ↦ by
    change ((0 : ℤ) : ℂ) • f z = 0
    rw [Int.cast_zero, zero_smul]
  zsmul_succ' k f := ext fun z ↦ by
    change ((Nat.succ k : ℤ) : ℂ) • f z = ((k : ℕ) : ℂ) • f z + f z
    push_cast
    rw [add_smul, one_smul]
  zsmul_neg' k f := ext fun z ↦ by
    change (Int.negSucc k : ℂ) • f z = -(((k + 1 : ℕ) : ℂ) • f z)
    push_cast
    rw [neg_smul]
  neg_add_cancel f := ext fun z ↦ neg_add_cancel (f z)
  sub_eq_add_neg f g := ext fun z ↦ sub_eq_add_neg (f z) (g z)
  add_comm f g := ext fun z ↦ add_comm (f z) (g z)

noncomputable instance instModuleComplex : Module ℂ (HolomorphicBallMap n) where
  one_smul f := ext fun z ↦ one_smul ℂ (f z)
  mul_smul a b f := ext fun z ↦ mul_smul a b (f z)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun z ↦ smul_add a (f z) (g z)
  add_smul a b f := ext fun z ↦ add_smul a b (f z)
  zero_smul f := ext fun z ↦ zero_smul ℂ (f z)

noncomputable instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (HolomorphicBallMap n) where
  smul_assoc r c f := ext fun z ↦ by
    ext i
    change ((r : ℂ) * c) * (f z) i = (r : ℂ) * (c * (f z) i)
    exact mul_assoc (r : ℂ) c ((f z) i)

noncomputable instance instModuleReal : Module ℝ (HolomorphicBallMap n) :=
  Module.compHom (HolomorphicBallMap n) (algebraMap ℝ ℂ)

@[simp]
theorem differential_zero {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (0 : HolomorphicBallMap n).differential z = 0 := by
  rw [differential_def]
  have heq : (0 : HolomorphicBallMap n).extend =ᶠ[𝓝 z] fun _ ↦ (0 : EuclideanSpace ℂ (Fin n)) := by
    filter_upwards [(isOpen_unitBall n).mem_nhds hz] with w hw
    rw [extend_of_mem _ hw, zero_apply]
  rw [heq.fderiv_eq, fderiv_const_apply]

@[simp]
theorem differential_add (f g : HolomorphicBallMap n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) :
    (f + g).differential z = f.differential z + g.differential z := by
  rw [differential_def]
  have heq : (f + g).extend =ᶠ[𝓝 z] f.extend + g.extend := by
    filter_upwards [(isOpen_unitBall n).mem_nhds hz] with w hw
    rw [extend_of_mem _ hw, add_apply, Pi.add_apply, f.extend_of_mem hw, g.extend_of_mem hw]
  rw [heq.fderiv_eq]
  exact ((f.hasFDerivAt_extend hz).add (g.hasFDerivAt_extend hz)).fderiv

@[simp]
theorem differential_neg (f : HolomorphicBallMap n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) :
    (-f).differential z = -f.differential z := by
  rw [differential_def]
  have heq : (-f).extend =ᶠ[𝓝 z] -f.extend := by
    filter_upwards [(isOpen_unitBall n).mem_nhds hz] with w hw
    rw [extend_of_mem _ hw, neg_apply, Pi.neg_apply, f.extend_of_mem hw]
  rw [heq.fderiv_eq]
  exact (f.hasFDerivAt_extend hz).neg.fderiv

@[simp]
theorem differential_sub (f g : HolomorphicBallMap n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) :
    (f - g).differential z = f.differential z - g.differential z := by
  rw [differential_def]
  have heq : (f - g).extend =ᶠ[𝓝 z] f.extend - g.extend := by
    filter_upwards [(isOpen_unitBall n).mem_nhds hz] with w hw
    rw [extend_of_mem _ hw, sub_apply, Pi.sub_apply, f.extend_of_mem hw, g.extend_of_mem hw]
  rw [heq.fderiv_eq]
  exact ((f.hasFDerivAt_extend hz).sub (g.hasFDerivAt_extend hz)).fderiv

@[simp]
theorem differential_smul (c : ℂ) (f : HolomorphicBallMap n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (c • f).differential z = c • f.differential z := by
  rw [differential_def]
  have heq : (c • f).extend =ᶠ[𝓝 z] c • f.extend := by
    filter_upwards [(isOpen_unitBall n).mem_nhds hz] with w hw
    rw [extend_of_mem _ hw, smul_complex_apply, Pi.smul_apply, f.extend_of_mem hw]
  rw [heq.fderiv_eq]
  exact ((f.hasFDerivAt_extend hz).const_smul c).fderiv

@[simp]
theorem differential_smul_real (r : ℝ) (f : HolomorphicBallMap n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (r • f).differential z = r • f.differential z := by
  change ((r : ℂ) • f).differential z = r • f.differential z
  rw [differential_smul (r : ℂ) f hz]
  ext v i
  exact Complex.real_smul.symm

/-- The identity mapping $\mathrm{Id}_{\mathbb{B}^n} \in H(\mathbb{B}^n)$. -/
noncomputable def id (n : ℕ) : HolomorphicBallMap n :=
  ofDifferentiableOn (fun z ↦ z) differentiableOn_id

@[simp] theorem id_apply (z : unitBall n) : HolomorphicBallMap.id n z = z.1 := rfl

@[simp] theorem range_id (n : ℕ) : Set.range (HolomorphicBallMap.id n) = unitBall n := by
  ext z; simp [HolomorphicBallMap.id_apply]

@[simp]
theorem differential_id {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (HolomorphicBallMap.id n).differential z =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
  rw [HolomorphicBallMap.id, differential_ofDifferentiableOn _ hz, fderiv_fun_id]

/-- Left composition $\varphi \circ f \in H(\mathbb{B}^n)$ of a holomorphic ball map `f` with an
entire mapping $\varphi : \mathbb{C}^n \to \mathbb{C}^n$. -/
noncomputable def compEntire (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hφ : Differentiable ℂ φ) (f : HolomorphicBallMap n) : HolomorphicBallMap n :=
  ofDifferentiableOn (φ ∘ f.extend)
    (Differentiable.comp_differentiableOn hφ f.differentiableOn_extend')

@[simp]
theorem compEntire_apply (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hφ : Differentiable ℂ φ) (f : HolomorphicBallMap n) (z : unitBall n) :
    compEntire φ hφ f z = φ (f z) := by simp [compEntire]

@[simp]
theorem range_compEntire (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hφ : Differentiable ℂ φ) (f : HolomorphicBallMap n) :
    Set.range (compEntire φ hφ f) = φ '' Set.range f := by ext w; simp [compEntire_apply]

/-- Chain rule for `HolomorphicBallMap.compEntire` at `z ∈ unitBall n`. -/
theorem differential_compEntire (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hφ : Differentiable ℂ φ) (f : HolomorphicBallMap n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (compEntire φ hφ f).differential z =
      (fderiv ℂ φ (f ⟨z, hz⟩)).comp (f.differential z) := by
  rw [compEntire, differential_ofDifferentiableOn _ hz]
  have hchain : HasFDerivAt (φ ∘ f.extend)
      ((fderiv ℂ φ (f.extend z)).comp (f.differential z)) z :=
    (hφ (f.extend z)).hasFDerivAt.comp z (f.hasFDerivAt_extend hz)
  rw [hchain.fderiv, f.extend_of_mem hz]

end AlgebraAndComposition

section Topology

variable {n : ℕ}

/-- Compact-open topology on `HolomorphicBallMap n`, induced from `C(unitBall n, ℂ^n)`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (HolomorphicBallMap n) :=
  TopologicalSpace.induced HolomorphicBallMap.toContinuousMap inferInstance

/-- `toContinuousMap` is a topology-inducing map from `HolomorphicBallMap n` to
`C(unitBall n, EuclideanSpace ℂ (Fin n))`. -/
theorem isInducing_toContinuousMap :
    IsInducing (HolomorphicBallMap.toContinuousMap (n := n)) := ⟨rfl⟩

/-- `toContinuousMap` is a topological embedding. -/
theorem isEmbedding_toContinuousMap :
    IsEmbedding (HolomorphicBallMap.toContinuousMap (n := n)) :=
  ⟨isInducing_toContinuousMap, toContinuousMap_injective⟩

/-- `HolomorphicBallMap n` is a Hausdorff (`T2`) topological space. -/
instance t2Space_holomorphicBallMap : T2Space (HolomorphicBallMap n) :=
  isEmbedding_toContinuousMap.t2Space

/-- Convergence in `HolomorphicBallMap n` is equivalent to locally uniform convergence of `extend`
on `unitBall n` (uniform convergence on compact subsets of $\mathbb{B}^n$). -/
theorem tendsto_holomorphicBallMap_iff_tendstoLocallyUniformlyOn
    {α : Type*} {l : Filter α} {F : α → HolomorphicBallMap n} {f : HolomorphicBallMap n} :
    Filter.Tendsto F l (𝓝 f) ↔
      TendstoLocallyUniformlyOn (fun i ↦ (F i).extend) f.extend l (unitBall n) := by
  let _ : LocallyCompactSpace (unitBall n) := (isOpen_unitBall n).locallyCompactSpace
  rw [isInducing_toContinuousMap.tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simp only [Function.comp_def, extend_coe]
  rfl

/-- Evaluation at any point `z : unitBall n` is continuous on `HolomorphicBallMap n`. -/
theorem continuous_eval (z : unitBall n) :
    Continuous (fun f : HolomorphicBallMap n ↦ f z) :=
  (continuous_eval_const z).comp isInducing_toContinuousMap.continuous

end Topology

end HolomorphicBallMap

/-! ### Normal Families in $H(\mathbb{B}^n)$ -/

/-- A subset $\mathcal{F} \subseteq H(\mathbb{B}^n)$ is a *normal family* if every sequence in
$\mathcal{F}$ admits a subsequence converging in `HolomorphicBallMap n` to a limit in
$H(\mathbb{B}^n)$. -/
def IsNormalFamily {n : ℕ} (ℱ : Set (HolomorphicBallMap n)) : Prop :=
  ∀ u : ℕ → HolomorphicBallMap n, (∀ k, u k ∈ ℱ) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : HolomorphicBallMap n,
      Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 g)

/-- Definitional unfolding of `IsNormalFamily`. -/
theorem isNormalFamily_def {n : ℕ} (ℱ : Set (HolomorphicBallMap n)) :
    IsNormalFamily ℱ =
      (∀ u : ℕ → HolomorphicBallMap n, (∀ k, u k ∈ ℱ) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : HolomorphicBallMap n,
          Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 g)) := rfl

/-- Equivalence characterization of `IsNormalFamily`. -/
@[simp, grind =]
theorem isNormalFamily_iff {n : ℕ} {ℱ : Set (HolomorphicBallMap n)} :
    IsNormalFamily ℱ ↔
      ∀ u : ℕ → HolomorphicBallMap n, (∀ k, u k ∈ ℱ) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : HolomorphicBallMap n,
          Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 g) := Iff.rfl

/-- The empty family in $H(\mathbb{B}^n)$ is a normal family. -/
theorem isNormalFamily_empty (n : ℕ) : IsNormalFamily (∅ : Set (HolomorphicBallMap n)) :=
  fun _ hu ↦ (hu 0).elim

/-- Any singleton `{f}` in $H(\mathbb{B}^n)$ is a normal family. -/
theorem isNormalFamily_singleton {n : ℕ} (f : HolomorphicBallMap n) :
    IsNormalFamily ({f} : Set (HolomorphicBallMap n)) := by
  intro u hu
  refine ⟨_root_.id, strictMono_id, f, ?_⟩
  have heq : u ∘ _root_.id = fun _ ↦ f := funext fun k ↦ Set.mem_singleton_iff.mp (hu k)
  rw [heq]; exact tendsto_const_nhds

/-- Monotonicity of `IsNormalFamily` under subset inclusion. -/
theorem IsNormalFamily.mono {n : ℕ} {ℱ 𝒢 : Set (HolomorphicBallMap n)}
    (h𝒢 : IsNormalFamily 𝒢) (hsub : ℱ ⊆ 𝒢) : IsNormalFamily ℱ :=
  fun u hu ↦ h𝒢 u fun k ↦ hsub (hu k)

/-- **Uniform boundedness on compacta for normal families**: if
$\mathcal{F} \subseteq H(\mathbb{B}^n)$ is a normal family and $K \subseteq \mathbb{B}^n$ is
compact, there exists $M \in \mathbb{R}$ such that $\|f(z)\| \le M$ for all $f \in \mathcal{F}$
and $z \in K$. -/
theorem IsNormalFamily.exists_norm_le_on_isCompact {n : ℕ} {ℱ : Set (HolomorphicBallMap n)}
    (hℱ : IsNormalFamily ℱ) {K : Set (EuclideanSpace ℂ (Fin n))}
    (hKU : K ⊆ unitBall n) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, ‖f.extend z‖ ≤ M := by
  classical
  by_contra h_unbdd
  push Not at h_unbdd
  have hex : ∀ k : ℕ, ∃ f : HolomorphicBallMap n, ∃ z : EuclideanSpace ℂ (Fin n),
      f ∈ ℱ ∧ z ∈ K ∧ (k : ℝ) < ‖f.extend z‖ := fun k ↦ by
    obtain ⟨f, hf, z, hzK, hk⟩ := h_unbdd (k : ℝ); exact ⟨f, z, hf, hzK, hk⟩
  choose u z hu hzK hnorm using hex
  obtain ⟨φ, hφ, g, hlim⟩ := hℱ u hu
  have hloc : TendstoLocallyUniformlyOn (fun j ↦ (u (φ j)).extend) g.extend atTop (unitBall n) :=
    HolomorphicBallMap.tendsto_holomorphicBallMap_iff_tendstoLocallyUniformlyOn.mp hlim
  have hunif : TendstoUniformlyOn (fun j ↦ (u (φ j)).extend) g.extend atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_unitBall n)).mp hloc K hKU hK
  obtain ⟨C, hC⟩ := hK.bddAbove_image (g.differentiableOn_extend'.continuousOn.mono hKU).norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos)
  let J : ℕ := max N (Nat.ceil (max C 0) + 2)
  have hdist : dist (g.extend (z (φ J))) ((u (φ J)).extend (z (φ J))) < 1 :=
    hN J (le_max_left _ _) (z (φ J)) (hzK (φ J))
  have hg_le : ‖g.extend (z (φ J))‖ ≤ max C 0 :=
    (hC ⟨z (φ J), hzK (φ J), rfl⟩).trans (le_max_left C 0)
  have htri : ‖(u (φ J)).extend (z (φ J))‖ ≤ ‖g.extend (z (φ J))‖ + 1 := by
    rw [dist_comm, dist_eq_norm] at hdist
    linarith [norm_sub_norm_le ((u (φ J)).extend (z (φ J))) (g.extend (z (φ J)))]
  have hJ_gt : max C 0 + 1 < (φ J : ℝ) := by
    have hceil : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil (max C 0)
    have hJ_nat : Nat.ceil (max C 0) + 2 ≤ φ J :=
      (le_max_right N (Nat.ceil (max C 0) + 2)).trans (hφ.id_le J)
    have hJ_real : ((Nat.ceil (max C 0) + 2 : ℕ) : ℝ) ≤ (φ J : ℝ) := by exact_mod_cast hJ_nat
    push_cast at hJ_real; linarith
  linarith [hnorm (φ J)]

/-- Uniform boundedness on closed subballs `closedBall 0 r` (`r < 1`) for a normal family. -/
theorem IsNormalFamily.exists_norm_le_on_closedBall {n : ℕ} {ℱ : Set (HolomorphicBallMap n)}
    (hℱ : IsNormalFamily ℱ) {r : ℝ} (hr : r < 1) :
    ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r, ‖f.extend z‖ ≤ M :=
  hℱ.exists_norm_le_on_isCompact (closedBall_subset_ball hr) (isCompact_closedBall 0 r)

/-! ### 3. Exact Subclasses and Definitions of `main.tex` -/

/-- A holomorphic mapping $f \in H(\mathbb{B}^n)$ is *normalized* if $f(0) = 0$ and
$df(0) = \mathrm{Id}$. -/
def IsNormalized {n : ℕ} (f : HolomorphicBallMap n) : Prop :=
  f (originBall n) = 0 ∧
    f.differential 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))

/-- Definitional unfolding of `IsNormalized`. -/
theorem isNormalized_def {n : ℕ} (f : HolomorphicBallMap n) :
    IsNormalized f =
      (f (originBall n) = 0 ∧
        f.differential 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) := rfl

/-- Equivalence characterization of `IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {n : ℕ} {f : HolomorphicBallMap n} :
    IsNormalized f ↔
      f (originBall n) = 0 ∧
        f.differential 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := Iff.rfl

/-- If `f` is normalized, then `0 ∈ Set.range f`. -/
theorem IsNormalized.zero_mem_range {n : ℕ} {f : HolomorphicBallMap n} (hf : IsNormalized f) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ Set.range f :=
  ⟨originBall n, hf.1⟩

/-- The identity map on $\mathbb{B}^n$ is normalized. -/
theorem isNormalized_id (n : ℕ) : IsNormalized (HolomorphicBallMap.id n) :=
  ⟨rfl, HolomorphicBallMap.differential_id (zero_mem_unitBall n)⟩

/-- The class $S(\mathbb{B}^n)$ of normalized univalent holomorphic mappings on $\mathbb{B}^n$. -/
def classS (n : ℕ) : Set (HolomorphicBallMap n) :=
  {f | Function.Injective f ∧ IsNormalized f}

/-- Definitional unfolding of `classS`. -/
theorem classS_def (n : ℕ) :
    classS n = {f : HolomorphicBallMap n | Function.Injective f ∧ IsNormalized f} := rfl

/-- Membership characterization for `classS n`. -/
@[simp, grind =]
theorem mem_classS_iff {n : ℕ} {f : HolomorphicBallMap n} :
    f ∈ classS n ↔ Function.Injective f ∧ IsNormalized f := Iff.rfl

/-- The identity mapping on $\mathbb{B}^n$ belongs to $S(\mathbb{B}^n)$. -/
theorem id_mem_classS (n : ℕ) : HolomorphicBallMap.id n ∈ classS n :=
  ⟨fun _ _ h ↦ Subtype.ext h, isNormalized_id n⟩

/-- The class $U_0(\mathbb{C}^n)$ of entire univalent mappings
$\varphi : \mathbb{C}^n \to \mathbb{C}^n$ satisfying $\varphi(0) = 0$ and
$d\varphi(0) = \mathrm{Id}$. -/
def classU0 (n : ℕ) : Set (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :=
  {φ | Differentiable ℂ φ ∧ Function.Injective φ ∧ φ 0 = 0 ∧
    fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))}

/-- Definitional unfolding of `classU0`. -/
theorem classU0_def (n : ℕ) :
    classU0 n =
      {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) |
        Differentiable ℂ φ ∧ Function.Injective φ ∧ φ 0 = 0 ∧
          fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))} := rfl

/-- Membership characterization for `classU0 n`. -/
@[simp, grind =]
theorem mem_classU0_iff {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    φ ∈ classU0 n ↔
      Differentiable ℂ φ ∧ Function.Injective φ ∧ φ 0 = 0 ∧
        fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := Iff.rfl

/-- The identity map on $\mathbb{C}^n$ belongs to $U_0(\mathbb{C}^n)$. -/
theorem id_mem_classU0 (n : ℕ) :
    (_root_.id : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) ∈ classU0 n :=
  ⟨differentiable_id, Function.injective_id, rfl, fderiv_fun_id⟩

/-- The class $A_0(\mathbb{C}^n)$ of surjective mappings in $U_0(\mathbb{C}^n)$ (entire
automorphisms of $\mathbb{C}^n$ tangent to the identity at the origin). -/
def classA0 (n : ℕ) : Set (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :=
  {φ ∈ classU0 n | Function.Surjective φ}

/-- Definitional unfolding of `classA0`. -/
theorem classA0_def (n : ℕ) : classA0 n = {φ ∈ classU0 n | Function.Surjective φ} := rfl

/-- Membership characterization for `classA0 n`. -/
@[simp, grind =]
theorem mem_classA0_iff {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    φ ∈ classA0 n ↔ φ ∈ classU0 n ∧ Function.Surjective φ := Iff.rfl

/-- $A_0(\mathbb{C}^n) \subseteq U_0(\mathbb{C}^n)$. -/
theorem classA0_subset_classU0 (n : ℕ) : classA0 n ⊆ classU0 n := fun _ h ↦ h.1

/-- The identity map on $\mathbb{C}^n$ belongs to $A_0(\mathbb{C}^n)$. -/
theorem id_mem_classA0 (n : ℕ) :
    (_root_.id : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) ∈ classA0 n :=
  ⟨id_mem_classU0 n, Function.surjective_id⟩

/-- Post-composition set $\Phi \circ \mathcal{F} \subseteq H(\mathbb{B}^n)$ for a family $\Phi$ of
ambient mappings on $\mathbb{C}^n$ and a family $\mathcal{F} \subseteq H(\mathbb{B}^n)$. -/
def entireCompSet {n : ℕ}
    (Φ : Set (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)))
    (ℱ : Set (HolomorphicBallMap n)) : Set (HolomorphicBallMap n) :=
  {h | ∃ φ ∈ Φ, ∃ f ∈ ℱ, ∀ z : unitBall n, h z = φ (f z)}

/-- Definitional unfolding of `entireCompSet`. -/
theorem entireCompSet_def {n : ℕ}
    (Φ : Set (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)))
    (ℱ : Set (HolomorphicBallMap n)) :
    entireCompSet Φ ℱ = {h | ∃ φ ∈ Φ, ∃ f ∈ ℱ, ∀ z : unitBall n, h z = φ (f z)} := rfl

/-- Membership characterization for `entireCompSet Φ ℱ`. -/
@[simp, grind =]
theorem mem_entireCompSet_iff {n : ℕ}
    {Φ : Set (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))}
    {ℱ : Set (HolomorphicBallMap n)} {h : HolomorphicBallMap n} :
    h ∈ entireCompSet Φ ℱ ↔ ∃ φ ∈ Φ, ∃ f ∈ ℱ, ∀ z : unitBall n, h z = φ (f z) := Iff.rfl

/-- If `h` agrees pointwise with `φ ∘ f` on `unitBall n` for an entire map `φ`, then
`h = HolomorphicBallMap.compEntire φ hφ f`. -/
theorem eq_compEntire_of_forall_apply_eq {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hφ : Differentiable ℂ φ)
    {f h : HolomorphicBallMap n} (heq : ∀ z : unitBall n, h z = φ (f z)) :
    h = HolomorphicBallMap.compEntire φ hφ f := by ext z; simp [heq z]

/-- Monotonicity of `entireCompSet` in both arguments. -/
theorem entireCompSet_mono {n : ℕ}
    {Φ₁ Φ₂ : Set (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))}
    {ℱ₁ ℱ₂ : Set (HolomorphicBallMap n)}
    (hΦ : Φ₁ ⊆ Φ₂) (hℱ : ℱ₁ ⊆ ℱ₂) :
    entireCompSet Φ₁ ℱ₁ ⊆ entireCompSet Φ₂ ℱ₂ :=
  fun _ ⟨φ, hφ, f, hf, heq⟩ ↦ ⟨φ, hΦ hφ, f, hℱ hf, heq⟩

/-- `compEntire φ hφ f` belongs to `entireCompSet Φ ℱ` whenever `φ ∈ Φ` and `f ∈ ℱ`. -/
theorem compEntire_mem_entireCompSet {n : ℕ}
    {Φ : Set (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))}
    {ℱ : Set (HolomorphicBallMap n)}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ_mem : φ ∈ Φ) (hφ : Differentiable ℂ φ)
    {f : HolomorphicBallMap n} (hf : f ∈ ℱ) :
    HolomorphicBallMap.compEntire φ hφ f ∈ entireCompSet Φ ℱ :=
  ⟨φ, hφ_mem, f, hf, fun z ↦ HolomorphicBallMap.compEntire_apply φ hφ f z⟩

/-- A family $(f_t)_{t \ge 0}$ in $H(\mathbb{B}^n)$ indexed by `NNReal` is a *Loewner chain* if
$e^{-t} f_t \in S(\mathbb{B}^n)$ for all $t \ge 0$ and
$f_s(\mathbb{B}^n) \subseteq f_t(\mathbb{B}^n)$ whenever $0 \le s \le t$. -/
def IsLoewnerChain {n : ℕ} (f : ℝ≥0 → HolomorphicBallMap n) : Prop :=
  (∀ t : ℝ≥0, Real.exp (-(t : ℝ)) • f t ∈ classS n) ∧
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Set.range (f s) ⊆ Set.range (f t)

/-- Definitional unfolding of `IsLoewnerChain`. -/
theorem isLoewnerChain_def {n : ℕ} (f : ℝ≥0 → HolomorphicBallMap n) :
    IsLoewnerChain f =
      ((∀ t : ℝ≥0, Real.exp (-(t : ℝ)) • f t ∈ classS n) ∧
        ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Set.range (f s) ⊆ Set.range (f t)) := rfl

/-- Equivalence characterization of `IsLoewnerChain`. -/
@[simp, grind =]
theorem isLoewnerChain_iff {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n} :
    IsLoewnerChain f ↔
      (∀ t : ℝ≥0, Real.exp (-(t : ℝ)) • f t ∈ classS n) ∧
        ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Set.range (f s) ⊆ Set.range (f t) := Iff.rfl

/-- Initial slice $f_0$ of any Loewner chain belongs to $S(\mathbb{B}^n)$. -/
theorem IsLoewnerChain.zero_mem_classS {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) : f 0 ∈ classS n := by
  have h := hf.1 0
  have heq : Real.exp (-((0 : ℝ≥0) : ℝ)) • f 0 = f 0 := by
    ext z
    simp
  rwa [heq] at h

/-- A Loewner chain $(f_t)_{t \ge 0}$ is a *normal Loewner chain* if $\{e^{-t} f_t\}_{t \ge 0}$ is
a normal family in $H(\mathbb{B}^n)$. -/
def IsNormalLoewnerChain {n : ℕ} (f : ℝ≥0 → HolomorphicBallMap n) : Prop :=
  IsLoewnerChain f ∧ IsNormalFamily (Set.range fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) • f t)

/-- Definitional unfolding of `IsNormalLoewnerChain`. -/
theorem isNormalLoewnerChain_def {n : ℕ} (f : ℝ≥0 → HolomorphicBallMap n) :
    IsNormalLoewnerChain f =
      (IsLoewnerChain f ∧ IsNormalFamily (Set.range fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) • f t)) :=
  rfl

/-- Equivalence characterization of `IsNormalLoewnerChain`. -/
@[simp, grind =]
theorem isNormalLoewnerChain_iff {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n} :
    IsNormalLoewnerChain f ↔
      IsLoewnerChain f ∧ IsNormalFamily (Set.range fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) • f t) :=
  Iff.rfl

/-- The *Loewner range* $R(f_t) = \bigcup_{t \ge 0} f_t(\mathbb{B}^n)$ of a family
$(f_t)_{t \ge 0}$ in $H(\mathbb{B}^n)$. -/
def loewnerRange {n : ℕ} (f : ℝ≥0 → HolomorphicBallMap n) : Set (EuclideanSpace ℂ (Fin n)) :=
  ⋃ t : ℝ≥0, Set.range (f t)

/-- Definitional unfolding of `loewnerRange`. -/
theorem loewnerRange_def {n : ℕ} (f : ℝ≥0 → HolomorphicBallMap n) :
    loewnerRange f = ⋃ t : ℝ≥0, Set.range (f t) := rfl

/-- Membership characterization for `loewnerRange f`. -/
@[simp, grind =]
theorem mem_loewnerRange_iff {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    {w : EuclideanSpace ℂ (Fin n)} :
    w ∈ loewnerRange f ↔ ∃ t : ℝ≥0, w ∈ Set.range (f t) := Set.mem_iUnion

/-- A mapping $f_0 \in H(\mathbb{B}^n)$ *embeds into a Loewner chain* $(f_t)_{t \ge 0}$ if $(f_t)$
is a Loewner chain and $f_0 = f(0)$. -/
def EmbedsIntoLoewnerChain {n : ℕ} (f₀ : HolomorphicBallMap n)
    (f : ℝ≥0 → HolomorphicBallMap n) : Prop :=
  IsLoewnerChain f ∧ f 0 = f₀

/-- Definitional unfolding of `EmbedsIntoLoewnerChain`. -/
theorem embedsIntoLoewnerChain_def {n : ℕ} (f₀ : HolomorphicBallMap n)
    (f : ℝ≥0 → HolomorphicBallMap n) :
    EmbedsIntoLoewnerChain f₀ f = (IsLoewnerChain f ∧ f 0 = f₀) := rfl

/-- Equivalence characterization of `EmbedsIntoLoewnerChain`. -/
@[simp, grind =]
theorem embedsIntoLoewnerChain_iff {n : ℕ} {f₀ : HolomorphicBallMap n}
    {f : ℝ≥0 → HolomorphicBallMap n} :
    EmbedsIntoLoewnerChain f₀ f ↔ IsLoewnerChain f ∧ f 0 = f₀ := Iff.rfl

/-- The subclass $S^0(\mathbb{B}^n)$ of mappings in $S(\mathbb{B}^n)$ that embed into a normal
Loewner chain. -/
def classS0 (n : ℕ) : Set (HolomorphicBallMap n) :=
  {f₀ ∈ classS n | ∃ f : ℝ≥0 → HolomorphicBallMap n, IsNormalLoewnerChain f ∧ f 0 = f₀}

/-- Definitional unfolding of `classS0`. -/
theorem classS0_def (n : ℕ) :
    classS0 n =
      {f₀ ∈ classS n | ∃ f : ℝ≥0 → HolomorphicBallMap n, IsNormalLoewnerChain f ∧ f 0 = f₀} := rfl

/-- Membership characterization for `classS0 n`. -/
@[simp, grind =]
theorem mem_classS0_iff {n : ℕ} {f₀ : HolomorphicBallMap n} :
    f₀ ∈ classS0 n ↔
      f₀ ∈ classS n ∧ ∃ f : ℝ≥0 → HolomorphicBallMap n, IsNormalLoewnerChain f ∧ f 0 = f₀ :=
  Iff.rfl

/-- The subclass $S^1(\mathbb{B}^n)$ of mappings in $S(\mathbb{B}^n)$ that embed into a Loewner
chain. -/
def classS1 (n : ℕ) : Set (HolomorphicBallMap n) :=
  {f₀ ∈ classS n | ∃ f : ℝ≥0 → HolomorphicBallMap n, IsLoewnerChain f ∧ f 0 = f₀}

/-- Definitional unfolding of `classS1`. -/
theorem classS1_def (n : ℕ) :
    classS1 n =
      {f₀ ∈ classS n | ∃ f : ℝ≥0 → HolomorphicBallMap n, IsLoewnerChain f ∧ f 0 = f₀} := rfl

/-- Membership characterization for `classS1 n`. -/
@[simp, grind =]
theorem mem_classS1_iff {n : ℕ} {f₀ : HolomorphicBallMap n} :
    f₀ ∈ classS1 n ↔
      f₀ ∈ classS n ∧ ∃ f : ℝ≥0 → HolomorphicBallMap n, IsLoewnerChain f ∧ f 0 = f₀ := Iff.rfl

/-- A subset $D \subseteq \mathbb{C}^n$ is a *Runge domain* if $D$ is a connected nonempty open set
on which every holomorphic function $h : D \to \mathbb{C}$ can be approximated uniformly on every
compact subset $K \subseteq D$ by complex polynomials in $n$ variables. -/
def IsRungeDomain {n : ℕ} (D : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧
    ∀ h : EuclideanSpace ℂ (Fin n) → ℂ, DifferentiableOn ℂ h D →
      ∀ K ⊆ D, IsCompact K → ∀ ε > 0,
        ∃ P : MvPolynomial (Fin n) ℂ, ∀ z ∈ K, ‖MvPolynomial.eval (WithLp.ofLp z) P - h z‖ < ε

/-- Definitional unfolding of `IsRungeDomain`. -/
theorem isRungeDomain_def {n : ℕ} (D : Set (EuclideanSpace ℂ (Fin n))) :
    IsRungeDomain D =
      (IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧
        ∀ h : EuclideanSpace ℂ (Fin n) → ℂ, DifferentiableOn ℂ h D →
          ∀ K ⊆ D, IsCompact K → ∀ ε > 0,
            ∃ P : MvPolynomial (Fin n) ℂ,
              ∀ z ∈ K, ‖MvPolynomial.eval (WithLp.ofLp z) P - h z‖ < ε) := rfl

/-- Equivalence characterization of `IsRungeDomain`. -/
@[simp, grind =]
theorem isRungeDomain_iff {n : ℕ} {D : Set (EuclideanSpace ℂ (Fin n))} :
    IsRungeDomain D ↔
      IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧
        ∀ h : EuclideanSpace ℂ (Fin n) → ℂ, DifferentiableOn ℂ h D →
          ∀ K ⊆ D, IsCompact K → ∀ ε > 0,
            ∃ P : MvPolynomial (Fin n) ℂ,
              ∀ z ∈ K, ‖MvPolynomial.eval (WithLp.ofLp z) P - h z‖ < ε := Iff.rfl

/-- The subclass $S_R(\mathbb{B}^n)$ of mappings $f \in S(\mathbb{B}^n)$ whose image
$f(\mathbb{B}^n)$ is a Runge domain in $\mathbb{C}^n$. -/
def classSR (n : ℕ) : Set (HolomorphicBallMap n) :=
  {f ∈ classS n | IsRungeDomain (Set.range f)}

/-- Definitional unfolding of `classSR`. -/
theorem classSR_def (n : ℕ) : classSR n = {f ∈ classS n | IsRungeDomain (Set.range f)} := rfl

/-- Membership characterization for `classSR n`. -/
@[simp, grind =]
theorem mem_classSR_iff {n : ℕ} {f : HolomorphicBallMap n} :
    f ∈ classSR n ↔ f ∈ classS n ∧ IsRungeDomain (Set.range f) := Iff.rfl

/-- The subclass $S^*(\mathbb{B}^n)$ of starlike mappings in $S(\mathbb{B}^n)$, i.e., normalized
univalent mappings $f$ whose image $f(\mathbb{B}^n)$ is star-convex with respect to $0$. -/
def classSStar (n : ℕ) : Set (HolomorphicBallMap n) :=
  {f ∈ classS n | StarConvex ℝ 0 (Set.range f)}

/-- Definitional unfolding of `classSStar`. -/
theorem classSStar_def (n : ℕ) :
    classSStar n = {f ∈ classS n | StarConvex ℝ 0 (Set.range f)} := rfl

/-- Membership characterization for `classSStar n`. -/
@[simp, grind =]
theorem mem_classSStar_iff {n : ℕ} {f : HolomorphicBallMap n} :
    f ∈ classSStar n ↔ f ∈ classS n ∧ StarConvex ℝ 0 (Set.range f) := Iff.rfl

/-- The identity mapping on $\mathbb{B}^n$ belongs to $S^*(\mathbb{B}^n)$. -/
theorem id_mem_classSStar (n : ℕ) : HolomorphicBallMap.id n ∈ classSStar n := by
  refine ⟨id_mem_classS n, ?_⟩
  rw [HolomorphicBallMap.range_id]
  exact (convex_unitBall n).starConvex (zero_mem_unitBall n)

/-- A map $\psi : \mathbb{C}^n \to \mathbb{C}^n$ is a *holomorphic automorphism* of $\mathbb{C}^n$
if $\psi$ is biholomorphic from `Set.univ` onto `Set.univ`. -/
def IsHolomorphicAutomorphism {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  Complex.IsBiholomorphicOn ψ Set.univ Set.univ

/-- Definitional unfolding of `IsHolomorphicAutomorphism`. -/
theorem isHolomorphicAutomorphism_def {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsHolomorphicAutomorphism ψ = Complex.IsBiholomorphicOn ψ Set.univ Set.univ := rfl

/-- Equivalence characterization of `IsHolomorphicAutomorphism`. -/
@[simp, grind =]
theorem isHolomorphicAutomorphism_iff {n : ℕ}
    {ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsHolomorphicAutomorphism ψ ↔ Complex.IsBiholomorphicOn ψ Set.univ Set.univ := Iff.rfl

/-- A domain $D \subseteq \mathbb{C}^n$ is a *starshapelike domain* if $D$ is a connected nonempty
open set and there exists a holomorphic automorphism $\psi : \mathbb{C}^n \to \mathbb{C}^n$ such
that $\psi(D)$ is star-convex with respect to the origin. -/
def IsStarshapelikeDomain {n : ℕ} (D : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧
    ∃ ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
      IsHolomorphicAutomorphism ψ ∧ StarConvex ℝ 0 (ψ '' D)

/-- Definitional unfolding of `IsStarshapelikeDomain`. -/
theorem isStarshapelikeDomain_def {n : ℕ} (D : Set (EuclideanSpace ℂ (Fin n))) :
    IsStarshapelikeDomain D =
      (IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧
        ∃ ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
          IsHolomorphicAutomorphism ψ ∧ StarConvex ℝ 0 (ψ '' D)) := rfl

/-- Equivalence characterization of `IsStarshapelikeDomain`. -/
@[simp, grind =]
theorem isStarshapelikeDomain_iff {n : ℕ} {D : Set (EuclideanSpace ℂ (Fin n))} :
    IsStarshapelikeDomain D ↔
      IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧
        ∃ ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
          IsHolomorphicAutomorphism ψ ∧ StarConvex ℝ 0 (ψ '' D) := Iff.rfl

/-- A mapping $f \in S(\mathbb{B}^n)$ is *starshapelike* if its image $f(\mathbb{B}^n)$ is a
starshapelike domain. -/
def IsStarshapelikeMap {n : ℕ} (f : HolomorphicBallMap n) : Prop :=
  f ∈ classS n ∧ IsStarshapelikeDomain (Set.range f)

/-- Definitional unfolding of `IsStarshapelikeMap`. -/
theorem isStarshapelikeMap_def {n : ℕ} (f : HolomorphicBallMap n) :
    IsStarshapelikeMap f = (f ∈ classS n ∧ IsStarshapelikeDomain (Set.range f)) := rfl

/-- Equivalence characterization of `IsStarshapelikeMap`. -/
@[simp, grind =]
theorem isStarshapelikeMap_iff {n : ℕ} {f : HolomorphicBallMap n} :
    IsStarshapelikeMap f ↔ f ∈ classS n ∧ IsStarshapelikeDomain (Set.range f) := Iff.rfl

/-! ### 4. Section 1 Introductory Theorems -/

/-- $S^0(\mathbb{B}^n) \subseteq S^1(\mathbb{B}^n)$. -/
theorem classS0_subset_classS1 (n : ℕ) : classS0 n ⊆ classS1 n :=
  fun _ ⟨hf₀, f, hnorm, heq⟩ ↦ ⟨hf₀, f, hnorm.1, heq⟩

/-- $S^1(\mathbb{B}^n) \subseteq S(\mathbb{B}^n)$. -/
theorem classS1_subset_classS (n : ℕ) : classS1 n ⊆ classS n := fun _ h ↦ h.1

/-- $S_R(\mathbb{B}^n) \subseteq S(\mathbb{B}^n)$. -/
theorem classSR_subset_classS (n : ℕ) : classSR n ⊆ classS n := fun _ h ↦ h.1

/-- $S^*(\mathbb{B}^n) \subseteq S(\mathbb{B}^n)$. -/
theorem classSStar_subset_classS (n : ℕ) : classSStar n ⊆ classS n := fun _ h ↦ h.1

/-- If $\varphi \in U_0(\mathbb{C}^n)$ and $f \in S(\mathbb{B}^n)$, then
$\varphi \circ f \in S(\mathbb{B}^n)$. -/
theorem compEntire_mem_classS_of_mem_classU0 {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hφ : φ ∈ classU0 n)
    {f : HolomorphicBallMap n} (hf : f ∈ classS n) :
    HolomorphicBallMap.compEntire φ (mem_classU0_iff.mp hφ).1 f ∈ classS n := by
  obtain ⟨hφ_diff, hφ_inj, hφ0, hφ_deriv⟩ := mem_classU0_iff.mp hφ
  rcases hf with ⟨hf_inj, hf0, hf_deriv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z w hzw
    rw [HolomorphicBallMap.compEntire_apply, HolomorphicBallMap.compEntire_apply] at hzw
    exact hf_inj (hφ_inj hzw)
  · simp [HolomorphicBallMap.compEntire_apply, hf0, hφ0]
  · rw [HolomorphicBallMap.differential_compEntire φ hφ_diff f (zero_mem_unitBall n)]
    have horig : (⟨0, zero_mem_unitBall n⟩ : unitBall n) = originBall n := rfl
    rw [horig, hf0, hφ_deriv, hf_deriv, ContinuousLinearMap.id_comp]

/-- $U_0(\mathbb{C}^n) \circ S(\mathbb{B}^n) = S(\mathbb{B}^n)$. -/
theorem entireCompSet_classU0_classS (n : ℕ) :
    entireCompSet (classU0 n) (classS n) = classS n := by
  apply Set.Subset.antisymm
  · rintro h ⟨φ, hφ, f, hf, heq⟩
    rw [eq_compEntire_of_forall_apply_eq (mem_classU0_iff.mp hφ).1 heq]
    exact compEntire_mem_classS_of_mem_classU0 hφ hf
  · exact fun f hf ↦ ⟨_root_.id, id_mem_classU0 n, f, hf, fun _ ↦ rfl⟩

/-- $A_0(\mathbb{C}^n) \circ S(\mathbb{B}^n) = S(\mathbb{B}^n)$. -/
theorem entireCompSet_classA0_classS (n : ℕ) :
    entireCompSet (classA0 n) (classS n) = classS n := by
  apply Set.Subset.antisymm
  · exact (entireCompSet_mono (classA0_subset_classU0 n) Subset.rfl).trans
      (entireCompSet_classU0_classS n).subset
  · exact fun f hf ↦ ⟨_root_.id, id_mem_classA0 n, f, hf, fun _ ↦ rfl⟩

/-- Every injective entire function $g : \mathbb{C} \to \mathbb{C}$ is an affine map
$z \mapsto a z + b$ with $a \ne 0$. -/
private theorem injective_entire_complex_eq_affine {g : ℂ → ℂ}
    (hg_diff : Differentiable ℂ g) (hg_inj : Function.Injective g) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, g z = a * z + b := by
  have hnot_trans : ¬ Complex.IsTranscendentalEntire g := fun htrans ↦ by
    have hopen : IsOpen (g '' Metric.ball (0 : ℂ) 1) :=
      Metric.isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
        hg_diff.continuous.continuousOn hg_inj.injOn rfl
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hz_eq⟩⟩ :=
      (htrans.dense_image_exterior 1).inter_open_nonempty _ hopen
        ⟨g 0, 0, Metric.mem_ball_self one_pos, rfl⟩
    have hz12 : z₁ = z₂ := hg_inj hz_eq.symm
    subst hz12
    have hlt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    have hgt : (1 : ℝ) < ‖z₁‖ := Set.mem_ofPred.mp hz₂
    linarith
  rw [Complex.isTranscendentalEntire_iff] at hnot_trans
  push Not at hnot_trans
  obtain ⟨p, hp⟩ := hnot_trans hg_diff
  have hdeg_le : p.natDegree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hp_inj : Function.Injective p.eval := hp ▸ hg_inj
    have hderiv_ne_zero : Polynomial.derivative p ≠ 0 := fun h0 ↦ by
      have hdeg0 := Polynomial.derivative_eq_zero.mp h0; omega
    obtain ⟨z₀, -, hz₀_nd⟩ :=
      (Set.infinite_univ.sdiff (Polynomial.finite_setOfPred_isRoot hderiv_ne_zero)).nonempty
    let q : ℂ[X] := p - Polynomial.C (p.eval z₀)
    obtain ⟨r, hr_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (show q.IsRoot z₀ by simp [q])
    have hq_deg : q.natDegree = p.natDegree := Polynomial.natDegree_sub_C
    have hq_ne : q ≠ 0 := fun hq0 ↦ by rw [hq0, Polynomial.natDegree_zero] at hq_deg; omega
    have hr_ne : r ≠ 0 := fun hr0 ↦ hq_ne (by rw [hr0, mul_zero] at hr_eq; exact hr_eq)
    have hr_deg : 0 < r.degree := by
      have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hr_ne
      rw [← hr_eq, Polynomial.natDegree_X_sub_C, hq_deg] at h1
      exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨z₁, hz₁_root⟩ := Complex.exists_root hr_deg
    have hq_z₁ : q.eval z₁ = 0 := by
      rw [hr_eq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hz₁_root, mul_zero]
    have hz10 : z₁ = z₀ := hp_inj (sub_eq_zero.mp (by simpa [q] using hq_z₁))
    subst hz10
    have hderiv_q : (Polynomial.derivative q).eval z₁ = 0 := by
      rw [hr_eq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.IsRoot.def.mp hz₁_root]
    exact hz₀_nd (by simpa [q] using hderiv_q)
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_le] at hp
  refine ⟨p.coeff 1, p.coeff 0, fun hc1 ↦ zero_ne_one (hg_inj ?_), fun z ↦ by rw [hp]; simp⟩
  rw [hp]; simp [hc1]

/-- One-dimensional rigidity of $U_0$: $U_0(\mathbb{C}) = \{\mathrm{Id}\}$. -/
theorem classU0_one_eq_singleton_id :
    classU0 1 = {(_root_.id : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1))} := by
  apply Set.Subset.antisymm
  · intro φ hφ
    obtain ⟨hφ_diff, hφ_inj, hφ0, hφ_deriv⟩ := mem_classU0_iff.mp hφ
    let toVec : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
    let fromVec : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 1)
    have h_left : ∀ w : ℂ, fromVec (toVec w) = w := fun w ↦ by
      simp [toVec, fromVec, EuclideanSpace.single]
    have h_right : ∀ v : EuclideanSpace ℂ (Fin 1), toVec (fromVec v) = v := fun v ↦ by
      ext i; rw [Subsingleton.elim i 0]; simp [toVec, fromVec, EuclideanSpace.single]
    let g : ℂ → ℂ := fun w ↦ fromVec (φ (toVec w))
    have hg_diff : Differentiable ℂ g :=
      fromVec.differentiable.comp (hφ_diff.comp toVec.differentiable)
    have hg_inj : Function.Injective g := fun w₁ w₂ hw ↦ by
      have h1 := congrArg toVec hw
      rw [h_right, h_right] at h1
      have h2 := congrArg fromVec (hφ_inj h1)
      rwa [h_left, h_left] at h2
    obtain ⟨a, b, -, hg_eq⟩ := injective_entire_complex_eq_affine hg_diff hg_inj
    have hb : b = 0 := by
      have hg0 : g 0 = 0 := by simp [g, map_zero, hφ0]
      have hgb := hg_eq 0
      rw [hg0, mul_zero, zero_add] at hgb; exact hgb.symm
    have ha : a = 1 := by
      have hfd1 : HasFDerivAt g (fromVec.comp ((fderiv ℂ φ (toVec 0)).comp toVec)) 0 :=
        fromVec.hasFDerivAt.comp 0 ((hφ_diff (toVec 0)).hasFDerivAt.comp 0 toVec.hasFDerivAt)
      have hfd2 : HasFDerivAt g (a • ContinuousLinearMap.id ℂ ℂ) 0 := by
        rw [funext hg_eq]; simpa using (((hasFDerivAt_id (0 : ℂ)).const_mul a).add_const b)
      have heval := DFunLike.congr_fun (hfd2.unique hfd1) 1
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, map_zero, hφ_deriv] at heval
      simpa [h_left 1] using heval
    rw [Set.mem_singleton_iff]
    ext v i; rw [Subsingleton.elim i 0]
    have hv : φ v = toVec (g (fromVec v)) := by simp only [g]; rw [h_right v, h_right (φ v)]
    rw [hv, hg_eq, ha, hb, one_mul, add_zero, h_right v]; rfl
  · rintro φ rfl; exact id_mem_classU0 1

/-- One-dimensional rigidity of $A_0$: $A_0(\mathbb{C}) = \{\mathrm{Id}\}$. -/
theorem classA0_one_eq_singleton_id :
    classA0 1 = {(_root_.id : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1))} :=
  Set.Subset.antisymm ((classA0_subset_classU0 1).trans classU0_one_eq_singleton_id.subset)
    fun _ h ↦ h ▸ id_mem_classA0 1

/-- Ambient quadratic shearing map $z \mapsto (z_0 + A z_1^2, z_1, \dots, z_{n-1})$ on
`EuclideanSpace ℂ (Fin n)` for $n \ge 2$, used to show non-compactness of $S(\mathbb{B}^n)$. -/
private noncomputable def quadShearAmbient {n : ℕ} (hn : 2 ≤ n) (A : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  z + (A * (z ⟨1, by omega⟩) ^ 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)

private theorem hasFDerivAt_quadShearAmbient {n : ℕ} (hn : 2 ≤ n) (A : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (quadShearAmbient hn A)
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) +
        ((A * (2 * z ⟨1, by omega⟩)) • EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).smulRight
          (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ))) z := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let p1 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj i1
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ w i1) p1 z := p1.hasFDerivAt
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ (w i1) ^ 2)
      (((2 : ℂ) * z i1) • p1) z := by simpa [pow_one] using hp1.pow 2
  have hmul : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ A * (w i1) ^ 2)
      ((A * (2 * z i1)) • p1) z := by simpa [smul_smul, mul_assoc] using hsq.const_mul A
  exact (hasFDerivAt_id z).add (hmul.smul_const (EuclideanSpace.single i0 (1 : ℂ)))

private theorem differentiableOn_quadShearAmbient {n : ℕ} (hn : 2 ≤ n) (A : ℂ) :
    DifferentiableOn ℂ (quadShearAmbient hn A) (unitBall n) :=
  fun z _ ↦ (hasFDerivAt_quadShearAmbient hn A z).differentiableAt.differentiableWithinAt

private theorem quadShear_mem_classS {n : ℕ} (hn : 2 ≤ n) (A : ℂ) :
    HolomorphicBallMap.ofDifferentiableOn (quadShearAmbient hn A)
      (differentiableOn_quadShearAmbient hn A) ∈ classS n := by
  refine ⟨?_, ?_, ?_⟩
  · intro z w hzw
    apply Subtype.ext
    have hzw' : quadShearAmbient hn A z.1 = quadShearAmbient hn A w.1 := hzw
    have hi1 : z.1 ⟨1, by omega⟩ = w.1 ⟨1, by omega⟩ := by
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v ⟨1, by omega⟩) hzw'
      simpa [quadShearAmbient, EuclideanSpace.single] using h
    ext i
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) hzw'
    simpa [quadShearAmbient, hi1] using h
  · change quadShearAmbient hn A 0 = 0
    simp [quadShearAmbient]
  · rw [HolomorphicBallMap.differential_ofDifferentiableOn
      (differentiableOn_quadShearAmbient hn A) (zero_mem_unitBall n),
      (hasFDerivAt_quadShearAmbient hn A 0).fderiv]
    ext v i; simp

/-- For every dimension $n \ge 2$, the family $S(\mathbb{B}^n)$ is not compact in $H(\mathbb{B}^n)$
with the compact-open topology. -/
theorem not_isCompact_classS {n : ℕ} (hn : 2 ≤ n) : ¬ IsCompact (classS n) := by
  intro hcpt
  let z₀_vec : EuclideanSpace ℂ (Fin n) :=
    ((1 / 2 : ℝ) : ℂ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℂ)
  have hz₀_mem : z₀_vec ∈ unitBall n := by
    rw [mem_unitBall_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  let z₀ : unitBall n := ⟨z₀_vec, hz₀_mem⟩
  obtain ⟨R, hR⟩ :=
    (hcpt.image (HolomorphicBallMap.continuous_eval z₀)).isBounded.subset_closedBall 0
  let k : ℕ := Nat.ceil (4 * max R 0) + 4
  let fk : HolomorphicBallMap n :=
    HolomorphicBallMap.ofDifferentiableOn (quadShearAmbient hn (k : ℂ))
      (differentiableOn_quadShearAmbient hn (k : ℂ))
  have hfk_le : ‖fk z₀‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hR ⟨fk, quadShear_mem_classS hn (k : ℂ), rfl⟩)
  have hcoord0 : fk z₀ ⟨0, by omega⟩ = (k : ℂ) / 4 := by
    have heval : fk z₀ = quadShearAmbient hn (k : ℂ) z₀_vec := rfl
    rw [heval]
    have hs0 : (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℂ)) ⟨0, by omega⟩ = 1 := by
      simp [EuclideanSpace.single]
    have hs10 : (EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℂ)) ⟨0, by omega⟩ = 0 := by
      simp [EuclideanSpace.single]
    have hs11 : (EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℂ)) ⟨1, by omega⟩ = 1 := by
      simp [EuclideanSpace.single]
    simp only [quadShearAmbient, z₀_vec, PiLp.add_apply, PiLp.smul_apply, hs0, hs10, hs11,
      smul_eq_mul, mul_one]
    push_cast; ring
  have hcoord_le : (k : ℝ) / 4 ≤ ‖fk z₀‖ := by
    have hle : ‖fk z₀ ⟨0, by omega⟩‖ ≤ ‖fk z₀‖ := PiLp.norm_apply_le (fk z₀) ⟨0, by omega⟩
    rw [hcoord0, norm_div, Complex.norm_natCast, show ‖(4 : ℂ)‖ = 4 by norm_num] at hle
    exact hle
  have hk_gt : max R 0 < (k : ℝ) / 4 := by
    have hceil : 4 * max R 0 ≤ (Nat.ceil (4 * max R 0) : ℝ) := Nat.le_ceil _
    have hk_def : (k : ℝ) = (Nat.ceil (4 * max R 0) : ℝ) + 4 := by exact_mod_cast rfl
    linarith
  linarith [le_max_left R 0]

/-- Every starlike mapping $f \in S^*(\mathbb{B}^n)$ embeds into the normal Loewner chain
$f_t = e^t f$, so $S^*(\mathbb{B}^n) \subseteq S^0(\mathbb{B}^n)$. -/
theorem classSStar_subset_classS0 (n : ℕ) : classSStar n ⊆ classS0 n := by
  rintro f₀ ⟨hf₀_S, hstar⟩
  have hcancel : ∀ t : ℝ≥0, Real.exp (-(t : ℝ)) • (Real.exp (t : ℝ) • f₀) = f₀ := fun t ↦
    HolomorphicBallMap.ext fun z ↦ by
      rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply, smul_smul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  refine ⟨hf₀_S, fun t : ℝ≥0 ↦ Real.exp (t : ℝ) • f₀, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro t
    rwa [hcancel t]
  · intro s t hst w hw
    rcases hw with ⟨z, rfl⟩
    have hratio_nonneg : 0 ≤ Real.exp ((s : ℝ) - (t : ℝ)) := (Real.exp_pos _).le
    have hratio_le : Real.exp ((s : ℝ) - (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))
    obtain ⟨w', hw'⟩ := hstar.smul_mem ⟨z, rfl⟩ hratio_nonneg hratio_le
    refine ⟨w', ?_⟩
    change (Real.exp (t : ℝ) • f₀) w' = (Real.exp (s : ℝ) • f₀) z
    rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply, hw', smul_smul,
      ← Real.exp_add]
    have hadd : (t : ℝ) + ((s : ℝ) - (t : ℝ)) = (s : ℝ) := by ring
    rw [hadd]
  · refine (isNormalFamily_singleton f₀).mono ?_
    rintro _ ⟨t, rfl⟩
    exact Set.mem_singleton_iff.mpr (hcancel t)
  · exact HolomorphicBallMap.ext fun z ↦ by
      rw [HolomorphicBallMap.smul_real_apply, NNReal.coe_zero, Real.exp_zero, one_smul]

/-- Left composition of a Loewner chain $(g_t)_{t \ge 0}$ with any $\varphi \in U_0(\mathbb{C}^n)$
is again a Loewner chain. -/
theorem entireCompSet_classU0_isLoewnerChain {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hφ : φ ∈ classU0 n)
    {g : ℝ≥0 → HolomorphicBallMap n} (hg : IsLoewnerChain g) :
    IsLoewnerChain (fun t : ℝ≥0 ↦
      HolomorphicBallMap.compEntire φ (mem_classU0_iff.mp hφ).1 (g t)) := by
  obtain ⟨hφ_diff, hφ_inj, hφ0, hφ_deriv⟩ := mem_classU0_iff.mp hφ
  refine ⟨?_, ?_⟩
  · intro t
    let c : ℝ := Real.exp (-(t : ℝ))
    have hc_pos : 0 < c := Real.exp_pos _
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    let ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun w ↦ (c : ℂ) • φ ((c⁻¹ : ℂ) • w)
    have hfd_ψ : ∀ w : EuclideanSpace ℂ (Fin n),
        HasFDerivAt ψ ((c : ℂ) • (fderiv ℂ φ ((c⁻¹ : ℂ) • w)).comp
          ((c⁻¹ : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))) w := fun w ↦
      ((hφ_diff ((c⁻¹ : ℂ) • w)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).const_smul (c⁻¹ : ℂ))).const_smul (c : ℂ)
    have hψ_diff : Differentiable ℂ ψ := fun w ↦ (hfd_ψ w).differentiableAt
    have hψ_U0 : ψ ∈ classU0 n := by
      refine ⟨hψ_diff, ?_, by simp [ψ, hφ0], ?_⟩
      · intro w₁ w₂ hw
        have h1 : φ ((c⁻¹ : ℂ) • w₁) = φ ((c⁻¹ : ℂ) • w₂) := smul_right_injective _ hc_ne hw
        exact smul_right_injective _ (inv_ne_zero hc_ne) (hφ_inj h1)
      · rw [(hfd_ψ 0).fderiv, smul_zero, hφ_deriv]
        ext v; simp [smul_smul, mul_inv_cancel₀ hc_ne]
    have h_eq : c • HolomorphicBallMap.compEntire φ hφ_diff (g t) =
        HolomorphicBallMap.compEntire ψ hψ_diff (c • g t) :=
      HolomorphicBallMap.ext fun z ↦ by
        rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.compEntire_apply,
          HolomorphicBallMap.compEntire_apply, HolomorphicBallMap.smul_real_apply]
        dsimp only [ψ]
        have harg : (c⁻¹ : ℂ) • (c • g t z) = g t z := by
          ext i
          change (c⁻¹ : ℂ) * ((c : ℝ) • (g t z) i) = (g t z) i
          rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul]
        rw [harg]
        ext i
        exact Complex.real_smul
    rw [h_eq]
    exact compEntire_mem_classS_of_mem_classU0 hψ_U0 (hg.1 t)
  · intro s t hst
    rw [HolomorphicBallMap.range_compEntire, HolomorphicBallMap.range_compEntire]
    exact Set.image_mono (hg.2 hst)

/-- Consequently, $U_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n) \subseteq S^1(\mathbb{B}^n)$. -/
theorem entireCompSet_classU0_classS0_subset_classS1 (n : ℕ) :
    entireCompSet (classU0 n) (classS0 n) ⊆ classS1 n := by
  rintro h ⟨φ, hφ, g₀, ⟨hg₀_S, g, hg_norm, rfl⟩, heq⟩
  rw [eq_compEntire_of_forall_apply_eq (mem_classU0_iff.mp hφ).1 heq]
  exact ⟨compEntire_mem_classS_of_mem_classU0 hφ hg₀_S,
    fun t ↦ HolomorphicBallMap.compEntire φ (mem_classU0_iff.mp hφ).1 (g t),
    entireCompSet_classU0_isLoewnerChain hφ hg_norm.1, rfl⟩

/-- More generally, $U_0(\mathbb{C}^n) \circ S^1(\mathbb{B}^n) = S^1(\mathbb{B}^n)$. -/
theorem entireCompSet_classU0_classS1 (n : ℕ) :
    entireCompSet (classU0 n) (classS1 n) = classS1 n := by
  apply Set.Subset.antisymm
  · rintro h ⟨φ, hφ, g₀, ⟨hg₀_S, g, hg_chain, rfl⟩, heq⟩
    rw [eq_compEntire_of_forall_apply_eq (mem_classU0_iff.mp hφ).1 heq]
    exact ⟨compEntire_mem_classS_of_mem_classU0 hφ hg₀_S,
      fun t ↦ HolomorphicBallMap.compEntire φ (mem_classU0_iff.mp hφ).1 (g t),
      entireCompSet_classU0_isLoewnerChain hφ hg_chain, rfl⟩
  · exact fun f hf ↦ ⟨_root_.id, id_mem_classU0 n, f, hf, fun _ ↦ rfl⟩

end Papers.arxiv_2202_00483

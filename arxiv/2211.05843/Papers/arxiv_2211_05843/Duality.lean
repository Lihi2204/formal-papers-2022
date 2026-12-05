module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bartl and Miklós Pintér,
   "The κ-core and the κ-balancedness of TU games", arXiv:2211.05843 (v1),
   https://arxiv.org/abs/2211.05843. Original paper copyright (c) 2022 David Bartl and
   Miklós Pintér, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Strong Supervalue Duality for Infinite Linear Programs

This module formalizes the infinite-dimensional linear programming duality theory over algebraic
dual pairs of real vector spaces from David Bartl and Miklós Pintér, *The $\kappa$-core and the
$\kappa$-balancedness of TU games*, `arXiv:2211.05843v1`, Section 2 ("Duality theorem").

Given real vector spaces `X` and `Y`, a pointed convex cone `P : PointedCone ℝ X`, a subspace
`Y_star : Submodule ℝ (Module.Dual ℝ Y)` of the algebraic dual of `Y`, a linear map `A : X →ₗ[ℝ] Y`,
a target `b : Y`, and an objective `c : X →ₗ[ℝ] ℝ`, the primal–dual pair of infinite LPs is:
- Primal $(\mathrm{P_{LP}})$: maximize $c(x)$ subject to $A(x) = b$, $x \in P$, relaxed via the
  closure of $D = \{(A(x), c(x)) : x \in P\}$ in $\sigma(Y, Y^*) \times \mathbb{R}$.
- Dual $(\mathrm{D_{LP}})$: minimize $y(b)$ subject to $A'(y) \geq_P c$ and $y \in Y^*$.

Using `geometric_hahn_banach_point_closed` on `WeakBilin (dualPairPairing Y_star) × ℝ` and
`LinearMap.dualEmbedding_surjective`, we prove Anderson–Nash strong supervalue duality under
standard Lean axioms for every subspace `Y_star` of `Module.Dual ℝ Y` (in particular, every dual
pair `(Y, Y_star)`), establish the directed-net characterizations, and exhibit an
infinite-dimensional benchmark on `ℕ →₀ ℝ` whose finite supervalue is unattained on the exact
primal fiber.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2211_05843`:

- `dualPairPairing`, `IsDualPair`, `isDualPair_iff_separatingLeft`,
  `IsDualPair.injective_dualPairPairing`, `IsDualPair.t2Space_weakBilin`, `toWeakDualPair`:
  weak pairing, dual-pair separation, Hausdorff weak topology, and linear equivalence to
  `WeakBilin`.
- `ConeGE`, `coneGE_transpose_iff`, `mem_nhds_weakBilin_iff`: cone preorder and unit-ball weak
  neighborhoods.
- `dualFeasibleSet`, `IsDualConsistent`, `dualValue`, `IsFiniteDualValue`,
  `isDualConsistent_and_isFiniteDualValue_iff_dualValue_eq_coe`: dual consistency and value in `ℝ`
  and `EReal`.
- `primalCone`, `primalSuperFiber`, `IsPrimalSuperconsistent`, `primalSupervalue`,
  `IsFiniteSupervalue`,
  `isPrimalSuperconsistent_and_isFiniteSupervalue_iff_primalSupervalue_eq_coe`: primal cone $D$,
  superconsistency, and supervalue.
- `mem_closure_primalCone_iff_exists_net`, `tendsto_toWeakDualPair_iff_forall_mem`,
  `isPrimalSuperconsistent_of_exists_bounded_net`, `isFiniteSupervalue_iff_isLUB_net`:
  right-directed net characterizations.
- `weak_duality_of_mem`, `primalSupervalue_le_dualValue`,
  `isPrimalSuperconsistent_and_isFiniteSupervalue_iff`,
  `primalSupervalue_eq_coe_iff_dualValue_eq_coe`: weak and strong supervalue duality (proved
  unconditionally for arbitrary `Y_star : Submodule ℝ (Module.Dual ℝ Y)`).
- `finsuppBenchmarkYStar`, `finsuppBenchmarkA`, `finsuppBenchmarkC`,
  `finsuppBenchmark_strong_duality_unattained`: infinite-dimensional witness on `ℕ →₀ ℝ` with
  `(b, z*) ∈ closure D \ D`.

## Source correspondence

- Lines 170, 174–187, 193–194: `dualPairPairing`, `IsDualPair`, `ConeGE`,
  `coneGE_transpose_iff`, `mem_nhds_weakBilin_iff`.
- Lines 189–191 (Definition 1): `dualFeasibleSet`, `IsDualConsistent`, `dualValue`,
  `IsFiniteDualValue`.
- Lines 195–202 (Definition 2, ): `primalCone`, `primalSuperFiber`,
  `IsPrimalSuperconsistent`, `primalSupervalue`, `IsFiniteSupervalue`,
  `mem_closure_primalCone_iff_exists_net`, `isPrimalSuperconsistent_of_exists_bounded_net`,
  `isFiniteSupervalue_iff_isLUB_net`.
- Lines 203–205 (Proposition 3, ):
  `isPrimalSuperconsistent_and_isFiniteSupervalue_iff`,
  `primalSupervalue_eq_coe_iff_dualValue_eq_coe`.

## Formalization Notes

None. (Line 199 defines a right-directed preordered set `(I, ≤)` with tacit nonemptiness `I ≠ ∅`
as standard for nets; our net characterizations make `[Nonempty I]` explicit so `atTop` is proper.)
-/

@[expose] public section

namespace Papers.arxiv_2211_05843

open Filter Set
open scoped Topology

/-! ### 1. Dual pairs, weak pairing, cone order, and weak neighborhoods -/

section DualPairAndWeakTopology

universe u v

variable {X : Type v} {Y : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Canonical bilinear pairing `Y →ₗ[ℝ] Y_star →ₗ[ℝ] ℝ` given by `(f, y) ↦ y f`. -/
def dualPairPairing (Y_star : Submodule ℝ (Module.Dual ℝ Y)) : Y →ₗ[ℝ] Y_star →ₗ[ℝ] ℝ :=
  Y_star.subtype.flip

lemma dualPairPairing_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) :
    dualPairPairing Y_star = Y_star.subtype.flip := rfl

@[simp, grind =] lemma dualPairPairing_apply (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (f : Y)
    (y : Y_star) : dualPairPairing Y_star f y = y.1 f := rfl

/-- A subspace `Y_star` of `Module.Dual ℝ Y` forms a dual pair `(Y, Y*)` if every nonzero `f : Y`
admits `y ∈ Y_star` with `y f ≠ 0`. -/
def IsDualPair (Y_star : Submodule ℝ (Module.Dual ℝ Y)) : Prop :=
  ∀ f : Y, f ≠ 0 → ∃ y ∈ Y_star, y f ≠ 0

lemma isDualPair_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) :
    IsDualPair Y_star = (∀ f : Y, f ≠ 0 → ∃ y ∈ Y_star, y f ≠ 0) := rfl

@[simp, grind =] lemma isDualPair_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)} :
    IsDualPair Y_star ↔ ∀ f : Y, f ≠ 0 → ∃ y ∈ Y_star, y f ≠ 0 := .rfl

/-- `IsDualPair Y_star` is equivalent to left-separability of `dualPairPairing Y_star`. -/
theorem isDualPair_iff_separatingLeft {Y_star : Submodule ℝ (Module.Dual ℝ Y)} :
    IsDualPair Y_star ↔ (dualPairPairing Y_star).SeparatingLeft := by
  rw [isDualPair_iff, LinearMap.SeparatingLeft]; refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · by_contra hf0; obtain ⟨y, hy, hyf⟩ := h f hf0; exact hyf (hf ⟨y, hy⟩)
  · by_contra! hall; exact hf (h f fun y ↦ hall y.1 y.2)

/-- When `(Y, Y_star)` is a dual pair, `dualPairPairing Y_star` is injective. -/
theorem IsDualPair.injective_dualPairPairing {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    (hY : IsDualPair Y_star) : Function.Injective (dualPairPairing Y_star) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf
  exact isDualPair_iff_separatingLeft.mp hY f fun y ↦ by
    simpa [dualPairPairing_apply] using LinearMap.congr_fun (LinearMap.mem_ker.mp hf) y

/-- When `(Y, Y_star)` is a dual pair, `WeakBilin (dualPairPairing Y_star)` is `T2Space`. -/
theorem IsDualPair.t2Space_weakBilin {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    (hY : IsDualPair Y_star) : T2Space (WeakBilin (dualPairPairing Y_star)) :=
  (WeakBilin.isEmbedding hY.injective_dualPairPairing).t2Space

/-- The canonical linear equivalence from `Y` to `WeakBilin (dualPairPairing Y_star)`. -/
def toWeakDualPair (Y_star : Submodule ℝ (Module.Dual ℝ Y)) :
    Y ≃ₗ[ℝ] WeakBilin (dualPairPairing Y_star) := LinearEquiv.refl ℝ Y

lemma toWeakDualPair_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) :
    toWeakDualPair Y_star = LinearEquiv.refl ℝ Y := rfl

@[grind =] lemma dualPairPairing_toWeakDualPair (Y_star : Submodule ℝ (Module.Dual ℝ Y))
    (f : Y) (y : Y_star) :
    dualPairPairing Y_star ((toWeakDualPair Y_star).symm (toWeakDualPair Y_star f)) y = y.1 f := by
  simp

@[simp] lemma toWeakDualPair_symm_apply_apply (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (f : Y) :
    (toWeakDualPair Y_star).symm (toWeakDualPair Y_star f) = f := rfl

@[simp] lemma toWeakDualPair_apply_symm_apply (Y_star : Submodule ℝ (Module.Dual ℝ Y))
    (f : WeakBilin (dualPairPairing Y_star)) :
    toWeakDualPair Y_star ((toWeakDualPair Y_star).symm f) = f := rfl

lemma toWeakDualPair_inj {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {f₁ f₂ : Y} :
    toWeakDualPair Y_star f₁ = toWeakDualPair Y_star f₂ ↔ f₁ = f₂ :=
  (toWeakDualPair Y_star).injective.eq_iff

/-- Evaluation of `y : Y_star` on `WeakBilin (dualPairPairing Y_star)` is weakly continuous. -/
theorem continuous_eval_weakDualPair (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (y : Y_star) :
    Continuous (fun f : WeakBilin (dualPairPairing Y_star) ↦
      y.1 ((toWeakDualPair Y_star).symm f)) :=
  WeakBilin.eval_continuous (dualPairPairing Y_star) y

/-- The cone dominance preorder `f ≥_P g` on `X →ₗ[ℝ] ℝ`: `g x ≤ f x` for all `x ∈ P`. -/
def ConeGE (P : PointedCone ℝ X) (f g : X →ₗ[ℝ] ℝ) : Prop := ∀ x ∈ P, g x ≤ f x

lemma coneGE_def (P : PointedCone ℝ X) (f g : X →ₗ[ℝ] ℝ) :
    ConeGE P f g = (∀ x ∈ P, g x ≤ f x) := rfl

@[simp, grind =] lemma coneGE_iff {P : PointedCone ℝ X} {f g : X →ₗ[ℝ] ℝ} :
    ConeGE P f g ↔ ∀ x ∈ P, g x ≤ f x := .rfl

@[refl] lemma ConeGE.refl (P : PointedCone ℝ X) (f : X →ₗ[ℝ] ℝ) : ConeGE P f f := fun _ _ ↦ le_rfl

lemma ConeGE.trans {P : PointedCone ℝ X} {f g h : X →ₗ[ℝ] ℝ}
    (hfg : ConeGE P f g) (hgh : ConeGE P g h) : ConeGE P f h :=
  fun x hx ↦ (hgh x hx).trans (hfg x hx)

/-- Adjoint characterization of `A'(y) ≥_P c`: `∀ x ∈ P, c x ≤ y (A x)`. -/
@[grind =] theorem coneGE_transpose_iff {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y}
    {y : Module.Dual ℝ Y} {c : X →ₗ[ℝ] ℝ} :
    ConeGE P (Module.Dual.transpose A y) c ↔ ∀ x ∈ P, c x ≤ y (A x) := .rfl

/-- Explicit unit-sublevel characterization of weak neighborhoods: a set `U` in
`WeakBilin (dualPairPairing Y_star)` is a neighborhood of `f₀` if and only if there exist `n : ℕ`
and functionals `y₁, …, yₙ ∈ Y_star` whose open unit strip intersection around `f₀` is contained
in `U`. -/
theorem mem_nhds_weakBilin_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {f₀ : WeakBilin (dualPairPairing Y_star)} {U : Set (WeakBilin (dualPairPairing Y_star))} :
    U ∈ 𝓝 f₀ ↔ ∃ (n : ℕ) (y : Fin n → Y_star),
      (⋂ j : Fin n, {f : WeakBilin (dualPairPairing Y_star) |
        |(y j).1 ((toWeakDualPair Y_star).symm f) -
          (y j).1 ((toWeakDualPair Y_star).symm f₀)| < 1}) ⊆ U := by
  constructor
  · intro hU
    have hU0 : (fun f ↦ f + f₀) ⁻¹' U ∈ 𝓝 (0 : WeakBilin (dualPairPairing Y_star)) := by
      have hcont : ContinuousAt (fun f : WeakBilin (dualPairPairing Y_star) ↦ f + f₀) 0 :=
        (continuous_id.add continuous_const).continuousAt
      exact hcont (by simpa only [zero_add] using hU)
    obtain ⟨V, hVbasis, hVU⟩ :=
      (LinearMap.hasBasis_weakBilin (dualPairPairing Y_star)).mem_iff.mp hU0
    obtain ⟨s, r, hr, rfl⟩ := (SeminormFamily.basisSets_iff _).mp hVbasis
    classical
    let e : Fin s.card ≃ s := s.equivFin.symm
    refine ⟨s.card, fun j ↦ r⁻¹ • (e j).1, fun f hf ↦ ?_⟩
    let pFam : SeminormFamily ℝ (WeakBilin (dualPairPairing Y_star)) Y_star :=
      (dualPairPairing Y_star).toSeminormFamily
    have hmem_ball : f - f₀ ∈ (s.sup pFam).ball (0 : WeakBilin (dualPairPairing Y_star)) r := by
      rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr, Set.mem_iInter₂]
      intro y hy
      have hj : e (e.symm ⟨y, hy⟩) = ⟨y, hy⟩ := e.apply_symm_apply ⟨y, hy⟩
      have hfj := Set.mem_iInter.mp hf (e.symm ⟨y, hy⟩)
      simp only [Set.mem_ofPred_eq, hj, Submodule.coe_smul_of_tower, LinearMap.smul_apply,
        smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr)] at hfj
      have hlt :
          |y.1 ((toWeakDualPair Y_star).symm f) - y.1 ((toWeakDualPair Y_star).symm f₀)| < r := by
        have hmul := mul_lt_mul_of_pos_left hfj hr
        rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at hmul
      rw [Seminorm.mem_ball_zero]
      change |y.1 ((toWeakDualPair Y_star).symm (f - f₀))| < r
      simpa only [map_sub] using hlt
    simpa only [Set.mem_preimage, sub_add_cancel] using hVU hmem_ball
  · rintro ⟨n, y, hyU⟩
    refine Filter.mem_of_superset (Filter.iInter_mem.mpr fun j ↦ ?_) hyU
    have hcont : Continuous (fun f : WeakBilin (dualPairPairing Y_star) ↦
        |(y j).1 ((toWeakDualPair Y_star).symm f) -
          (y j).1 ((toWeakDualPair Y_star).symm f₀)|) :=
      continuous_abs.comp ((continuous_eval_weakDualPair Y_star (y j)).sub continuous_const)
    exact (hcont.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)

end DualPairAndWeakTopology

/-! ### 2. Dual program `(D_LP)`: consistency and value -/

section DualProgram

universe u v

variable {X : Type v} {Y : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The feasible set `{y ∈ Y_star | A'(y) ≥_P c}` of the dual infinite linear program `(D_LP)`. -/
def dualFeasibleSet (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) : Set (Module.Dual ℝ Y) :=
  {y | y ∈ Y_star ∧ ConeGE P (Module.Dual.transpose A y) c}

lemma dualFeasibleSet_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    dualFeasibleSet Y_star P A c = {y | y ∈ Y_star ∧ ConeGE P (Module.Dual.transpose A y) c} := rfl

@[simp, grind =] lemma mem_dualFeasibleSet_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {c : X →ₗ[ℝ] ℝ} {y : Module.Dual ℝ Y} :
    y ∈ dualFeasibleSet Y_star P A c ↔ y ∈ Y_star ∧ ConeGE P (Module.Dual.transpose A y) c := .rfl

/-- Convexity of the dual feasible set `dualFeasibleSet Y_star P A c`. -/
theorem convex_dualFeasibleSet (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) : Convex ℝ (dualFeasibleSet Y_star P A c) := by
  rintro y₁ ⟨hy₁, hc₁⟩ y₂ ⟨hy₂, hc₂⟩ u v hu hv huv
  refine ⟨Y_star.convex hy₁ hy₂ hu hv huv, fun x hx ↦ ?_⟩
  simp only [Module.Dual.transpose_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul]
  calc c x = u * c x + v * c x := by rw [← add_mul, huv, one_mul]
    _ ≤ u * y₁ (A x) + v * y₂ (A x) :=
      add_le_add (mul_le_mul_of_nonneg_left (hc₁ x hx) hu) (mul_le_mul_of_nonneg_left (hc₂ x hx) hv)

/-- Consistency of `(D_LP)`: existence of `y ∈ Y_star` satisfying `A'(y) ≥_P c`. -/
def IsDualConsistent (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) : Prop :=
  ∃ y ∈ Y_star, ConeGE P (Module.Dual.transpose A y) c

lemma isDualConsistent_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    IsDualConsistent Y_star P A c = (∃ y ∈ Y_star, ConeGE P (Module.Dual.transpose A y) c) := rfl

@[simp, grind =] lemma isDualConsistent_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {c : X →ₗ[ℝ] ℝ} :
    IsDualConsistent Y_star P A c ↔ ∃ y ∈ Y_star, ConeGE P (Module.Dual.transpose A y) c := .rfl

/-- `IsDualConsistent Y_star P A c` holds iff `dualFeasibleSet Y_star P A c` is nonempty. -/
theorem isDualConsistent_iff_nonempty {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {c : X →ₗ[ℝ] ℝ} :
    IsDualConsistent Y_star P A c ↔ (dualFeasibleSet Y_star P A c).Nonempty := by
  simp [Set.Nonempty]

/-- Extended-real value `inf {y(b) : y ∈ Y_star, A'(y) ≥_P c}` of `(D_LP)` (`⊤` if inconsistent). -/
noncomputable def dualValue (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) : EReal :=
  sInf ((fun y : Module.Dual ℝ Y ↦ (y b : EReal)) '' dualFeasibleSet Y_star P A c)

lemma dualValue_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) :
    dualValue Y_star P A b c =
      sInf ((fun y : Module.Dual ℝ Y ↦ (y b : EReal)) '' dualFeasibleSet Y_star P A c) := rfl

/-- `dualValue Y_star P A b c = ⊤` if and only if `(D_LP)` is inconsistent. -/
theorem dualValue_eq_top_iff_not_isDualConsistent {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} :
    dualValue Y_star P A b c = ⊤ ↔ ¬ IsDualConsistent Y_star P A c := by
  rw [dualValue_def, sInf_eq_top, isDualConsistent_iff_nonempty]
  exact ⟨fun h ⟨y, hy⟩ ↦ EReal.coe_ne_top (y b) (h (y b) ⟨y, hy, rfl⟩),
    fun h _ ⟨y, hy, _⟩ ↦ False.elim (h ⟨y, hy⟩)⟩

/-- `z_star` is the greatest lower bound of `{y(b) : y ∈ dualFeasibleSet Y_star P A c}`. -/
def IsFiniteDualValue (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) (z_star : ℝ) : Prop :=
  IsGLB ((fun y : Module.Dual ℝ Y ↦ y b) '' dualFeasibleSet Y_star P A c) z_star

lemma isFiniteDualValue_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) (z_star : ℝ) :
    IsFiniteDualValue Y_star P A b c z_star =
      IsGLB ((fun y : Module.Dual ℝ Y ↦ y b) '' dualFeasibleSet Y_star P A c) z_star := rfl

@[simp, grind =] lemma isFiniteDualValue_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z_star : ℝ} :
    IsFiniteDualValue Y_star P A b c z_star ↔
      IsGLB ((fun y : Module.Dual ℝ Y ↦ y b) '' dualFeasibleSet Y_star P A c) z_star := .rfl

/-- `(D_LP)` is consistent with finite value `z_star` iff `dualValue = (z_star : EReal)`. -/
theorem isDualConsistent_and_isFiniteDualValue_iff_dualValue_eq_coe
    {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z_star : ℝ} :
    (IsDualConsistent Y_star P A c ∧ IsFiniteDualValue Y_star P A b c z_star) ↔
      dualValue Y_star P A b c = (z_star : EReal) := by
  constructor
  · rintro ⟨_, hglb⟩; rw [dualValue_def]
    refine le_antisymm ?_
      (le_sInf (Set.forall_mem_image.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hglb.1 ⟨y, hy, rfl⟩)))
    rw [← not_lt]; intro hlt
    obtain ⟨w, hw1, hw2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    exact (EReal.coe_lt_coe_iff.mp hw1).not_ge (hglb.2 (Set.forall_mem_image.mpr fun y hy ↦
      EReal.coe_le_coe_iff.mp (hw2.le.trans (sInf_le ⟨y, hy, rfl⟩))))
  · intro heq
    have hcons : IsDualConsistent Y_star P A c := by
      by_contra hnot
      exact EReal.coe_ne_top z_star
        (heq.symm.trans (dualValue_eq_top_iff_not_isDualConsistent.mpr hnot))
    refine ⟨hcons, ⟨Set.forall_mem_image.mpr fun y hy ↦
      EReal.coe_le_coe_iff.mp (heq ▸ sInf_le ⟨y, hy, rfl⟩), fun w hw ↦ ?_⟩⟩
    have hle : (w : EReal) ≤ dualValue Y_star P A b c := by
      rw [dualValue_def]
      exact le_sInf (Set.forall_mem_image.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hw ⟨y, hy, rfl⟩))
    exact EReal.coe_le_coe_iff.mp (hle.trans heq.le)

end DualProgram

/-! ### 3. Primal program `(P_LP)`: superconsistency, supervalue, and net characterizations -/

section PrimalProgram

universe u v

variable {X : Type v} {Y : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Primal image cone `D = {(A(x), c(x)) : x ∈ P}` in `WeakBilin (dualPairPairing Y_star) × ℝ`. -/
def primalCone (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) : Set (WeakBilin (dualPairPairing Y_star) × ℝ) :=
  {p | ∃ x ∈ P, (toWeakDualPair Y_star (A x), c x) = p}

lemma primalCone_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    primalCone Y_star P A c = {p | ∃ x ∈ P, (toWeakDualPair Y_star (A x), c x) = p} := rfl

@[simp, grind =] lemma mem_primalCone_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {c : X →ₗ[ℝ] ℝ}
    {p : WeakBilin (dualPairPairing Y_star) × ℝ} :
    p ∈ primalCone Y_star P A c ↔ ∃ x ∈ P, (toWeakDualPair Y_star (A x), c x) = p := .rfl

/-- `(0, 0)` belongs to `primalCone Y_star P A c`. -/
theorem zero_mem_primalCone (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    (0 : WeakBilin (dualPairPairing Y_star) × ℝ) ∈ primalCone Y_star P A c :=
  ⟨0, P.zero_mem, by simp⟩

/-- `primalCone Y_star P A c` is closed under addition. -/
theorem add_mem_primalCone {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {c : X →ₗ[ℝ] ℝ} {p q : WeakBilin (dualPairPairing Y_star) × ℝ}
    (hp : p ∈ primalCone Y_star P A c) (hq : q ∈ primalCone Y_star P A c) :
    p + q ∈ primalCone Y_star P A c := by
  rcases hp with ⟨x, hx, rfl⟩; rcases hq with ⟨y, hy, rfl⟩
  exact ⟨x + y, P.add_mem hx hy, by simp⟩

/-- `primalCone Y_star P A c` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_primalCone {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {c : X →ₗ[ℝ] ℝ} {r : ℝ} (hr : 0 ≤ r)
    {p : WeakBilin (dualPairPairing Y_star) × ℝ} (hp : p ∈ primalCone Y_star P A c) :
    r • p ∈ primalCone Y_star P A c := by
  rcases hp with ⟨x, hx, rfl⟩; exact ⟨r • x, P.smul_mem hr hx, by simp [smul_eq_mul]⟩

/-- `primalCone Y_star P A c` is convex. -/
theorem convex_primalCone (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) : Convex ℝ (primalCone Y_star P A c) :=
  fun _ hp _ hq _ _ hu hv _ ↦
    add_mem_primalCone (smul_mem_primalCone hu hp) (smul_mem_primalCone hv hq)

/-- `closure (primalCone Y_star P A c)` is convex. -/
theorem convex_closure_primalCone (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) : Convex ℝ (closure (primalCone Y_star P A c)) :=
  (convex_primalCone Y_star P A c).closure

/-- Primal supervalue fiber `{z ∈ ℝ | (b, z) ∈ closure D}` of `(P_LP)` at `b`. -/
def primalSuperFiber (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) : Set ℝ :=
  {z : ℝ | (toWeakDualPair Y_star b, z) ∈ closure (primalCone Y_star P A c)}

lemma primalSuperFiber_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) :
    primalSuperFiber Y_star P A b c =
      {z : ℝ | (toWeakDualPair Y_star b, z) ∈ closure (primalCone Y_star P A c)} := rfl

@[simp, grind =] lemma mem_primalSuperFiber_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z : ℝ} :
    z ∈ primalSuperFiber Y_star P A b c ↔
      (toWeakDualPair Y_star b, z) ∈ closure (primalCone Y_star P A c) := .rfl

/-- Every exact feasible `x ∈ P` with `A x = b` places `c x` in `primalSuperFiber`. -/
theorem apply_mem_primalSuperFiber_of_mem {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {x : X}
    (hx : x ∈ P) (hAx : A x = b) : c x ∈ primalSuperFiber Y_star P A b c :=
  subset_closure ⟨x, hx, by simp [hAx]⟩

/-- Superconsistency of `(P_LP)`: existence of `z ∈ ℝ` with `(b, z) ∈ closure D`. -/
def IsPrimalSuperconsistent (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) : Prop :=
  (primalSuperFiber Y_star P A b c).Nonempty

lemma isPrimalSuperconsistent_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) :
    IsPrimalSuperconsistent Y_star P A b c = (primalSuperFiber Y_star P A b c).Nonempty := rfl

@[simp, grind =] lemma isPrimalSuperconsistent_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} :
    IsPrimalSuperconsistent Y_star P A b c ↔
      ∃ z : ℝ, (toWeakDualPair Y_star b, z) ∈ closure (primalCone Y_star P A c) := .rfl

/-- Extended-real supervalue `sup {z : (b, z) ∈ closure D}` of `(P_LP)` (`⊥` if inconsistent). -/
noncomputable def primalSupervalue (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) : EReal :=
  sSup ((fun z : ℝ ↦ (z : EReal)) '' primalSuperFiber Y_star P A b c)

lemma primalSupervalue_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) :
    primalSupervalue Y_star P A b c =
      sSup ((fun z : ℝ ↦ (z : EReal)) '' primalSuperFiber Y_star P A b c) := rfl

/-- `primalSupervalue Y_star P A b c = ⊥` if and only if `(P_LP)` is not superconsistent. -/
theorem primalSupervalue_eq_bot_iff_not_isPrimalSuperconsistent
    {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} :
    primalSupervalue Y_star P A b c = ⊥ ↔ ¬ IsPrimalSuperconsistent Y_star P A b c := by
  rw [primalSupervalue_def, sSup_eq_bot, isPrimalSuperconsistent_def]
  exact ⟨fun h ⟨z, hz⟩ ↦ EReal.coe_ne_bot z (h (z : EReal) ⟨z, hz, rfl⟩),
    fun h _ ⟨z, hz, _⟩ ↦ False.elim (h ⟨z, hz⟩)⟩

/-- `z_star` is the least upper bound of `primalSuperFiber Y_star P A b c`. -/
def IsFiniteSupervalue (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) (z_star : ℝ) : Prop :=
  IsLUB (primalSuperFiber Y_star P A b c) z_star

lemma isFiniteSupervalue_def (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) (z_star : ℝ) :
    IsFiniteSupervalue Y_star P A b c z_star = IsLUB (primalSuperFiber Y_star P A b c) z_star := rfl

@[simp, grind =] lemma isFiniteSupervalue_iff {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z_star : ℝ} :
    IsFiniteSupervalue Y_star P A b c z_star ↔
      IsLUB (primalSuperFiber Y_star P A b c) z_star := .rfl

/-- `(P_LP)` is superconsistent with finite supervalue `z_star` iff `primalSupervalue = z_star`. -/
theorem isPrimalSuperconsistent_and_isFiniteSupervalue_iff_primalSupervalue_eq_coe
    {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z_star : ℝ} :
    (IsPrimalSuperconsistent Y_star P A b c ∧ IsFiniteSupervalue Y_star P A b c z_star) ↔
      primalSupervalue Y_star P A b c = (z_star : EReal) := by
  constructor
  · rintro ⟨_, hlub⟩
    rw [primalSupervalue_def]
    refine le_antisymm
      (sSup_le (Set.forall_mem_image.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr (hlub.1 hz))) ?_
    rw [← not_lt]; intro hlt
    obtain ⟨w, hw1, hw2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hw_ub : w ∈ upperBounds (primalSuperFiber Y_star P A b c) := fun z hz ↦ by
      have hmem : (z : EReal) ∈ (fun z : ℝ ↦ (z : EReal)) '' primalSuperFiber Y_star P A b c :=
        ⟨z, hz, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_sSup hmem).trans hw1.le)
    exact (EReal.coe_lt_coe_iff.mp hw2).not_ge (hlub.2 hw_ub)
  · intro heq
    have hcons : IsPrimalSuperconsistent Y_star P A b c := by
      by_contra hnot
      exact EReal.coe_ne_bot z_star
        (heq.symm.trans (primalSupervalue_eq_bot_iff_not_isPrimalSuperconsistent.mpr hnot))
    refine ⟨hcons, ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩⟩
    · have hmem : (z : EReal) ∈ (fun z : ℝ ↦ (z : EReal)) '' primalSuperFiber Y_star P A b c :=
        ⟨z, hz, rfl⟩
      rw [primalSupervalue_def] at heq
      exact EReal.coe_le_coe_iff.mp ((le_sSup hmem).trans heq.le)
    · have hle : primalSupervalue Y_star P A b c ≤ (w : EReal) := by
        rw [primalSupervalue_def]
        exact sSup_le (Set.forall_mem_image.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr (hw hz))
      exact EReal.coe_le_coe_iff.mp (heq.ge.trans hle)

/-- Under `IsDualPair Y_star`, convergence in `WeakBilin (dualPairPairing Y_star)` is equivalent to
pointwise convergence along every functional `y ∈ Y_star`. -/
theorem tendsto_toWeakDualPair_iff_forall_mem {ι : Type*} {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    (hY : IsDualPair Y_star) {l : Filter ι} {g : ι → Y} {b : Y} :
    Tendsto (fun i ↦ toWeakDualPair Y_star (g i)) l (𝓝 (toWeakDualPair Y_star b)) ↔
      ∀ y ∈ Y_star, Tendsto (fun i ↦ y (g i)) l (𝓝 (y b)) := by
  rw [WeakBilin.tendsto_iff_forall_eval_tendsto (dualPairPairing Y_star)
    hY.injective_dualPairPairing]
  exact ⟨fun h y hy ↦ h ⟨y, hy⟩, fun h ⟨y, hy⟩ ↦ h y hy⟩

/-- Directed-net characterization of `(b, z) ∈ closure D`: `(toWeakDualPair Y_star b, z)` lies in
`closure (primalCone Y_star P A c)` if and only if there exists a nonempty right-directed net
`x : I → X` in `P` such that `A(x_i) →^w b` and `c(x_i) → z`. -/
theorem mem_closure_primalCone_iff_exists_net {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z : ℝ} :
    (toWeakDualPair Y_star b, z) ∈ closure (primalCone Y_star P A c) ↔
      ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I) (x : I → X),
        (∀ i, x i ∈ P) ∧
          Tendsto (fun i ↦ toWeakDualPair Y_star (A (x i))) atTop (𝓝 (toWeakDualPair Y_star b)) ∧
          Tendsto (fun i ↦ c (x i)) atTop (𝓝 z) := by
  constructor
  · intro hcl
    let p₀ : WeakBilin (dualPairPairing Y_star) × ℝ := (toWeakDualPair Y_star b, z)
    let I := {U : Set (WeakBilin (dualPairPairing Y_star) × ℝ) // U ∈ 𝓝 p₀}
    let instPre : Preorder I := Preorder.lift (fun U : I ↦ OrderDual.toDual U.1)
    have instDir : IsDirected I instPre.le := ⟨fun U V ↦
      ⟨⟨U.1 ∩ V.1, Filter.inter_mem U.2 V.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩
    have instNe : Nonempty I := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
    have hex : ∀ U : I, ∃ x ∈ P, (toWeakDualPair Y_star (A x), c x) ∈ U.1 := fun U ↦ by
      obtain ⟨_, hqU, x, hx, rfl⟩ := mem_closure_iff_nhds.mp hcl U.1 U.2; exact ⟨x, hx, hqU⟩
    choose x hxP hxU using hex
    refine ⟨I, instPre, instDir, instNe, x, hxP, ?_⟩
    have hprod : Tendsto (fun U : I ↦ (toWeakDualPair Y_star (A (x U)), c (x U))) atTop (𝓝 p₀) :=
      Filter.tendsto_def.mpr fun V hV ↦
        Filter.mem_atTop_sets.mpr ⟨⟨V, hV⟩, fun U hUV ↦ hUV (hxU U)⟩
    exact ⟨(continuous_fst.tendsto p₀).comp hprod, (continuous_snd.tendsto p₀).comp hprod⟩
  · rintro ⟨I, _, _, _, x, hxP, hA, hc⟩
    exact mem_closure_of_tendsto (hA.prodMk_nhds hc)
      (Filter.Eventually.of_forall fun i ↦ ⟨x i, hxP i, rfl⟩)

/-- Bounded-net superconsistency criterion: if there exists a nonempty right-directed net
`(x_i)_{i ∈ I}` in `P` such that `A(x_i) →^w b` and `(c(x_i))_{i ∈ I}` is bounded, then `(P_LP)`
is superconsistent. -/
theorem isPrimalSuperconsistent_of_exists_bounded_net {I : Type*} [Preorder I]
    [IsDirected I (· ≤ ·)] [Nonempty I] {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ}
    (x : I → X) (hxP : ∀ i, x i ∈ P)
    (hA : Tendsto (fun i ↦ toWeakDualPair Y_star (A (x i))) atTop (𝓝 (toWeakDualPair Y_star b)))
    (hc : ∃ M : ℝ, ∀ i, |c (x i)| ≤ M) : IsPrimalSuperconsistent Y_star P A b c := by
  rcases hc with ⟨M, hM⟩
  have hle : Filter.map (fun i ↦ c (x i)) atTop ≤ 𝓟 (Set.Icc (-M) M) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun i ↦ abs_le.mp (hM i)
  obtain ⟨z, _, hzcl⟩ := isCompact_Icc.exists_clusterPt hle
  refine ⟨z, mem_closure_iff_nhds.mpr fun W hW ↦ ?_⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  rcases hW with ⟨U, hU, V, hV, hUV⟩
  obtain ⟨i, hiC, hiA⟩ :=
    (((mapClusterPt_iff_frequently.mp hzcl) V hV).and_eventually (hA hU)).exists
  exact ⟨(toWeakDualPair Y_star (A (x i)), c (x i)), hUV ⟨hiA, hiC⟩, x i, hxP i, rfl⟩

/-- Directed-net characterization of finite supervalue: `z_star` is the finite supervalue of
`(P_LP)` if and only if `z_star` is the least upper bound of all `z : ℝ` attainable as limits
`c(x_i) → z` along nonempty right-directed nets `(x_i)_{i ∈ I}` in `P` with `A(x_i) →^w b`. -/
theorem isFiniteSupervalue_iff_isLUB_net {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z_star : ℝ} :
    IsFiniteSupervalue Y_star P A b c z_star ↔
      IsLUB {z : ℝ |
        ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I) (x : I → X),
          (∀ i, x i ∈ P) ∧
            Tendsto (fun i ↦ toWeakDualPair Y_star (A (x i))) atTop
              (𝓝 (toWeakDualPair Y_star b)) ∧
            Tendsto (fun i ↦ c (x i)) atTop (𝓝 z)} z_star := by
  have hset : primalSuperFiber Y_star P A b c = {z : ℝ |
      ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I) (x : I → X),
        (∀ i, x i ∈ P) ∧
          Tendsto (fun i ↦ toWeakDualPair Y_star (A (x i))) atTop (𝓝 (toWeakDualPair Y_star b)) ∧
          Tendsto (fun i ↦ c (x i)) atTop (𝓝 z)} :=
    Set.ext fun _ ↦ mem_closure_primalCone_iff_exists_net
  rw [isFiniteSupervalue_iff, hset]

end PrimalProgram

/-! ### 4. Weak and strong supervalue duality for infinite linear programs -/

section DualityTheorem

universe u v

variable {X : Type v} {Y : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Weak supervalue duality on elements: if `z ∈ primalSuperFiber Y_star P A b c` and
`y ∈ dualFeasibleSet Y_star P A c`, then `z ≤ y b`. -/
theorem weak_duality_of_mem {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z : ℝ} {y : Module.Dual ℝ Y}
    (hz : z ∈ primalSuperFiber Y_star P A b c) (hy : y ∈ dualFeasibleSet Y_star P A c) :
    z ≤ y b := by
  let S : Set (WeakBilin (dualPairPairing Y_star) × ℝ) :=
    {p | p.2 ≤ y ((toWeakDualPair Y_star).symm p.1)}
  refine closure_minimal ?_ (isClosed_le continuous_snd
    ((continuous_eval_weakDualPair Y_star ⟨y, hy.1⟩).comp continuous_fst)) hz
  rintro _ ⟨x, hx, rfl⟩; exact hy.2 x hx

/-- Weak supervalue duality: `primalSupervalue Y_star P A b c ≤ dualValue Y_star P A b c`. -/
theorem primalSupervalue_le_dualValue (Y_star : Submodule ℝ (Module.Dual ℝ Y))
    (P : PointedCone ℝ X) (A : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ) :
    primalSupervalue Y_star P A b c ≤ dualValue Y_star P A b c := by
  rw [primalSupervalue_def, dualValue_def]
  exact sSup_le (Set.forall_mem_image.mpr fun z hz ↦
    le_sInf (Set.forall_mem_image.mpr fun y hy ↦
      EReal.coe_le_coe_iff.mpr (weak_duality_of_mem hz hy)))

/-- The primal hypograph cone `H = {(A(x), c(x) - r) : x ∈ P, r ≥ 0}` used in the Hahn–Banach
separation proof of strong supervalue duality. -/
private def primalHypographCone (Y_star : Submodule ℝ (Module.Dual ℝ Y)) (P : PointedCone ℝ X)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) : Set (WeakBilin (dualPairPairing Y_star) × ℝ) :=
  {p | ∃ x ∈ P, ∃ r : ℝ, 0 ≤ r ∧ (toWeakDualPair Y_star (A x), c x - r) = p}

private lemma subset_primalHypographCone (Y_star : Submodule ℝ (Module.Dual ℝ Y))
    (P : PointedCone ℝ X) (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    primalCone Y_star P A c ⊆ primalHypographCone Y_star P A c :=
  fun _ ⟨x, hx, h⟩ ↦ ⟨x, hx, 0, le_rfl, by simpa using h⟩

private lemma zero_mem_primalHypographCone (Y_star : Submodule ℝ (Module.Dual ℝ Y))
    (P : PointedCone ℝ X) (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    (0 : WeakBilin (dualPairPairing Y_star) × ℝ) ∈ primalHypographCone Y_star P A c :=
  ⟨0, P.zero_mem, 0, le_rfl, by simp⟩

private lemma neg_one_mem_primalHypographCone (Y_star : Submodule ℝ (Module.Dual ℝ Y))
    (P : PointedCone ℝ X) (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    ((0 : WeakBilin (dualPairPairing Y_star)), (-1 : ℝ)) ∈ primalHypographCone Y_star P A c :=
  ⟨0, P.zero_mem, 1, zero_le_one, by simp⟩

private lemma convex_closure_primalHypographCone (Y_star : Submodule ℝ (Module.Dual ℝ Y))
    (P : PointedCone ℝ X) (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    Convex ℝ (closure (primalHypographCone Y_star P A c)) := by
  have hconv : Convex ℝ (primalHypographCone Y_star P A c) := by
    rintro _ ⟨x₁, hx₁, r₁, hr₁, rfl⟩ _ ⟨x₂, hx₂, r₂, hr₂, rfl⟩ u v hu hv _
    refine ⟨u • x₁ + v • x₂, P.add_mem (P.smul_mem hu hx₁) (P.smul_mem hv hx₂), u * r₁ + v * r₂,
      add_nonneg (mul_nonneg hu hr₁) (mul_nonneg hv hr₂), ?_⟩
    ext; · simp
    · simp only [map_add, map_smul, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]; ring
  exact hconv.closure

private lemma smul_mem_primalHypographCone {Y_star : Submodule ℝ (Module.Dual ℝ Y)}
    {P : PointedCone ℝ X} {A : X →ₗ[ℝ] Y} {c : X →ₗ[ℝ] ℝ} {t : ℝ} (ht : 0 ≤ t)
    {p : WeakBilin (dualPairPairing Y_star) × ℝ} (hp : p ∈ primalHypographCone Y_star P A c) :
    t • p ∈ primalHypographCone Y_star P A c := by
  rcases hp with ⟨x, hx, r, hr, rfl⟩
  refine ⟨t • x, P.smul_mem ht hx, t * r, mul_nonneg ht hr, ?_⟩
  ext; · simp
  · simp only [map_smul, smul_eq_mul, Prod.smul_mk]; ring

/-- Core conic separation lemma on `WeakBilin (dualPairPairing Y_star) × ℝ`: if `(b, w)` lies
outside `closure (primalHypographCone Y_star P A c)`, Hahn–Banach separation combined with
`LinearMap.dualEmbedding_surjective` produces `y₁ ∈ Y_star` and `γ ≥ 0` such that
`y₁ b - γ * w < 0` and `∀ x ∈ P, γ * c x ≤ y₁ (A x)`. -/
private lemma exists_separating_dual_of_notMem_closure_hypograph
    {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {w : ℝ}
    (hnot : (toWeakDualPair Y_star b, w) ∉ closure (primalHypographCone Y_star P A c)) :
    ∃ y₁ ∈ Y_star, ∃ γ : ℝ, 0 ≤ γ ∧ y₁ b - γ * w < 0 ∧ ∀ x ∈ P, γ * c x ≤ y₁ (A x) := by
  obtain ⟨ℓ, u, hbw_lt, hu_lt⟩ := geometric_hahn_banach_point_closed
    (convex_closure_primalHypographCone Y_star P A c) isClosed_closure hnot
  have hu_neg : u < 0 := by
    simpa using hu_lt 0 (subset_closure (zero_mem_primalHypographCone Y_star P A c))
  have hℓ_nonneg : ∀ q ∈ primalHypographCone Y_star P A c, 0 ≤ ℓ q := fun q hq ↦ by
    by_contra! hneg
    have ht : 0 ≤ u / ℓ q + 1 := by linarith [div_pos_of_neg_of_neg hu_neg hneg]
    have hgt := hu_lt _ (subset_closure (smul_mem_primalHypographCone ht hq))
    rw [map_smul, smul_eq_mul] at hgt
    have heq : (u / ℓ q + 1) * ℓ q = u + ℓ q := by rw [add_mul, one_mul, div_mul_cancel₀ _ hneg.ne]
    linarith
  obtain ⟨⟨y₁, hy₁_mem⟩, hy₁_eq⟩ := LinearMap.dualEmbedding_surjective (dualPairPairing Y_star)
    (ℓ.comp (ContinuousLinearMap.inl ℝ (WeakBilin (dualPairPairing Y_star)) ℝ))
  let γ : ℝ := -ℓ (0, 1)
  have hdecomp : ∀ (f : WeakBilin (dualPairPairing Y_star)) (s : ℝ),
      ℓ (f, s) = y₁ ((toWeakDualPair Y_star).symm f) - γ * s := fun f s ↦ by
    have hpair : (f, s) = (f, 0) + s • ((0 : WeakBilin (dualPairPairing Y_star)), (1 : ℝ)) := by
      ext <;> simp
    have hy₁_f : ℓ (f, 0) = y₁ ((toWeakDualPair Y_star).symm f) :=
      (DFunLike.congr_fun hy₁_eq f).symm
    rw [hpair, map_add, map_smul, smul_eq_mul, hy₁_f]; simp only [γ]; ring
  have hγ_nonneg : 0 ≤ γ := by
    have h := hℓ_nonneg _ (neg_one_mem_primalHypographCone Y_star P A c)
    rw [hdecomp] at h; simpa using h
  have hbw_neg : y₁ b - γ * w < 0 := by
    have h := hbw_lt.trans hu_neg; rwa [hdecomp, toWeakDualPair_symm_apply_apply] at h
  refine ⟨y₁, hy₁_mem, γ, hγ_nonneg, hbw_neg, fun x hx ↦ ?_⟩
  have h := hℓ_nonneg _ (subset_primalHypographCone Y_star P A c ⟨x, hx, rfl⟩)
  rw [hdecomp, toWeakDualPair_symm_apply_apply] at h; linarith

/-- Forward helper for strong duality: if `(b, z₀) ∈ closure D` and
`IsLUB primalSuperFiber z_star`, then `(b, z_star + ε) ∉ closure H` for every `ε > 0`. -/
private lemma notMem_closure_hypograph_add_pos
    {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z₀ z_star ε : ℝ}
    (hz₀ : z₀ ∈ primalSuperFiber Y_star P A b c)
    (hlub : IsFiniteSupervalue Y_star P A b c z_star) (hε : 0 < ε) :
    (toWeakDualPair Y_star b, z_star + ε) ∉ closure (primalHypographCone Y_star P A c) := by
  intro hmemH
  suffices hmid : z_star + ε / 2 ∈ primalSuperFiber Y_star P A b c by linarith [hlub.1 hmid]
  rw [mem_primalSuperFiber_iff, mem_closure_iff_nhds]
  intro N hN
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hN
  rcases hN with ⟨U₀, hU₀, V₀, hV₀, hUV₀⟩
  obtain ⟨U, ⟨hU_nhds, hU_conv⟩, hUU₀⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (toWeakDualPair Y_star b)).mem_iff.mp hU₀
  obtain ⟨δ₁, hδ₁_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hV₀
  let δ : ℝ := min (δ₁ / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (by linarith)
  have hδ_le_ε4 : δ ≤ ε / 4 := min_le_right _ _
  have hz₀_le : z₀ ≤ z_star := hlub.1 hz₀
  obtain ⟨_, ⟨hq₀U, hq₀V⟩, ⟨x₀, hx₀P, rfl⟩⟩ := mem_closure_iff_nhds.mp hz₀ _
    (prod_mem_nhds hU_nhds (Metric.ball_mem_nhds z₀ hδ_pos))
  have hc₀_lt : c x₀ < z_star + ε / 4 := by
    rw [Metric.mem_ball, Real.dist_eq] at hq₀V; linarith [(abs_lt.mp hq₀V).2]
  obtain ⟨_, ⟨hq₁U, hq₁V⟩, ⟨x₁, hx₁P, r₁, hr₁, rfl⟩⟩ := mem_closure_iff_nhds.mp hmemH _
    (prod_mem_nhds hU_nhds (Metric.ball_mem_nhds (z_star + ε) hδ_pos))
  have hc₁_gt : z_star + 3 * ε / 4 < c x₁ := by
    rw [Metric.mem_ball, Real.dist_eq] at hq₁V; linarith [(abs_lt.mp hq₁V).1]
  have hdenom_pos : 0 < c x₁ - c x₀ := by linarith
  let t : ℝ := (z_star + ε / 2 - c x₀) / (c x₁ - c x₀)
  have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) hdenom_pos.le
  have ht_le_one : t ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith)
  let x_t : X := (1 - t) • x₀ + t • x₁
  have hx_t_P : x_t ∈ P :=
    P.add_mem (P.smul_mem (sub_nonneg.mpr ht_le_one) hx₀P) (P.smul_mem ht_nonneg hx₁P)
  have hAx_t_U : toWeakDualPair Y_star (A x_t) ∈ U := by
    have heq : toWeakDualPair Y_star (A x_t) =
        (1 - t) • toWeakDualPair Y_star (A x₀) + t • toWeakDualPair Y_star (A x₁) := by simp [x_t]
    rw [heq]; exact hU_conv hq₀U hq₁U (sub_nonneg.mpr ht_le_one) ht_nonneg (sub_add_cancel 1 t)
  have hcx_t : c x_t = z_star + ε / 2 := by
    simp only [x_t, map_add, map_smul, smul_eq_mul]
    linarith [div_mul_cancel₀ (z_star + ε / 2 - c x₀) hdenom_pos.ne']
  have hcx_t_V₀ : c x_t ∈ V₀ := hball_sub (by rw [hcx_t]; exact Metric.mem_ball_self hδ₁_pos)
  exact ⟨(toWeakDualPair Y_star (A x_t), c x_t), hUV₀ ⟨hUU₀ hAx_t_U, hcx_t_V₀⟩, x_t, hx_t_P, rfl⟩

/-- Reverse helper for strong duality: if `(b, z_star) ∈ closure H` and `z_star` is the greatest
lower bound of the dual values, then `z_star ∈ primalSuperFiber Y_star P A b c`. -/
private lemma mem_primalSuperFiber_of_mem_closure_hypograph
    {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z_star : ℝ}
    (hmemH : (toWeakDualPair Y_star b, z_star) ∈ closure (primalHypographCone Y_star P A c))
    (hglb : IsFiniteDualValue Y_star P A b c z_star) :
    z_star ∈ primalSuperFiber Y_star P A b c := by
  rw [mem_primalSuperFiber_iff, mem_closure_iff_nhds]; intro N hN
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hN; rcases hN with ⟨U, hU, V, hV, hUV⟩
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hV
  have hex_y : ∃ y_δ ∈ dualFeasibleSet Y_star P A c, y_δ b < z_star + δ / 3 := by
    by_contra! hall; linarith [hglb.2 (Set.forall_mem_image.mpr hall)]
  rcases hex_y with ⟨y_δ, hy_δ, hy_δ_lt⟩
  let U' : Set (WeakBilin (dualPairPairing Y_star)) :=
    U ∩ {f | |y_δ ((toWeakDualPair Y_star).symm f) - y_δ b| < δ / 3}
  have hU'_nhds : U' ∈ 𝓝 (toWeakDualPair Y_star b) := by
    refine Filter.inter_mem hU ?_
    have hcont : Continuous (fun f : WeakBilin (dualPairPairing Y_star) ↦
        |y_δ ((toWeakDualPair Y_star).symm f) - y_δ b|) :=
      continuous_abs.comp ((continuous_eval_weakDualPair Y_star ⟨y_δ, hy_δ.1⟩).sub continuous_const)
    have hb_mem : toWeakDualPair Y_star b ∈
        {f | |y_δ ((toWeakDualPair Y_star).symm f) - y_δ b| < δ / 3} := by
      simp only [Set.mem_ofPred_eq, toWeakDualPair_symm_apply_apply, sub_self, abs_zero]; linarith
    exact (hcont.isOpen_preimage _ isOpen_Iio).mem_nhds hb_mem
  have hNH : U' ×ˢ Metric.ball z_star (δ / 3) ∈ 𝓝 (toWeakDualPair Y_star b, z_star) :=
    prod_mem_nhds hU'_nhds (Metric.ball_mem_nhds z_star (by linarith))
  obtain ⟨_, ⟨⟨hxU, hx_strip⟩, hx_ball⟩, ⟨x, hxP, r, hr, rfl⟩⟩ :=
    mem_closure_iff_nhds.mp hmemH _ hNH
  simp only [Set.mem_ofPred_eq, toWeakDualPair_symm_apply_apply] at hx_strip
  rw [Metric.mem_ball, Real.dist_eq] at hx_ball
  have hb1 := (abs_lt.mp hx_ball).1; have hs2 := (abs_lt.mp hx_strip).2
  have hle1 : c x ≤ y_δ (A x) := hy_δ.2 x hxP
  have hcx_V : c x ∈ V := hball_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  exact ⟨(toWeakDualPair Y_star (A x), c x), hUV ⟨hxU, hcx_V⟩, x, hxP, rfl⟩

/-- Strong supervalue duality for infinite linear programs (valid for every subspace `Y_star` of
`Module.Dual ℝ Y`, in particular whenever `(Y, Y_star)` is a dual pair): program `(P_LP)` is
superconsistent with finite supervalue `z_star` if and only if program `(D_LP)` is consistent with
finite value `z_star`. -/
theorem isPrimalSuperconsistent_and_isFiniteSupervalue_iff
    {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z_star : ℝ} :
    (IsPrimalSuperconsistent Y_star P A b c ∧ IsFiniteSupervalue Y_star P A b c z_star) ↔
      (IsDualConsistent Y_star P A c ∧ IsFiniteDualValue Y_star P A b c z_star) := by
  constructor
  · rintro ⟨⟨z₀, hz₀⟩, hlub⟩
    have hex_lt : ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ dualFeasibleSet Y_star P A c, y b < z_star + ε := fun ε hε ↦ by
      obtain ⟨y₁, hy₁_mem, γ, hγ_nonneg, hbw_neg, hγ_le⟩ :=
        exists_separating_dual_of_notMem_closure_hypograph
          (notMem_closure_hypograph_add_pos hz₀ hlub hε)
      have hγ_pos : 0 < γ := by
        rcases eq_or_lt_of_le hγ_nonneg with rfl | hpos
        · exfalso
          have hy₁_b_neg : y₁ b < 0 := by simpa using hbw_neg
          have hsub : primalCone Y_star P A c ⊆
              {p | 0 ≤ y₁ ((toWeakDualPair Y_star).symm p.1)} := by
            rintro _ ⟨x, hx, rfl⟩
            change 0 ≤ y₁ ((toWeakDualPair Y_star).symm (toWeakDualPair Y_star (A x)))
            rw [toWeakDualPair_symm_apply_apply]; linarith [hγ_le x hx]
          have hy₁_b_nonneg : 0 ≤ y₁ b := closure_minimal hsub (isClosed_le continuous_const
            ((continuous_eval_weakDualPair Y_star ⟨y₁, hy₁_mem⟩).comp continuous_fst)) hz₀
          linarith
        · exact hpos
      refine ⟨γ⁻¹ • y₁, ⟨Y_star.smul_mem γ⁻¹ hy₁_mem, fun x hx ↦ ?_⟩, ?_⟩
      · simp only [Module.Dual.transpose_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          smul_eq_mul]
        exact (le_inv_mul_iff₀ hγ_pos).mpr (by linarith [hγ_le x hx])
      · simp only [LinearMap.smul_apply, smul_eq_mul]
        exact (inv_mul_lt_iff₀ hγ_pos).mpr (by linarith)
    obtain ⟨y_wit, hy_wit, -⟩ := hex_lt 1 zero_lt_one
    refine ⟨⟨y_wit, hy_wit.1, hy_wit.2⟩,
      ⟨Set.forall_mem_image.mpr fun y hy ↦ hlub.2 fun z hz ↦ weak_duality_of_mem hz hy,
        fun w hw ↦ ?_⟩⟩
    by_contra! hlt
    obtain ⟨y, hy, hyb⟩ := hex_lt (w - z_star) (sub_pos.mpr hlt)
    have hw_le : w ≤ y b := hw ⟨y, hy, rfl⟩; linarith
  · rintro ⟨⟨y₀, hy₀_mem, hy₀_ge⟩, hglb⟩
    have hy₀ : y₀ ∈ dualFeasibleSet Y_star P A c := ⟨hy₀_mem, hy₀_ge⟩
    have hmemH : (toWeakDualPair Y_star b, z_star) ∈
        closure (primalHypographCone Y_star P A c) := by
      by_contra hnot
      obtain ⟨y₁, hy₁_mem, γ, hγ_nonneg, hbw_neg, hγ_le⟩ :=
        exists_separating_dual_of_notMem_closure_hypograph hnot
      rcases eq_or_lt_of_le hγ_nonneg with rfl | hγ_pos
      · have hy₁_b_neg : y₁ b < 0 := by simpa using hbw_neg
        let t : ℝ := (y₀ b - z_star + 1) / (-y₁ b)
        have hy₀_ge_z : z_star ≤ y₀ b := hglb.1 ⟨y₀, hy₀, rfl⟩
        have ht_pos : 0 < t := div_pos (by linarith) (neg_pos.mpr hy₁_b_neg)
        have hfeas : y₀ + t • y₁ ∈ dualFeasibleSet Y_star P A c := by
          refine ⟨Y_star.add_mem hy₀_mem (Y_star.smul_mem t hy₁_mem), fun x hx ↦ ?_⟩
          simp only [Module.Dual.transpose_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, smul_eq_mul]
          have h0 : 0 ≤ y₁ (A x) := by linarith [hγ_le x hx]
          have hcx : c x ≤ y₀ (A x) := hy₀_ge x hx
          have hmul0 : 0 ≤ t * y₁ (A x) := mul_nonneg ht_pos.le h0; linarith
        have hval_ge : z_star ≤ (y₀ + t • y₁) b := hglb.1 ⟨y₀ + t • y₁, hfeas, rfl⟩
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hval_ge
        have hmul : t * (-y₁ b) = y₀ b - z_star + 1 :=
          div_mul_cancel₀ _ (neg_pos.mpr hy₁_b_neg).ne'
        linarith
      · have hfeas : γ⁻¹ • y₁ ∈ dualFeasibleSet Y_star P A c := by
          refine ⟨Y_star.smul_mem γ⁻¹ hy₁_mem, fun x hx ↦ ?_⟩
          simp only [Module.Dual.transpose_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            smul_eq_mul]
          exact (le_inv_mul_iff₀ hγ_pos).mpr (by linarith [hγ_le x hx])
        have hval_ge : z_star ≤ (γ⁻¹ • y₁) b := hglb.1 ⟨γ⁻¹ • y₁, hfeas, rfl⟩
        simp only [LinearMap.smul_apply, smul_eq_mul] at hval_ge
        have hlt : γ⁻¹ * y₁ b < z_star := (inv_mul_lt_iff₀ hγ_pos).mpr (by linarith); linarith
    have hz_mem := mem_primalSuperFiber_of_mem_closure_hypograph hmemH hglb
    exact ⟨⟨z_star, hz_mem⟩,
      ⟨fun z hz ↦ hglb.2 (Set.forall_mem_image.mpr fun y hy ↦ weak_duality_of_mem hz hy),
        fun w hw ↦ hw hz_mem⟩⟩

/-- Extended-real corollary of strong supervalue duality: for any `z_star : ℝ`,
`primalSupervalue Y_star P A b c = (z_star : EReal)` if and only if
`dualValue Y_star P A b c = (z_star : EReal)`. -/
theorem primalSupervalue_eq_coe_iff_dualValue_eq_coe
    {Y_star : Submodule ℝ (Module.Dual ℝ Y)} {P : PointedCone ℝ X}
    {A : X →ₗ[ℝ] Y} {b : Y} {c : X →ₗ[ℝ] ℝ} {z_star : ℝ} :
    primalSupervalue Y_star P A b c = (z_star : EReal) ↔
      dualValue Y_star P A b c = (z_star : EReal) := by
  rw [← isPrimalSuperconsistent_and_isFiniteSupervalue_iff_primalSupervalue_eq_coe,
    ← isDualConsistent_and_isFiniteDualValue_iff_dualValue_eq_coe,
    isPrimalSuperconsistent_and_isFiniteSupervalue_iff]

end DualityTheorem

/-! ### 5. Infinite-dimensional non-vacuity benchmark with unattained supervalue -/

section BenchmarkWitness

/-- Coordinate summation functional `f ↦ ∑ n ∈ f.support, f n` on `ℕ →₀ ℝ`. -/
noncomputable def finsuppSumLM : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lsum ℝ (fun _ ↦ LinearMap.id)

lemma finsuppSumLM_def : finsuppSumLM = Finsupp.lsum ℝ (fun _ ↦ LinearMap.id) := rfl

@[simp, grind =] lemma finsuppSumLM_single (n : ℕ) (r : ℝ) :
    finsuppSumLM (Finsupp.single n r) = r := by simp [finsuppSumLM_def]

/-- Subspace `Y_star ⊆ Module.Dual ℝ (ℝ × (ℕ →₀ ℝ))` spanned by `fst` and second-coordinate
evaluations `(p.2) n` (`n : ℕ`). -/
noncomputable def finsuppBenchmarkYStar : Submodule ℝ (Module.Dual ℝ (ℝ × (ℕ →₀ ℝ))) :=
  Submodule.span ℝ ({LinearMap.fst ℝ ℝ (ℕ →₀ ℝ)} ∪
    Set.range (fun n : ℕ ↦ (Finsupp.lapply (R := ℝ) n).comp (LinearMap.snd ℝ ℝ (ℕ →₀ ℝ))))

lemma finsuppBenchmarkYStar_def :
    finsuppBenchmarkYStar = Submodule.span ℝ ({LinearMap.fst ℝ ℝ (ℕ →₀ ℝ)} ∪
      Set.range (fun n : ℕ ↦ (Finsupp.lapply (R := ℝ) n).comp (LinearMap.snd ℝ ℝ (ℕ →₀ ℝ)))) := rfl

/-- `(ℝ × (ℕ →₀ ℝ), finsuppBenchmarkYStar)` is a genuine infinite-dimensional dual pair. -/
theorem isDualPair_finsuppBenchmarkYStar : IsDualPair finsuppBenchmarkYStar := by
  rw [isDualPair_iff]; rintro ⟨r, g⟩ hne
  by_cases hr : r ≠ 0
  · exact ⟨LinearMap.fst ℝ ℝ (ℕ →₀ ℝ), Submodule.subset_span (Set.mem_union_left _ rfl), hr⟩
  · push Not at hr; subst hr
    obtain ⟨n, hn⟩ := Finsupp.ne_iff.mp (fun hg0 ↦ hne (Prod.ext rfl hg0))
    exact ⟨(Finsupp.lapply (R := ℝ) n).comp (LinearMap.snd ℝ ℝ (ℕ →₀ ℝ)),
      Submodule.subset_span (Set.mem_union_right _ ⟨n, rfl⟩), by simpa using hn⟩

/-- Primal map `A : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ × (ℕ →₀ ℝ)`, `x ↦ (finsuppSumLM x, x - single 0 (x 0))`. -/
noncomputable def finsuppBenchmarkA : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ × (ℕ →₀ ℝ) :=
  finsuppSumLM.prod (LinearMap.id - (Finsupp.lsingle 0).comp (Finsupp.lapply 0))

lemma finsuppBenchmarkA_def : finsuppBenchmarkA =
    finsuppSumLM.prod (LinearMap.id - (Finsupp.lsingle 0).comp (Finsupp.lapply 0)) := rfl

@[simp, grind =] lemma finsuppBenchmarkA_single_zero (r : ℝ) :
    finsuppBenchmarkA (Finsupp.single 0 r) = (r, 0) := by ext <;> simp [finsuppBenchmarkA_def]

@[simp, grind =] lemma finsuppBenchmarkA_single_succ (n : ℕ) (r : ℝ) :
    finsuppBenchmarkA (Finsupp.single (n + 1) r) = (r, Finsupp.single (n + 1) r) := by
  ext <;> simp [finsuppBenchmarkA_def, Finsupp.single_eq_of_ne (Nat.succ_ne_zero n).symm]

/-- Primal objective `c : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ` sending `e_0 ↦ 0` and `e_{n+1} ↦ 1`. -/
noncomputable def finsuppBenchmarkC : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := finsuppSumLM - Finsupp.lapply 0

lemma finsuppBenchmarkC_def : finsuppBenchmarkC = finsuppSumLM - Finsupp.lapply 0 := rfl

@[simp, grind =] lemma finsuppBenchmarkC_single_zero (r : ℝ) :
    finsuppBenchmarkC (Finsupp.single 0 r) = 0 := by simp [finsuppBenchmarkC_def]

@[simp, grind =] lemma finsuppBenchmarkC_single_succ (n : ℕ) (r : ℝ) :
    finsuppBenchmarkC (Finsupp.single (n + 1) r) = r := by
  simp [finsuppBenchmarkC_def, Finsupp.single_eq_of_ne (Nat.succ_ne_zero n).symm]

private lemma tendsto_finsuppBenchmark_seq :
    Tendsto (fun n : ℕ ↦
      toWeakDualPair finsuppBenchmarkYStar (finsuppBenchmarkA (Finsupp.single (n + 1) 1)))
      atTop (𝓝 (toWeakDualPair finsuppBenchmarkYStar ((1 : ℝ), (0 : ℕ →₀ ℝ)))) := by
  rw [tendsto_toWeakDualPair_iff_forall_mem isDualPair_finsuppBenchmarkYStar]; intro y hy
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simpa only [LinearMap.add_apply] using h₁.add h₂)
    (fun r _ _ hφ ↦ by simpa only [LinearMap.smul_apply, smul_eq_mul] using hφ.const_smul r) hy
  rintro φ (rfl | ⟨k, rfl⟩)
  · simp only [finsuppBenchmarkA_single_succ, LinearMap.fst_apply]; exact tendsto_const_nhds
  · simp only [finsuppBenchmarkA_single_succ, LinearMap.comp_apply, LinearMap.snd_apply,
      Finsupp.lapply_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact tendsto_nhds_of_eventually_eq
      (Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ Finsupp.single_eq_of_ne (by omega)⟩)

/-- Infinite-dimensional benchmark on `X = (ℕ →₀ ℝ)` with `P = PointedCone.positive ℝ (ℕ →₀ ℝ)`
and `b = (1, 0)`: `(P_LP)` is superconsistent with finite supervalue `1`, `(D_LP)` is consistent
with finite value `1`, yet `(b, 1) ∉ D` (every exact primal feasible `x` has `c x = 0`). -/
theorem finsuppBenchmark_strong_duality_unattained :
    let P := PointedCone.positive ℝ (ℕ →₀ ℝ)
    let b : ℝ × (ℕ →₀ ℝ) := (1, 0)
    IsDualPair finsuppBenchmarkYStar ∧
      IsPrimalSuperconsistent finsuppBenchmarkYStar P finsuppBenchmarkA b finsuppBenchmarkC ∧
      IsFiniteSupervalue finsuppBenchmarkYStar P finsuppBenchmarkA b finsuppBenchmarkC 1 ∧
      IsDualConsistent finsuppBenchmarkYStar P finsuppBenchmarkA finsuppBenchmarkC ∧
      IsFiniteDualValue finsuppBenchmarkYStar P finsuppBenchmarkA b finsuppBenchmarkC 1 ∧
      (toWeakDualPair finsuppBenchmarkYStar b, (1 : ℝ)) ∉
        primalCone finsuppBenchmarkYStar P finsuppBenchmarkA finsuppBenchmarkC := by
  intro P b
  have h1_mem : (1 : ℝ) ∈
      primalSuperFiber finsuppBenchmarkYStar P finsuppBenchmarkA b finsuppBenchmarkC := by
    rw [mem_primalSuperFiber_iff, mem_closure_primalCone_iff_exists_net]
    refine ⟨ℕ, inferInstance, inferInstance, inferInstance, fun n ↦ Finsupp.single (n + 1) 1,
      fun n ↦ (PointedCone.mem_positive ℝ (ℕ →₀ ℝ)).mpr (Finsupp.single_nonneg.mpr zero_le_one),
      tendsto_finsuppBenchmark_seq, ?_⟩
    simp only [finsuppBenchmarkC_single_succ]; exact tendsto_const_nhds
  have hy_fst_mem : LinearMap.fst ℝ ℝ (ℕ →₀ ℝ) ∈
      dualFeasibleSet finsuppBenchmarkYStar P finsuppBenchmarkA finsuppBenchmarkC := by
    refine ⟨Submodule.subset_span (Set.mem_union_left _ rfl), fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x 0 := ((PointedCone.mem_positive ℝ (ℕ →₀ ℝ)).mp hx) 0
    have hf1 : (LinearMap.fst ℝ ℝ (ℕ →₀ ℝ)) (finsuppBenchmarkA x) = finsuppSumLM x := rfl
    have hc1 : finsuppBenchmarkC x = finsuppSumLM x - x 0 := rfl
    change finsuppBenchmarkC x ≤ (LinearMap.fst ℝ ℝ (ℕ →₀ ℝ)) (finsuppBenchmarkA x)
    rw [hf1, hc1]; linarith
  have hlub : IsFiniteSupervalue finsuppBenchmarkYStar P finsuppBenchmarkA b finsuppBenchmarkC 1 :=
    ⟨fun z hz ↦ by simpa [b] using weak_duality_of_mem hz hy_fst_mem, fun w hw ↦ hw h1_mem⟩
  have hstrong := isPrimalSuperconsistent_and_isFiniteSupervalue_iff.mp ⟨⟨1, h1_mem⟩, hlub⟩
  refine ⟨isDualPair_finsuppBenchmarkYStar, ⟨1, h1_mem⟩, hlub, hstrong.1, hstrong.2, ?_⟩
  rintro ⟨x, _, hpair⟩; injection hpair with hAx hcx
  have hAx' : finsuppBenchmarkA x = (1, 0) := (toWeakDualPair finsuppBenchmarkYStar).injective hAx
  have hx_eq : x = Finsupp.single 0 (x 0) := sub_eq_zero.mp (congr_arg Prod.snd hAx')
  rw [hx_eq, finsuppBenchmarkC_single_zero] at hcx; exact zero_ne_one hcx

end BenchmarkWitness

end Papers.arxiv_2211_05843

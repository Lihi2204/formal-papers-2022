module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Geng, Shoumin Liu, Xumin Wang,
   "Characteristic polynomials and finitely dimensional representations of simple Lie Algebras",
   arXiv:2211.00979, https://arxiv.org/abs/2211.00979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieCharPoly.Characters
public import PaperLib.Algebra.LieCharPoly.Sl2CharPoly
public import Papers.arxiv_2211_00979.Section2
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan

import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.DirectSum

/-!
# Sections 3 and 4: Linearization, Representation Rigidity, and Resolution Monoids

Formalization of Section 3 ("Decomposition of the representations of simple Lie algebra through
characteristic polynomials", `main.tex`, lines 541–612) and
Section 4 ("Monoid structures on $\mathbf{CP}_{\mathfrak{g}}$ and
$\widetilde{\mathbf{CP}_{\mathfrak{g}}}$", `main.tex`,
lines 626–717) of Amin Geng, Shoumin Liu, and Xumin Wang, *Characteristic polynomials and
finitely dimensional representations of simple Lie Algebras* (`arXiv:2211.00979`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_00979.def3_1_linearization`,
  `Papers.arxiv_2211_00979.def3_1_eval_linearization_eq_det`,
  `Papers.arxiv_2211_00979.def3_1_linearization_eq_restrict`,
  `Papers.arxiv_2211_00979.def3_1_linearization_eq_restrict_canonical`,
  `Papers.arxiv_2211_00979.exists_extendedBasis_of_cartan`:
  Cartan linearization $\tilde{f}_\phi(\tilde{z})$, specialization from an extended basis or the
  canonical Cartan–Weyl basis `cartanWeylBasis`, and existence of an extended basis of
  $\mathfrak{g}$ from a basis of a subalgebra $\mathfrak{h}$.
* `Papers.arxiv_2211_00979.def3_1_charPolySet`,
  `Papers.arxiv_2211_00979.def3_1_linearizedCharPolySet`,
  `Papers.arxiv_2211_00979.mem_def3_1_charPolySet_iff_univ`,
  `Papers.arxiv_2211_00979.mem_def3_1_linearizedCharPolySet_iff_univ`,
  `Papers.arxiv_2211_00979.def3_1_restrictionMap`:
  characteristic polynomial sets $\mathbf{CP}_{\mathfrak{g}}$ and
  $\widetilde{\mathbf{CP}_{\mathfrak{g}}}$, universe-lifting invariance, and specialization $\rho$.
* `Papers.arxiv_2211_00979.prop3_2_restrictionMap_bijective`,
  `Papers.arxiv_2211_00979.prop3_2_canonical_restrictionMap_bijective`,
  `Papers.arxiv_2211_00979.prop3_2_complete_decomposition`,
  `Papers.arxiv_2211_00979.thm3_3_unique_module_of_charPoly_eq`,
  `Papers.arxiv_2211_00979.thm3_3_unique_module_of_linearization_eq`:
  bijectivity of $\rho$ (including on `cartanWeylBasis`), Weyl complete-reducibility
  factorization (`DECOM` / `linfac`), and uniqueness of a finite-dimensional $\mathfrak{g}$-module
  from its characteristic polynomial.
* `Papers.arxiv_2211_00979.def3_1_linearization_eq_prod_weights`,
  `Papers.arxiv_2211_00979.def4_1_resolutionMul`,
  `Papers.arxiv_2211_00979.def4_1_resolutionMul_eq_prod_weights`,
  `Papers.arxiv_2211_00979.prop4_2_resolutionMul_eq_tensorProduct`:
  weight-factorization formula, resolution product on $\widetilde{\mathbf{CP}_{\mathfrak{g}}}$,
  and tensor-product compatibility.
* `Papers.arxiv_2211_00979.thm4_3_linearizedCharPolySet_commMonoid`,
  `Papers.arxiv_2211_00979.instCommMonoidCharPolySet`,
  `Papers.arxiv_2211_00979.thm4_4_mul_charPoly_eq_tensorProduct`,
  `Papers.arxiv_2211_00979.thm4_4_restrictionMulEquiv`,
  `Papers.arxiv_2211_00979.thm4_4_canonical_restrictionMulEquiv`,
  `Papers.arxiv_2211_00979.thm4_4_charPolySet_commMonoid_and_mulEquiv`:
  commutative monoid structures with unit $z_0$ and monoid isomorphism via $\rho$ (including on
  `cartanWeylBasis`).
* `Papers.arxiv_2211_00979.sl2_charPoly_sl2Std_one_ne_two`,
  `Papers.arxiv_2211_00979.sl2_restrictionMulEquiv_tensor_witness`:
  intended-domain instantiation on $\mathfrak{sl}_2(\mathbb{C})$ with `TauCeti.Sl2Std ℂ 1` and
  `TauCeti.Sl2Std ℂ 2`.

## Source correspondence

In `main.tex` (Sections 3–4, lines 541–717):
* Definition 3.1 & sets $\mathbf{CP}_{\mathfrak{g}}, \widetilde{\mathbf{CP}_{\mathfrak{g}}}$
  (lines 545–555): `def3_1_linearization`, `def3_1_eval_linearization_eq_det`,
  `def3_1_linearization_eq_restrict`, `def3_1_linearization_eq_restrict_canonical`,
  `def3_1_charPolySet`, `def3_1_linearizedCharPolySet`, `def3_1_restrictionMap`,
  `def3_1_restrictionMap_apply_charPoly`.
* Proposition 3.2 & Equations (3.1)–(3.2) ,  (lines 559–588):
  `prop3_2_restrictionMap_bijective`, `prop3_2_canonical_restrictionMap_bijective`,
  `prop3_2_complete_decomposition`.
* Theorem 3.3 & weight factorization (lines 591–612): `def3_1_linearization_eq_prod_weights`,
  `thm3_3_unique_module_of_charPoly_eq`, `thm3_3_unique_module_of_linearization_eq`,
  `thm3_3_nonempty_lieModuleEquiv_iff_charPoly_eq`.
* Definition 4.1 (lines 639–654): `def4_1_resolutionMul`, `def4_1_resolutionMul_eq_prod_weights`.
* Proposition 4.2 (lines 656–689): `prop4_2_resolutionMul_eq_tensorProduct`,
  `prop4_2_resolutionMul_linearization_eq`.
* Theorem 4.3 (lines 692–705): `thm4_3_linearizedCharPolySet_commMonoid`,
  `X_none_mem_def3_1_linearizedCharPolySet`.
* Theorem 4.4 (lines 707–717): `instCommMonoidCharPolySet`, `thm4_4_mul_eq_symm_resolutionMul`,
  `thm4_4_mul_charPoly_eq_tensorProduct`, `thm4_4_restrictionMulEquiv`,
  `thm4_4_canonical_restrictionMulEquiv`, `thm4_4_canonical_restrictionMulEquiv_apply`,
  `thm4_4_charPolySet_commMonoid_and_mulEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00979

open LieAlgebra LieModule
open scoped BigOperators DirectSum TensorProduct

/-! ### 1. Linearization, characteristic polynomial sets, and restriction map -/

section Def3_1

@[instance_reducible] private def transportLieRingModule {g V' V : Type*} [LieRing g]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    (e : V' ≃ₗ[ℂ] V) : LieRingModule g V' where
  bracket x v := e.symm ⁅x, e v⁆
  add_lie x y v := by simp [add_lie]
  lie_add x v w := by simp [lie_add]
  leibniz_lie x y v := by
    change e.symm ⁅x, e (e.symm ⁅y, e v⁆)⁆ =
      e.symm ⁅⁅x, y⁆, e v⁆ + e.symm ⁅y, e (e.symm ⁅x, e v⁆)⁆
    rw [e.apply_symm_apply, e.apply_symm_apply, leibniz_lie, map_add]

private theorem transportLieModule {g V' V : Type*}
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] (e : V' ≃ₗ[ℂ] V) :
    let _ := transportLieRingModule (g := g) e
    LieModule ℂ g V' :=
  let _ := transportLieRingModule (g := g) e
  { smul_lie := fun c x v ↦ by
      change e.symm ⁅c • x, e v⁆ = c • e.symm ⁅x, e v⁆; simp [smul_lie]
    lie_smul := fun c x v ↦ by
      change e.symm ⁅x, e (c • v)⁆ = c • e.symm ⁅x, e v⁆; simp [lie_smul] }

private def transportLieModuleEquiv {g V' V : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] (e : V' ≃ₗ[ℂ] V) :
    let _ := transportLieRingModule (g := g) e
    let _ := transportLieModule (g := g) e
    V' ≃ₗ⁅ℂ,g⁆ V :=
  let _ := transportLieRingModule (g := g) e
  let _ := transportLieModule (g := g) e
  { e with
    map_lie' := fun {x m} ↦ by
      change e (e.symm ⁅x, e m⁆) = ⁅x, e m⁆; exact e.apply_symm_apply _ }

private theorem isIrreducible_of_lieModuleEquiv {g V W : Type*} [LieRing g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule g W]
    (e : V ≃ₗ⁅ℂ,g⁆ W) [LieModule.IsIrreducible ℂ g W] :
    LieModule.IsIrreducible ℂ g V := by
  have hne : (⊥ : LieSubmodule ℂ g V) ≠ ⊤ := by
    intro h
    have hbot : (⊥ : LieSubmodule ℂ g W) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hv : e.symm w ∈ (⊥ : LieSubmodule ℂ g V) := h ▸ trivial
      rw [LieSubmodule.mem_bot] at hv
      have hw : w = 0 := by simpa using congrArg e hv
      simp [hw]
    exact bot_ne_top hbot
  let _ : Nontrivial (LieSubmodule ℂ g V) := ⟨⟨⊥, ⊤, hne⟩⟩
  refine ⟨fun S ↦ ?_⟩
  rcases eq_bot_or_eq_top (S.map (e : V →ₗ⁅ℂ,g⁆ W)) with hbot | htop
  · left
    rw [eq_bot_iff]
    intro v hv
    have hev : e v ∈ (⊥ : LieSubmodule ℂ g W) := by
      rw [← hbot]
      exact Submodule.mem_map.mpr ⟨v, hv, rfl⟩
    rw [LieSubmodule.mem_bot] at hev
    rw [LieSubmodule.mem_bot]
    exact e.injective (hev.trans (map_zero e).symm)
  · right
    rw [eq_top_iff]
    intro v _
    have hev : e v ∈ S.map (e : V →ₗ⁅ℂ,g⁆ W) := htop ▸ trivial
    obtain ⟨u, hu, heu⟩ := Submodule.mem_map.mp hev
    rwa [e.injective heu] at hu

attribute [local instance 100] LieRing.ofAssociativeRing

private def restrictLieModuleEquiv {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule g W]
    (e : V ≃ₗ⁅ℂ,g⁆ W) : V ≃ₗ⁅ℂ,H⁆ W :=
  { e.toLinearEquiv with map_lie' := fun {x m} ↦ e.map_lie (x : g) m }

/-- The Cartan linearization $\tilde{f}_\phi(\tilde{z})$ of the characteristic polynomial of a
finite-dimensional complex `g`-module `V` with respect to a finite basis `BH` of `H`. -/
noncomputable def def3_1_linearization (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] : MvPolynomial (Option ιH) ℂ :=
  def2_1_charPoly H V BH

/-- Definitional unfolding of `def3_1_linearization` as `def2_1_charPoly H V BH`. -/
theorem def3_1_linearization_def (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] :
    def3_1_linearization g H BH V = def2_1_charPoly H V BH := by
  unfold def3_1_linearization
  rfl

/-- Determinant evaluation formula for `def3_1_linearization`:
$\tilde{f}_\phi(\tilde{z}) = \det(z_0 I + \sum_i z_i \phi(h_i))$. -/
theorem def3_1_eval_linearization_eq_det (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] (z : Option ιH → ℂ) :
    MvPolynomial.eval z (def3_1_linearization g H BH V) =
      LinearMap.det (z none • LinearMap.id +
        ∑ i : ιH, z (some i) • LieModule.toEnd ℂ g V (BH i : g)) := by
  rw [def3_1_linearization_def, def2_1_eval_charPoly_eq_det]; rfl

/-- Isomorphic finite-dimensional `g`-modules have equal Cartan linearizations. -/
theorem def3_1_linearization_congr {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W] (e : V ≃ₗ⁅ℂ,g⁆ W) :
    def3_1_linearization g H BH V = def3_1_linearization g H BH W := by
  rw [def3_1_linearization_def, def3_1_linearization_def, def2_1_charPoly_def, def2_1_charPoly_def]
  exact LieModule.charPoly_congr BH (restrictLieModuleEquiv H e)

/-- Specializing the complementary coordinates `some (.inr j) ↦ 0` in `def2_1_charPoly g V B`
for any basis `B : Module.Basis (ιH ⊕ ιC) ℂ g` extending `BH` yields `def3_1_linearization`. -/
theorem def3_1_linearization_eq_restrict (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g))
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] :
    MvPolynomial.aeval
        (fun x ↦ Option.elim x (MvPolynomial.X none)
          (Sum.elim (fun i ↦ MvPolynomial.X (some i)) (fun _ ↦ 0)))
        (def2_1_charPoly g V B) =
      def3_1_linearization g H BH V := by
  rw [def2_1_charPoly_def, def3_1_linearization_def, def2_1_charPoly_def]
  exact LieModule.charPoly_restrict_sum H BH B hB

/-- Any `1`-dimensional trivial `g`-module has characteristic polynomial `MvPolynomial.X none`. -/
theorem def2_1_charPoly_of_isTrivial_finrank_one
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [LieModule.IsTrivial g V] (hfin : Module.finrank ℂ V = 1) :
    def2_1_charPoly g V B = MvPolynomial.X none :=
  LieModule.charPoly_of_isTrivial_of_finrank_eq_one B hfin

/-- Any `1`-dimensional trivial `g`-module has Cartan linearization `MvPolynomial.X none`. -/
theorem def3_1_linearization_of_isTrivial_finrank_one
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] (H : LieSubalgebra ℂ g)
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [LieModule.IsTrivial g V] (hfin : Module.finrank ℂ V = 1) :
    def3_1_linearization g H BH V = MvPolynomial.X none := by
  have _ : LieModule.IsTrivial H V := ⟨fun x v ↦ LieModule.IsTrivial.trivial (x : g) v⟩
  rw [def3_1_linearization_def, def2_1_charPoly_def]
  exact LieModule.charPoly_of_isTrivial_of_finrank_eq_one BH hfin

/-- The set $\mathbf{CP}_{\mathfrak{g}}$ of multivariable characteristic polynomials of all
finite-dimensional complex representations of `g` with respect to a basis `B`. -/
def def3_1_charPolySet (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) : Set (MvPolynomial (Option ι) ℂ) :=
  {p | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
    (_ : LieModule ℂ g V) (_ : FiniteDimensional ℂ V), def2_1_charPoly g V B = p}

/-- Definitional characterization of `def3_1_charPolySet`. -/
theorem def3_1_charPolySet_def (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    def3_1_charPolySet g B =
      {p | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
        (_ : LieModule ℂ g V) (_ : FiniteDimensional ℂ V), def2_1_charPoly g V B = p} := by
  unfold def3_1_charPolySet
  rfl

@[grind =]
theorem mem_def3_1_charPolySet_iff {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) {p : MvPolynomial (Option ι) ℂ} :
    p ∈ def3_1_charPolySet g B ↔
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
        (_ : LieModule ℂ g V) (_ : FiniteDimensional ℂ V), def2_1_charPoly g V B = p :=
  Iff.rfl

/-- Every finite-dimensional `g`-module `V : Type*` (in any universe) has characteristic
polynomial belonging to `def3_1_charPolySet g B`. -/
@[simp]
theorem def2_1_charPoly_mem_charPolySet (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] :
    def2_1_charPoly g V B ∈ def3_1_charPolySet g B := by
  let V₀ : Type := Fin (Module.finrank ℂ V) → ℂ
  let e : V₀ ≃ₗ[ℂ] V := (Module.finBasis ℂ V).equivFun.symm
  let _ : LieRingModule g V₀ := transportLieRingModule (g := g) e
  let _ : LieModule ℂ g V₀ := transportLieModule (g := g) e
  exact ⟨V₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    LieModule.charPoly_congr B (transportLieModuleEquiv (g := g) e)⟩

/-- Universe-lifting invariance of `def3_1_charPolySet`: quantifying over representations in any
universe `Type w` yields the exact same set of characteristic polynomials. -/
theorem mem_def3_1_charPolySet_iff_univ.{w} {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) {p : MvPolynomial (Option ι) ℂ} :
    p ∈ def3_1_charPolySet g B ↔
      ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
        (_ : LieModule ℂ g V) (_ : FiniteDimensional ℂ V), def2_1_charPoly g V B = p := by
  refine ⟨fun ⟨V₀, _, _, _, _, _, hV₀⟩ ↦ ?_, fun ⟨V, _, _, _, _, _, hV⟩ ↦
    hV ▸ def2_1_charPoly_mem_charPolySet g B V⟩
  let e : ULift.{w} V₀ ≃ₗ[ℂ] V₀ := ULift.moduleEquiv
  let _ : FiniteDimensional ℂ (ULift.{w} V₀) := e.symm.finiteDimensional
  let _ : LieRingModule g (ULift.{w} V₀) := transportLieRingModule (g := g) e
  let _ : LieModule ℂ g (ULift.{w} V₀) := transportLieModule (g := g) e
  exact ⟨ULift.{w} V₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (LieModule.charPoly_congr B (transportLieModuleEquiv (g := g) e)).trans hV₀⟩

/-- The variable $z_0$ (`MvPolynomial.X none`) belongs to `def3_1_charPolySet g B`, realized by
the `1`-dimensional trivial `g`-module `ℂ` (`LieModule.IsTrivial g ℂ`). -/
@[simp]
theorem X_none_mem_def3_1_charPolySet {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    MvPolynomial.X none ∈ def3_1_charPolySet g B := by
  let _ : LieRingModule g ℂ := LieRingModule.compLieHom ℂ (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
  let _ : LieModule ℂ g ℂ := LieModule.compLieHom ℂ (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
  have _ : LieModule.IsTrivial g ℂ := ⟨fun _ _ ↦ rfl⟩
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    def2_1_charPoly_of_isTrivial_finrank_one B ℂ (Module.finrank_self ℂ)⟩

/-- The set $\widetilde{\mathbf{CP}_{\mathfrak{g}}}$ of linearized characteristic polynomials of
all finite-dimensional complex representations of `g` on `H` with respect to `BH`. -/
def def3_1_linearizedCharPolySet (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H) :
    Set (MvPolynomial (Option ιH) ℂ) :=
  {q | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
    (_ : LieModule ℂ g V) (_ : FiniteDimensional ℂ V), def3_1_linearization g H BH V = q}

/-- Definitional characterization of `def3_1_linearizedCharPolySet`. -/
theorem def3_1_linearizedCharPolySet_def (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H) :
    def3_1_linearizedCharPolySet g H BH =
      {q | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
        (_ : LieModule ℂ g V) (_ : FiniteDimensional ℂ V), def3_1_linearization g H BH V = q} := by
  unfold def3_1_linearizedCharPolySet
  rfl

@[grind =]
theorem mem_def3_1_linearizedCharPolySet_iff {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    {q : MvPolynomial (Option ιH) ℂ} :
    q ∈ def3_1_linearizedCharPolySet g H BH ↔
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
        (_ : LieModule ℂ g V) (_ : FiniteDimensional ℂ V), def3_1_linearization g H BH V = q :=
  Iff.rfl

/-- Every finite-dimensional `g`-module `V : Type*` (in any universe) has Cartan linearization
belonging to `def3_1_linearizedCharPolySet g H BH`. -/
@[simp]
theorem def3_1_linearization_mem_linearizedCharPolySet (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] :
    def3_1_linearization g H BH V ∈ def3_1_linearizedCharPolySet g H BH := by
  let V₀ : Type := Fin (Module.finrank ℂ V) → ℂ
  let e : V₀ ≃ₗ[ℂ] V := (Module.finBasis ℂ V).equivFun.symm
  let _ : LieRingModule g V₀ := transportLieRingModule (g := g) e
  let _ : LieModule ℂ g V₀ := transportLieModule (g := g) e
  exact ⟨V₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    def3_1_linearization_congr H BH (transportLieModuleEquiv (g := g) e)⟩

/-- Universe-lifting invariance of `def3_1_linearizedCharPolySet`: quantifying over
representations in any universe `Type w` yields the exact same linearized polynomial set. -/
theorem mem_def3_1_linearizedCharPolySet_iff_univ.{w} {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    {q : MvPolynomial (Option ιH) ℂ} :
    q ∈ def3_1_linearizedCharPolySet g H BH ↔
      ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
        (_ : LieModule ℂ g V) (_ : FiniteDimensional ℂ V), def3_1_linearization g H BH V = q := by
  refine ⟨fun ⟨V₀, _, _, _, _, _, hV₀⟩ ↦ ?_, fun ⟨V, _, _, _, _, _, hV⟩ ↦
    hV ▸ def3_1_linearization_mem_linearizedCharPolySet g H BH V⟩
  let e : ULift.{w} V₀ ≃ₗ[ℂ] V₀ := ULift.moduleEquiv
  let _ : FiniteDimensional ℂ (ULift.{w} V₀) := e.symm.finiteDimensional
  let _ : LieRingModule g (ULift.{w} V₀) := transportLieRingModule (g := g) e
  let _ : LieModule ℂ g (ULift.{w} V₀) := transportLieModule (g := g) e
  exact ⟨ULift.{w} V₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (def3_1_linearization_congr H BH (transportLieModuleEquiv (g := g) e)).trans hV₀⟩

/-- The variable $z_0$ (`MvPolynomial.X none`) belongs to `def3_1_linearizedCharPolySet g H BH`,
realized by the `1`-dimensional trivial `g`-module `ℂ` (`LieModule.IsTrivial g ℂ`). -/
@[simp]
theorem X_none_mem_def3_1_linearizedCharPolySet {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H) :
    MvPolynomial.X none ∈ def3_1_linearizedCharPolySet g H BH := by
  let _ : LieRingModule g ℂ := LieRingModule.compLieHom ℂ (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
  let _ : LieModule ℂ g ℂ := LieModule.compLieHom ℂ (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
  have _ : LieModule.IsTrivial g ℂ := ⟨fun _ _ ↦ rfl⟩
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    def3_1_linearization_of_isTrivial_finrank_one H BH ℂ (Module.finrank_self ℂ)⟩

/-- The specialization map $\rho : \mathbf{CP}_{\mathfrak{g}} \to
\widetilde{\mathbf{CP}_{\mathfrak{g}}}$ setting the complementary variables of an extended basis
`B : Module.Basis (ιH ⊕ ιC) ℂ g` (`∀ i, B (.inl i) = BH i`) to zero. -/
noncomputable def def3_1_restrictionMap (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g)) :
    def3_1_charPolySet g B → def3_1_linearizedCharPolySet g H BH := fun f ↦
  ⟨MvPolynomial.aeval
      (fun x ↦ Option.elim x (MvPolynomial.X none)
        (Sum.elim (fun i ↦ MvPolynomial.X (some i)) (fun _ ↦ 0))) f.1, by
    obtain ⟨V, _, _, _, _, _, hV⟩ := f.2
    refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [← def3_1_linearization_eq_restrict g H BH B hB V, hV]⟩

/-- Definitional characterization of `def3_1_restrictionMap`. -/
theorem def3_1_restrictionMap_def (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g)) (f : def3_1_charPolySet g B) :
    (def3_1_restrictionMap g H BH B hB f : MvPolynomial (Option ιH) ℂ) =
      MvPolynomial.aeval
        (fun x ↦ Option.elim x (MvPolynomial.X none)
          (Sum.elim (fun i ↦ MvPolynomial.X (some i)) (fun _ ↦ 0))) f.1 := by
  unfold def3_1_restrictionMap
  rfl

@[simp, grind =]
theorem coe_def3_1_restrictionMap_apply {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {H : LieSubalgebra ℂ g} {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    {BH : Module.Basis ιH ℂ H} {B : Module.Basis (ιH ⊕ ιC) ℂ g}
    (hB : ∀ i, B (.inl i) = (BH i : g)) (f : def3_1_charPolySet g B) :
    (def3_1_restrictionMap g H BH B hB f : MvPolynomial (Option ιH) ℂ) =
      MvPolynomial.aeval
        (fun x ↦ Option.elim x (MvPolynomial.X none)
          (Sum.elim (fun i ↦ MvPolynomial.X (some i)) (fun _ ↦ 0))) f.1 := by
  unfold def3_1_restrictionMap
  rfl

/-- The restriction map sends the characteristic polynomial of any finite-dimensional `g`-module
`V` to its Cartan linearization $\tilde{f}_\phi$. -/
@[simp]
theorem def3_1_restrictionMap_apply_charPoly (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g))
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] (hf : def2_1_charPoly g V B ∈ def3_1_charPolySet g B) :
    def3_1_restrictionMap g H BH B hB ⟨def2_1_charPoly g V B, hf⟩ =
      ⟨def3_1_linearization g H BH V,
        def3_1_linearization_mem_linearizedCharPolySet g H BH V⟩ :=
  Subtype.ext (def3_1_linearization_eq_restrict g H BH B hB V)

/-- Every basis `BH` of a Lie subalgebra `H` of a finite-dimensional complex Lie algebra `g`
extends to a basis `B : Module.Basis (ιH ⊕ ιC) ℂ g` with `B (.inl i) = (BH i : g)`. -/
theorem exists_extendedBasis_of_cartan (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] (H : LieSubalgebra ℂ g) {ιH : Type*}
    (BH : Module.Basis ιH ℂ H) :
    ∃ (ιC : Type) (_ : Fintype ιC) (B : Module.Basis (ιH ⊕ ιC) ℂ g),
      ∀ i, B (.inl i) = (BH i : g) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl H.toSubmodule
  refine ⟨Fin (Module.finrank ℂ C), inferInstance,
    (BH.prod (Module.finBasis ℂ C)).map (Submodule.prodEquivOfIsCompl H.toSubmodule C hC),
    fun i ↦ ?_⟩
  simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl]
  exact add_zero _

private theorem cartanWeylBasis_inl_eq_coweight {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0) (i : b.support) :
    cartanWeylBasis b E hE (.inl i) = (b.toCoweightBasis i : g) := by
  rw [cartanWeylBasis_inl, RootPairing.Base.toCoweightBasis_apply,
    IsKilling.rootSystem_coroot_apply]

/-- Specializing the complementary root variables `some (.inr α) ↦ 0` in
`def2_1_canonicalCharPoly g V b E hE` yields `def3_1_linearization g H b.toCoweightBasis V`. -/
theorem def3_1_linearization_eq_restrict_canonical (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] :
    MvPolynomial.aeval
        (fun x ↦ Option.elim x (MvPolynomial.X none)
          (Sum.elim (fun i ↦ MvPolynomial.X (some i)) (fun _ ↦ 0)))
        (def2_1_canonicalCharPoly g V b E hE) =
      def3_1_linearization g H b.toCoweightBasis V := by
  rw [def2_1_canonicalCharPoly_def]
  exact def3_1_linearization_eq_restrict g H b.toCoweightBasis (cartanWeylBasis b E hE)
    (cartanWeylBasis_inl_eq_coweight b E hE) V

end Def3_1

/-! ### 2. Bijectivity of restriction and representation rigidity from `charPoly` -/

section Section3Main

variable (g : Type*) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsKilling ℂ g]

/-- Weight-space linear-factor decomposition of the Cartan linearization:
$\tilde{f}_\phi(z) = \prod_{\lambda} (z_0 + \sum_i \lambda(h_i) z_i)^{\dim V_\lambda}$. -/
theorem def3_1_linearization_eq_prod_weights (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] :
    def3_1_linearization g H BH V =
      ∏ w : LieModule.Weight ℂ H V,
        (MvPolynomial.X none +
          ∑ i : ιH, MvPolynomial.C (w (BH i)) * MvPolynomial.X (some i)) ^
          Module.finrank ℂ (LieModule.weightSpace V (w : H → ℂ)) := by
  rw [def3_1_linearization_def, def2_1_charPoly_def,
    LieModule.charPoly_cartan_eq_prod_monicLinearPoly (L := g) V BH]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [MvPolynomial.monicLinearPoly_def]
    rfl

/-- `def3_1_linearization` coincides with `MvPolynomial.weightPoly` of the Cartan weight
multiplicity measure `LieModule.cartanWeightMult ℂ H V BH`. -/
theorem def3_1_linearization_eq_weightPoly (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] :
    def3_1_linearization g H BH V =
      MvPolynomial.weightPoly (LieModule.cartanWeightMult ℂ H V BH) :=
  LieModule.charPoly_cartan_eq_weightPoly (L := g) V BH

/-- Every polynomial in `def3_1_linearizedCharPolySet g H BH` belongs to
`MvPolynomial.weightPolySet ιH ℂ`. -/
theorem def3_1_linearizedCharPolySet_subset_weightPolySet
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H) :
    def3_1_linearizedCharPolySet g H BH ⊆ MvPolynomial.weightPolySet ιH ℂ := by
  rintro q ⟨V, _, _, _, _, _, rfl⟩
  exact LieModule.charPoly_cartan_mem_weightPolySet (L := g) V BH

/-- The specialization map $\rho : \mathbf{CP}_{\mathfrak{g}} \to
\widetilde{\mathbf{CP}_{\mathfrak{g}}}$ from characteristic polynomials to Cartan linearizations
is bijective. -/
theorem prop3_2_restrictionMap_bijective (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g)) :
    Function.Bijective (def3_1_restrictionMap g H BH B hB) := by
  refine ⟨fun f₁ f₂ h ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨V₁, _, _, _, _, _, hV₁⟩ := f₁.2
    obtain ⟨V₂, _, _, _, _, _, hV₂⟩ := f₂.2
    have hf₁ : f₁ = ⟨def2_1_charPoly g V₁ B, def2_1_charPoly_mem_charPolySet g B V₁⟩ :=
      Subtype.ext hV₁.symm
    have hf₂ : f₂ = ⟨def2_1_charPoly g V₂ B, def2_1_charPoly_mem_charPolySet g B V₂⟩ :=
      Subtype.ext hV₂.symm
    rw [hf₁, hf₂, def3_1_restrictionMap_apply_charPoly,
      def3_1_restrictionMap_apply_charPoly] at h
    have hH : LieModule.charPoly ℂ H V₁ BH = LieModule.charPoly ℂ H V₂ BH := Subtype.ext_iff.mp h
    have hB_eq : LieModule.charPoly ℂ g V₁ B = LieModule.charPoly ℂ g V₂ B :=
      ((LieModule.nonempty_lieModuleEquiv_tfae V₁ V₂ BH B).out 3 4).mp hH
    exact Subtype.ext (hV₁.symm.trans (hB_eq.trans hV₂))
  · obtain ⟨V, _, _, _, _, _, hV⟩ := q.2
    exact ⟨⟨def2_1_charPoly g V B, def2_1_charPoly_mem_charPolySet g B V⟩,
      (def3_1_restrictionMap_apply_charPoly g H BH B hB V _).trans (Subtype.ext hV)⟩

/-- Two finite-dimensional complex `g`-modules have equal Cartan linearizations if and only if
they are isomorphic as `g`-modules. -/
theorem thm3_3_nonempty_lieModuleEquiv_iff_linearization_eq
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W] :
    Nonempty (V ≃ₗ⁅ℂ,g⁆ W) ↔
      def3_1_linearization g H BH V = def3_1_linearization g H BH W :=
  (LieModule.nonempty_lieModuleEquiv_tfae V W BH (Module.finBasis ℂ g)).out 1 3

/-- Equality of Cartan linearizations uniquely determines the isomorphism class of a
finite-dimensional complex `g`-module. -/
theorem thm3_3_unique_module_of_linearization_eq
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W]
    (h : def3_1_linearization g H BH V = def3_1_linearization g H BH W) :
    Nonempty (V ≃ₗ⁅ℂ,g⁆ W) :=
  (thm3_3_nonempty_lieModuleEquiv_iff_linearization_eq g H BH V W).mpr h

/-- Two finite-dimensional complex `g`-modules are isomorphic if and only if they have the same
multivariable characteristic polynomial with respect to any finite basis `B` of `g`. -/
theorem thm3_3_nonempty_lieModuleEquiv_iff_charPoly_eq
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W] :
    Nonempty (V ≃ₗ⁅ℂ,g⁆ W) ↔ def2_1_charPoly g V B = def2_1_charPoly g W B := by
  obtain ⟨x, hCartan⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℂ) (L := g)
  let H : LieSubalgebra ℂ g := LieSubalgebra.engel ℂ x
  exact (LieModule.nonempty_lieModuleEquiv_tfae V W (Module.finBasis ℂ H) B).out 1 4

/-- A finite-dimensional complex `g`-module is uniquely determined up to `g`-module isomorphism
by its multivariable characteristic polynomial with respect to any finite basis `B` of `g`. -/
theorem thm3_3_unique_module_of_charPoly_eq
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W] (h : def2_1_charPoly g V B = def2_1_charPoly g W B) :
    Nonempty (V ≃ₗ⁅ℂ,g⁆ W) :=
  (thm3_3_nonempty_lieModuleEquiv_iff_charPoly_eq g B V W).mpr h

/-- Canonical Cartan–Weyl specialization of `prop3_2_restrictionMap_bijective`: the restriction
map from `def3_1_charPolySet g (cartanWeylBasis b E hE)` to
`def3_1_linearizedCharPolySet g H b.toCoweightBasis` is bijective. -/
theorem prop3_2_canonical_restrictionMap_bijective [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0) :
    Function.Bijective
      (def3_1_restrictionMap g H b.toCoweightBasis (cartanWeylBasis b E hE)
        (fun i ↦ by
          rw [cartanWeylBasis_inl, RootPairing.Base.toCoweightBasis_apply,
            IsKilling.rootSystem_coroot_apply])) :=
  prop3_2_restrictionMap_bijective g H b.toCoweightBasis (cartanWeylBasis b E hE)
    (cartanWeylBasis_inl_eq_coweight b E hE)

/-- Weyl complete-reducibility factorization for characteristic polynomials and Cartan
linearizations (`DECOM` and `linfac`): every finite-dimensional complex `g`-module `V` decomposes
as a finite direct sum of finite-dimensional irreducible `g`-modules `M k`, with
$f_\phi = \prod_k f_{\phi_k}$ and $\tilde{f}_\phi = \prod_k \tilde{f}_{\phi_k}$. -/
theorem prop3_2_complete_decomposition {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {ι ιH : Type*} [Fintype ι] [Fintype ιH]
    (B : Module.Basis ι ℂ g) (BH : Module.Basis ιH ℂ H)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] :
    ∃ (κ : Type) (_ : Fintype κ) (M : κ → Type) (_ : ∀ k, AddCommGroup (M k))
      (_ : ∀ k, Module ℂ (M k)) (_ : ∀ k, LieRingModule g (M k))
      (_ : ∀ k, LieModule ℂ g (M k)) (_ : ∀ k, FiniteDimensional ℂ (M k)),
      (∀ k, LieModule.IsIrreducible ℂ g (M k)) ∧
        Nonempty (V ≃ₗ⁅ℂ,g⁆ ⨁ k : κ, M k) ∧
        def2_1_charPoly g V B = ∏ k : κ, def2_1_charPoly g (M k) B ∧
        def3_1_linearization g H BH V = ∏ k : κ, def3_1_linearization g H BH (M k) := by
  classical
  obtain ⟨b⟩ := RootPairing.nonempty_base (P := IsKilling.rootSystem H)
  obtain ⟨e⟩ :=
    LieModule.nonempty_lieModuleEquiv_directSum_irreducibleQuotient_of_isTriangularizable b (M := V)
  let σ := Σ lam : {l : Module.Dual ℂ H // TauCeti.IsDominantIntegral b l},
    Fin (LieModule.isotypicMultiplicity ℂ g V (TauCeti.irreducibleQuotient b lam.1))
  let Q (q : σ) := TauCeti.irreducibleQuotient b q.1.1
  have hQne (q : σ) : ∃ v : Q q, v ≠ 0 := by
    have _ := TauCeti.isIrreducible_irreducibleQuotient b q.1.1
    have _ : Nontrivial (Q q) := LieModule.nontrivial_of_isIrreducible (R := ℂ) (L := g) (M := Q q)
    exact exists_ne 0
  choose v hv using hQne
  have hlin : LinearIndependent ℂ (fun q : σ ↦ e.symm (DirectSum.of Q q (v q))) := by
    refine (linearIndependent_iff'.2 fun s c hc q hq ↦ ?_)
    have hc' : (∑ i ∈ s, c i • DirectSum.of Q i (v i)) q = 0 := by
      have hmap := congrArg (fun x ↦ (e x) q) hc
      simp only [map_sum, map_smul, LieModuleEquiv.apply_symm_apply, map_zero,
        DirectSum.zero_apply] at hmap
      exact hmap
    simp only [DirectSum.sum_apply, DirectSum.smul_apply] at hc'
    rw [Finset.sum_eq_single q] at hc'
    · rw [DirectSum.of_eq_same] at hc'
      exact (smul_eq_zero.mp hc').resolve_right (hv q)
    · intro i _ hi
      rw [DirectSum.of_eq_of_ne i q (v i) hi.symm, smul_zero]
    · intro hqn
      exact absurd hq hqn
  have _ : Finite σ := hlin.finite
  let _ : Fintype σ := Fintype.ofFinite σ
  let κ := Fin (Fintype.card σ)
  let eκ : κ ≃ σ := (Fintype.equivFin σ).symm
  have _ (q : σ) : FiniteDimensional ℂ (Q q) :=
    TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral q.1.2
  let M : κ → Type := fun k ↦ Fin (Module.finrank ℂ (Q (eκ k))) → ℂ
  let e₀ (k : κ) : M k ≃ₗ[ℂ] Q (eκ k) := (Module.finBasis ℂ (Q (eκ k))).equivFun.symm
  let _ (k : κ) : LieRingModule g (M k) := transportLieRingModule (g := g) (e₀ k)
  let _ (k : κ) : LieModule ℂ g (M k) := transportLieModule (g := g) (e₀ k)
  let eLoc (k : κ) : M k ≃ₗ⁅ℂ,g⁆ Q (eκ k) := transportLieModuleEquiv (g := g) (e₀ k)
  have hMirr : ∀ k : κ, LieModule.IsIrreducible ℂ g (M k) := fun k ↦
    have _ := TauCeti.isIrreducible_irreducibleQuotient b (eκ k).1.1
    isIrreducible_of_lieModuleEquiv (eLoc k)
  let eDir : V ≃ₗ⁅ℂ,g⁆ ⨁ k : κ, M k :=
    e.trans ((DirectSum.lieModuleEquivCongrLeft ℂ g (P := Q) eκ.symm).trans
      (DirectSum.lieModuleEquivCongrRight eLoc).symm)
  refine ⟨κ, inferInstance, M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hMirr, ⟨eDir⟩, ?_, ?_⟩
  · rw [def2_1_charPoly_def, LieModule.charPoly_congr B eDir, LieModule.charPoly_directSum M B]
    rfl
  · rw [def3_1_linearization_congr H BH eDir, def3_1_linearization_def, def2_1_charPoly_def,
      LieModule.charPoly_directSum M BH]
    rfl

end Section3Main

/-! ### 3. Resolution product and commutative monoid structures on `CP_g` and `~CP_g` -/

section Section4Main

variable (g : Type*) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsKilling ℂ g]

/-- The resolution product $\tilde{f}_\phi * \tilde{f}_\varphi$ on the linearized characteristic
polynomial set $\widetilde{\mathbf{CP}_{\mathfrak{g}}}$. -/
noncomputable def def4_1_resolutionMul (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H) :
    def3_1_linearizedCharPolySet g H BH → def3_1_linearizedCharPolySet g H BH →
      def3_1_linearizedCharPolySet g H BH := fun p q ↦
  ⟨MvPolynomial.resolutionMul p.1 q.1, by
    obtain ⟨V, _, _, _, _, _, hV⟩ := p.2
    obtain ⟨W, _, _, _, _, _, hW⟩ := q.2
    rw [← hV, ← hW,
      show MvPolynomial.resolutionMul (def3_1_linearization g H BH V)
          (def3_1_linearization g H BH W) = def3_1_linearization g H BH (V ⊗[ℂ] W) from
        (LieModule.charPoly_cartan_tensorProduct (L := g) V W BH).symm]
    exact def3_1_linearization_mem_linearizedCharPolySet g H BH (V ⊗[ℂ] W)⟩

/-- Definitional characterization of `def4_1_resolutionMul`. -/
theorem def4_1_resolutionMul_def (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (p q : def3_1_linearizedCharPolySet g H BH) :
    (def4_1_resolutionMul g H BH p q : MvPolynomial (Option ιH) ℂ) =
      MvPolynomial.resolutionMul p.1 q.1 := by
  unfold def4_1_resolutionMul
  rfl

@[simp, grind =]
theorem coe_def4_1_resolutionMul_apply {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] {BH : Module.Basis ιH ℂ H}
    (p q : def3_1_linearizedCharPolySet g H BH) :
    (def4_1_resolutionMul g H BH p q : MvPolynomial (Option ιH) ℂ) =
      MvPolynomial.resolutionMul p.1 q.1 := by
  unfold def4_1_resolutionMul
  rfl

/-- Explicit pairwise weight-sum expansion of the resolution product:
$\tilde{f}_\phi * \tilde{f}_\varphi = \prod_{\lambda, \mu} (z_0 + \sum_i (\lambda(h_i) +
\mu(h_i)) z_i)^{d_\lambda d_\mu}$. -/
theorem def4_1_resolutionMul_eq_prod_weights (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W]
    (hp : def3_1_linearization g H BH V ∈ def3_1_linearizedCharPolySet g H BH)
    (hq : def3_1_linearization g H BH W ∈ def3_1_linearizedCharPolySet g H BH) :
    (def4_1_resolutionMul g H BH ⟨def3_1_linearization g H BH V, hp⟩
        ⟨def3_1_linearization g H BH W, hq⟩ : MvPolynomial (Option ιH) ℂ) =
      ∏ wV : LieModule.Weight ℂ H V, ∏ wW : LieModule.Weight ℂ H W,
        (MvPolynomial.X none +
          ∑ i : ιH, MvPolynomial.C (wV (BH i) + wW (BH i)) * MvPolynomial.X (some i)) ^
          (Module.finrank ℂ (LieModule.weightSpace V (wV : H → ℂ)) *
            Module.finrank ℂ (LieModule.weightSpace W (wW : H → ℂ))) := by
  classical
  rw [coe_def4_1_resolutionMul_apply]
  change MvPolynomial.resolutionMul (def3_1_linearization g H BH V)
      (def3_1_linearization g H BH W) = _
  rw [def3_1_linearization_eq_weightPoly, def3_1_linearization_eq_weightPoly,
    MvPolynomial.resolutionMul_weightPoly, LieModule.cartanWeightMult_def,
    LieModule.cartanWeightMult_def, Finset.sum_mul_sum, MvPolynomial.weightPoly_sum]
  refine Finset.prod_congr rfl fun wV _ ↦ ?_
  rw [MvPolynomial.weightPoly_sum]
  refine Finset.prod_congr rfl fun wW _ ↦ ?_
  rw [AddMonoidAlgebra.single_mul_single, MvPolynomial.weightPoly_single,
    MvPolynomial.monicLinearPoly_def]
  rfl

/-- Polynomial-level tensor-product identity for the resolution product:
$\tilde{f}_\phi * \tilde{f}_\varphi = \tilde{f}_{\phi \otimes \varphi}$. -/
theorem prop4_2_resolutionMul_linearization_eq (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W] :
    MvPolynomial.resolutionMul (def3_1_linearization g H BH V)
        (def3_1_linearization g H BH W) =
      def3_1_linearization g H BH (V ⊗[ℂ] W) :=
  (LieModule.charPoly_cartan_tensorProduct (L := g) V W BH).symm

/-- On $\widetilde{\mathbf{CP}_{\mathfrak{g}}}$, the resolution product of the linearizations of
two finite-dimensional `g`-modules `V` and `W` equals the linearization of `V ⊗[ℂ] W`. -/
@[simp]
theorem prop4_2_resolutionMul_eq_tensorProduct (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W]
    (hp : def3_1_linearization g H BH V ∈ def3_1_linearizedCharPolySet g H BH)
    (hq : def3_1_linearization g H BH W ∈ def3_1_linearizedCharPolySet g H BH) :
    def4_1_resolutionMul g H BH ⟨def3_1_linearization g H BH V, hp⟩
        ⟨def3_1_linearization g H BH W, hq⟩ =
      ⟨def3_1_linearization g H BH (V ⊗[ℂ] W),
        def3_1_linearization_mem_linearizedCharPolySet g H BH (V ⊗[ℂ] W)⟩ :=
  Subtype.ext (prop4_2_resolutionMul_linearization_eq g H BH V W)

/-- Commutative monoid structure on $\widetilde{\mathbf{CP}_{\mathfrak{g}}}$ under the resolution
product `def4_1_resolutionMul` with identity element $z_0$ (`MvPolynomial.X none`). -/
noncomputable instance thm4_3_linearizedCharPolySet_commMonoid
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] (BH : Module.Basis ιH ℂ H) :
    CommMonoid (def3_1_linearizedCharPolySet g H BH) where
  one := ⟨MvPolynomial.X none, X_none_mem_def3_1_linearizedCharPolySet H BH⟩
  mul := def4_1_resolutionMul g H BH
  mul_assoc a b c := by
    apply Subtype.ext
    change (def4_1_resolutionMul g H BH (def4_1_resolutionMul g H BH a b) c :
        MvPolynomial (Option ιH) ℂ) =
      (def4_1_resolutionMul g H BH a (def4_1_resolutionMul g H BH b c) :
        MvPolynomial (Option ιH) ℂ)
    simp only [coe_def4_1_resolutionMul_apply, MvPolynomial.resolutionMul_assoc]
  one_mul a := by
    apply Subtype.ext
    change (def4_1_resolutionMul g H BH ⟨MvPolynomial.X none, _⟩ a :
        MvPolynomial (Option ιH) ℂ) = a.1
    rw [coe_def4_1_resolutionMul_apply]
    exact MvPolynomial.X_none_resolutionMul
      (def3_1_linearizedCharPolySet_subset_weightPolySet g H BH a.2)
  mul_one a := by
    apply Subtype.ext
    change (def4_1_resolutionMul g H BH a ⟨MvPolynomial.X none, _⟩ :
        MvPolynomial (Option ιH) ℂ) = a.1
    rw [coe_def4_1_resolutionMul_apply]
    exact MvPolynomial.resolutionMul_X_none
      (def3_1_linearizedCharPolySet_subset_weightPolySet g H BH a.2)
  mul_comm a b := by
    apply Subtype.ext
    change (def4_1_resolutionMul g H BH a b : MvPolynomial (Option ιH) ℂ) =
      (def4_1_resolutionMul g H BH b a : MvPolynomial (Option ιH) ℂ)
    rw [coe_def4_1_resolutionMul_apply, coe_def4_1_resolutionMul_apply,
      MvPolynomial.resolutionMul_comm]

@[simp]
theorem coe_one_linearizedCharPolySet {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] {BH : Module.Basis ιH ℂ H} :
    ((1 : def3_1_linearizedCharPolySet g H BH) : MvPolynomial (Option ιH) ℂ) =
      MvPolynomial.X none := by
  rfl

@[simp]
theorem coe_mul_linearizedCharPolySet {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {ιH : Type*} [Fintype ιH] {BH : Module.Basis ιH ℂ H}
    (p q : def3_1_linearizedCharPolySet g H BH) :
    ((p * q : def3_1_linearizedCharPolySet g H BH) : MvPolynomial (Option ιH) ℂ) =
      MvPolynomial.resolutionMul p.1 q.1 := by
  change (def4_1_resolutionMul g H BH p q : MvPolynomial (Option ιH) ℂ) = _
  exact coe_def4_1_resolutionMul_apply g p q

private noncomputable def defaultCartan : LieSubalgebra ℂ g :=
  LieSubalgebra.engel ℂ (LieAlgebra.exists_isCartanSubalgebra_engel (K := ℂ) (L := g)).choose

private instance : (defaultCartan g).IsCartanSubalgebra :=
  (LieAlgebra.exists_isCartanSubalgebra_engel (K := ℂ) (L := g)).choose_spec

/-- Multiplication on `def3_1_charPolySet g B` induced by tensor products of witness
representations. -/
noncomputable def charPolySetMul {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g)
    (f f' : def3_1_charPolySet g B) : def3_1_charPolySet g B :=
  let V := Classical.choose f.2
  let h1 := Classical.choose_spec f.2
  let _ : AddCommGroup V := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let _ : Module ℂ V := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let _ : LieRingModule g V := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let _ : LieModule ℂ g V := Classical.choose h4
  let h5 := Classical.choose_spec h4
  let _ : FiniteDimensional ℂ V := Classical.choose h5
  let V' := Classical.choose f'.2
  let h1' := Classical.choose_spec f'.2
  let _ : AddCommGroup V' := Classical.choose h1'
  let h2' := Classical.choose_spec h1'
  let _ : Module ℂ V' := Classical.choose h2'
  let h3' := Classical.choose_spec h2'
  let _ : LieRingModule g V' := Classical.choose h3'
  let h4' := Classical.choose_spec h3'
  let _ : LieModule ℂ g V' := Classical.choose h4'
  let h5' := Classical.choose_spec h4'
  let _ : FiniteDimensional ℂ V' := Classical.choose h5'
  ⟨def2_1_charPoly g (V ⊗[ℂ] V') B, def2_1_charPoly_mem_charPolySet g B (V ⊗[ℂ] V')⟩

private theorem charPolySetMul_apply_charPoly {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W]
    (hf : def2_1_charPoly g V B ∈ def3_1_charPolySet g B)
    (hf' : def2_1_charPoly g W B ∈ def3_1_charPolySet g B) :
    charPolySetMul g B ⟨def2_1_charPoly g V B, hf⟩ ⟨def2_1_charPoly g W B, hf'⟩ =
      ⟨def2_1_charPoly g (V ⊗[ℂ] W) B, def2_1_charPoly_mem_charPolySet g B (V ⊗[ℂ] W)⟩ := by
  let V₀ := Classical.choose hf
  let h1 := Classical.choose_spec hf
  let _ : AddCommGroup V₀ := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let _ : Module ℂ V₀ := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let _ : LieRingModule g V₀ := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let _ : LieModule ℂ g V₀ := Classical.choose h4
  let h5 := Classical.choose_spec h4
  let _ : FiniteDimensional ℂ V₀ := Classical.choose h5
  let W₀ := Classical.choose hf'
  let h1' := Classical.choose_spec hf'
  let _ : AddCommGroup W₀ := Classical.choose h1'
  let h2' := Classical.choose_spec h1'
  let _ : Module ℂ W₀ := Classical.choose h2'
  let h3' := Classical.choose_spec h2'
  let _ : LieRingModule g W₀ := Classical.choose h3'
  let h4' := Classical.choose_spec h3'
  let _ : LieModule ℂ g W₀ := Classical.choose h4'
  let h5' := Classical.choose_spec h4'
  let _ : FiniteDimensional ℂ W₀ := Classical.choose h5'
  let H := defaultCartan g
  let BH := Module.finBasis ℂ H
  have hHV : LieModule.charPoly ℂ H V₀ BH = LieModule.charPoly ℂ H V BH :=
    ((LieModule.nonempty_lieModuleEquiv_tfae V₀ V BH B).out 4 3).mp (Classical.choose_spec h5)
  have hHW : LieModule.charPoly ℂ H W₀ BH = LieModule.charPoly ℂ H W BH :=
    ((LieModule.nonempty_lieModuleEquiv_tfae W₀ W BH B).out 4 3).mp (Classical.choose_spec h5')
  have hHten : LieModule.charPoly ℂ H (V₀ ⊗[ℂ] W₀) BH =
      LieModule.charPoly ℂ H (V ⊗[ℂ] W) BH := by
    rw [LieModule.charPoly_cartan_tensorProduct (L := g) V₀ W₀ BH, hHV, hHW,
      ← LieModule.charPoly_cartan_tensorProduct (L := g) V W BH]
  exact Subtype.ext
    (((LieModule.nonempty_lieModuleEquiv_tfae (V₀ ⊗[ℂ] W₀) (V ⊗[ℂ] W) BH B).out 3 4).mp hHten)

/-- Commutative monoid structure on $\mathbf{CP}_{\mathfrak{g}}$ (`def3_1_charPolySet g B`) with
identity element $z_0$ (`MvPolynomial.X none`) and multiplication induced by the resolution
product (equivalently, tensor product of representations). -/
noncomputable instance instCommMonoidCharPolySet {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    CommMonoid (def3_1_charPolySet g B) where
  one := ⟨MvPolynomial.X none, X_none_mem_def3_1_charPolySet B⟩
  mul := charPolySetMul g B
  mul_assoc f₁ f₂ f₃ := by
    obtain ⟨V₁, _, _, _, _, _, hV₁⟩ := f₁.2
    obtain ⟨V₂, _, _, _, _, _, hV₂⟩ := f₂.2
    obtain ⟨V₃, _, _, _, _, _, hV₃⟩ := f₃.2
    have hf₁ : f₁ = ⟨def2_1_charPoly g V₁ B, def2_1_charPoly_mem_charPolySet g B V₁⟩ :=
      Subtype.ext hV₁.symm
    have hf₂ : f₂ = ⟨def2_1_charPoly g V₂ B, def2_1_charPoly_mem_charPolySet g B V₂⟩ :=
      Subtype.ext hV₂.symm
    have hf₃ : f₃ = ⟨def2_1_charPoly g V₃ B, def2_1_charPoly_mem_charPolySet g B V₃⟩ :=
      Subtype.ext hV₃.symm
    change charPolySetMul g B (charPolySetMul g B f₁ f₂) f₃ =
      charPolySetMul g B f₁ (charPolySetMul g B f₂ f₃)
    rw [hf₁, hf₂, hf₃, charPolySetMul_apply_charPoly, charPolySetMul_apply_charPoly,
      charPolySetMul_apply_charPoly, charPolySetMul_apply_charPoly]
    let H := defaultCartan g
    let BH := Module.finBasis ℂ H
    have hH : LieModule.charPoly ℂ H ((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) BH =
        LieModule.charPoly ℂ H (V₁ ⊗[ℂ] (V₂ ⊗[ℂ] V₃)) BH := by
      simp only [LieModule.charPoly_cartan_tensorProduct (L := g), MvPolynomial.resolutionMul_assoc]
    exact Subtype.ext (((LieModule.nonempty_lieModuleEquiv_tfae
      ((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) (V₁ ⊗[ℂ] (V₂ ⊗[ℂ] V₃)) BH B).out 3 4).mp hH)
  one_mul f := by
    obtain ⟨V, _, _, _, _, _, hV⟩ := f.2
    have hf : f = ⟨def2_1_charPoly g V B, def2_1_charPoly_mem_charPolySet g B V⟩ :=
      Subtype.ext hV.symm
    let _ : LieRing (Module.End ℂ ℂ) := LieRing.ofAssociativeRing
    let _ : LieRingModule g ℂ := LieRingModule.compLieHom ℂ (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    let _ : LieModule ℂ g ℂ := LieModule.compLieHom ℂ (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    have _ : LieModule.IsTrivial g ℂ := ⟨fun _ _ ↦ rfl⟩
    have hone : (⟨MvPolynomial.X none, X_none_mem_def3_1_charPolySet B⟩ :
        def3_1_charPolySet g B) =
        ⟨def2_1_charPoly g ℂ B, def2_1_charPoly_mem_charPolySet g B ℂ⟩ :=
      Subtype.ext (def2_1_charPoly_of_isTrivial_finrank_one B ℂ (Module.finrank_self ℂ)).symm
    change charPolySetMul g B ⟨MvPolynomial.X none, X_none_mem_def3_1_charPolySet B⟩ f = f
    rw [hone, hf, charPolySetMul_apply_charPoly]
    let H := defaultCartan g
    let BH := Module.finBasis ℂ H
    have hH : LieModule.charPoly ℂ H (ℂ ⊗[ℂ] V) BH = LieModule.charPoly ℂ H V BH := by
      rw [LieModule.charPoly_cartan_tensorProduct (L := g) ℂ V BH,
        show LieModule.charPoly ℂ H ℂ BH = MvPolynomial.X none from by
          rw [← def2_1_charPoly_def, ← def3_1_linearization_def]
          exact def3_1_linearization_of_isTrivial_finrank_one H BH ℂ (Module.finrank_self ℂ)]
      exact MvPolynomial.X_none_resolutionMul
        (LieModule.charPoly_cartan_mem_weightPolySet (L := g) V BH)
    exact Subtype.ext
      (((LieModule.nonempty_lieModuleEquiv_tfae (ℂ ⊗[ℂ] V) V BH B).out 3 4).mp hH)
  mul_comm f₁ f₂ := by
    obtain ⟨V₁, _, _, _, _, _, hV₁⟩ := f₁.2
    obtain ⟨V₂, _, _, _, _, _, hV₂⟩ := f₂.2
    have hf₁ : f₁ = ⟨def2_1_charPoly g V₁ B, def2_1_charPoly_mem_charPolySet g B V₁⟩ :=
      Subtype.ext hV₁.symm
    have hf₂ : f₂ = ⟨def2_1_charPoly g V₂ B, def2_1_charPoly_mem_charPolySet g B V₂⟩ :=
      Subtype.ext hV₂.symm
    change charPolySetMul g B f₁ f₂ = charPolySetMul g B f₂ f₁
    rw [hf₁, hf₂, charPolySetMul_apply_charPoly, charPolySetMul_apply_charPoly]
    let H := defaultCartan g
    let BH := Module.finBasis ℂ H
    have hH : LieModule.charPoly ℂ H (V₁ ⊗[ℂ] V₂) BH =
        LieModule.charPoly ℂ H (V₂ ⊗[ℂ] V₁) BH := by
      simp only [LieModule.charPoly_cartan_tensorProduct (L := g), MvPolynomial.resolutionMul_comm]
    exact Subtype.ext (((LieModule.nonempty_lieModuleEquiv_tfae
      (V₁ ⊗[ℂ] V₂) (V₂ ⊗[ℂ] V₁) BH B).out 3 4).mp hH)
  mul_one f := by
    obtain ⟨V, _, _, _, _, _, hV⟩ := f.2
    have hf : f = ⟨def2_1_charPoly g V B, def2_1_charPoly_mem_charPolySet g B V⟩ :=
      Subtype.ext hV.symm
    let _ : LieRing (Module.End ℂ ℂ) := LieRing.ofAssociativeRing
    let _ : LieRingModule g ℂ := LieRingModule.compLieHom ℂ (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    let _ : LieModule ℂ g ℂ := LieModule.compLieHom ℂ (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    have _ : LieModule.IsTrivial g ℂ := ⟨fun _ _ ↦ rfl⟩
    have hone : (⟨MvPolynomial.X none, X_none_mem_def3_1_charPolySet B⟩ :
        def3_1_charPolySet g B) =
        ⟨def2_1_charPoly g ℂ B, def2_1_charPoly_mem_charPolySet g B ℂ⟩ :=
      Subtype.ext (def2_1_charPoly_of_isTrivial_finrank_one B ℂ (Module.finrank_self ℂ)).symm
    change charPolySetMul g B f ⟨MvPolynomial.X none, X_none_mem_def3_1_charPolySet B⟩ = f
    rw [hone, hf, charPolySetMul_apply_charPoly]
    let H := defaultCartan g
    let BH := Module.finBasis ℂ H
    have hH : LieModule.charPoly ℂ H (V ⊗[ℂ] ℂ) BH = LieModule.charPoly ℂ H V BH := by
      rw [LieModule.charPoly_cartan_tensorProduct (L := g) V ℂ BH,
        show LieModule.charPoly ℂ H ℂ BH = MvPolynomial.X none from by
          rw [← def2_1_charPoly_def, ← def3_1_linearization_def]
          exact def3_1_linearization_of_isTrivial_finrank_one H BH ℂ (Module.finrank_self ℂ)]
      exact MvPolynomial.resolutionMul_X_none
        (LieModule.charPoly_cartan_mem_weightPolySet (L := g) V BH)
    exact Subtype.ext
      (((LieModule.nonempty_lieModuleEquiv_tfae (V ⊗[ℂ] ℂ) V BH B).out 3 4).mp hH)

@[simp]
theorem coe_one_charPolySet {ι : Type*} [Fintype ι] {B : Module.Basis ι ℂ g} :
    ((1 : def3_1_charPolySet g B) : MvPolynomial (Option ι) ℂ) = MvPolynomial.X none := by
  rfl

/-- On $\mathbf{CP}_{\mathfrak{g}}$, the resolution product of the characteristic polynomials of
two finite-dimensional `g`-modules `V` and `W` equals the characteristic polynomial of
`V ⊗[ℂ] W`. -/
@[simp]
theorem thm4_4_mul_charPoly_eq_tensorProduct {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W]
    (hf : def2_1_charPoly g V B ∈ def3_1_charPolySet g B)
    (hf' : def2_1_charPoly g W B ∈ def3_1_charPolySet g B) :
    (⟨def2_1_charPoly g V B, hf⟩ : def3_1_charPolySet g B) * ⟨def2_1_charPoly g W B, hf'⟩ =
      ⟨def2_1_charPoly g (V ⊗[ℂ] W) B, def2_1_charPoly_mem_charPolySet g B (V ⊗[ℂ] W)⟩ := by
  change charPolySetMul g B ⟨def2_1_charPoly g V B, hf⟩ ⟨def2_1_charPoly g W B, hf'⟩ = _
  exact charPolySetMul_apply_charPoly g B V W hf hf'

/-- The multiplication on `def3_1_charPolySet g B` coincides with $\rho^{-1}(\rho(f) * \rho(f'))$
for any Cartan subalgebra `H` with basis `BH` extended to `B`. -/
theorem thm4_4_mul_eq_symm_resolutionMul (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g)) (f f' : def3_1_charPolySet g B) :
    f * f' =
      (Equiv.ofBijective (def3_1_restrictionMap g H BH B hB)
        (prop3_2_restrictionMap_bijective g H BH B hB)).symm
        (def4_1_resolutionMul g H BH
          (def3_1_restrictionMap g H BH B hB f)
          (def3_1_restrictionMap g H BH B hB f')) := by
  let e := Equiv.ofBijective (def3_1_restrictionMap g H BH B hB)
    (prop3_2_restrictionMap_bijective g H BH B hB)
  apply e.injective
  rw [e.apply_symm_apply]
  obtain ⟨V, _, _, _, _, _, hV⟩ := f.2
  obtain ⟨W, _, _, _, _, _, hW⟩ := f'.2
  have hf : f = ⟨def2_1_charPoly g V B, def2_1_charPoly_mem_charPolySet g B V⟩ :=
    Subtype.ext hV.symm
  have hf' : f' = ⟨def2_1_charPoly g W B, def2_1_charPoly_mem_charPolySet g B W⟩ :=
    Subtype.ext hW.symm
  rw [hf, hf', thm4_4_mul_charPoly_eq_tensorProduct]
  simp only [e, Equiv.ofBijective_apply, def3_1_restrictionMap_apply_charPoly,
    prop4_2_resolutionMul_eq_tensorProduct]

/-- Monoid isomorphism $\mathbf{CP}_{\mathfrak{g}} \simeq^* \widetilde{\mathbf{CP}_{\mathfrak{g}}}$
induced by the Cartan linearization map `def3_1_restrictionMap`. -/
noncomputable def thm4_4_restrictionMulEquiv (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g)) :
    def3_1_charPolySet g B ≃* def3_1_linearizedCharPolySet g H BH :=
  { Equiv.ofBijective (def3_1_restrictionMap g H BH B hB)
      (prop3_2_restrictionMap_bijective g H BH B hB) with
    map_mul' := fun f f' ↦ by
      let e := Equiv.ofBijective (def3_1_restrictionMap g H BH B hB)
        (prop3_2_restrictionMap_bijective g H BH B hB)
      change e (f * f') = def4_1_resolutionMul g H BH (e f) (e f')
      rw [thm4_4_mul_eq_symm_resolutionMul g H BH B hB f f', e.apply_symm_apply]
      rfl }

@[simp]
theorem thm4_4_restrictionMulEquiv_apply (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g)) (f : def3_1_charPolySet g B) :
    thm4_4_restrictionMulEquiv g H BH B hB f = def3_1_restrictionMap g H BH B hB f := by
  rfl

@[simp]
theorem thm4_4_restrictionMulEquiv_symm_apply_linearization
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g))
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V]
    (hq : def3_1_linearization g H BH V ∈ def3_1_linearizedCharPolySet g H BH) :
    (thm4_4_restrictionMulEquiv g H BH B hB).symm ⟨def3_1_linearization g H BH V, hq⟩ =
      ⟨def2_1_charPoly g V B, def2_1_charPoly_mem_charPolySet g B V⟩ := by
  apply (thm4_4_restrictionMulEquiv g H BH B hB).injective
  simp

/-- Combined monoid-structure and linearization-isomorphism theorem for $\mathbf{CP}_{\mathfrak{g}}$
and $\widetilde{\mathbf{CP}_{\mathfrak{g}}}$: `def3_1_charPolySet g B` is a commutative monoid with
unit `MvPolynomial.X none`, multiplication $f * f' = \rho^{-1}(\rho(f) * \rho(f'))$, and monoid
isomorphism `thm4_4_restrictionMulEquiv` onto `def3_1_linearizedCharPolySet g H BH`. -/
theorem thm4_4_charPolySet_commMonoid_and_mulEquiv
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {ιH ιC : Type*} [Fintype ιH] [Fintype ιC]
    (BH : Module.Basis ιH ℂ H) (B : Module.Basis (ιH ⊕ ιC) ℂ g)
    (hB : ∀ i, B (.inl i) = (BH i : g)) :
    ((1 : def3_1_charPolySet g B) : MvPolynomial (Option (ιH ⊕ ιC)) ℂ) = MvPolynomial.X none ∧
      (∀ f f' : def3_1_charPolySet g B,
        f * f' =
          (Equiv.ofBijective (def3_1_restrictionMap g H BH B hB)
            (prop3_2_restrictionMap_bijective g H BH B hB)).symm
            (def4_1_resolutionMul g H BH
              (def3_1_restrictionMap g H BH B hB f)
              (def3_1_restrictionMap g H BH B hB f'))) ∧
      (∀ f : def3_1_charPolySet g B,
        thm4_4_restrictionMulEquiv g H BH B hB f = def3_1_restrictionMap g H BH B hB f) := by
  exact ⟨rfl, thm4_4_mul_eq_symm_resolutionMul g H BH B hB, fun _ ↦ rfl⟩

/-- Canonical Cartan–Weyl monoid isomorphism
$\mathbf{CP}_{\mathfrak{g}} \simeq^* \widetilde{\mathbf{CP}_{\mathfrak{g}}}$ specializing
`thm4_4_restrictionMulEquiv` to `cartanWeylBasis b E hE` and `b.toCoweightBasis`. -/
noncomputable def thm4_4_canonical_restrictionMulEquiv [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0) :
    def3_1_charPolySet g (cartanWeylBasis b E hE) ≃*
      def3_1_linearizedCharPolySet g H b.toCoweightBasis :=
  thm4_4_restrictionMulEquiv g H b.toCoweightBasis (cartanWeylBasis b E hE)
    (cartanWeylBasis_inl_eq_coweight b E hE)

@[simp]
theorem thm4_4_canonical_restrictionMulEquiv_apply [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0)
    (f : def3_1_charPolySet g (cartanWeylBasis b E hE)) :
    thm4_4_canonical_restrictionMulEquiv g H b E hE f =
      def3_1_restrictionMap g H b.toCoweightBasis (cartanWeylBasis b E hE)
        (fun i ↦ by
          rw [cartanWeylBasis_inl, RootPairing.Base.toCoweightBasis_apply,
            IsKilling.rootSystem_coroot_apply]) f := by
  rfl

end Section4Main

/-! ### 4. Intended-domain instantiation on `sl (Fin 2) ℂ` -/

section Sl2SanityCheck

open LieAlgebra.SpecialLinear

/-- Singleton `ℂ`-basis of the diagonal Cartan subalgebra `TauCeti.slTwoDiagonalCartan ℂ` of
`sl (Fin 2) ℂ` generated by `TauCeti.slTwoCartanGenerator ℂ = h₀`. -/
noncomputable def sl2CartanBasis :
    Module.Basis (Fin 1) ℂ (TauCeti.slTwoDiagonalCartan ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun x _ ↦ x.val.val 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ c 0 • TauCeti.slTwoCartanGenerator ℂ
      left_inv := fun x ↦ (TauCeti.eq_smul_slTwoCartanGenerator x).symm
      right_inv := fun c ↦ by
        funext i
        rw [Subsingleton.elim i 0]
        have hgen := TauCeti.slTwoRoot_slTwoCartanGenerator (K := ℂ)
        rw [TauCeti.slTwoRoot_apply] at hgen
        have h1 : (TauCeti.slTwoCartanGenerator ℂ).val.val 0 0 = 1 :=
          mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by rw [hgen, mul_one])
        change c 0 * (TauCeti.slTwoCartanGenerator ℂ).val.val 0 0 = c 0
        rw [h1, mul_one] }

@[simp]
theorem coe_sl2CartanBasis_zero :
    (sl2CartanBasis 0 : sl (Fin 2) ℂ) = sl2StandardBasis ℂ 0 := by
  have h : sl2CartanBasis 0 = TauCeti.slTwoCartanGenerator ℂ := by
    simp [sl2CartanBasis, Module.Basis.ofEquivFun]
  rw [h, TauCeti.coe_slTwoCartanGenerator, sl2StandardBasis_zero]

/-- Extended basis `(Fin 1 ⊕ Fin 2)` of `sl (Fin 2) ℂ` extending `sl2CartanBasis` by `(e₀, f₀)`. -/
noncomputable def sl2ExtendedBasis :
    Module.Basis (Fin 1 ⊕ Fin 2) ℂ (sl (Fin 2) ℂ) :=
  (sl2StandardBasis ℂ).reindex (finSumFinEquiv (m := 1) (n := 2)).symm

theorem sl2ExtendedBasis_inl (i : Fin 1) :
    sl2ExtendedBasis (.inl i) = (sl2CartanBasis i : sl (Fin 2) ℂ) := by
  rw [Subsingleton.elim i 0, sl2ExtendedBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    coe_sl2CartanBasis_zero]
  rfl

/-- Intended-domain nontriviality witness on `sl (Fin 2) ℂ`: the irreducible representations
`TauCeti.Sl2Std ℂ 1` (standard `2`-dimensional) and `TauCeti.Sl2Std ℂ 2` (adjoint `3`-dimensional)
have distinct characteristic polynomials and distinct Cartan linearizations. -/
theorem sl2_charPoly_sl2Std_one_ne_two :
    def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 1) (sl2StandardBasis ℂ) ≠
        def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 2) (sl2StandardBasis ℂ) ∧
      def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 1) sl2ExtendedBasis ≠
        def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 2) sl2ExtendedBasis ∧
      def3_1_linearization (sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ) sl2CartanBasis
          (TauCeti.Sl2Std ℂ 1) ≠
        def3_1_linearization (sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ) sl2CartanBasis
          (TauCeti.Sl2Std ℂ 2) := by
  have hdeg1 : ∀ {ι : Type} [Fintype ι] (B : Module.Basis ι ℂ (sl (Fin 2) ℂ)),
      (def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 1) B).totalDegree = 2 := fun B ↦ by
    rw [def2_1_charPoly_def, LieModule.totalDegree_charPoly, TauCeti.Sl2Std.finrank_eq]
  have hdeg2 : ∀ {ι : Type} [Fintype ι] (B : Module.Basis ι ℂ (sl (Fin 2) ℂ)),
      (def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 2) B).totalDegree = 3 := fun B ↦ by
    rw [def2_1_charPoly_def, LieModule.totalDegree_charPoly, TauCeti.Sl2Std.finrank_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hd := congrArg MvPolynomial.totalDegree h
    rw [hdeg1, hdeg2] at hd; omega
  · have hd := congrArg MvPolynomial.totalDegree h
    rw [hdeg1, hdeg2] at hd; omega
  · have hd := congrArg MvPolynomial.totalDegree h
    rw [def3_1_linearization_def, def3_1_linearization_def, def2_1_charPoly_def,
      def2_1_charPoly_def, LieModule.totalDegree_charPoly, LieModule.totalDegree_charPoly,
      TauCeti.Sl2Std.finrank_eq, TauCeti.Sl2Std.finrank_eq] at hd
    omega

/-- Intended-domain monoid-isomorphism witness on `sl (Fin 2) ℂ`: `thm4_4_restrictionMulEquiv`
transports the product of `TauCeti.Sl2Std ℂ 1` and `TauCeti.Sl2Std ℂ 2` in `def3_1_charPolySet`
to the resolution product of their Cartan linearizations, corresponding to the `6`-dimensional
tensor product `TauCeti.Sl2Std ℂ 1 ⊗[ℂ] TauCeti.Sl2Std ℂ 2`. -/
theorem sl2_restrictionMulEquiv_tensor_witness :
    let f₁ : def3_1_charPolySet (sl (Fin 2) ℂ) sl2ExtendedBasis :=
      ⟨def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 1) sl2ExtendedBasis,
        def2_1_charPoly_mem_charPolySet _ _ _⟩
    let f₂ : def3_1_charPolySet (sl (Fin 2) ℂ) sl2ExtendedBasis :=
      ⟨def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 2) sl2ExtendedBasis,
        def2_1_charPoly_mem_charPolySet _ _ _⟩
    let Φ := thm4_4_restrictionMulEquiv (sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
      sl2CartanBasis sl2ExtendedBasis sl2ExtendedBasis_inl
    Φ (f₁ * f₂) = Φ f₁ * Φ f₂ ∧
      ((f₁ * f₂ : def3_1_charPolySet (sl (Fin 2) ℂ) sl2ExtendedBasis) :
          MvPolynomial (Option (Fin 1 ⊕ Fin 2)) ℂ).totalDegree = 6 := by
  intro f₁ f₂ Φ
  refine ⟨map_mul Φ f₁ f₂, ?_⟩
  have hten : f₁ * f₂ =
      ⟨def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 1 ⊗[ℂ] TauCeti.Sl2Std ℂ 2)
        sl2ExtendedBasis, def2_1_charPoly_mem_charPolySet _ _ _⟩ :=
    thm4_4_mul_charPoly_eq_tensorProduct (sl (Fin 2) ℂ) sl2ExtendedBasis
      (TauCeti.Sl2Std ℂ 1) (TauCeti.Sl2Std ℂ 2) f₁.2 f₂.2
  rw [hten]
  change (def2_1_charPoly (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 1 ⊗[ℂ] TauCeti.Sl2Std ℂ 2)
    sl2ExtendedBasis).totalDegree = 6
  rw [def2_1_charPoly_def, LieModule.totalDegree_charPoly, Module.finrank_tensorProduct,
    TauCeti.Sl2Std.finrank_eq, TauCeti.Sl2Std.finrank_eq]

end Sl2SanityCheck

end Papers.arxiv_2211_00979

end

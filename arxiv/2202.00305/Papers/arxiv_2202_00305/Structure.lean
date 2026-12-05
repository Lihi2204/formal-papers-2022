module

public import PaperLib.Algebra.Lie.SemisimpleLocalDerivation
public import PaperLib.Algebra.NonAssociative.Leibniz.LeviDecomposition
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Semisimple.Basic

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import TauCeti.Algebra.Lie.DirectSum
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Submodule.DirectSum
import TauCeti.Algebra.Lie.Weights.Central

/-!
# Structure and Derivations of Semisimple Right Leibniz Algebras

This module formalizes Section 1 of Ivan Kaygorodov, Karimbergen Kudaybergenov, and Inomjon
Yuldashev, *Local derivations of semisimple Leibniz algebras* (`arXiv:2202.00305v1`), on canonical
`RightLeibnizAlgebra`, `SemiDirect`, and Lie-module carriers:

- Equivalence transfer for right Leibniz derivations and local derivations, and the `R`-submodule
  `localDerivationSubmodule` (Definition 0.1).
- Product splitting of derivations and local derivations across finite-indexed families of
  semisimple right Leibniz algebras, together with Section 1's decomposition into irreducible
  `S`-submodules (`\eqref{semisimplest}`).
- The complete classification of `RightLeibnizDerivation K (SemiDirect K S V)` and
  `RightLeibnizDerivation K (SemiDirect K S (∀ k, V k))` for semisimple `S` over a
  characteristic-zero field `K` (`\eqref{derirred}`, using `S →ₗ⁅K,S⁆ V k` so non-simple `S` is
  handled faithfully).
- Block projections `deltaProj` (`\Delta_{p,q}`) and their derivation decomposition formula
  (`\eqref{derres}`).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2202_00305.localDerivationSubmodule`,
  `Papers.arxiv_2202_00305.RightLeibnizDerivation.conjEquiv`,
  `Papers.arxiv_2202_00305.isLocalDerivation_conj_iff`,
  `Papers.arxiv_2202_00305.exists_derivation_conj_iff`: local derivation submodule and transport
  along `RightLeibnizEquiv`.
* `Papers.arxiv_2202_00305.RightLeibnizDerivation.ofPi`,
  `Papers.arxiv_2202_00305.piProjComponent`,
  `Papers.arxiv_2202_00305.piBlockEnd`,
  `Papers.arxiv_2202_00305.derivation_eq_ofPi_of_isSemisimple`,
  `Papers.arxiv_2202_00305.exists_derivation_iff_forall_piBlockEnd`,
  `Papers.arxiv_2202_00305.isLocalDerivation_piBlockEnd_of_isLocalDerivation`: direct-product
  splitting of derivations and local derivations (`\eqref{semisimplest}` and Section 1.2).
* `Papers.arxiv_2202_00305.exists_semiDirect_irreducible_equiv_of_isSemisimple`: decomposition of
  finite-dimensional semisimple right Leibniz algebras into `S ⋉ ∀ k, V k` with `V k`
  irreducible nontrivial `S`-modules.
* `Papers.arxiv_2202_00305.semiDirectDerivOfParts`,
  `Papers.arxiv_2202_00305.exists_derivation_of_isSemisimple_semiDirect`,
  `Papers.arxiv_2202_00305.derivation_eq_rightMul_add_of_isSemisimple_pi`: complete
  classification of derivations of semisimple hemisemidirect products (`\eqref{derirred}`).
* `Papers.arxiv_2202_00305.deltaProj`,
  `Papers.arxiv_2202_00305.deltaProj_eq_of_local_pointwise`,
  `Papers.arxiv_2202_00305.exists_scalar_of_lieModuleHom_of_isIrreducible`,
  `Papers.arxiv_2202_00305.lieModuleHom_eq_zero_of_isEmpty_equiv`: block `\Delta_{p,q}`
  projections, `\eqref{derres}`, and Schur reduction lemmas.

## Source correspondence

- `959-Kaygorodov_Kudaybergenov_Yuldashev.tex`, Definition 0.1
  (lines 77–81): `RightLeibnizAlgebra.IsLocalDerivation`, `localDerivationSubmodule`.
- Lines 100–136 (`\eqref{semisimplest}`): `RightLeibnizAlgebra.barnes_levi_decomposition`,
  `RightLeibnizAlgebra.exists_semiDirectEquiv_of_isSemisimple`,
  `exists_semiDirect_irreducible_equiv_of_isSemisimple`.
- Lines 140–168 (`\eqref{derirred}`): `RightLeibnizDerivation.ofPi`,
  `piProjComponent`, `piBlockEnd`, `derivation_eq_ofPi_of_isSemisimple`,
  `exists_derivation_iff_forall_piBlockEnd`, `isLocalDerivation_piBlockEnd_of_isLocalDerivation`,
  `semiDirectDerivOfParts`, `exists_derivation_of_isSemisimple_semiDirect`,
  `derivation_eq_rightMul_add_of_isSemisimple_pi`.
- Lines 198–224 (`\eqref{derres}`): `deltaProj`, `deltaProj_eq_of_local_pointwise`.

## Formalization Notes

- Lines 123–125 state Barnes's theorem as `\mathcal{L} = \mathcal{S} \ltimes \mathcal{I}` with
  `\mathcal{I}` equal to the Leibniz kernel for all finite-dimensional Leibniz algebras in
  characteristic zero; the true general statement (`barnes_levi_decomposition`) splits the solvable
  radical, whereas splitting `leibnizKernel` holds when `Liezation` is semisimple.
- Lines 163–167 (`\eqref{derirred}`) write cross-terms `\theta_k` only for summands
  `\mathcal{V}_k` isomorphic to `\mathcal{S}`; when `\mathcal{S}` is semisimple but not simple,
  `S →ₗ⁅K,S⁆ V k` is nonzero whenever `\mathcal{V}_k` is isomorphic to a simple ideal of
  `\mathcal{S}`. Here `\eqref{derirred}` is proved with `S →ₗ⁅K,S⁆ V k` (`Witnesses.lean` gives
  an explicit counterexample on `sl₂ × sl₂` showing the need for this correction).
-/

public section

namespace Papers.arxiv_2202_00305

open RightLeibnizAlgebra LieAlgebra LieModule
open scoped DirectSum


/-! ### Local derivation submodule and equivalence transport -/

section LocalDerivations

variable (R : Type*) {A B : Type*} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]
  [RightLeibnizRing B] [RightLeibnizAlgebra R B]

/-- The `R`-submodule of all `R`-linear local derivations of a right Leibniz `R`-algebra `A`. -/
def localDerivationSubmodule : Submodule R (A →ₗ[R] A) where
  carrier := {Δ : A →ₗ[R] A | IsLocalDerivation R A Δ}
  zero_mem' := isLocalDerivation_zero
  add_mem' ha hb := ha.add hb
  smul_mem' r _ hx := hx.smul r

@[simp]
theorem mem_localDerivationSubmodule {Δ : A →ₗ[R] A} :
    Δ ∈ localDerivationSubmodule R (A := A) ↔ IsLocalDerivation R A Δ :=
  Iff.rfl

/-- Transport a global right Leibniz derivation along a `RightLeibnizEquiv e : A ≃ B` by
conjugation `x ↦ e (D (e.symm x))`. -/
@[expose] def RightLeibnizDerivation.conjEquiv (e : RightLeibnizEquiv R A B) :
    RightLeibnizDerivation R A ≃ₗ[R] RightLeibnizDerivation R B where
  toFun D :=
    { toLinearMap := e.toLinearEquiv.conj (D : A →ₗ[R] A)
      leibniz' x y := by
        change e.toLinearEquiv (D (e.toLinearEquiv.symm ⁅x, y⁆)) =
          ⁅e.toLinearEquiv (D (e.toLinearEquiv.symm x)), y⁆ +
            ⁅x, e.toLinearEquiv (D (e.toLinearEquiv.symm y))⁆
        have hsymm : e.toLinearEquiv.symm ⁅x, y⁆ =
            ⁅e.toLinearEquiv.symm x, e.toLinearEquiv.symm y⁆ :=
          e.symm.map_lie x y
        rw [hsymm, D.map_lie, map_add]
        have h1 : e.toLinearEquiv ⁅D (e.toLinearEquiv.symm x), e.toLinearEquiv.symm y⁆ =
            ⁅e.toLinearEquiv (D (e.toLinearEquiv.symm x)), y⁆ := by
          change e ⁅D (e.symm x), e.symm y⁆ = ⁅e (D (e.symm x)), y⁆
          rw [e.map_lie, e.apply_symm_apply]
        have h2 : e.toLinearEquiv ⁅e.toLinearEquiv.symm x, D (e.toLinearEquiv.symm y)⁆ =
            ⁅x, e.toLinearEquiv (D (e.toLinearEquiv.symm y))⁆ := by
          change e ⁅e.symm x, D (e.symm y)⁆ = ⁅x, e (D (e.symm y))⁆
          rw [e.map_lie, e.apply_symm_apply]
        rw [h1, h2] }
  invFun D :=
    { toLinearMap := e.symm.toLinearEquiv.conj (D : B →ₗ[R] B)
      leibniz' x y := by
        change e.symm.toLinearEquiv (D (e.symm.toLinearEquiv.symm ⁅x, y⁆)) =
          ⁅e.symm.toLinearEquiv (D (e.symm.toLinearEquiv.symm x)), y⁆ +
            ⁅x, e.symm.toLinearEquiv (D (e.symm.toLinearEquiv.symm y))⁆
        have hfwd : e.symm.toLinearEquiv.symm ⁅x, y⁆ =
            ⁅e.symm.toLinearEquiv.symm x, e.symm.toLinearEquiv.symm y⁆ :=
          e.map_lie x y
        rw [hfwd, D.map_lie, map_add]
        have h1 : e.symm.toLinearEquiv
              ⁅D (e.symm.toLinearEquiv.symm x), e.symm.toLinearEquiv.symm y⁆ =
            ⁅e.symm.toLinearEquiv (D (e.symm.toLinearEquiv.symm x)), y⁆ := by
          change e.symm ⁅D (e x), e y⁆ = ⁅e.symm (D (e x)), y⁆
          rw [e.symm.map_lie, e.symm_apply_apply]
        have h2 : e.symm.toLinearEquiv
              ⁅e.symm.toLinearEquiv.symm x, D (e.symm.toLinearEquiv.symm y)⁆ =
            ⁅x, e.symm.toLinearEquiv (D (e.symm.toLinearEquiv.symm y))⁆ := by
          change e.symm ⁅e x, D (e y)⁆ = ⁅x, e.symm (D (e y))⁆
          rw [e.symm.map_lie, e.symm_apply_apply]
        rw [h1, h2] }
  left_inv D := RightLeibnizDerivation.ext fun x ↦ by
    change e.symm.toLinearEquiv (e.toLinearEquiv (D (e.toLinearEquiv.symm
      (e.symm.toLinearEquiv.symm x)))) = D x
    change e.symm (e (D (e.symm (e x)))) = D x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv D := RightLeibnizDerivation.ext fun x ↦ by
    change e.toLinearEquiv (e.symm.toLinearEquiv (D (e.symm.toLinearEquiv.symm
      (e.toLinearEquiv.symm x)))) = D x
    change e (e.symm (D (e (e.symm x)))) = D x
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_add' D₁ D₂ := RightLeibnizDerivation.ext fun x ↦ by
    change e ((D₁ + D₂) (e.symm x)) = e (D₁ (e.symm x)) + e (D₂ (e.symm x))
    simp
  map_smul' r D := RightLeibnizDerivation.ext fun x ↦ by
    change e ((r • D) (e.symm x)) = r • e (D (e.symm x))
    simp

@[simp]
theorem RightLeibnizDerivation.conjEquiv_apply (e : RightLeibnizEquiv R A B)
    (D : RightLeibnizDerivation R A) (x : B) :
    RightLeibnizDerivation.conjEquiv R e D x = e (D (e.symm x)) :=
  rfl

@[simp]
theorem RightLeibnizDerivation.conjEquiv_symm_apply (e : RightLeibnizEquiv R A B)
    (D : RightLeibnizDerivation R B) (x : A) :
    (RightLeibnizDerivation.conjEquiv R e).symm D x = e.symm (D (e x)) :=
  rfl

/-- Conjugating a linear endomorphism by `e : RightLeibnizEquiv R A B` preserves being a local
derivation. -/
theorem isLocalDerivation_conj_iff (e : RightLeibnizEquiv R A B) (Δ : A →ₗ[R] A) :
    IsLocalDerivation R B (e.toLinearEquiv.conj Δ) ↔ IsLocalDerivation R A Δ := by
  constructor
  · intro hΔ x
    obtain ⟨D, hD⟩ := hΔ (e x)
    refine ⟨(RightLeibnizDerivation.conjEquiv R e).symm D, ?_⟩
    rw [RightLeibnizDerivation.conjEquiv_symm_apply]
    have hD' : e (Δ x) = D (e x) := by
      change e.toLinearEquiv (Δ (e.toLinearEquiv.symm (e.toLinearEquiv x))) = D (e x) at hD
      rwa [e.toLinearEquiv.symm_apply_apply] at hD
    rw [← hD', e.symm_apply_apply]
  · intro hΔ y
    obtain ⟨D, hD⟩ := hΔ (e.symm y)
    refine ⟨RightLeibnizDerivation.conjEquiv R e D, ?_⟩
    change e.toLinearEquiv (Δ (e.toLinearEquiv.symm y)) = RightLeibnizDerivation.conjEquiv R e D y
    rw [RightLeibnizDerivation.conjEquiv_apply]
    change e (Δ (e.symm y)) = e (D (e.symm y))
    rw [hD]

/-- Conjugating a linear endomorphism by `e : RightLeibnizEquiv R A B` preserves being a global
derivation. -/
theorem exists_derivation_conj_iff (e : RightLeibnizEquiv R A B) (Δ : A →ₗ[R] A) :
    (∃ D : RightLeibnizDerivation R B, (D : B →ₗ[R] B) = e.toLinearEquiv.conj Δ) ↔
      ∃ D : RightLeibnizDerivation R A, (D : A →ₗ[R] A) = Δ := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨(RightLeibnizDerivation.conjEquiv R e).symm D, LinearMap.ext fun x ↦ ?_⟩
    change (RightLeibnizDerivation.conjEquiv R e).symm D x = Δ x
    rw [RightLeibnizDerivation.conjEquiv_symm_apply]
    have hDx := LinearMap.congr_fun hD (e x)
    change D (e x) = e.toLinearEquiv (Δ (e.toLinearEquiv.symm (e.toLinearEquiv x))) at hDx
    rw [e.toLinearEquiv.symm_apply_apply] at hDx
    have hDx' : e.symm (D (e x)) = e.symm (e (Δ x)) := congrArg (⇑e.symm) hDx
    rwa [e.symm_apply_apply] at hDx'
  · rintro ⟨D, hD⟩
    refine ⟨RightLeibnizDerivation.conjEquiv R e D, LinearMap.ext fun y ↦ ?_⟩
    change RightLeibnizDerivation.conjEquiv R e D y = e.toLinearEquiv (Δ (e.toLinearEquiv.symm y))
    rw [RightLeibnizDerivation.conjEquiv_apply]
    have hDy : D (e.symm y) = Δ (e.symm y) := LinearMap.congr_fun hD (e.symm y)
    exact congrArg (⇑e) hDy

end LocalDerivations

/-! ### Semisimplicity helpers and ideal decomposition (`\eqref{semisimplest}`) -/

section StructureDecomposition

private lemma leibnizKernel_map_equiv {R A B : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    [RightLeibnizRing B] [RightLeibnizAlgebra R B]
    (e : RightLeibnizEquiv R A B) {x : A} :
    e x ∈ leibnizKernel R B ↔ x ∈ leibnizKernel R A := by
  constructor
  · intro hx
    have hle : leibnizKernel R B ≤ (leibnizKernel R A).map e.toLinearEquiv.toLinearMap := by
      rw [leibnizKernel_def, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      refine ⟨⁅e.symm y, e.symm y⁆, lie_self_mem_leibnizKernel _, ?_⟩
      change e ⁅e.symm y, e.symm y⁆ = ⁅y, y⁆
      rw [e.map_lie, e.apply_symm_apply]
    obtain ⟨u, hu, hue⟩ := hle hx
    exact (e.toLinearEquiv.injective hue) ▸ hu
  · intro hx
    have hle : leibnizKernel R A ≤ (leibnizKernel R B).map e.symm.toLinearEquiv.toLinearMap := by
      rw [leibnizKernel_def, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      refine ⟨⁅e y, e y⁆, lie_self_mem_leibnizKernel _, ?_⟩
      change e.symm ⁅e y, e y⁆ = ⁅y, y⁆
      rw [e.symm.map_lie, e.symm_apply_apply]
    obtain ⟨u, hu, hue⟩ := hle hx
    change (e.symm.toLinearEquiv : B → A) u = x at hue
    have hu' : u = e x := by
      have := congrArg (⇑e) hue
      change (e (e.symm u)) = e x at this
      rwa [e.apply_symm_apply] at this
    exact hu' ▸ hu

/-- A `RightLeibnizEquiv` induces a Lie algebra equivalence on `Liezation`. -/
@[expose] noncomputable def liezationEquivOfRightLeibnizEquiv {R A B : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    [RightLeibnizRing B] [RightLeibnizAlgebra R B]
    (e : RightLeibnizEquiv R A B) : Liezation R A ≃ₗ⁅R⁆ Liezation R B :=
  LieEquiv.ofBijective (liftLiezation ((mkLiezation R B).comp e.toRightLeibnizHom))
    ⟨by
      rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := mkLiezation_surjective q
      change mkLiezation R B (e x) = 0 at hq
      rw [mkLiezation_eq_zero_iff, leibnizKernel_map_equiv e] at hq
      exact mkLiezation_eq_zero_iff.mpr hq,
     fun q ↦ by
      obtain ⟨y, rfl⟩ := mkLiezation_surjective q
      exact ⟨mkLiezation R A (e.symm y), by
        change mkLiezation R B (e (e.symm y)) = mkLiezation R B y
        rw [e.apply_symm_apply]⟩⟩

@[simp]
theorem liezationEquivOfRightLeibnizEquiv_apply {R A B : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    [RightLeibnizRing B] [RightLeibnizAlgebra R B]
    (e : RightLeibnizEquiv R A B) (x : A) :
    liezationEquivOfRightLeibnizEquiv e (mkLiezation R A x) = mkLiezation R B (e x) := rfl

/-- Semisimplicity of right Leibniz algebras is preserved by `RightLeibnizEquiv`. -/
theorem isSemisimple_of_equiv {K A B : Type*} [Field K] [CharZero K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    [RightLeibnizRing B] [RightLeibnizAlgebra K B] [FiniteDimensional K B]
    (e : RightLeibnizEquiv K A B) (hA : IsSemisimple K A) : IsSemisimple K B := by
  rw [isSemisimple_iff] at hA ⊢
  let _ := hA
  have : LieAlgebra.IsKilling K (Liezation K A) := inferInstance
  have : LieAlgebra.IsKilling K (Liezation K B) :=
    LieAlgebra.isKilling_of_equiv (liezationEquivOfRightLeibnizEquiv e)
  exact inferInstance

/-- Right Leibniz equivalence between `SemiDirect R S V` and `SemiDirect R S W` induced by an
`S`-module equivalence `V ≃ₗ⁅R,S⁆ W`. -/
@[expose] def semiDirectEquivOfLieModuleEquiv (R : Type*) {S V W : Type*} [CommRing R]
    [LieRing S] [LieAlgebra R S]
    [AddCommGroup V] [Module R V] [LieRingModule S V] [LieModule R S V]
    [AddCommGroup W] [Module R W] [LieRingModule S W] [LieModule R S W]
    (eV : V ≃ₗ⁅R,S⁆ W) :
    RightLeibnizEquiv R (SemiDirect R S V) (SemiDirect R S W) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨x.fst, eV x.snd⟩
      invFun := fun y ↦ ⟨y.fst, eV.symm y.snd⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp }
  map_lie' x y := by
    ext
    · rfl
    · change eV.toLinearEquiv (-⁅y.fst, x.snd⁆) = -⁅y.fst, eV.toLinearEquiv x.snd⁆
      rw [map_neg]
      congr 1
      exact eV.map_lie y.fst x.snd

@[simp]
theorem semiDirectEquivOfLieModuleEquiv_apply (R : Type*) {S V W : Type*} [CommRing R]
    [LieRing S] [LieAlgebra R S]
    [AddCommGroup V] [Module R V] [LieRingModule S V] [LieModule R S V]
    [AddCommGroup W] [Module R W] [LieRingModule S W] [LieModule R S W]
    (eV : V ≃ₗ⁅R,S⁆ W) (x : SemiDirect R S V) :
    semiDirectEquivOfLieModuleEquiv R eV x = ⟨x.fst, eV x.snd⟩ := rfl

@[simp]
theorem semiDirectEquivOfLieModuleEquiv_symm_apply (R : Type*) {S V W : Type*} [CommRing R]
    [LieRing S] [LieAlgebra R S]
    [AddCommGroup V] [Module R V] [LieRingModule S V] [LieModule R S V]
    [AddCommGroup W] [Module R W] [LieRingModule S W] [LieModule R S W]
    (eV : V ≃ₗ⁅R,S⁆ W) (y : SemiDirect R S W) :
    (semiDirectEquivOfLieModuleEquiv R eV).symm y = ⟨y.fst, eV.symm y.snd⟩ := rfl

section SemiDirectFinitePi

/-- Pointwise `LieRingModule S` instance on an indexed family `∀ k, V k` of `S`-modules. -/
scoped instance instLieRingModulePi {S : Type*} {κ : Type*} {V : κ → Type*} [LieRing S]
    [∀ k, AddCommGroup (V k)] [∀ k, LieRingModule S (V k)] :
    LieRingModule S (∀ k, V k) where
  bracket s v k := ⁅s, v k⁆
  add_lie _ _ _ := funext fun _ ↦ add_lie _ _ _
  lie_add _ _ _ := funext fun _ ↦ lie_add _ _ _
  leibniz_lie _ _ _ := funext fun _ ↦ leibniz_lie _ _ _

@[scoped simp]
theorem pi_lie_apply {S : Type*} {κ : Type*} {V : κ → Type*} [LieRing S]
    [∀ k, AddCommGroup (V k)] [∀ k, LieRingModule S (V k)]
    (s : S) (v : ∀ k, V k) (k : κ) : (⁅s, v⁆ : ∀ j, V j) k = ⁅s, v k⁆ := rfl

/-- Pointwise `LieModule R S` instance on an indexed family `∀ k, V k` of `S`-modules. -/
scoped instance instLieModulePi {R S : Type*} {κ : Type*} {V : κ → Type*} [CommRing R] [LieRing S]
    [LieAlgebra R S] [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule R S (V k)] :
    LieModule R S (∀ k, V k) where
  smul_lie _ _ _ := funext fun _ ↦ smul_lie _ _ _
  lie_smul _ _ _ := funext fun _ ↦ lie_smul _ _ _

open scoped Papers.arxiv_2202_00305

/-- Equivalence between `⨁ k, V k` and `∀ k, V k` as `S`-modules when `κ` is finite. -/
@[expose] def directSumLieModuleEquivPi (R S : Type*) {κ : Type*} [Fintype κ]
    (V : κ → Type*) [CommRing R] [LieRing S]
    [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    [∀ k, LieRingModule S (V k)] :
    (⨁ k, V k) ≃ₗ⁅R,S⁆ (∀ k, V k) :=
  { DirectSum.linearEquivFunOnFintype R κ V with
    map_lie' := fun {_ _} ↦ funext fun _ ↦ rfl }

@[simp]
theorem directSumLieModuleEquivPi_apply (R S : Type*) {κ : Type*} [Fintype κ]
    (V : κ → Type*) [CommRing R] [LieRing S]
    [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    [∀ k, LieRingModule S (V k)]
    (v : ⨁ k, V k) (k : κ) :
    directSumLieModuleEquivPi R S V v k = v k := rfl

/-- Coordinate projection `(∀ k, V k) →ₗ⁅R,S⁆ V p` onto factor `p`. -/
@[expose] def piLieModuleProj (R S : Type*) {κ : Type*} (V : κ → Type*) [CommRing R]
    [LieRing S] [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    [∀ k, LieRingModule S (V k)] (p : κ) :
    (∀ k, V k) →ₗ⁅R,S⁆ V p :=
  { (LinearMap.proj p : (∀ k, V k) →ₗ[R] V p) with
    map_lie' := fun {_ _} ↦ rfl }

@[simp]
theorem piLieModuleProj_apply {R S : Type*} {κ : Type*} (V : κ → Type*) [CommRing R]
    [LieRing S] [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    [∀ k, LieRingModule S (V k)] (p : κ) (v : ∀ k, V k) :
    piLieModuleProj R S V p v = v p := rfl

/-- Coordinate embedding `V p →ₗ⁅R,S⁆ (∀ k, V k)` at factor `p`. -/
@[expose] def piLieModuleSingle (R S : Type*) {κ : Type*} [DecidableEq κ] (V : κ → Type*)
    [CommRing R] [LieRing S] [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    [∀ k, LieRingModule S (V k)] (p : κ) :
    V p →ₗ⁅R,S⁆ (∀ k, V k) :=
  { LinearMap.single R V p with
    map_lie' := fun {s v} ↦ funext fun k ↦ by
      by_cases hk : k = p
      · subst hk; simp
      · simp [hk] }

@[simp]
theorem piLieModuleSingle_apply {R S : Type*} {κ : Type*} [DecidableEq κ] (V : κ → Type*)
    [CommRing R] [LieRing S] [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    [∀ k, LieRingModule S (V k)] (p : κ) (v : V p) :
    piLieModuleSingle R S V p v = Pi.single p v := rfl

/-- Every finite-dimensional semisimple right Leibniz algebra `A` over a characteristic-zero field
decomposes as `SemiDirect K ↥S (∀ k, N k)` where `↥S` is a semisimple Lie algebra and each `N k`
is a nontrivial irreducible `↥S`-module. -/
theorem exists_semiDirect_irreducible_equiv_of_isSemisimple
    {K A : Type*} [Field K] [CharZero K] [RightLeibnizRing A] [RightLeibnizAlgebra K A]
    [FiniteDimensional K A] (hss : IsSemisimple K A) :
    ∃ (S : RightLeibnizSubalgebra K A) (hcompl : IsCompl (leibnizKernel K A) S.toSubmodule)
      (m : ℕ),
      let _ := S.toLieRingOfDisjoint hcompl.disjoint
      let _ := S.toLieAlgebraOfDisjoint hcompl.disjoint
      let _ := S.leibnizKernelLieRingModule hcompl.disjoint
      let _ := S.leibnizKernelLieModule hcompl.disjoint
      ∃ (N : Fin m → LieSubmodule K ↥S (leibnizKernel K A)),
        LieAlgebra.IsSemisimple K ↥S ∧
        DirectSum.IsInternal (fun k ↦ (N k).toSubmodule) ∧
        (∀ k, LieModule.IsIrreducible K ↥S (N k)) ∧
        (∀ k, ¬ LieModule.IsTrivial ↥S (N k)) ∧
        Nonempty (RightLeibnizEquiv K (SemiDirect K ↥S (∀ k, N k)) A) := by
  obtain ⟨S, hcompl, hSss, ⟨e₀⟩⟩ := exists_semiDirectEquiv_of_isSemisimple hss
  let _ := S.toLieRingOfDisjoint hcompl.disjoint
  let _ := S.toLieAlgebraOfDisjoint hcompl.disjoint
  let _ := S.leibnizKernelLieRingModule hcompl.disjoint
  let _ := S.leibnizKernelLieModule hcompl.disjoint
  have hS_kill : LieAlgebra.IsKilling K ↥S := by
    let _ := hSss
    exact inferInstance
  have hsd_ss : IsSemisimple K (SemiDirect K ↥S (leibnizKernel K A)) :=
    isSemisimple_of_equiv e₀.symm hss
  have htriv : LieModule.maxTrivSubmodule K ↥S (leibnizKernel K A) = ⊥ :=
    (isSemisimple_semiDirect_iff.mp hsd_ss).2
  obtain ⟨m, N, hInt, hIrr⟩ :=
    TauCeti.exists_isInternal_isIrreducible_of_isKilling (K := K) (L := ↥S)
      (M := leibnizKernel K A)
  refine ⟨S, hcompl, m, N, hSss, hInt, hIrr, fun k hk ↦ ?_, ?_⟩
  · have hnt : Nontrivial (N k) :=
      LieModule.nontrivial_of_isIrreducible K ↥S (N k)
    obtain ⟨v, hv0⟩ := exists_ne (0 : N k)
    have hvm : (v : leibnizKernel K A) ∈ LieModule.maxTrivSubmodule K ↥S (leibnizKernel K A) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro s
      have h0 : ⁅s, v⁆ = 0 := LieModule.IsTrivial.trivial s v
      exact congrArg Subtype.val h0
    rw [htriv, LieSubmodule.mem_bot] at hvm
    exact hv0 (Subtype.ext hvm)
  · have eV : (∀ k, N k) ≃ₗ⁅K,↥S⁆ leibnizKernel K A :=
      (directSumLieModuleEquivPi K ↥S (fun k ↦ ↥(N k))).symm.trans
        (DirectSum.lieModuleEquivOfIsInternal N hInt)
    exact ⟨(semiDirectEquivOfLieModuleEquiv K eV).trans e₀⟩

end SemiDirectFinitePi

end StructureDecomposition

/-! ### Product splitting of derivations and local derivations -/

section ProductSplitting

variable {R : Type*} [CommRing R]

/-- Assemble componentwise right Leibniz derivations `(D i)` into a derivation on `∀ i, L i`. -/
@[expose] def RightLeibnizDerivation.ofPi {ι : Type*} {L : ι → Type*}
    [∀ i, RightLeibnizRing (L i)] [∀ i, RightLeibnizAlgebra R (L i)]
    (D : ∀ i, RightLeibnizDerivation R (L i)) :
    RightLeibnizDerivation R (∀ i, L i) where
  toLinearMap :=
    { toFun := fun x i ↦ D i (x i)
      map_add' := fun x y ↦ funext fun i ↦ (D i).map_add (x i) (y i)
      map_smul' := fun r x ↦ funext fun i ↦ (D i).map_smul r (x i) }
  leibniz' x y := funext fun i ↦ (D i).map_lie (x i) (y i)

@[simp]
theorem RightLeibnizDerivation.ofPi_apply {ι : Type*} {L : ι → Type*}
    [∀ i, RightLeibnizRing (L i)] [∀ i, RightLeibnizAlgebra R (L i)]
    (D : ∀ i, RightLeibnizDerivation R (L i)) (x : ∀ i, L i) (i : ι) :
    RightLeibnizDerivation.ofPi D x i = D i (x i) := rfl

/-- Given an endomorphism `f` of `∀ i, L i`, its `i`-th diagonal block `L i →ₗ[R] L i`. -/
@[expose] def piBlockEnd {ι : Type*} [DecidableEq ι] {L : ι → Type*}
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (f : (∀ j, L j) →ₗ[R] (∀ j, L j)) (i : ι) : L i →ₗ[R] L i :=
  (LinearMap.proj i).comp (f.comp (LinearMap.single R L i))

@[simp]
theorem piBlockEnd_apply {ι : Type*} [DecidableEq ι] {L : ι → Type*}
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (f : (∀ j, L j) →ₗ[R] (∀ j, L j)) (i : ι) (x : L i) :
    piBlockEnd f i x = f (Pi.single i x) i := rfl

/-- Restrict a global derivation `D` on `∀ j, L j` to its `i`-th diagonal block `L i →ₗ[R] L i`,
yielding a global derivation of `L i`. -/
@[expose] def piProjComponent {ι : Type*} [DecidableEq ι] {L : ι → Type*}
    [∀ i, RightLeibnizRing (L i)] [∀ i, RightLeibnizAlgebra R (L i)]
    (D : RightLeibnizDerivation R (∀ j, L j)) (i : ι) :
    RightLeibnizDerivation R (L i) where
  toLinearMap := piBlockEnd (D : (∀ j, L j) →ₗ[R] (∀ j, L j)) i
  leibniz' x y := by
    change D (Pi.single i ⁅x, y⁆) i = ⁅D (Pi.single i x) i, y⁆ + ⁅x, D (Pi.single i y) i⁆
    have hbr : Pi.single i ⁅x, y⁆ = (⁅Pi.single i x, Pi.single i y⁆ : ∀ j, L j) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hbr, D.map_lie]
    simp

@[simp]
theorem piProjComponent_apply {ι : Type*} [DecidableEq ι] {L : ι → Type*}
    [∀ i, RightLeibnizRing (L i)] [∀ i, RightLeibnizAlgebra R (L i)]
    (D : RightLeibnizDerivation R (∀ j, L j)) (i : ι) (x : L i) :
    piProjComponent D i x = D (Pi.single i x) i := rfl

section FinitePiSemisimple

variable {K : Type*} [Field K] [CharZero K]

/-- Every finite-dimensional semisimple right Leibniz algebra `A` over a characteristic-zero field
equals its own square: `bracketSubmodule K A ⊤ ⊤ = ⊤`. -/
theorem bracket_span_eq_top_of_isSemisimple
    {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (hss : IsSemisimple K A) :
    bracketSubmodule K A ⊤ ⊤ = ⊤ := by
  obtain ⟨S, hcompl, hSss, _⟩ := exists_semiDirectEquiv_of_isSemisimple hss
  let _ := S.toLieRingOfDisjoint hcompl.disjoint
  let _ := S.toLieAlgebraOfDisjoint hcompl.disjoint
  have hS_kill : LieAlgebra.IsKilling K ↥S := by
    let _ := hSss
    exact inferInstance
  have hS_perf : LieAlgebra.derivedSeries K ↥S 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling K ↥S
  have hle_S : S.toSubmodule ≤ bracketSubmodule K A ⊤ ⊤ := by
    have hmap :
        (LieAlgebra.derivedSeries K ↥S 1).toSubmodule.map S.toSubmodule.subtype ≤
          bracketSubmodule K A ⊤ ⊤ := by
      change (⁅(⊤ : LieIdeal K ↥S), (⊤ : LieIdeal K ↥S)⁆ : LieSubmodule K ↥S ↥S).toSubmodule.map
        S.toSubmodule.subtype ≤ bracketSubmodule K A ⊤ ⊤
      rw [Submodule.map_le_iff_le_comap, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨a, _, b, _, rfl⟩
      exact lie_mem_bracketSubmodule trivial trivial
    intro s hs
    exact hmap ⟨⟨s, hs⟩, hS_perf ▸ trivial, rfl⟩
  have hle_K : leibnizKernel K A ≤ bracketSubmodule K A ⊤ ⊤ := by
    rw [leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact lie_mem_bracketSubmodule trivial trivial
  rw [eq_top_iff]
  calc
    (⊤ : Submodule K A) = leibnizKernel K A ⊔ S.toSubmodule := hcompl.codisjoint.eq_top.symm
    _ ≤ bracketSubmodule K A ⊤ ⊤ := sup_le hle_K hle_S

/-- Any global right Leibniz derivation `D` of a finite product `∀ i, L i` of finite-dimensional
semisimple right Leibniz algebras over a characteristic-zero field splits into the product of its
diagonal components. -/
theorem derivation_eq_ofPi_of_isSemisimple
    {ι : Type*} [Finite ι] [DecidableEq ι] {L : ι → Type*}
    [∀ i, RightLeibnizRing (L i)] [∀ i, RightLeibnizAlgebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] (hss : ∀ i, IsSemisimple K (L i))
    (D : RightLeibnizDerivation K (∀ i, L i)) :
    D = RightLeibnizDerivation.ofPi (fun i ↦ piProjComponent D i) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hoff : ∀ (i j : ι) (hij : i ≠ j) (x : L i), D (Pi.single i x) j = 0 := by
    intro i j hij x
    have hx_mem : x ∈ bracketSubmodule K (L i) ⊤ ⊤ := by
      rw [bracket_span_eq_top_of_isSemisimple (hss i)]
      trivial
    rw [bracketSubmodule_def] at hx_mem
    induction hx_mem using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨a, _, b, _, rfl⟩ := ha
      have hsingle : Pi.single i ⁅a, b⁆ = (⁅Pi.single i a, Pi.single i b⁆ : ∀ k, L k) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      rw [hsingle, D.map_lie]
      simp [hij.symm]
    | zero => simp
    | add x y _ _ ha hb =>
      rw [Pi.single_add, map_add, Pi.add_apply, ha, hb, add_zero]
    | smul r x _ ha =>
      rw [Pi.single_smul, map_smul, Pi.smul_apply, ha, smul_zero]
  ext x j
  have hsum : x = ∑ i : ι, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  conv_lhs => rw [hsum]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rfl
  · intro i _ hij
    exact hoff i j hij (x i)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Any local derivation `Δ` on a finite product `∀ i, L i` of finite-dimensional semisimple
right Leibniz algebras over a characteristic-zero field is diagonal (zero off-diagonal blocks), and
is a global derivation if and only if each diagonal block `piBlockEnd Δ i` is a global derivation
of `L i`. -/
theorem eq_pi_diagonal_of_isLocalDerivation_of_isSemisimple
    {ι : Type*} [DecidableEq ι] {L : ι → Type*} [Finite ι]
    [∀ i, RightLeibnizRing (L i)] [∀ i, RightLeibnizAlgebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] (hss : ∀ i, IsSemisimple K (L i))
    {Δ : (∀ i, L i) →ₗ[K] (∀ i, L i)} (hΔ : IsLocalDerivation K (∀ i, L i) Δ)
    (x : ∀ i, L i) (j : ι) :
    Δ x j = piBlockEnd Δ j (x j) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hoff : ∀ (i j : ι) (hij : i ≠ j) (y : L i), Δ (Pi.single i y) j = 0 := by
    intro i j hij y
    obtain ⟨D, hD⟩ := hΔ (Pi.single i y)
    rw [hD, derivation_eq_ofPi_of_isSemisimple hss D]
    simp [hij]
  have hsum : x = ∑ i : ι, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  conv_lhs => rw [hsum]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rfl
  · intro i _ hij
    exact hoff i j hij (x i)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

omit [CharZero K] in
/-- A local derivation `Δ` on `∀ i, L i` induces local derivations on every diagonal block
`piBlockEnd Δ i`. -/
theorem isLocalDerivation_piBlockEnd_of_isLocalDerivation
    {ι : Type*} [DecidableEq ι] {L : ι → Type*}
    [∀ i, RightLeibnizRing (L i)] [∀ i, RightLeibnizAlgebra K (L i)]
    {Δ : (∀ i, L i) →ₗ[K] (∀ i, L i)} (hΔ : IsLocalDerivation K (∀ i, L i) Δ) (i : ι) :
    IsLocalDerivation K (L i) (piBlockEnd Δ i) := by
  intro x
  obtain ⟨D, hD⟩ := hΔ (Pi.single i x)
  refine ⟨piProjComponent D i, ?_⟩
  rw [piBlockEnd_apply, hD, piProjComponent_apply]

/-- Equivalence between `∃ D, D = Δ` on `∀ i, L i` and `∀ i, ∃ Dᵢ, Dᵢ = piBlockEnd Δ i`, for
local derivations of finite products of finite-dimensional semisimple right Leibniz algebras. -/
theorem exists_derivation_iff_forall_piBlockEnd
    {ι : Type*} [DecidableEq ι] {L : ι → Type*} [Finite ι]
    [∀ i, RightLeibnizRing (L i)] [∀ i, RightLeibnizAlgebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] (hss : ∀ i, IsSemisimple K (L i))
    {Δ : (∀ i, L i) →ₗ[K] (∀ i, L i)} (hΔ : IsLocalDerivation K (∀ i, L i) Δ) :
    (∃ D : RightLeibnizDerivation K (∀ i, L i), (D : (∀ i, L i) →ₗ[K] (∀ i, L i)) = Δ) ↔
      ∀ i : ι, ∃ Dᵢ : RightLeibnizDerivation K (L i),
        (Dᵢ : L i →ₗ[K] L i) = piBlockEnd Δ i := by
  constructor
  · rintro ⟨D, hD⟩ i
    refine ⟨piProjComponent D i, LinearMap.ext fun x ↦ ?_⟩
    rw [← hD]
    rfl
  · intro hall
    choose Dᵢ hDᵢ using hall
    refine ⟨RightLeibnizDerivation.ofPi Dᵢ, LinearMap.ext fun x ↦ funext fun j ↦ ?_⟩
    rw [eq_pi_diagonal_of_isLocalDerivation_of_isSemisimple hss hΔ x j, ← hDᵢ j]
    rfl

end FinitePiSemisimple

end ProductSplitting

/-! ### Complete derivation classification on `SemiDirect K S V` (`\eqref{derirred}`) -/

section SemiDirectDerivations

section Builder

variable {K S V : Type*} [Field K]
  [LieRing S] [LieAlgebra K S]
  [AddCommGroup V] [Module K V] [LieRingModule S V] [LieModule K S V]

/-- Construct a global right Leibniz derivation on `SemiDirect K S V` from `(a : S)`, an
`S`-module homomorphism `θ : S →ₗ⁅K,S⁆ V`, and an `S`-module endomorphism `π : V →ₗ⁅K,S⁆ V`,
via `(x, v) ↦ (⁅x, a⁆, -⁅a, v⁆ + θ x + π v)`. -/
@[expose] def semiDirectDerivOfParts (a : S) (θ : S →ₗ⁅K,S⁆ V) (π : V →ₗ⁅K,S⁆ V) :
    RightLeibnizDerivation K (SemiDirect K S V) where
  toLinearMap :=
    { toFun := fun p ↦ ⟨⁅p.fst, a⁆, -⁅a, p.snd⁆ + θ p.fst + π p.snd⟩
      map_add' := fun p q ↦ by
        ext
        · simp [add_lie]
        · simp only [SemiDirect.add_fst, SemiDirect.add_snd, lie_add, map_add]
          abel
      map_smul' := fun r p ↦ by
        ext
        · simp [smul_lie]
        · simp only [RingHom.id_apply, SemiDirect.smul_fst, SemiDirect.smul_snd, lie_smul,
            map_smul, smul_add, smul_neg] }
  leibniz' p q := by
    ext
    · change ⁅⁅p.fst, q.fst⁆, a⁆ = ⁅⁅p.fst, a⁆, q.fst⁆ + ⁅p.fst, ⁅q.fst, a⁆⁆
      have h1 : ⁅a, ⁅p.fst, q.fst⁆⁆ = ⁅⁅a, p.fst⁆, q.fst⁆ + ⁅p.fst, ⁅a, q.fst⁆⁆ :=
        leibniz_lie a p.fst q.fst
      have hL : ⁅⁅p.fst, q.fst⁆, a⁆ = -⁅a, ⁅p.fst, q.fst⁆⁆ := (lie_skew _ _).symm
      have hR1 : ⁅⁅p.fst, a⁆, q.fst⁆ = -⁅⁅a, p.fst⁆, q.fst⁆ := by
        rw [← lie_skew p.fst a, neg_lie]
      have hR2 : ⁅p.fst, ⁅q.fst, a⁆⁆ = -⁅p.fst, ⁅a, q.fst⁆⁆ := by
        rw [← lie_skew q.fst a, lie_neg]
      rw [hL, h1, hR1, hR2]
      abel
    · change -⁅a, -⁅q.fst, p.snd⁆⁆ + θ ⁅p.fst, q.fst⁆ + π (-⁅q.fst, p.snd⁆) =
        (-⁅q.fst, -⁅a, p.snd⁆ + θ p.fst + π p.snd⁆) + (-⁅⁅q.fst, a⁆, p.snd⁆)
      have hjac : -⁅q.fst, -⁅a, p.snd⁆⁆ + -⁅⁅q.fst, a⁆, p.snd⁆ = -⁅a, -⁅q.fst, p.snd⁆⁆ := by
        simp only [lie_neg, neg_neg, lie_lie]
        abel
      have hθ : θ ⁅p.fst, q.fst⁆ = -⁅q.fst, θ p.fst⁆ := by
        rw [← lie_skew p.fst q.fst, map_neg, θ.map_lie]
      have hπ : π (-⁅q.fst, p.snd⁆) = -⁅q.fst, π p.snd⁆ := by
        rw [map_neg, π.map_lie]
      rw [hθ, hπ, ← hjac, lie_add, lie_add, neg_add, neg_add]
      abel

@[simp]
theorem semiDirectDerivOfParts_apply (a : S) (θ : S →ₗ⁅K,S⁆ V) (π : V →ₗ⁅K,S⁆ V)
    (p : SemiDirect K S V) :
    semiDirectDerivOfParts a θ π p = ⟨⁅p.fst, a⁆, -⁅a, p.snd⁆ + θ p.fst + π p.snd⟩ := rfl

@[simp]
theorem semiDirectDerivOfParts_fst (a : S) (θ : S →ₗ⁅K,S⁆ V) (π : V →ₗ⁅K,S⁆ V)
    (p : SemiDirect K S V) :
    (semiDirectDerivOfParts a θ π p).fst = ⁅p.fst, a⁆ := rfl

@[simp]
theorem semiDirectDerivOfParts_snd (a : S) (θ : S →ₗ⁅K,S⁆ V) (π : V →ₗ⁅K,S⁆ V)
    (p : SemiDirect K S V) :
    (semiDirectDerivOfParts a θ π p).snd = -⁅a, p.snd⁆ + θ p.fst + π p.snd := rfl

end Builder

variable {K S V : Type*} [Field K] [CharZero K]
  [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
  [AddCommGroup V] [Module K V] [LieRingModule S V] [LieModule K S V] [FiniteDimensional K V]

/-- Over a characteristic-zero field, if `S` is semisimple and `maxTrivSubmodule K S V = ⊥`, then
every global right Leibniz derivation `D` of `SemiDirect K S V` has the canonical form
`semiDirectDerivOfParts a θ π` for `(a : S)`, `θ : S →ₗ⁅K,S⁆ V`, `π : V →ₗ⁅K,S⁆ V`. -/
theorem exists_derivation_of_isSemisimple_semiDirect
    (hV : LieModule.maxTrivSubmodule K S V = ⊥)
    (D : RightLeibnizDerivation K (SemiDirect K S V)) :
    ∃ (a : S) (θ : S →ₗ⁅K,S⁆ V) (π : V →ₗ⁅K,S⁆ V),
      D = semiDirectDerivOfParts a θ π := by
  have hS_kill : LieAlgebra.IsKilling K S := inferInstance
  have hker_D : ∀ v : V, (D ⟨0, v⟩).fst = 0 := by
    intro v
    have hmem : (⟨0, v⟩ : SemiDirect K S V) ∈ leibnizKernel K (SemiDirect K S V) := by
      rw [leibnizKernel_semiDirect_eq_range_inr hV]
      exact ⟨v, rfl⟩
    have hDmem := derivation_map_mem_leibnizKernel D hmem
    rw [leibnizKernel_semiDirect_eq_range_inr hV] at hDmem
    obtain ⟨w, hw⟩ := hDmem
    exact congrArg SemiDirect.fst hw.symm
  let Dbar : LieDerivation K S S :=
    { toFun := fun x ↦ (D ⟨x, 0⟩).fst
      map_add' := fun x y ↦ by
        have hadd : (⟨x + y, 0⟩ : SemiDirect K S V) = ⟨x, 0⟩ + ⟨y, 0⟩ := by ext <;> simp
        change (D ⟨x + y, 0⟩).fst = (D ⟨x, 0⟩).fst + (D ⟨y, 0⟩).fst
        rw [hadd, map_add, SemiDirect.add_fst]
      map_smul' := fun r x ↦ by
        have hsmul : (⟨r • x, 0⟩ : SemiDirect K S V) = r • ⟨x, 0⟩ := by ext <;> simp
        change (D ⟨r • x, 0⟩).fst = r • (D ⟨x, 0⟩).fst
        rw [hsmul, map_smul, SemiDirect.smul_fst]
      leibniz' := fun x y ↦ by
        have hbr : (⟨⁅x, y⁆, 0⟩ : SemiDirect K S V) =
            ⁅(⟨x, 0⟩ : SemiDirect K S V), ⟨y, 0⟩⁆ := by
          ext <;> simp [SemiDirect.rightAct_def]
        change (D ⟨⁅x, y⁆, 0⟩).fst = ⁅x, (D ⟨y, 0⟩).fst⁆ - ⁅y, (D ⟨x, 0⟩).fst⁆
        rw [hbr, D.map_lie]
        simp only [SemiDirect.add_fst, SemiDirect.bracket_fst]
        rw [← lie_skew y (D ⟨x, 0⟩).fst, ← lie_skew x (D ⟨y, 0⟩).fst]
        abel }
  obtain ⟨a₀, ha₀⟩ := LieDerivation.IsKilling.exists_eq_ad Dbar
  let a : S := -a₀
  have hD_fst : ∀ x : S, (D ⟨x, 0⟩).fst = ⁅x, a⁆ := fun x ↦ by
    have hax : LieAlgebra.ad K S a₀ x = Dbar x := by
      rw [← LieDerivation.coe_ad_apply_eq_ad_apply]
      exact congrArg (fun f : LieDerivation K S S ↦ f x) ha₀
    change Dbar x = ⁅x, -a₀⁆
    rw [← hax, LieAlgebra.ad_apply, ← lie_skew a₀ x, lie_neg]
  let D' : RightLeibnizDerivation K (SemiDirect K S V) :=
    D - rightMulDeriv K (SemiDirect K S V) ⟨a, 0⟩
  have hD'_fst : ∀ p : SemiDirect K S V, (D' p).fst = 0 := fun p ↦ by
    have hp : p = ⟨p.fst, 0⟩ + ⟨0, p.snd⟩ := by ext <;> simp
    change (D p).fst - ⁅p, (⟨a, 0⟩ : SemiDirect K S V)⁆.fst = 0
    have h1 : (D p).fst = ⁅p.fst, a⁆ := by
      conv_lhs => rw [hp, map_add, SemiDirect.add_fst, hker_D p.snd, add_zero, hD_fst p.fst]
    rw [h1, SemiDirect.bracket_fst, sub_self]
  let θ : S →ₗ⁅K,S⁆ V :=
    { toFun := fun x ↦ (D' ⟨x, 0⟩).snd
      map_add' := fun x y ↦ by
        have hadd : (⟨x + y, 0⟩ : SemiDirect K S V) = ⟨x, 0⟩ + ⟨y, 0⟩ := by ext <;> simp
        change (D' ⟨x + y, 0⟩).snd = (D' ⟨x, 0⟩).snd + (D' ⟨y, 0⟩).snd
        rw [hadd, map_add, SemiDirect.add_snd]
      map_smul' := fun r x ↦ by
        have hsmul : (⟨r • x, 0⟩ : SemiDirect K S V) = r • ⟨x, 0⟩ := by ext <;> simp
        change (D' ⟨r • x, 0⟩).snd = r • (D' ⟨x, 0⟩).snd
        rw [hsmul, map_smul, SemiDirect.smul_snd]
      map_lie' := fun {x y} ↦ by
        have hbr : (⟨⁅x, y⁆, 0⟩ : SemiDirect K S V) =
            -⁅(⟨y, 0⟩ : SemiDirect K S V), ⟨x, 0⟩⁆ := by
          ext <;> simp [SemiDirect.rightAct_def, lie_skew]
        change (D' ⟨⁅x, y⁆, 0⟩).snd = ⁅x, (D' ⟨y, 0⟩).snd⁆
        rw [hbr, map_neg, SemiDirect.neg_snd, D'.map_lie, SemiDirect.add_snd,
          SemiDirect.bracket_snd, SemiDirect.bracket_snd, SemiDirect.rightAct_def,
          SemiDirect.rightAct_def]
        simp only [lie_zero, neg_zero, add_zero, neg_neg] }
  let π : V →ₗ⁅K,S⁆ V :=
    { toFun := fun v ↦ (D' ⟨0, v⟩).snd
      map_add' := fun v w ↦ by
        have hadd : (⟨0, v + w⟩ : SemiDirect K S V) = ⟨0, v⟩ + ⟨0, w⟩ := by ext <;> simp
        change (D' ⟨0, v + w⟩).snd = (D' ⟨0, v⟩).snd + (D' ⟨0, w⟩).snd
        rw [hadd, map_add, SemiDirect.add_snd]
      map_smul' := fun r v ↦ by
        have hsmul : (⟨0, r • v⟩ : SemiDirect K S V) = r • ⟨0, v⟩ := by ext <;> simp
        change (D' ⟨0, r • v⟩).snd = r • (D' ⟨0, v⟩).snd
        rw [hsmul, map_smul, SemiDirect.smul_snd]
      map_lie' := fun {x v} ↦ by
        have hbr : (⟨0, ⁅x, v⁆⟩ : SemiDirect K S V) =
            -⁅(⟨0, v⟩ : SemiDirect K S V), ⟨x, 0⟩⁆ := by
          ext <;> simp [SemiDirect.rightAct_def]
        change (D' ⟨0, ⁅x, v⁆⟩).snd = ⁅x, (D' ⟨0, v⟩).snd⁆
        have h0x : (D' ⟨x, 0⟩).fst = 0 := hD'_fst ⟨x, 0⟩
        rw [hbr, map_neg, SemiDirect.neg_snd, D'.map_lie, SemiDirect.add_snd,
          SemiDirect.bracket_snd, SemiDirect.bracket_snd, SemiDirect.rightAct_def,
          SemiDirect.rightAct_def, h0x, zero_lie, neg_zero, add_zero, neg_neg] }
  refine ⟨a, θ, π, ?_⟩
  ext p
  · change (D p).fst = ⁅p.fst, a⁆
    have hp : p = ⟨p.fst, 0⟩ + ⟨0, p.snd⟩ := by ext <;> simp
    conv_lhs => rw [hp, map_add, SemiDirect.add_fst, hker_D p.snd, add_zero, hD_fst p.fst]
  · change (D p).snd = -⁅a, p.snd⁆ + (D' ⟨p.fst, 0⟩).snd + (D' ⟨0, p.snd⟩).snd
    have hp : p = ⟨p.fst, 0⟩ + ⟨0, p.snd⟩ := by ext <;> simp
    have hD_eq : D p = D' p + ⁅p, (⟨a, 0⟩ : SemiDirect K S V)⁆ := by
      change D p = (D p - ⁅p, (⟨a, 0⟩ : SemiDirect K S V)⁆) + ⁅p, ⟨a, 0⟩⁆
      rw [sub_add_cancel]
    have hlin : (D' p).snd = (D' ⟨p.fst, 0⟩).snd + (D' ⟨0, p.snd⟩).snd := by
      conv_lhs => rw [hp, map_add, SemiDirect.add_snd]
    rw [hD_eq, SemiDirect.add_snd, hlin]
    simp only [SemiDirect.bracket_snd, SemiDirect.rightAct_def]
    abel

/-- Explicit decomposition for a finite product `V = ∀ k, V k` of `S`-modules: every global right
Leibniz derivation `D` of `SemiDirect K S (∀ k, V k)` splits into a right multiplication
`rightMulDeriv _ ⟨a, 0⟩`, componentwise cross-homomorphisms `θ k : S →ₗ⁅K,S⁆ V k`, and
inter-summand equivariant maps `π k j : V j →ₗ⁅K,S⁆ V k`. -/
theorem derivation_eq_rightMul_add_of_isSemisimple_pi
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥)
    (D : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k))) :
    ∃ (a : S) (θ : ∀ k, S →ₗ⁅K,S⁆ V k) (π : ∀ k j, V j →ₗ⁅K,S⁆ V k),
      ∀ (x : S) (v : ∀ k, V k) (q : κ),
        (D ⟨x, v⟩).fst = ⁅x, a⁆ ∧
        (D ⟨x, v⟩).snd q = -⁅a, v q⁆ + θ q x + by
          classical
          let _ : Fintype κ := Fintype.ofFinite κ
          exact ∑ j ∈ Finset.univ, π q j (v j) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨a, θ₀, π₀, rfl⟩ := exists_derivation_of_isSemisimple_semiDirect hV D
  let θ : ∀ k, S →ₗ⁅K,S⁆ V k := fun k ↦ (piLieModuleProj K S V k).comp θ₀
  let π : ∀ k j, V j →ₗ⁅K,S⁆ V k := fun k j ↦
    (piLieModuleProj K S V k).comp (π₀.comp (piLieModuleSingle K S V j))
  refine ⟨a, θ, π, fun x v q ↦ ⟨rfl, ?_⟩⟩
  simp only [semiDirectDerivOfParts_snd, Pi.add_apply, Pi.neg_apply, pi_lie_apply,
    LieModuleHom.comp_apply, piLieModuleProj_apply, piLieModuleSingle_apply, θ, π]
  have hv : v = ∑ j ∈ Finset.univ, Pi.single j (v j) := (Finset.univ_sum_single v).symm
  have hsum : π₀ v = ∑ j ∈ Finset.univ, π₀ (Pi.single j (v j)) := by
    calc
      π₀ v = π₀ (∑ j ∈ Finset.univ, Pi.single j (v j)) := congrArg π₀ hv
      _ = ∑ j ∈ Finset.univ, π₀ (Pi.single j (v j)) :=
        map_sum (π₀ : (∀ k, V k) →ₗ[K] (∀ k, V k)) (fun j ↦ Pi.single j (v j)) Finset.univ
  rw [hsum, Finset.sum_apply]

end SemiDirectDerivations

/-! ### Block projections `\Delta_{p,q}` and `\eqref{derres}` -/

section BlockProjections

section Defs

variable {K S : Type*} [Field K] [AddCommGroup S] [Module K S]
  {κ : Type*} [DecidableEq κ] {V : κ → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]

/-- The `(p, q)`-block projection `SemiDirect K S (V p) →ₗ[K] V q` of a linear endomorphism `Δ`
of `SemiDirect K S (∀ k, V k)`, defined by restricting to `S ⋉ V p` and projecting onto the
`q`-th summand of the module part. -/
@[expose] def deltaProj
    (Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)) (p q : κ) :
    SemiDirect K S (V p) →ₗ[K] V q where
  toFun z := (Δ ⟨z.fst, Pi.single p z.snd⟩).snd q
  map_add' z₁ z₂ := by
    change (Δ ⟨z₁.fst + z₂.fst, Pi.single p (z₁.snd + z₂.snd)⟩).snd q =
      (Δ ⟨z₁.fst, Pi.single p z₁.snd⟩).snd q + (Δ ⟨z₂.fst, Pi.single p z₂.snd⟩).snd q
    rw [Pi.single_add,
      show (⟨z₁.fst + z₂.fst, Pi.single p z₁.snd + Pi.single p z₂.snd⟩ :
        SemiDirect K S (∀ k, V k)) =
        ⟨z₁.fst, Pi.single p z₁.snd⟩ + ⟨z₂.fst, Pi.single p z₂.snd⟩ by ext <;> simp,
      map_add, SemiDirect.add_snd, Pi.add_apply]
  map_smul' r z := by
    change (Δ ⟨r • z.fst, Pi.single p (r • z.snd)⟩).snd q =
      r • (Δ ⟨z.fst, Pi.single p z.snd⟩).snd q
    rw [Pi.single_smul,
      show (⟨r • z.fst, r • Pi.single p z.snd⟩ : SemiDirect K S (∀ k, V k)) =
        r • ⟨z.fst, Pi.single p z.snd⟩ by ext <;> simp,
      map_smul, SemiDirect.smul_snd, Pi.smul_apply]

@[simp]
theorem deltaProj_apply (Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k))
    (p q : κ) (x : S) (v : V p) :
    deltaProj Δ p q ⟨x, v⟩ = (Δ ⟨x, Pi.single p v⟩).snd q := rfl

end Defs

section PointwiseFormula

variable {K S : Type*} [Field K] [CharZero K]
  [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
  {κ : Type*} [Finite κ] {V : κ → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
  [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]

/-- Pointwise block formula: at any `⟨x, v⟩ : SemiDirect K S (V p)`, a local derivation `Δ` on
`SemiDirect K S (∀ k, V k)` produces `a : S`, `θ : S →ₗ⁅K,S⁆ V q`, and `π : V p →ₗ⁅K,S⁆ V q` with
`deltaProj Δ p q ⟨x, v⟩ = (if p = q then -⁅a, v⁆ else 0) + θ x + π v`. Because `[v, a] = -⁅a, v⁆`
keeps `V p` invariant, the action term vanishes when `p ≠ q`. -/
theorem deltaProj_eq_of_local_pointwise
    [DecidableEq κ] (hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥)
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (p q : κ) (x : S) (v : V p) :
    ∃ (a : S) (θ : S →ₗ⁅K,S⁆ V q) (π : V p →ₗ⁅K,S⁆ V q),
      (Δ ⟨x, Pi.single p v⟩).fst = ⁅x, a⁆ ∧
      deltaProj Δ p q ⟨x, v⟩ =
        (if h : p = q then h ▸ (-⁅a, v⁆) else 0) + θ x + π v := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨D, hD⟩ := hΔ ⟨x, Pi.single p v⟩
  obtain ⟨a, θ', π', hDa⟩ := derivation_eq_rightMul_add_of_isSemisimple_pi hV D
  obtain ⟨hfst, hsnd⟩ := hDa x (Pi.single p v) q
  refine ⟨a, θ' q, π' q p, ?_, ?_⟩
  · have hDfst := congrArg SemiDirect.fst hD
    rw [hDfst, hfst]
  · have hDsnd := congrArg (fun u : SemiDirect K S (∀ k, V k) ↦ u.snd q) hD
    rw [deltaProj_apply, hDsnd, hsnd]
    have hact : -⁅a, Pi.single p v q⁆ = if h : p = q then h ▸ (-⁅a, v⁆) else 0 := by
      by_cases hpq : p = q
      · subst hpq; simp
      · have hnq : q ≠ p := fun h ↦ hpq h.symm
        simp [hpq, hnq]
    have hsum : (∑ j ∈ Finset.univ, π' q j (Pi.single p v j)) = π' q p v := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro j _ hjp
        simp [Pi.single_eq_of_ne hjp v]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    rw [hact, hsum]

end PointwiseFormula

section SchurReduction

variable {K S : Type*} [Field K]
  [LieRing S] [LieAlgebra K S]
  {M N : Type*}
  [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
  [AddCommGroup N] [Module K N] [LieRingModule S N] [LieModule K S N]

omit [LieModule K S N] in
/-- Over an algebraically closed field, every equivariant map between irreducible
finite-dimensional `S`-modules is a scalar multiple of any chosen isomorphism `e : M ≃ₗ⁅K,S⁆ N`. -/
theorem exists_scalar_of_lieModuleHom_of_isIrreducible
    [IsAlgClosed K] [FiniteDimensional K M]
    [LieModule.IsIrreducible K S M]
    (e : M ≃ₗ⁅K,S⁆ N) (π : M →ₗ⁅K,S⁆ N) :
    ∃ c : K, ∀ m : M, π m = c • e m := by
  let f : M →ₗ⁅K,S⁆ M := (e.symm : N →ₗ⁅K,S⁆ M).comp π
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_apply_eq_smul (K := K) (L := S) (M := M) f
  refine ⟨c, fun m ↦ ?_⟩
  have hm := congrArg e (hc m)
  simpa [f] using hm

omit [LieAlgebra K S] [LieModule K S M] [LieModule K S N] in
/-- Every `S`-module homomorphism between non-isomorphic irreducible `S`-modules vanishes. -/
theorem lieModuleHom_eq_zero_of_isEmpty_equiv
    [LieModule.IsIrreducible K S M] [LieModule.IsIrreducible K S N]
    (h : IsEmpty (M ≃ₗ⁅K,S⁆ N)) (π : M →ₗ⁅K,S⁆ N) :
    π = 0 :=
  TauCeti.LieModule.eq_zero_of_isEmpty_lieModuleEquiv h π

end SchurReduction

end BlockProjections

section ScalarAndMaxTrivHelpers

/-- Over any field `K`, if a `K`-linear map `T` agrees pointwise up to a point-dependent scalar
with a fixed `K`-linear map `L`, then `T = c • L` for a single global scalar `c : K`. -/
theorem exists_eq_smul_of_forall_exists_apply_eq_smul {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (T L : U →ₗ[K] W) (h : ∀ u : U, ∃ c : K, T u = c • L u) :
    ∃ c : K, T = c • L := by
  by_cases hL : L = 0
  · refine ⟨0, LinearMap.ext fun u ↦ ?_⟩
    obtain ⟨c, hc⟩ := h u
    simpa [hL] using hc
  · obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, L u₀ ≠ 0 := by
      by_contra! hall
      exact hL (LinearMap.ext hall)
    obtain ⟨c₀, hc₀⟩ := h u₀
    refine ⟨c₀, LinearMap.ext fun u ↦ ?_⟩
    by_cases hdep : ∃ r : K, L u = r • L u₀
    · obtain ⟨r, hr⟩ := hdep
      have hker : L (u - r • u₀) = 0 := by rw [map_sub, map_smul, hr, sub_self]
      obtain ⟨c', hc'⟩ := h (u - r • u₀)
      rw [hker, smul_zero, map_sub, map_smul, sub_eq_zero] at hc'
      rw [hc', hc₀, LinearMap.smul_apply, hr, smul_comm]
    · obtain ⟨c, hc⟩ := h u
      obtain ⟨c', hc'⟩ := h (u + u₀)
      have hsum : (c - c') • L u + (c₀ - c') • L u₀ = 0 := by
        have h1 : T (u + u₀) = T u + T u₀ := map_add T u u₀
        rw [hc', hc, hc₀, map_add, smul_add] at h1
        calc
          (c - c') • L u + (c₀ - c') • L u₀
              = (c • L u + c₀ • L u₀) - (c' • L u + c' • L u₀) := by
                simp only [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr h1.symm
      have hcc' : c = c' := by
        by_contra hne
        refine hdep ⟨-((c - c')⁻¹ * (c₀ - c')), ?_⟩
        have hinv : (c - c')⁻¹ • ((c - c') • L u + (c₀ - c') • L u₀) = 0 := by
          rw [hsum, smul_zero]
        rw [smul_add, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul,
          smul_smul] at hinv
        rw [eq_neg_of_add_eq_zero_left hinv, neg_smul]
      have hcc0' : c₀ = c' := by
        rw [hcc', sub_self, zero_smul, zero_add] at hsum
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hu₀)
      rw [hc, hcc', ← hcc0', LinearMap.smul_apply]

/-- A nontrivial irreducible `S`-module has trivial invariant submodule `maxTrivSubmodule`. -/
theorem maxTrivSubmodule_eq_bot_of_isIrreducible {K S M : Type*} [Field K]
    [LieRing S] [LieAlgebra K S] [AddCommGroup M] [Module K M]
    [LieRingModule S M] [LieModule K S M] [LieModule.IsIrreducible K S M]
    (hNtriv : ¬ LieModule.IsTrivial S M) :
    LieModule.maxTrivSubmodule K S M = ⊥ := by
  rcases eq_bot_or_eq_top (LieModule.maxTrivSubmodule K S M) with h | h
  · exact h
  · exfalso
    apply hNtriv
    refine ⟨fun s m ↦ ?_⟩
    have hm : m ∈ LieModule.maxTrivSubmodule K S M := h ▸ trivial
    exact (LieModule.mem_maxTrivSubmodule K S M m).mp hm s

/-- A product of nontrivial irreducible `S`-modules has trivial `maxTrivSubmodule`. -/
theorem maxTrivSubmodule_pi_eq_bot {K S κ : Type*} [Field K]
    [LieRing S] [LieAlgebra K S] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k)) :
    LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [LieSubmodule.mem_bot]
  funext k
  have hk : v k ∈ LieModule.maxTrivSubmodule K S (V k) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro s
    have hvs : (⁅s, v⁆ : ∀ j, V j) k = 0 :=
      congrFun ((LieModule.mem_maxTrivSubmodule K S _ _).mp hv s) k
    simpa using hvs
  rw [maxTrivSubmodule_eq_bot_of_isIrreducible (hNtriv k), LieSubmodule.mem_bot] at hk
  exact hk

end ScalarAndMaxTrivHelpers

end Papers.arxiv_2202_00305

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Brochard, "Independent sequences
   and freeness criteria", arXiv:2204.07006, https://arxiv.org/abs/2204.07006, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.001. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
public import TauCeti.CategoryTheory.Monoidal.Tor
public import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
public import TauCeti.RingTheory.Ideal.Cotangent.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
public import TauCeti.RingTheory.LocalRing.Module
public import TauCeti.RingTheory.LocalRing.Quotient
public import TauCeti.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Module.MinimalGenerators
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Logic.Small.Defs
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Torsion Ratio and Balanced Modules over Local Rings

This module formalizes the torsion ratio $t_A(M)$, the regular-case freeness criterion of
Calegari and Geraghty, the presentation and base-change properties of $t_A(M)$, the minimal
presentation characterization of partial maximal-ideal generation, and the formal power series
quotient example from Section 4 of Sylvain Brochard, *Independent sequences and freeness
criteria* (`arXiv:2204.07006`), in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_07006.TorResidue`, `Papers.arxiv_2204_07006.torResidueModule`,
  `Papers.arxiv_2204_07006.torResidueEquivTor`, `Papers.arxiv_2204_07006.torResidueFinrank`:
  canonical $\kappa(A)$-vector space structure and finite dimension on
  $\mathrm{Tor}_n^A(M, \kappa(A))$.
- `Papers.arxiv_2204_07006.torsionRatio`, `Papers.arxiv_2204_07006.IsBalancedModule`,
  `Papers.arxiv_2204_07006.free_iff_torsionRatio_eq_zero`: the torsion ratio
  $t_A(M) \in \mathbb{Q}$, balanced modules ($t_A(M) \le 1$), and the freeness characterization
  $t_A(M) = 0$.
- `Papers.arxiv_2204_07006.torOneResidueEquivQuotientKer`,
  `Papers.arxiv_2204_07006.torsionRatio_eq_spanFinrank_ker_div`: minimal presentation formula
  $\mathrm{Tor}_1^A(M, \kappa(A)) \simeq_{\kappa(A)} K / \mathfrak{m}_A K$ and
  $t_A(M) = \mu_A(K) / r$.
- `Papers.arxiv_2204_07006.free_of_regularLocalRing_of_torResidueFinrank_one_le_zero`:
  Calegari–Geraghty freeness criterion over regular local rings with $\dim A = \dim B + 1$.
- `Papers.arxiv_2204_07006.torsionRatio_quotient_le`,
  `Papers.arxiv_2204_07006.torsionRatio_le_quotient_of_maximalIdeal_sq_eq_bot`: behavior of
  the torsion ratio under base change to $A / I$ and under quotients $M / N$ when
  $\mathfrak{m}_A^2 = 0$.
- `Papers.arxiv_2204_07006.exists_matrix_sum_smul_of_ker_le_maximalIdeal_smul`,
  `Papers.arxiv_2204_07006.maximalIdeal_smul_eq_span_drop_iff_surjective`,
  `Papers.arxiv_2204_07006.mul_le_of_maximalIdeal_smul_eq_span_drop`,
  `Papers.arxiv_2204_07006.le_torsionRatio_of_maximalIdeal_smul_eq_span_drop`,
  `Papers.arxiv_2204_07006.torsionRatio_eq_iff_bijective`: minimal presentation characterization
  of $\mathfrak{m}_A M = (x_{\delta+1}, \dots, x_n) M$ and equality condition $t_A(M) = \delta$.
- `Papers.arxiv_2204_07006.torsionRatio_mvPowerSeries_quotient_maximalIdeal_pow`: for
  $A = k\llbracket X, Y \rrbracket$ and $n \ge 1$, $t_A(A / \mathfrak{m}_A^n) = n + 1$.

## Source correspondence

- Proposition 4.1:
  `free_of_regularLocalRing_of_torResidueFinrank_one_le_zero`.
- Definition 4.2 & Remark 4.3: `torsionRatio`, `IsBalancedModule`, `torsionRatio_nonneg`,
  `free_iff_torsionRatio_eq_zero`.
- Proposition 4.4: `torOneResidueEquivQuotientKer`,
  `torsionRatio_eq_spanFinrank_ker_div`.
- Proposition 4.5 & Proposition 4.6:
  `torsionRatio_quotient_le`, `torsionRatio_le_quotient_of_maximalIdeal_sq_eq_bot`.
- Lemma 4.7:
  `exists_matrix_sum_smul_of_ker_le_maximalIdeal_smul`,
  `maximalIdeal_smul_eq_span_drop_iff_surjective`, `mul_le_of_maximalIdeal_smul_eq_span_drop`,
  `le_torsionRatio_of_maximalIdeal_smul_eq_span_drop`, `torsionRatio_eq_iff_bijective`.
- Example 4.9: `torsionRatio_mvPowerSeries_quotient_maximalIdeal_pow`.

## Formalization Notes

None.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory IsLocalRing
open scoped TensorProduct Pointwise

namespace Papers.arxiv_2204_07006

universe u

/-! ### 1. Canonical residue-field vector space structure on `Tor` -/

section TorResidue

variable (A : Type u) [CommRing A] [IsLocalRing A]
variable (M : Type u) [AddCommGroup M] [Module A M]

/-- The $n$-th torsion module $\mathrm{Tor}_n^A(M, \kappa(A))$, computed by deriving the tensor
product in its first variable (`CategoryTheory.Tor'`). -/
abbrev TorResidue (n : ℕ) : ModuleCat.{u} A :=
  (((Tor' (ModuleCat.{u} A) n).obj (ModuleCat.of A M)).obj
    (ModuleCat.of A (ResidueField A)))

/-- Symmetry of tensor product gives a natural isomorphism between `Tor'` (deriving the first
variable) and `Tor` (deriving the second variable). -/
def torPrimeObjIsoTorObj (X Y : ModuleCat.{u} A) (n : ℕ) :
    (((Tor' (ModuleCat.{u} A) n).obj X).obj Y) ≅ (((Tor (ModuleCat.{u} A) n).obj Y).obj X) := by
  let e : (tensoringRight (ModuleCat.{u} A)).obj Y ≅ (tensoringLeft (ModuleCat.{u} A)).obj Y :=
    (BraidedCategory.tensorLeftIsoTensorRight Y).symm
  have h₁ : (NatTrans.leftDerived e.hom n).app X ≫ (NatTrans.leftDerived e.inv n).app X =
      𝟙 ((((tensoringRight (ModuleCat.{u} A)).obj Y).leftDerived n).obj X) := by
    rw [← NatTrans.comp_app, ← NatTrans.leftDerived_comp, e.hom_inv_id, NatTrans.leftDerived_id,
      NatTrans.id_app]
  have h₂ : (NatTrans.leftDerived e.inv n).app X ≫ (NatTrans.leftDerived e.hom n).app X =
      𝟙 ((((tensoringLeft (ModuleCat.{u} A)).obj Y).leftDerived n).obj X) := by
    rw [← NatTrans.comp_app, ← NatTrans.leftDerived_comp, e.inv_hom_id, NatTrans.leftDerived_id,
      NatTrans.id_app]
  exact { hom := (NatTrans.leftDerived e.hom n).app X, inv := (NatTrans.leftDerived e.inv n).app X,
          hom_inv_id := h₁, inv_hom_id := h₂ }

/-- Canonical $A$-linear equivalence between $\mathrm{Tor}'_n^A(M, \kappa(A))$ and
$\mathrm{Tor}_n^A(\kappa(A), M)$. -/
def torResidueEquivTor (n : ℕ) :
    TorResidue A M n ≃ₗ[A]
      (((Tor (ModuleCat.{u} A) n).obj (ModuleCat.of A (ResidueField A))).obj
        (ModuleCat.of A M)) :=
  (torPrimeObjIsoTorObj A (ModuleCat.of A M) (ModuleCat.of A (ResidueField A)) n).toLinearEquiv

/-- Every element of the maximal ideal $\mathfrak{m}_A$ annihilates $\mathrm{Tor}_n^A(M, \kappa(A))$
for all $n \ge 0$. -/
theorem smul_torResidue_eq_zero {a : A} (ha : a ∈ maximalIdeal A) (n : ℕ)
    (z : TorResidue A M n) : a • z = 0 := by
  let κ : ModuleCat.{u} A := ModuleCat.of A (ResidueField A)
  let P := projectiveResolution (ModuleCat.of A M)
  let F := (tensoringRight (ModuleCat.{u} A)).obj κ
  let C := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have haX (i : ℕ) (w : C.X i) : a • w = 0 := by
    induction w using TensorProduct.inductionOn with
    | tmul p c =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      have hac : a • (c : ResidueField A) = 0 := by
        rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff a).mpr ha, zero_mul]
      change p ⊗ₜ[A] (a • (c : ResidueField A)) = 0; rw [hac, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => rw [smul_add, h₁, h₂, add_zero]
  let z' : (F.leftDerived n).obj (ModuleCat.of A M) := z
  change a • z' = 0
  let e := (P.isoLeftDerivedObj F n).toLinearEquiv
  apply e.injective; rw [map_smul, map_zero]
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance (e z')
  rw [← hc]; change a • (C.homologyπ n).hom c = 0; rw [← map_smul]
  have hac : a • c = 0 :=
    ((ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance)
      (by change (C.iCycles n).hom (a • c) = (C.iCycles n).hom 0; rw [map_smul, map_zero, haX n])
  rw [hac, map_zero]

private theorem smul_torResidue_congr {r₁ r₂ : A} (h : residue A r₁ = residue A r₂) (n : ℕ)
    (z : TorResidue A M n) : r₁ • z = r₂ • z := by
  rw [← sub_eq_zero, ← sub_smul]
  exact smul_torResidue_eq_zero A M
    ((residue_eq_zero_iff _).mp (by rw [map_sub, h, sub_self])) n z

/-- Canonical $\kappa(A)$-vector space structure on $\mathrm{Tor}_n^A(M, \kappa(A))$, descending
from the $A$-module structure killed by $\mathfrak{m}_A$. -/
@[instance_reducible]
def torResidueModule (n : ℕ) : Module (ResidueField A) (TorResidue A M n) :=
  let lift : ResidueField A → A := Function.surjInv residue_surjective
  have hlift : ∀ c : ResidueField A, residue A (lift c) = c :=
    Function.surjInv_eq residue_surjective
  { smul := fun c z ↦ lift c • z
    one_smul := fun z ↦ (smul_torResidue_congr A M
      ((hlift 1).trans (map_one (residue A)).symm) n z).trans (one_smul A z)
    mul_smul := fun c₁ c₂ z ↦ (smul_torResidue_congr A M
      ((hlift (c₁ * c₂)).trans (by rw [map_mul, hlift, hlift])) n z).trans (mul_smul _ _ z)
    smul_zero := fun c ↦ smul_zero (lift c)
    smul_add := fun c x y ↦ smul_add (lift c) x y
    add_smul := fun c₁ c₂ z ↦ (smul_torResidue_congr A M
      ((hlift (c₁ + c₂)).trans (by rw [map_add, hlift, hlift])) n z).trans (add_smul _ _ z)
    zero_smul := fun z ↦ (smul_torResidue_congr A M
      ((hlift 0).trans (map_zero (residue A)).symm) n z).trans (zero_smul A z) }

attribute [local instance] torResidueModule

/-- Scalar tower compatibility between $A$ and $\kappa(A)$ on $\mathrm{Tor}_n^A(M, \kappa(A))$. -/
scoped instance torResidueIsScalarTower (n : ℕ) :
    IsScalarTower A (ResidueField A) (TorResidue A M n) where
  smul_assoc r c z := by
    let lift : ResidueField A → A := Function.surjInv residue_surjective
    have hlift : ∀ d : ResidueField A, residue A (lift d) = d :=
      Function.surjInv_eq residue_surjective
    change lift (r • c) • z = r • lift c • z
    refine (smul_torResidue_congr A M ?_ n z).trans (mul_smul r (lift c) z)
    rw [hlift, Algebra.smul_def, ResidueField.algebraMap_eq, map_mul, hlift]

/-- Evaluating a residue scalar `residue A r` on `TorResidue A M n` agrees with `r • z`. -/
@[scoped simp, scoped grind =]
theorem residue_smul_torResidue (r : A) (n : ℕ) (z : TorResidue A M n) :
    residue A r • z = r • z := by
  rw [← ResidueField.algebraMap_eq, algebraMap_smul]

/-- Canonical $\kappa(A)$-linear equivalence
$\mathrm{Tor}_0^A(M, \kappa(A)) \simeq_{\kappa(A)} \kappa(A) \otimes_A M$. -/
def torZeroResidueEquivTensor :
    TorResidue A M 0 ≃ₗ[ResidueField A] (ResidueField A ⊗[A] M) := by
  have : PreservesColimitsOfSize.{0, 0}
      ((tensoringLeft (ModuleCat.{u} A)).obj (ModuleCat.of A (ResidueField A))) :=
    (ihom.adjunction (ModuleCat.of A (ResidueField A))).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits
      ((tensoringLeft (ModuleCat.{u} A)).obj (ModuleCat.of A (ResidueField A))) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  exact ((torResidueEquivTor A M 0).trans
    (((Functor.leftDerivedZeroIsoSelf
      ((tensoringLeft (ModuleCat.{u} A)).obj (ModuleCat.of A (ResidueField A)))).app
      (ModuleCat.of A M)).toLinearEquiv)).extendScalarsOfSurjective residue_surjective

/-- Canonical $\kappa(A)$-module structure on $M \⧸ \mathfrak{m}_A M$. -/
@[instance_reducible]
def quotientMaximalIdealSmulModule :
    Module (ResidueField A) (M ⧸ (maximalIdeal A • (⊤ : Submodule A M))) :=
  inferInstanceAs (Module (A ⧸ maximalIdeal A) (M ⧸ (maximalIdeal A • (⊤ : Submodule A M))))

attribute [local instance] quotientMaximalIdealSmulModule

/-- Scalar tower compatibility between $A$ and $\kappa(A)$ on $M \⧸ \mathfrak{m}_A M$. -/
scoped instance quotientMaximalIdealSmulIsScalarTower :
    IsScalarTower A (ResidueField A) (M ⧸ (maximalIdeal A • (⊤ : Submodule A M))) :=
  inferInstanceAs (IsScalarTower A (A ⧸ maximalIdeal A)
    (M ⧸ (maximalIdeal A • (⊤ : Submodule A M))))

/-- Evaluating a residue scalar `residue A r` on $M \⧸ \mathfrak{m}_A M$ agrees with `r • x`. -/
@[scoped simp, scoped grind =]
theorem residue_smul_quotientMaximalIdeal (r : A)
    (x : M ⧸ (maximalIdeal A • (⊤ : Submodule A M))) : residue A r • x = r • x := by
  rw [← ResidueField.algebraMap_eq, algebraMap_smul]

/-- Canonical $\kappa(A)$-linear equivalence
$\kappa(A) \otimes_A M \simeq_{\kappa(A)} M \⧸ \mathfrak{m}_A M$. -/
def residueTensorEquivQuotient :
    (ResidueField A ⊗[A] M) ≃ₗ[ResidueField A] (M ⧸ (maximalIdeal A • (⊤ : Submodule A M))) :=
  have eR : ResidueField A ≃ₗ[A] (A ⧸ maximalIdeal A) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ((eR.rTensor M).trans (TensorProduct.quotTensorEquivQuotSMul M
    (maximalIdeal A))).extendScalarsOfSurjective residue_surjective

/-- Canonical $\kappa(A)$-linear equivalence
$\mathrm{Tor}_0^A(M, \kappa(A)) \simeq_{\kappa(A)} M \⧸ \mathfrak{m}_A M$. -/
def torZeroResidueEquivQuotient :
    TorResidue A M 0 ≃ₗ[ResidueField A] (M ⧸ (maximalIdeal A • (⊤ : Submodule A M))) :=
  (torZeroResidueEquivTensor A M).trans (residueTensorEquivQuotient A M)

/-- Over a Noetherian local ring $A$, if $M$ is a finite $A$-module, then every
$\mathrm{Tor}_n^A(M, \kappa(A))$ is finite-dimensional over $\kappa(A)$. -/
scoped instance torResidue_finite [IsNoetherianRing A] [Module.Finite A M] (n : ℕ) :
    Module.Finite (ResidueField A) (TorResidue A M n) := by
  suffices hA : Module.Finite A (TorResidue A M n) from
    Module.Finite.of_restrictScalars_finite A (ResidueField A) (TorResidue A M n)
  let U : FGModuleCat.{u} A ⥤ ModuleCat.{u} A := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  have : U.PreservesProjectiveObjects :=
    { projective_obj := fun {X} _ ↦ by
        have hP : Module.Projective A X.obj := FGModuleCat.moduleProjective_of_projective X
        exact @ModuleCat.projective_of_categoryTheory_projective A _ X.obj hP }
  let Pfg : ProjectiveResolution (FGModuleCat.of A M) := projectiveResolution (FGModuleCat.of A M)
  let P : ProjectiveResolution (ModuleCat.of A M) := U.mapProjectiveResolution Pfg
  let F := (tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (ResidueField A))
  let C := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have hXn : Module.Finite A (C.X n) := by
    have : Module.Finite A (Pfg.complex.X n) := inferInstance
    change Module.Finite A ((Pfg.complex.X n).obj ⊗[A] ResidueField A)
    exact Module.Finite.tensorProduct A (Pfg.complex.X n).obj (ResidueField A)
  have : IsNoetherian A (C.X n) := isNoetherian_of_isNoetherianRing_of_finite A (C.X n)
  have : IsNoetherian A (C.cycles n) :=
    isNoetherian_of_injective (C.iCycles n).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : Module.Finite A (C.cycles n) := Module.IsNoetherian.finite A (C.cycles n)
  have hHom : Module.Finite A ((HomologicalComplex.homologyFunctor (ModuleCat.{u} A)
      (ComplexShape.down ℕ) n).obj C) :=
    Module.Finite.of_surjective (C.homologyπ n).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact Module.Finite.equiv (P.isoLeftDerivedObj F n).toLinearEquiv.symm

/-- Dimension $\dim_{\kappa(A)} \mathrm{Tor}_n^A(M, \kappa(A))$ over the residue field
$\kappa(A)$. -/
def torResidueFinrank (n : ℕ) : ℕ :=
  Module.finrank (ResidueField A) (TorResidue A M n)

/-- Definitional unfolding of `torResidueFinrank`. -/
theorem torResidueFinrank_def (n : ℕ) :
    torResidueFinrank A M n = Module.finrank (ResidueField A) (TorResidue A M n) := by rfl

/-- The degree-zero torsion dimension equals $\dim_{\kappa(A)}(\kappa(A) \otimes_A M)$. -/
@[simp, grind =]
theorem torResidueFinrank_zero_eq_finrank_tensor :
    torResidueFinrank A M 0 = Module.finrank (ResidueField A) (ResidueField A ⊗[A] M) :=
  (torZeroResidueEquivTensor A M).finrank_eq

/-- For a finite module $M$ over a local ring $A$, $\dim_{\kappa(A)} \mathrm{Tor}_0^A(M, \kappa(A))$
equals the minimal number of generators $\mu_A(M)$. -/
theorem torResidueFinrank_zero_eq_spanFinrank [Module.Finite A M] :
    torResidueFinrank A M 0 = (⊤ : Submodule A M).spanFinrank := by
  have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
  rw [torResidueFinrank_zero_eq_finrank_tensor,
    ← (Submodule.topEquiv.baseChange (R := A) (ResidueField A)).finrank_eq,
    Module.finrank_eq_spanFinrank_of_free,
    TensorProduct.spanFinrank_top_eq_of_residueField _ Module.Finite.fg_top]

end TorResidue

/-! ### 2. Minimal presentation of $\mathrm{Tor}_1$, torsion ratio, and regular-case freeness -/

section TorsionRatio

attribute [local instance] torResidueModule quotientMaximalIdealSmulModule

/-- When a surjective map $f : P \to M$ from a module satisfies
$\ker f \subseteq \mathfrak{m}_A P$, the induced map
$\kappa(A) \otimes_A \ker f \to \kappa(A) \otimes_A P$ is zero. -/
theorem baseChange_ker_subtype_eq_zero_of_ker_le_maximalIdeal_smul
    {A : Type*} [CommRing A] [IsLocalRing A]
    {P : Type*} [AddCommGroup P] [Module A P]
    {M : Type*} [AddCommGroup M] [Module A M]
    (f : P →ₗ[A] M) (hker : LinearMap.ker f ≤ maximalIdeal A • ⊤) :
    have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
    (LinearMap.ker f).subtype.baseChange (ResidueField A) = 0 := by
  have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
  refine LinearMap.ext fun z ↦ ?_; rw [LinearMap.zero_apply]
  induction z using TensorProduct.inductionOn with
  | tmul c k =>
    change c ⊗ₜ[A] (k : P) = 0
    refine Submodule.smul_induction_on (hker k.2) (fun a ha p _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · have hac : a • c = 0 := by
        rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff a).mpr ha, zero_mul]
      rw [← TensorProduct.smul_tmul a c p, hac, TensorProduct.zero_tmul]
    · rw [TensorProduct.tmul_add, hx, hy, add_zero]
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]

section Presentation

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {P M : Type u} [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]

/-- For a presentation $0 \to K \to P \xrightarrow{f} M \to 0$ with $P$ projective over $A$,
$\mathrm{Tor}_1^A(M, \kappa(A))$ is canonically $\kappa(A)$-linearly isomorphic to the kernel of
$\kappa(A) \otimes_A K \to \kappa(A) \otimes_A P$. -/
def torOneResidueEquivKerLTensor [Module.Projective A P] (f : P →ₗ[A] M)
    (hf : Function.Surjective f) :
    have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
    TorResidue A M 1 ≃ₗ[ResidueField A]
      LinearMap.ker ((LinearMap.ker f).subtype.baseChange (ResidueField A)) := by
  have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
  have hPproj : Projective (ModuleCat.of A P) :=
    ModuleCat.projective_of_categoryTheory_projective _
  let R := CategoryTheory.projectiveResolution (ModuleCat.of A (LinearMap.ker f))
  let p : R.complex.X 0 ⟶ ModuleCat.of A (LinearMap.ker f) :=
    R.π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom
  have hp : R.complex.d 1 0 ≫ p = 0 := by
    simp only [p, ← Category.assoc, R.complex_d_comp_π_f_zero, zero_comp]
  have hp_surj : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).1 inferInstance
  have hR_exact : Function.Exact (R.complex.d 1 0).hom p.hom := fun x ↦ by
    rw [Set.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ ConcreteCategory.congr_hom hp y⟩
    have hx' : R.π.f 0 x = 0 := by
      apply (ModuleCat.mono_iff_injective (HomologicalComplex.singleObjXSelf _ 0 _).hom).1
        inferInstance
      exact hx
    exact (ShortComplex.moduleCat_exact_iff _).1 R.exact₀ x hx'
  let d₁₀ : R.complex.X 0 ⟶ ModuleCat.of A P := p ≫ ModuleCat.ofHom (LinearMap.ker f).subtype
  have hd₁₀ : R.complex.d 1 0 ≫ d₁₀ = 0 := by
    dsimp only [d₁₀]; rw [← Category.assoc, hp, zero_comp]
  let K := R.complex.augment d₁₀ hd₁₀
  let q : K.X 0 ⟶ ModuleCat.of A M := ModuleCat.ofHom f
  have hq : K.d 1 0 ≫ q = 0 := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (p x).property)
  let KProj : ProjectiveResolution (ModuleCat.of A M) :=
    { complex := K, projective := fun | 0 => hPproj | n + 1 => R.projective n,
      π := (ChainComplex.toSingle₀Equiv K _).symm ⟨q, hq⟩,
      quasiIso := ⟨fun
        | 0 => by
          rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
          · dsimp; simp only [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
            refine ⟨(ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ?_,
              (ModuleCat.epi_iff_surjective _).2 hf⟩
            obtain ⟨y, hy⟩ := hp_surj ⟨x, hx⟩; exact ⟨y, congrArg Subtype.val hy⟩
          all_goals rfl
        | n + 1 => by
          rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
            HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n (by simp) (by simp)]
          cases n with
          | zero =>
            exact (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
              (hR_exact x).mp (Subtype.val_injective hx)
          | succ n => exact R.exact_succ n⟩ }
  let κ : ModuleCat.{u} A := ModuleCat.of A (ResidueField A)
  let F := (tensoringLeft (ModuleCat.{u} A)).obj κ
  let C := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  have hm : (ComplexShape.down ℕ).next 1 = 0 := by simp
  have hp2 : (ComplexShape.down ℕ).prev 1 = 2 := by simp
  let πH : LinearMap.ker (C.d 1 0).hom →ₗ[A] C.homology 1 := C.moduleCatKerHomologyClass hm
  let TargetSub : Submodule A (ResidueField A ⊗[A] LinearMap.ker f) :=
    (LinearMap.ker ((LinearMap.ker f).subtype.baseChange (ResidueField A))).restrictScalars A
  let ψ₀ : C.X 1 →ₗ[A] (ResidueField A ⊗[A] LinearMap.ker f) := p.hom.lTensor (ResidueField A)
  have hψ₀_surj : Function.Surjective ψ₀ := p.hom.lTensor_surjective (ResidueField A) hp_surj
  have hd10_eq : (C.d 1 0).hom = ((LinearMap.ker f).subtype.lTensor (ResidueField A)) ∘ₗ ψ₀ := by
    change (κ ◁ d₁₀).hom = _; rw [whiskerLeft_comp, ModuleCat.hom_comp]; rfl
  let ψ : LinearMap.ker (C.d 1 0).hom →ₗ[A] TargetSub :=
    (ψ₀ ∘ₗ (LinearMap.ker (C.d 1 0).hom).subtype).codRestrict TargetSub fun z ↦ by
      change ((LinearMap.ker f).subtype.lTensor (ResidueField A)) (ψ₀ z.1) = 0
      rw [← LinearMap.comp_apply, ← hd10_eq]; exact z.2
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := hψ₀_surj y.1
    have h0 : (((LinearMap.ker f).subtype.lTensor (ResidueField A)) ∘ₗ ψ₀) x = 0 := by
      rw [LinearMap.comp_apply, hx]; exact y.2
    exact ⟨⟨x, LinearMap.mem_ker.mpr ((LinearMap.congr_fun hd10_eq x).trans h0)⟩, Subtype.ext hx⟩
  have hker_eq : LinearMap.ker πH = LinearMap.ker ψ := by
    ext z; dsimp only [πH]
    rw [LinearMap.exact_iff.mp (C.exact_inclusion_moduleCatKerHomologyClass hm hp2),
      LinearMap.mem_range]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨⟨_, y, rfl⟩, hzy⟩
      rw [LinearMap.mem_ker]; ext1; change ψ₀ z.1 = 0; rw [← congrArg Subtype.val hzy]
      exact (lTensor_exact (ResidueField A) hR_exact hp_surj _).mpr ⟨y, rfl⟩
    · obtain ⟨y, hy⟩ := (lTensor_exact (ResidueField A) hR_exact hp_surj z.1).mp
        (congrArg Subtype.val hz)
      exact ⟨⟨(C.d 2 1).hom y, y, rfl⟩, Subtype.ext hy⟩
  let eHom : C.homology 1 ≃ₗ[A]
      LinearMap.ker ((LinearMap.ker f).subtype.baseChange (ResidueField A)) :=
    (πH.quotKerEquivOfSurjective (C.moduleCatKerHomologyClass_surjective hm)).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker_eq).trans (ψ.quotKerEquivOfSurjective hψ_surj))
  exact (((torResidueEquivTor A M 1).trans (KProj.isoLeftDerivedObj F 1).toLinearEquiv).trans
    eHom).extendScalarsOfSurjective residue_surjective

/-- **Minimal presentation computation of $\mathrm{Tor}_1$**: for a surjective map
$f : P \to M$ from a projective $A$-module with $K = \ker f \subseteq \mathfrak{m}_A P$,
$\mathrm{Tor}_1^A(M, \kappa(A)) \simeq_{\kappa(A)} \kappa(A) \otimes_A K$. -/
def torOneResidueEquivTensorKer [Module.Projective A P] (f : P →ₗ[A] M)
    (hf : Function.Surjective f) (hker : LinearMap.ker f ≤ maximalIdeal A • ⊤) :
    TorResidue A M 1 ≃ₗ[ResidueField A] (ResidueField A ⊗[A] LinearMap.ker f) := by
  have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
  exact (torOneResidueEquivKerLTensor f hf).trans (LinearEquiv.ofTop _ (by
    rw [baseChange_ker_subtype_eq_zero_of_ker_le_maximalIdeal_smul f hker, LinearMap.ker_zero]))

/-- **Minimal presentation computation of $\mathrm{Tor}_1$ modulo $\mathfrak{m}_A$**: for a
surjective map $f : P \to M$ from a projective $A$-module with
$K = \ker f \subseteq \mathfrak{m}_A P$,
$\mathrm{Tor}_1^A(M, \kappa(A)) \simeq_{\kappa(A)} K \⧸ \mathfrak{m}_A K$. -/
def torOneResidueEquivQuotientKer [Module.Projective A P] (f : P →ₗ[A] M)
    (hf : Function.Surjective f) (hker : LinearMap.ker f ≤ maximalIdeal A • ⊤) :
    TorResidue A M 1 ≃ₗ[ResidueField A]
      (LinearMap.ker f ⧸ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker f)))) :=
  (torOneResidueEquivTensorKer f hf hker).trans (residueTensorEquivQuotient A (LinearMap.ker f))

/-- Dimension formula $\dim_{\kappa(A)} \mathrm{Tor}_1^A(M, \kappa(A)) = \mu_A(\ker f)$ for a
minimal projective cover $f : P \to M$ over a Noetherian local ring $A$. -/
theorem torResidueFinrank_one_eq_spanFinrank_ker [IsNoetherianRing A] [Module.Finite A P]
    [Module.Projective A P] (f : P →ₗ[A] M) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ maximalIdeal A • ⊤) :
    torResidueFinrank A M 1 = (⊤ : Submodule A (LinearMap.ker f)).spanFinrank := by
  have : Module.Finite A (LinearMap.ker f) := Module.IsNoetherian.finite A (LinearMap.ker f)
  rw [torResidueFinrank_def, (torOneResidueEquivTensorKer f hf hker).finrank_eq,
    ← torResidueFinrank_zero_eq_finrank_tensor A (LinearMap.ker f),
    torResidueFinrank_zero_eq_spanFinrank A (LinearMap.ker f)]

/-- Over a Noetherian local ring $A$, a finite module $M$ is free if and only if
$\mathrm{Tor}_1^A(M, \kappa(A)) = 0$. -/
theorem free_iff_subsingleton_torResidue_one [IsNoetherianRing A] [Module.Finite A M] :
    Module.Free A M ↔ Subsingleton (TorResidue A M 1) := by
  have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
  refine ⟨fun _ ↦ ?_, fun hsub ↦ ?_⟩
  · have : Projective (ModuleCat.of A M) :=
      ModuleCat.projective_of_free (Module.Free.chooseBasis A M)
    exact ModuleCat.subsingleton_of_isZero (isZero_Tor'_succ_of_projective (ModuleCat.{u} A)
      (ModuleCat.of A M) (ModuleCat.of A (ResidueField A)) 0)
  · obtain ⟨f, hf, _⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
    have : Module.Finite A (LinearMap.ker f) := Module.IsNoetherian.finite A (LinearMap.ker f)
    have hinj : Function.Injective ((LinearMap.ker f).subtype.lTensor (ResidueField A)) := by
      rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.ker_eq_bot,
        ← Submodule.subsingleton_iff_eq_bot]
      exact (torOneResidueEquivKerLTensor f hf).toEquiv.subsingleton_congr.mp hsub
    exact Module.free_of_lTensor_residueField_injective (LinearMap.ker f).subtype f hf
      (LinearMap.exact_subtype_ker_map f) hinj

end Presentation

section RatioAndBalanced

variable (A : Type u) [CommRing A] [IsLocalRing A]
variable (M : Type u) [AddCommGroup M] [Module A M]

private theorem torResidueFinrank_zero_pos [Module.Finite A M] [Nontrivial M] :
    0 < torResidueFinrank A M 0 := by
  rw [torResidueFinrank_zero_eq_finrank_tensor]
  have : Nontrivial (ResidueField A ⊗[A] M) :=
    not_subsingleton_iff_nontrivial.mp
      (mt IsLocalRing.subsingleton_tensorProduct.mp (not_subsingleton M))
  exact Module.finrank_pos

/-- The **torsion ratio** $t_A(M) = \frac{\dim_{\kappa(A)} \mathrm{Tor}_1^A(M, \kappa(A))}
{\dim_{\kappa(A)} \mathrm{Tor}_0^A(M, \kappa(A))} \in \mathbb{Q}$ of an $A$-module $M$. When
$M = 0$ (so $\mathrm{Tor}_0^A(M, \kappa(A)) = 0$), the denominator vanishes and $t_A(M) = 0$ by
convention in $\mathbb{Q}$. -/
def torsionRatio : ℚ :=
  (torResidueFinrank A M 1 : ℚ) / (torResidueFinrank A M 0 : ℚ)

/-- Definitional unfolding of `torsionRatio`. -/
theorem torsionRatio_def :
    torsionRatio A M = (torResidueFinrank A M 1 : ℚ) / (torResidueFinrank A M 0 : ℚ) := by rfl

/-- An $A$-module $M$ is **balanced** if $t_A(M) \le 1$. -/
def IsBalancedModule : Prop :=
  torsionRatio A M ≤ 1

/-- Definitional unfolding of `IsBalancedModule`. -/
@[simp, grind =]
theorem isBalancedModule_iff :
    IsBalancedModule A M ↔ torsionRatio A M ≤ 1 := Iff.rfl

/-- Equivalent inequality characterization of balanced modules without division:
$\dim_{\kappa(A)} \mathrm{Tor}_1^A(M, \kappa(A)) \le
\dim_{\kappa(A)} \mathrm{Tor}_0^A(M, \kappa(A))$ when $M$ is nontrivial and finite. -/
theorem isBalancedModule_iff_torResidueFinrank_le [Module.Finite A M] [Nontrivial M] :
    IsBalancedModule A M ↔ torResidueFinrank A M 1 ≤ torResidueFinrank A M 0 := by
  rw [isBalancedModule_iff, torsionRatio_def,
    div_le_one (Nat.cast_pos.mpr (torResidueFinrank_zero_pos A M)), Nat.cast_le]

/-- The torsion ratio $t_A(M)$ is always non-negative. -/
theorem torsionRatio_nonneg : 0 ≤ torsionRatio A M := by rw [torsionRatio_def]; positivity

/-- When $M = 0$, $t_A(M) = 0$. -/
@[simp]
theorem torsionRatio_of_subsingleton [Subsingleton M] : torsionRatio A M = 0 := by
  have : Subsingleton (ResidueField A ⊗[A] M) :=
    (IsLocalRing.subsingleton_tensorProduct (R := A) (M := M)).mpr inferInstance
  have h0 : torResidueFinrank A M 0 = 0 := by
    rw [torResidueFinrank_zero_eq_finrank_tensor]; exact Module.finrank_zero_of_subsingleton
  rw [torsionRatio_def, h0, Nat.cast_zero, div_zero]

/-- Over a Noetherian local ring $A$, a finite module $M$ is free over $A$ if and only if
$t_A(M) = 0$. -/
theorem free_iff_torsionRatio_eq_zero [IsNoetherianRing A] [Module.Finite A M] :
    Module.Free A M ↔ torsionRatio A M = 0 := by
  by_cases hsub : Subsingleton M
  · exact ⟨fun _ ↦ torsionRatio_of_subsingleton A M, fun _ ↦ Module.Free.of_subsingleton A M⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hneQ : (torResidueFinrank A M 0 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (torResidueFinrank_zero_pos A M).ne'
    rw [free_iff_subsingleton_torResidue_one (A := A) (M := M), torsionRatio_def, div_eq_zero_iff]
    refine ⟨fun _ ↦ Or.inl (Nat.cast_eq_zero.mpr Module.finrank_zero_of_subsingleton), fun h ↦ ?_⟩
    exact h.elim (fun h1 ↦ Module.finrank_zero_iff.mp (Nat.cast_eq_zero.mp h1))
      (fun h0 ↦ (hneQ h0).elim)

/-- **Minimal presentation formula for the torsion ratio**: if
$0 \to K \to A^r \xrightarrow{f} M \to 0$ is a minimal free presentation of a finite module $M$
over a Noetherian local ring $A$ (meaning $f$ is surjective and
$K = \ker f \subseteq \mathfrak{m}_A A^r$), then
$\dim_{\kappa(A)} \mathrm{Tor}_0^A(M, \kappa(A)) = r$ and $t_A(M) = \mu_A(K) / r$. -/
theorem torsionRatio_eq_spanFinrank_ker_div [IsNoetherianRing A] {r : ℕ}
    (f : (Fin r → A) →ₗ[A] M) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ maximalIdeal A • ⊤) :
    torResidueFinrank A M 0 = r ∧
      torsionRatio A M = ((⊤ : Submodule A (LinearMap.ker f)).spanFinrank : ℚ) / (r : ℚ) := by
  have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
  have : Module.Finite A M := Module.Finite.of_surjective f hf
  have hr : torResidueFinrank A M 0 = r := by
    rw [torResidueFinrank_zero_eq_finrank_tensor]
    let fbar := f.baseChange (ResidueField A)
    have hfbar_ker : LinearMap.ker fbar = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
      obtain ⟨y, hy⟩ := (lTensor_exact (ResidueField A) (LinearMap.exact_subtype_ker_map f) hf z).mp
        hz
      change (LinearMap.ker f).subtype.baseChange (ResidueField A) y = z at hy
      rw [← hy, baseChange_ker_subtype_eq_zero_of_ker_le_maximalIdeal_smul f hker]; rfl
    let e := LinearEquiv.ofBijective fbar
      ⟨LinearMap.ker_eq_bot.mp hfbar_ker, f.lTensor_surjective (ResidueField A) hf⟩
    rw [← e.finrank_eq, Module.finrank_tensorProduct, Module.finrank_self, Module.finrank_fin_fun,
      one_mul]
  exact ⟨hr, by rw [torsionRatio_def, hr, torResidueFinrank_one_eq_spanFinrank_ker f hf hker]⟩

end RatioAndBalanced

section RegularCase

universe v in
/-- **Calegari–Geraghty freeness criterion in the regular case**: let $A \to B$ be a local
morphism of regular local rings such that $\dim A = \dim B + 1$, and let $M$ be a $B$-module of
finite type over $A$ such that
$\dim_{\kappa(A)} \mathrm{Tor}_1^A(M, \kappa(A)) \le
\dim_{\kappa(A)} \mathrm{Tor}_0^A(M, \kappa(A))$ (equivalently $t_A(M) \le 1$, i.e. $M$ is balanced
over $A$). Then $M$ is free over $B$. -/
theorem free_of_regularLocalRing_of_torResidueFinrank_one_le_zero
    (A : Type u) (B : Type v) (M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [IsRegularLocalRing A] [IsRegularLocalRing B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite A M]
    (hdim : ringKrullDim A = ringKrullDim B + 1)
    (hbal : torResidueFinrank A M 1 ≤ torResidueFinrank A M 0) :
    Module.Free B M := by
  have : Module.Finite B M := Module.Finite.of_restrictScalars_finite A B M
  by_cases hsub : Subsingleton M
  · exact Module.Free.of_subsingleton B M
  rw [not_subsingleton_iff_nontrivial] at hsub
  have : IsDomain A := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ringKrullDim B = m :=
    ⟨(maximalIdeal B).spanFinrank, (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm⟩
  have hmA : ringKrullDim A = (m + 1 : ℕ) := by rw [hdim, hm]; norm_cast
  -- Step 1: Minimal presentation `A^d →[g] A^d →[f] M → 0` over `A`.
  set d := Module.finrank (ResidueField A) (ResidueField A ⊗[A] M)
  obtain ⟨f, hf, hker⟩ : ∃ f : (Fin d → A) →ₗ[A] M,
      Function.Surjective f ∧ LinearMap.ker f ≤ maximalIdeal A • ⊤ :=
    TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
  have hd0 : torResidueFinrank A M 0 = d := torResidueFinrank_zero_eq_finrank_tensor A M
  have : Module.Finite A (LinearMap.ker f) := Module.IsNoetherian.finite A (LinearMap.ker f)
  have hspanK : (⊤ : Submodule A (LinearMap.ker f)).spanFinrank ≤ d := by
    rwa [← torResidueFinrank_one_eq_spanFinrank_ker f hf hker, ← hd0]
  obtain ⟨v, hv⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (Module.Finite.fg_top (R := A) (M := LinearMap.ker f)) d).mp hspanK
  let g0 : (Fin d → A) →ₗ[A] LinearMap.ker f := Fintype.linearCombination A v
  have hg0 : Function.Surjective g0 := by
    rwa [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  let g : (Fin d → A) →ₗ[A] (Fin d → A) := (LinearMap.ker f).subtype ∘ₗ g0
  have hfg : LinearMap.ker f = LinearMap.range g := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hg0, Submodule.map_top,
      Submodule.range_subtype]
  -- Step 2: `B ⧸ Ann_B(M)` embeds into `End_A(M)`, hence is module-finite (and integral) over `A`.
  let IB := Module.annihilator B M; let IA := Module.annihilator A M
  let Bbar := B ⧸ IB; let Abar := A ⧸ IA
  let toEnd : B →ₗ[A] (M →ₗ[A] M) :=
    { toFun := fun b ↦
        { toFun := fun x ↦ b • x, map_add' := smul_add b, map_smul' := fun a x ↦ smul_comm b a x }
      map_add' := fun b₁ b₂ ↦ by ext x; exact add_smul b₁ b₂ x
      map_smul' := fun a b ↦ by ext x; exact smul_assoc a b x }
  have hkerEnd : LinearMap.ker toEnd = IB.restrictScalars A := by
    ext b; simp [toEnd, IB, Module.mem_annihilator, LinearMap.ext_iff]
  let embEnd : Bbar →ₗ[A] (M →ₗ[A] M) := (IB.restrictScalars A).liftQ toEnd hkerEnd.ge
  have hembInj : Function.Injective embEnd :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ hkerEnd.ge hkerEnd.le)
  have : IsNoetherian A Bbar := isNoetherian_of_injective embEnd hembInj
  have : Module.Finite A Bbar := Module.IsNoetherian.finite A Bbar
  have hcomap : IB.comap (algebraMap A B) = IA := by
    ext a; simp [IB, IA, Module.mem_annihilator, algebraMap_smul]
  have hlift : ∀ a ∈ IA, ((Ideal.Quotient.mk IB).comp (algebraMap A B)) a = 0 := fun a ha ↦ by
    rwa [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hcomap]
  let φbar : Abar →+* Bbar :=
    Ideal.Quotient.lift IA ((Ideal.Quotient.mk IB).comp (algebraMap A B)) hlift
  let _ : Algebra Abar Bbar := φbar.toAlgebra
  have hφbar_inj : Function.Injective (algebraMap Abar Bbar) :=
    RingHom.lift_injective_of_ker_le_ideal IA hlift fun a ha ↦ by
      rwa [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        ← Ideal.mem_comap, hcomap] at ha
  have : FaithfulSMul Abar Bbar := (faithfulSMul_iff_algebraMap_injective Abar Bbar).mpr hφbar_inj
  have : IsScalarTower A Abar Bbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite Abar Bbar := Module.Finite.of_restrictScalars_finite A Abar Bbar
  have : Algebra.IsIntegral Abar Bbar := Algebra.IsIntegral.of_finite Abar Bbar
  have hdimLe : Module.supportDim A M ≤ ringKrullDim B := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      ← (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul :
        ringKrullDim Bbar = ringKrullDim Abar),
      ← Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    exact Module.supportDim_le_ringKrullDim B M
  -- Step 3: Generic point `(0)` of `Spec A` is not in `Supp_A(M)`, so `Frac(A) ⊗_A M = 0`.
  have hIA_ne_bot : IA ≠ ⊥ := fun hbot ↦ by
    have hAbar : ringKrullDim Abar = ringKrullDim A := by
      dsimp [Abar]; rw [hbot]; exact RingEquiv.ringKrullDim (RingEquiv.quotientBot A)
    have hbad : ringKrullDim A ≤ ringKrullDim B := by
      rwa [← hAbar, ← Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    rw [hmA, hm] at hbad; exact absurd hbad (by norm_cast; omega)
  obtain ⟨s, hsIA, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIA_ne_bot
  let K := FractionRing A
  have hMK : Subsingleton (K ⊗[A] M) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      obtain ⟨u, hu⟩ : IsUnit (algebraMap A K s) :=
        IsLocalization.map_units K ⟨s, mem_nonZeroDivisors_of_ne_zero hs0⟩
      have hq : q = s • ((q * ↑u⁻¹) : K) := by
        rw [Algebra.smul_def, mul_comm (algebraMap A K s), mul_assoc, ← hu, Units.inv_mul, mul_one]
      rw [hq, TensorProduct.smul_tmul, Module.mem_annihilator.mp hsIA x, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
  -- Step 4: `g` is injective because `1_K ⊗ g : K ⊗_A A^d → K ⊗_A A^d` is surjective, hence
  -- bijective by Orzech's property, and `A ↪ K` is injective.
  have hgK_bij : Function.Bijective (g.baseChange K) :=
    OrzechProperty.bijective_of_surjective_endomorphism (g.baseChange K) fun z ↦
      (lTensor_exact K (LinearMap.exact_iff.mpr hfg) hf z).mp (Subsingleton.elim _ _)
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    have htmul := hgK_bij.1 (show g.baseChange K (1 ⊗ₜ[A] x) = g.baseChange K (1 ⊗ₜ[A] y) by
      simp [hxy])
    ext i; apply IsFractionRing.injective A K
    let proj : K ⊗[A] (Fin d → A) →ₗ[A] K :=
      ((TensorProduct.rid A K).toLinearMap.restrictScalars A) ∘ₗ (LinearMap.proj i).lTensor K
    simpa [proj, Algebra.smul_def] using congrArg proj htmul
  -- Step 5: Therefore `ker f ≃ A^d` is projective, so `pd_A(M) ≤ 1`.
  have : Module.Free A (LinearMap.ker f) := Module.Free.of_equiv
    (LinearEquiv.ofBijective g0 ⟨fun _ _ hxy ↦ hg_inj (congrArg Subtype.val hxy), hg0⟩)
  have hpdM : HasProjectiveDimensionLE (ModuleCat.of A M) 1 := by
    rw [f.hasProjectiveDimensionLE_succ_iff_ker hf]
    have : Projective (ModuleCat.of A (LinearMap.ker f)) :=
      ModuleCat.projective_of_free (Module.Free.chooseBasis A (LinearMap.ker f))
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  -- Step 6: Auslander–Buchsbaum over `A` gives `depth_A(M) ≥ m`.
  have hpdM_le : projectiveDimension (ModuleCat.of A M) ≤ (1 : ℕ) :=
    (projectiveDimension_le_iff (ModuleCat.of A M) 1).mpr hpdM
  have habA := ModuleCat.projectiveDimension_add_depth_eq_depth (ModuleCat.of A M)
    (hpdM_le.trans_lt (by decide)).ne
  rw [TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim, hmA] at habA
  have hdepthA : (m : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A M) := by
    have h1 : ((m : ℕ∞) : WithBot ℕ∞) + 1 ≤
        (IsLocalRing.depth (ModuleCat.of A M) : WithBot ℕ∞) + 1 := by
      calc ((m : ℕ∞) : WithBot ℕ∞) + 1
        _ = ((m + 1 : ℕ) : WithBot ℕ∞) := by norm_cast
        _ = projectiveDimension (ModuleCat.of A M) +
            (IsLocalRing.depth (ModuleCat.of A M) : WithBot ℕ∞) := by exact_mod_cast habA.symm
        _ ≤ (1 : WithBot ℕ∞) + (IsLocalRing.depth (ModuleCat.of A M) : WithBot ℕ∞) :=
            add_le_add_left hpdM_le _
        _ = (IsLocalRing.depth (ModuleCat.of A M) : WithBot ℕ∞) + 1 := add_comm _ _
    exact WithBot.coe_le_coe.mp (ENat.WithBot.add_le_add_one_right_iff.mp h1)
  -- Step 7: Any `M`-regular sequence in `𝔪_A` maps into `𝔪_B` as an `M`-regular sequence, so
  -- `depth_B(M) ≥ depth_A(M) ≥ m`, and Auslander–Buchsbaum over `B` gives `pd_B(M) = 0`.
  obtain ⟨rs, hrs_len, hrs_mem, hrs_reg⟩ :=
    IsLocalRing.exists_isWeaklyRegular_of_le_depth (ModuleCat.of A M) hdepthA
  have hrsB_mem : ∀ b ∈ rs.map (algebraMap A B), b ∈ maximalIdeal B := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact (maximalIdeal_comap (algebraMap A B)).symm.le (hrs_mem a ha)
  let M' := ULift.{v} M
  let eM : M' ≃ₗ[B] M := ULift.moduleEquiv
  have : Small.{max u v} B := small_max B
  have : Module.Finite B M' := Module.Finite.equiv eM.symm
  have : Nontrivial M' := eM.toEquiv.nontrivial
  have hregB : RingTheory.Sequence.IsWeaklyRegular M' (rs.map (algebraMap A B)) :=
    (eM.symm.isWeaklyRegular_congr _).mp
      ((RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff B M rs).mpr hrs_reg)
  have hdepthB : (m : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of B M') := by
    rw [IsLocalRing.depth_eq_sSup_length_isWeaklyRegular]
    exact le_sSup ⟨rs.map (algebraMap A B), hregB, hrsB_mem, by simp [hrs_len]⟩
  have hpdB_le : HasProjectiveDimensionLE (ModuleCat.of B M') m :=
    TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE (by rw [hm]) (ModuleCat.of B M')
  have hpdB_ne_top : projectiveDimension (ModuleCat.of B M') ≠ ⊤ :=
    (((projectiveDimension_le_iff (ModuleCat.of B M') m).mpr hpdB_le).trans_lt
      (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top m))).ne
  have habB := ModuleCat.projectiveDimension_add_depth_eq_depth (ModuleCat.of B M') hpdB_ne_top
  rw [TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim, hm] at habB
  have hpdB_zero : projectiveDimension (ModuleCat.of B M') ≤ (0 : ℕ) := by
    have hbot : projectiveDimension (ModuleCat.of B M') ≠ ⊥ := fun h ↦
      not_subsingleton M' (ModuleCat.subsingleton_of_isZero
        ((projectiveDimension_eq_bot_iff _).mp h))
    obtain ⟨pE, hpE⟩ := WithBot.ne_bot_iff_exists.mp hbot
    obtain ⟨p, rfl⟩ := ENat.ne_top_iff_exists.mp (fun h : pE = ⊤ ↦ by
      rw [h] at hpE; exact hpdB_ne_top hpE.symm)
    obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp
      (fun h : IsLocalRing.depth (ModuleCat.of B M') = ⊤ ↦
        not_subsingleton M' ((IsLocalRing.depth_eq_top_iff _).mp h))
    rw [← hpE] at habB ⊢; rw [← hq] at habB hdepthB
    have hqm : m ≤ q := ENat.natCast_le_natCast.mp hdepthB
    have hpqm : p + q = m := by exact_mod_cast habB
    exact_mod_cast (by omega : p ≤ 0)
  have hprojB : Projective (ModuleCat.of B M') :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr
      ((projectiveDimension_le_iff (ModuleCat.of B M') 0).mp hpdB_zero)
  have : Module.Projective B M' := (IsProjective.iff_projective M').mpr hprojB
  have : Module.Free B M' := Module.free_of_flat_of_isLocalRing
  exact Module.Free.of_equiv eM

end RegularCase

/-! ### 3. Base change, quotients, partial maximal-ideal generation, and power series example -/

section QuotientsAndPresentations

private theorem mem_ideal_smul_pi_iff {R : Type*} [CommRing R] (I : Ideal R) {r : ℕ}
    (u : Fin r → R) : u ∈ I • (⊤ : Submodule R (Fin r → R)) ↔ ∀ k, u k ∈ I := by
  refine ⟨fun hu k ↦ Submodule.smul_induction_on hu
    (fun a ha v _ ↦ I.mul_mem_right (v k) ha) (fun _ _ hx hy ↦ I.add_mem hx hy), fun h ↦ ?_⟩
  rw [pi_eq_sum_univ u]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem_smul (h k) Submodule.mem_top

/-- **Reduction of the torsion ratio modulo an ideal**: if $A$ is a Noetherian local ring, $M$ is a
finite $A$-module, and $I \subseteq \mathfrak{m}_A$ is an ideal of $A$, then
$t_{A/I}(M / I M) \le t_A(M)$. -/
theorem torsionRatio_quotient_le (A M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (I : Ideal A) (hI : I ≤ maximalIdeal A) :
    have : Nontrivial (A ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI)
    have : IsLocalRing (A ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    torsionRatio (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) ≤ torsionRatio A M := by
  dsimp only
  let Abar := A ⧸ I
  let Mbar := M ⧸ (I • (⊤ : Submodule A M))
  have : Nontrivial Abar :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI)
  have : IsLocalRing Abar :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmax : maximalIdeal Abar = (maximalIdeal A).map (Ideal.Quotient.mk I) :=
    (map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).symm
  set r := Module.finrank (ResidueField A) (ResidueField A ⊗[A] M)
  obtain ⟨π, hπ, hker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
  let πbar : (Fin r → Abar) →ₗ[Abar] Mbar :=
    Fintype.linearCombination Abar fun k ↦ (Submodule.Quotient.mk (π (Pi.single k 1)) : Mbar)
  have hπbar_eq (u : Fin r → A) :
      πbar (fun k ↦ Ideal.Quotient.mk I (u k)) = Submodule.Quotient.mk (π u) := by
    rw [Fintype.linearCombination_apply]
    have hu : u = ∑ k, u k • Pi.single k (1 : A) := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    change _ = (I • (⊤ : Submodule A M)).mkQ (∑ k, π (u k • Pi.single k 1))
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
  have hπbar_surj : Function.Surjective πbar := fun z ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨u, rfl⟩ := hπ m
    exact ⟨fun k ↦ Ideal.Quotient.mk I (u k), hπbar_eq u⟩
  have hlift (v : Fin r → Abar) (hv : v ∈ LinearMap.ker πbar) :
      ∃ u w : Fin r → A, (∀ k, Ideal.Quotient.mk I (u k) = v k) ∧
        w ∈ I • (⊤ : Submodule A (Fin r → A)) ∧ u - w ∈ LinearMap.ker π := by
    choose u hu using fun k ↦ Ideal.Quotient.mk_surjective (v k)
    have hmem : π u ∈ (I • (⊤ : Submodule A (Fin r → A))).map π := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ,
        ← Submodule.Quotient.mk_eq_zero, ← hπbar_eq u, funext hu]
      exact hv
    obtain ⟨w, hw, hwu⟩ := hmem
    exact ⟨u, w, hu, hw, by rw [LinearMap.mem_ker, map_sub, hwu, sub_self]⟩
  have hπbar_ker : LinearMap.ker πbar ≤ maximalIdeal Abar • ⊤ := fun v hv ↦ by
    obtain ⟨u, w, hu, hw, huw⟩ := hlift v hv
    have hu_max : u ∈ maximalIdeal A • (⊤ : Submodule A (Fin r → A)) := by
      simpa using add_mem (hker huw) (Submodule.smul_mono_left hI hw)
    refine (mem_ideal_smul_pi_iff (maximalIdeal Abar) v).mpr fun k ↦ ?_
    rw [← hu k, hmax]
    exact Ideal.mem_map_of_mem _ ((mem_ideal_smul_pi_iff (maximalIdeal A) u).mp hu_max k)
  have : Module.Finite A (LinearMap.ker π) := Module.IsNoetherian.finite A _
  have : Module.Finite Abar (LinearMap.ker πbar) := Module.IsNoetherian.finite Abar _
  set s := (⊤ : Submodule A (LinearMap.ker π)).spanFinrank
  obtain ⟨g, hg⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (Module.Finite.fg_top (R := A) (M := LinearMap.ker π)) s).mp le_rfl
  let gbar (i : Fin s) : LinearMap.ker πbar :=
    ⟨fun k ↦ Ideal.Quotient.mk I ((g i).1 k), by
      rw [LinearMap.mem_ker, hπbar_eq, (g i).2, Submodule.Quotient.mk_zero]⟩
  have hspan_le : (⊤ : Submodule Abar (LinearMap.ker πbar)).spanFinrank ≤ s := by
    rw [Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family Module.Finite.fg_top]
    refine ⟨gbar, eq_top_iff.mpr fun ⟨v, hv⟩ _ ↦ ?_⟩
    obtain ⟨u, w, hu, hw, huw⟩ := hlift v hv
    obtain ⟨c, hc⟩ : (⟨u - w, huw⟩ : LinearMap.ker π) ∈
        LinearMap.range (Fintype.linearCombination A g) := by
      rw [Fintype.range_linearCombination, hg]; exact Submodule.mem_top
    rw [← Fintype.range_linearCombination]
    refine ⟨fun i ↦ Ideal.Quotient.mk I (c i), Subtype.ext ?_⟩
    rw [Fintype.linearCombination_apply, Submodule.coe_sum]
    ext k
    have hck : (∑ i, c i • (g i).1) k = u k - w k := by
      simpa [Fintype.linearCombination_apply] using congrArg (fun z : LinearMap.ker π ↦ z.1 k) hc
    have hwk : Ideal.Quotient.mk I (w k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_ideal_smul_pi_iff I w).mp hw k)
    change (∑ i, Ideal.Quotient.mk I (c i) • (gbar i).1) k = v k
    rw [← hu k, show Ideal.Quotient.mk I (u k) = Ideal.Quotient.mk I (u k - w k) by
      rw [map_sub, hwk, sub_zero], ← hck]
    simp [gbar, ← Ideal.Quotient.mk_eq_mk, map_sum, map_mul]
  change torsionRatio Abar Mbar ≤ torsionRatio A M
  rw [(torsionRatio_eq_spanFinrank_ker_div A M π hπ hker).2,
    (torsionRatio_eq_spanFinrank_ker_div Abar Mbar πbar hπbar_surj hπbar_ker).2]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hspan_le) (Nat.cast_nonneg r)

/-- **Monotonicity of the torsion ratio on quotients when $\mathfrak{m}_A^2 = 0$**: if $A$ is a
Noetherian local ring with $\mathfrak{m}_A^2 = 0$, $M$ is a finite $A$-module, and
$N \subseteq \mathfrak{m}_A M$ is a submodule, then $t_A(M) \le t_A(M / N)$. -/
theorem torsionRatio_le_quotient_of_maximalIdeal_sq_eq_bot (A M : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] (hsq : maximalIdeal A ^ 2 = ⊥) (N : Submodule A M)
    (hN : N ≤ maximalIdeal A • ⊤) :
    torsionRatio A M ≤ torsionRatio A (M ⧸ N) := by
  set d := Module.finrank (ResidueField A) (ResidueField A ⊗[A] M)
  obtain ⟨π, hπ, hker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
  let πQ : (Fin d → A) →ₗ[A] M ⧸ N := N.mkQ ∘ₗ π
  have hπQ_surj : Function.Surjective πQ := N.mkQ_surjective.comp hπ
  have hπQ_ker : LinearMap.ker πQ ≤ maximalIdeal A • ⊤ := fun x hx ↦ by
    have hπx : π x ∈ (maximalIdeal A • (⊤ : Submodule A (Fin d → A))).map π := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
      exact hN ((Submodule.Quotient.mk_eq_zero N).mp hx)
    obtain ⟨y, hy, hyx⟩ := hπx
    have hxy : x - y ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
    simpa using add_mem (hker hxy) hy
  have hleK : LinearMap.ker π ≤ LinearMap.ker πQ := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  have hkill : maximalIdeal A • (⊤ : Submodule A (LinearMap.ker πQ)) = ⊥ := by
    rw [eq_bot_iff]
    refine fun z hz ↦ Submodule.smul_induction_on hz (fun a ha w _ ↦ ?_) (fun _ _ hx hy ↦ ?_)
    · ext k; change a * w.1 k = 0
      have hprod : a * w.1 k ∈ maximalIdeal A ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul ha ((mem_ideal_smul_pi_iff _ w.1).mp (hπQ_ker w.2) k)
      rwa [hsq, Ideal.mem_bot] at hprod
    · rw [Submodule.mem_bot] at hx hy ⊢; rw [hx, hy, add_zero]
  let inc : LinearMap.ker π →ₗ[A] LinearMap.ker πQ := Submodule.inclusion hleK
  let incQ : (LinearMap.ker π ⧸ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker π)))) →ₗ[
      ResidueField A]
      (LinearMap.ker πQ ⧸ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker πQ)))) :=
    (Submodule.mapQ _ _ inc (Submodule.smul_top_le_comap_smul_top _ inc)).extendScalarsOfSurjective
      residue_surjective
  have hincQ_inj : Function.Injective incQ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : inc x ∈ maximalIdeal A • (⊤ : Submodule A (LinearMap.ker πQ)) :=
      (Submodule.Quotient.mk_eq_zero _).mp hq
    rw [hkill, Submodule.mem_bot] at hmem
    have hx0 : x = 0 := Submodule.inclusion_injective hleK (hmem.trans (map_zero inc).symm)
    rw [hx0, Submodule.Quotient.mk_zero]; exact zero_mem _
  have : Module.Finite A (LinearMap.ker π) := Module.IsNoetherian.finite A _
  have : Module.Finite A (LinearMap.ker πQ) := Module.IsNoetherian.finite A _
  have : Module.Finite (ResidueField A)
      (LinearMap.ker πQ ⧸ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker πQ)))) :=
    Module.Finite.equiv (torZeroResidueEquivQuotient A (LinearMap.ker πQ))
  have hspan_le :
      (⊤ : Submodule A (LinearMap.ker π)).spanFinrank ≤
        (⊤ : Submodule A (LinearMap.ker πQ)).spanFinrank := by
    rw [← torResidueFinrank_zero_eq_spanFinrank A (LinearMap.ker π),
      ← torResidueFinrank_zero_eq_spanFinrank A (LinearMap.ker πQ),
      torResidueFinrank_def, torResidueFinrank_def,
      (torZeroResidueEquivQuotient A (LinearMap.ker π)).finrank_eq,
      (torZeroResidueEquivQuotient A (LinearMap.ker πQ)).finrank_eq]
    exact LinearMap.finrank_le_finrank_of_injective hincQ_inj
  rw [(torsionRatio_eq_spanFinrank_ker_div A M π hπ hker).2,
    (torsionRatio_eq_spanFinrank_ker_div A (M ⧸ N) πQ hπQ_surj hπQ_ker).2]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hspan_le) (Nat.cast_nonneg d)

private theorem fin_sum_split {β : Type*} [AddCommMonoid β] {n δ : ℕ} (hδ : δ ≤ n)
    (G : Fin n → β) :
    ∑ i : Fin n, G i =
      (∑ i : Fin δ, G ⟨i.1, by omega⟩) + ∑ j : Fin (n - δ), G ⟨δ + j.1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < δ) G]
  congr 1
  · refine (Finset.sum_bij (fun (i : Fin δ) _ ↦ (⟨i.1, by omega⟩ : Fin n))
      (fun i _ ↦ by simp [i.2]) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
      (fun _ _ ↦ rfl)).symm
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩
  · refine (Finset.sum_bij (fun (j : Fin (n - δ)) _ ↦ (⟨δ + j.1, by omega⟩ : Fin n))
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ ?_) ?_ (fun _ _ ↦ rfl)).symm
    · have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact ⟨⟨i.1 - δ, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private theorem ker_le_maximalIdeal_smul_of_spanFinrank_eq {A M : Type u} [CommRing A]
    [IsLocalRing A] [AddCommGroup M] [Module A M] {r : ℕ} {π : (Fin r → A) →ₗ[A] M}
    (hπ : Function.Surjective π) (hr : (⊤ : Submodule A M).spanFinrank = r) :
    LinearMap.ker π ≤ maximalIdeal A • ⊤ := by
  have : IsScalarTower A (ResidueField A) (ResidueField A) := IsScalarTower.right
  have : Module.Finite A M := Module.Finite.of_surjective π hπ
  have hrk : (⊤ : Submodule A (Fin r → A)).spanFinrank = (⊤ : Submodule A M).spanFinrank := by
    rw [← Module.finrank_eq_spanFinrank_of_free, Module.finrank_fin_fun, hr]
  have hinj := (π.baseChange_bijective_of_surjective_of_spanFinrank_eq hπ hrk).1
  intro u hu; rw [mem_ideal_smul_pi_iff]
  have hu0 : (1 : ResidueField A) ⊗ₜ[A] u = 0 := hinj (by
    rw [map_zero, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hu, TensorProduct.tmul_zero])
  intro k
  let coord : ResidueField A ⊗[A] (Fin r → A) →ₗ[A] ResidueField A :=
    ((TensorProduct.rid A (ResidueField A)).toLinearMap.restrictScalars A) ∘ₗ
      (LinearMap.proj k).lTensor (ResidueField A)
  have hk := congrArg coord hu0
  simp only [coord, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_zero,
    Algebra.smul_def, ResidueField.algebraMap_eq, mul_one] at hk
  exact (residue_eq_zero_iff (u k)).mp hk

private theorem ker_le_maximalIdeal_smul_of_matrix_sum {A M : Type u} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] {n r t : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A) {π : (Fin r → A) →ₗ[A] M}
    {D : Matrix (Fin r) (Fin t) A} (hD : LinearMap.range (Matrix.mulVecLin D) = LinearMap.ker π)
    {D_part : Fin n → Matrix (Fin r) (Fin t) A} (hD_part : D = ∑ i, x i • D_part i) :
    LinearMap.ker π ≤ maximalIdeal A • ⊤ := by
  rw [← hD]; rintro _ ⟨v, rfl⟩; rw [mem_ideal_smul_pi_iff]; intro k
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_right (v l) _ ?_
  rw [hD_part, Matrix.sum_apply]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hx ▸ Ideal.subset_span ⟨i, rfl⟩)

/-- **Matrix decomposition along generators of $\mathfrak{m}_A$**: if $x_1, \dots, x_n$ span
$\mathfrak{m}_A$ and a matrix $D \in M_{r \times t}(A)$ maps $A^t$ into
$\ker \pi \subseteq \mathfrak{m}_A A^r$, then $D = \sum_{i=1}^n x_i D_i$ for some matrices
$D_i \in M_{r \times t}(A)$. -/
theorem exists_matrix_sum_smul_of_ker_le_maximalIdeal_smul
    {A M : Type u} [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M]
    {n r t : ℕ} {x : Fin n → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
    {π : (Fin r → A) →ₗ[A] M} (hker : LinearMap.ker π ≤ maximalIdeal A • ⊤)
    {D : Matrix (Fin r) (Fin t) A}
    (hD : LinearMap.range (Matrix.mulVecLin D) ≤ LinearMap.ker π) :
    ∃ D_part : Fin n → Matrix (Fin r) (Fin t) A, D = ∑ i, x i • D_part i := by
  have hex (k : Fin r) (l : Fin t) : ∃ c : Fin n → A, ∑ i, x i * c i = D k l := by
    have hcol : Matrix.mulVecLin D (Pi.single l 1) ∈ maximalIdeal A • ⊤ :=
      hker (hD ⟨Pi.single l 1, rfl⟩)
    have hk : D k l ∈ LinearMap.range (Fintype.linearCombination A x) := by
      rw [Fintype.range_linearCombination]; change D k l ∈ Ideal.span (Set.range x); rw [hx]
      have hmem := (mem_ideal_smul_pi_iff (maximalIdeal A) _).mp hcol k
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, mul_one] using hmem
    obtain ⟨c, hc⟩ := hk
    exact ⟨c, by simpa [Fintype.linearCombination_apply, mul_comm] using hc⟩
  choose c hc using hex
  refine ⟨fun i ↦ Matrix.of fun k l ↦ c k l i, ?_⟩
  ext k l; simp [Matrix.sum_apply, ← hc k l]

/-- **Minimal presentation characterization of partial maximal-ideal generation**: for a minimal
system of generators $x_1, \dots, x_n$ of $\mathfrak{m}_A$ and a presentation
$A^t \xrightarrow{D} A^r \xrightarrow{\pi} M \to 0$ with $D = \sum_{i=1}^n x_i D_i$, one has
$\mathfrak{m}_A M = (x_{\delta+1}, \dots, x_n) M$ if and only if the combined reduction map
$(\overline{D}_1, \dots, \overline{D}_\delta) : \kappa(A)^t \to \kappa(A)^{\delta r}$ is
surjective. -/
theorem maximalIdeal_smul_eq_span_drop_iff_surjective
    {A M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    {n δ r t : ℕ} {x : Fin n → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hn : (maximalIdeal A).spanFinrank = n) (hδ : δ ≤ n)
    {π : (Fin r → A) →ₗ[A] M} (hπ : Function.Surjective π)
    {D : Matrix (Fin r) (Fin t) A}
    (hD : LinearMap.range (Matrix.mulVecLin D) = LinearMap.ker π)
    {D_part : Fin n → Matrix (Fin r) (Fin t) A} (hD_part : D = ∑ i, x i • D_part i) :
    maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤ ↔
      Function.Surjective
        (LinearMap.pi fun i : Fin δ ↦
          Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A))) := by
  let y : Fin (n - δ) → A := fun j ↦ x ⟨δ + j.1, by omega⟩
  let I_drop : Ideal A := Ideal.span (Set.range y)
  let L : (Fin t → ResidueField A) →ₗ[ResidueField A] (Fin δ → Fin r → ResidueField A) :=
    LinearMap.pi fun i : Fin δ ↦ Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A))
  have hxm (i : Fin n) : x i ∈ maximalIdeal A := hx ▸ Ideal.subset_span ⟨i, rfl⟩
  have hD_apply (lam : Fin t → A) :
      Matrix.mulVecLin D lam = ∑ i : Fin n, x i • Matrix.mulVec (D_part i) lam := by
    ext k
    simp only [hD_part, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ mul_assoc (x i) (D_part i k l) (lam l)
  have hL_res (lam : Fin t → A) (i : Fin δ) (k : Fin r) :
      L (fun l ↦ residue A (lam l)) i k =
        residue A (Matrix.mulVec (D_part ⟨i.1, by omega⟩) lam k) := by
    simp [L, Matrix.mulVec, dotProduct]
  constructor
  · intro hm w
    choose f₀ hf₀ using fun (i : Fin δ) (k : Fin r) ↦ residue_surjective (w i k)
    have hm₀ : ∑ i : Fin δ, x ⟨i.1, by omega⟩ • π (f₀ i) ∈ I_drop • (⊤ : Submodule A M) := by
      rw [← hm]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hxm _) Submodule.mem_top
    have hex_tail : ∀ z ∈ I_drop • (⊤ : Submodule A M),
        ∃ m_tail : Fin (n - δ) → M, z = ∑ j : Fin (n - δ), y j • m_tail j := fun z hz ↦
      Submodule.smul_induction_on hz
        (fun a ha m _ ↦ by
          obtain ⟨c, rfl⟩ : a ∈ LinearMap.range (Fintype.linearCombination A y) := by
            rwa [Fintype.range_linearCombination]
          refine ⟨fun j ↦ c j • m, ?_⟩
          rw [Fintype.linearCombination_apply, Finset.sum_smul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm, mul_smul])
        (fun _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ⟨t₁ + t₂, by
          rw [ht₁, ht₂]; simp [Finset.sum_add_distrib, smul_add]⟩)
    obtain ⟨m_tail, hm_tail⟩ := hex_tail _ hm₀
    choose f₁ hf₁ using fun j : Fin (n - δ) ↦ hπ (-m_tail j)
    let f : Fin n → (Fin r → A) := fun i ↦
      if hi : i.1 < δ then f₀ ⟨i.1, hi⟩ else f₁ ⟨i.1 - δ, by omega⟩
    have hsum_ker : ∑ i : Fin n, x i • f i ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sum, fin_sum_split hδ]
      have h1 : (∑ i : Fin δ, π (x ⟨i.1, by omega⟩ • f ⟨i.1, by omega⟩)) =
          ∑ i : Fin δ, x ⟨i.1, by omega⟩ • π (f₀ i) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
      have h2 : (∑ j : Fin (n - δ), π (x ⟨δ + j.1, by omega⟩ • f ⟨δ + j.1, by omega⟩)) =
          -∑ j : Fin (n - δ), y j • m_tail j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ (δ + j.1 < δ) := by omega
        simp [f, hnot, hf₁ j, y]
      rw [h1, h2, hm_tail, add_neg_cancel]
    rw [← hD] at hsum_ker
    obtain ⟨lam, hlam⟩ := hsum_ker
    have hrel : ∑ i : Fin n, x i • (f i - Matrix.mulVec (D_part i) lam) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← hlam, hD_apply, sub_self]
    have hind (i : Fin n) (k : Fin r) :
        (f i - Matrix.mulVec (D_part i) lam) k ∈ maximalIdeal A := by
      refine TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq hx hn
        (c := fun idx ↦ (f idx - Matrix.mulVec (D_part idx) lam) k) ?_ i
      have h0 : ∑ idx : Fin n, (f idx - Matrix.mulVec (D_part idx) lam) k * x idx = 0 := by
        simpa [mul_comm] using congrFun hrel k
      rw [h0]; exact zero_mem _
    refine ⟨fun l ↦ residue A (lam l), ?_⟩
    ext i k; rw [hL_res]
    have hik := (residue_eq_zero_iff _).mpr (hind ⟨i.1, by omega⟩ k)
    simp only [Pi.sub_apply, map_sub, sub_eq_zero, f, i.2, ↓reduceDIte] at hik
    exact hik.symm.trans (hf₀ i k)
  · intro hL
    have hle_right : I_drop • (⊤ : Submodule A M) ≤ maximalIdeal A • ⊤ :=
      Submodule.smul_mono_left (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hxm _))
    refine le_antisymm ?_ hle_right
    refine Submodule.le_of_le_smul_of_le_jacobson
      (IsNoetherian.noetherian (maximalIdeal A • (⊤ : Submodule A M)))
      (ringJacobson_eq_maximalIdeal A).ge fun z hz ↦ ?_
    refine Submodule.smul_induction_on hz (fun a ha m _ ↦ ?_) (fun _ _ hz₁ hz₂ ↦ add_mem hz₁ hz₂)
    obtain ⟨u, rfl⟩ := hπ m
    obtain ⟨c, rfl⟩ : a ∈ LinearMap.range (Fintype.linearCombination A x) := by
      rw [Fintype.range_linearCombination]; change a ∈ Ideal.span (Set.range x); rwa [hx]
    rw [Fintype.linearCombination_apply, Finset.sum_smul]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    rw [smul_eq_mul, mul_comm, mul_smul, ← map_smul]
    set v := c idx • u
    by_cases hidx : idx.1 < δ
    · let i₀ : Fin δ := ⟨idx.1, hidx⟩
      obtain ⟨lambar, hlam⟩ := hL (Pi.single i₀ (fun k ↦ residue A (v k)))
      choose lam hlam_res using fun l ↦ residue_surjective (lambar l)
      let f₀ : Fin δ → (Fin r → A) := Pi.single i₀ v
      have hdiff_mem (i : Fin δ) : f₀ i - Matrix.mulVec (D_part ⟨i.1, by omega⟩) lam ∈
          maximalIdeal A • (⊤ : Submodule A (Fin r → A)) := by
        rw [mem_ideal_smul_pi_iff]; intro k
        rw [Pi.sub_apply, ← residue_eq_zero_iff, map_sub, sub_eq_zero, ← hL_res,
          show (fun l ↦ residue A (lam l)) = lambar from funext hlam_res,
          congrFun (congrFun hlam i) k]
        by_cases hi : i = i₀ <;> simp [f₀, hi]
      have hπD : ∑ j : Fin n, x j • π (Matrix.mulVec (D_part j) lam) = 0 := by
        have hker_lam : Matrix.mulVecLin D lam ∈ LinearMap.ker π := hD ▸ ⟨lam, rfl⟩
        rw [LinearMap.mem_ker, hD_apply, map_sum] at hker_lam
        simpa only [map_smul] using hker_lam
      rw [fin_sum_split hδ] at hπD
      have hsingle : x idx • π v = ∑ i : Fin δ, x ⟨i.1, by omega⟩ • π (f₀ i) := by
        change x ⟨i₀.1, by omega⟩ • π v = _; rw [Finset.sum_eq_single i₀]
        · simp [f₀]
        · intro b _ hb; simp [f₀, hb]
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
      have hdecomp : x idx • π v =
          (∑ i : Fin δ, x ⟨i.1, by omega⟩ • π (f₀ i - Matrix.mulVec (D_part ⟨i.1, by omega⟩) lam)) -
            ∑ j : Fin (n - δ), y j • π (Matrix.mulVec (D_part ⟨δ + j.1, by omega⟩) lam) := by
        rw [hsingle]; simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib]
        rw [eq_neg_of_add_eq_zero_left hπD, sub_neg_eq_add]
        exact (add_sub_cancel_right _ _).symm
      rw [hdecomp]
      have hleft : ∑ j : Fin (n - δ), y j • π (Matrix.mulVec (D_part ⟨δ + j.1, by omega⟩) lam) ∈
          I_drop • (⊤ : Submodule A M) :=
        Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem_smul (Ideal.subset_span ⟨j, rfl⟩) Submodule.mem_top
      refine sub_mem
        (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hxm _) ?_))
        (Submodule.mem_sup_left hleft)
      have hmap : π (f₀ i - Matrix.mulVec (D_part ⟨i.1, by omega⟩) lam) ∈
          (maximalIdeal A • (⊤ : Submodule A (Fin r → A))).map π := ⟨_, hdiff_mem i, rfl⟩
      rw [Submodule.map_smul'', Submodule.map_top] at hmap
      exact Submodule.smul_mono le_rfl le_top hmap
    · have hj : idx = ⟨δ + (idx.1 - δ), by omega⟩ := Fin.ext (by dsimp; omega)
      have hx_in : x idx ∈ I_drop := hj ▸ Ideal.subset_span ⟨⟨idx.1 - δ, by omega⟩, rfl⟩
      exact Submodule.mem_sup_left (Submodule.smul_mem_smul hx_in
        (Submodule.mem_top : π v ∈ (⊤ : Submodule A M)))

/-- **Generator bound under partial maximal-ideal generation**: if $x_1, \dots, x_n$ is a minimal
system of generators of $\mathfrak{m}_A$, $\pi : A^r \to M$ is a minimal surjection with
$r = \mu_A(M)$ and $t = \mu_A(\ker \pi)$, and
$\mathfrak{m}_A M = (x_{\delta+1}, \dots, x_n) M$, then $\delta r \le t$. -/
theorem mul_le_of_maximalIdeal_smul_eq_span_drop
    {A M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] {n δ r t : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A) (hn : (maximalIdeal A).spanFinrank = n)
    (hδ : δ ≤ n) {π : (Fin r → A) →ₗ[A] M} (hπ : Function.Surjective π)
    (hr : (⊤ : Submodule A M).spanFinrank = r) (ht : (LinearMap.ker π).spanFinrank = t)
    (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    δ * r ≤ t := by
  have hker := ker_le_maximalIdeal_smul_of_spanFinrank_eq hπ hr
  have : Module.Finite A (LinearMap.ker π) := Module.IsNoetherian.finite A _
  obtain ⟨g, hg⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (Module.Finite.fg_top (R := A) (M := LinearMap.ker π)) t).mp
    (by rw [Submodule.spanFinrank_top, ht])
  let D : Matrix (Fin r) (Fin t) A := Matrix.of fun k l ↦ (g l).1 k
  have hD : LinearMap.range (Matrix.mulVecLin D) = LinearMap.ker π := by
    have : Matrix.mulVecLin D = (LinearMap.ker π).subtype ∘ₗ Fintype.linearCombination A g := by
      ext l k; simp [D, Matrix.mulVec_single]
    rw [this, LinearMap.range_comp, Fintype.range_linearCombination, hg, Submodule.map_top,
      Submodule.range_subtype]
  obtain ⟨D_part, hD_part⟩ := exists_matrix_sum_smul_of_ker_le_maximalIdeal_smul hx hker hD.le
  have hsurj := (maximalIdeal_smul_eq_span_drop_iff_surjective hx hn hδ hπ hD hD_part).mp hm
  let L := LinearMap.pi fun i : Fin δ ↦ Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A))
  calc δ * r
    _ = Module.finrank (ResidueField A) (Fin δ → Fin r → ResidueField A) := by
      simp [Module.finrank_pi_fintype]
    _ = Module.finrank (ResidueField A) (LinearMap.range L) := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    _ ≤ Module.finrank (ResidueField A) (Fin t → ResidueField A) := LinearMap.finrank_range_le L
    _ = t := by simp

/-- **Lower bound on the torsion ratio from partial maximal-ideal generation**: if
$x_1, \dots, x_n$ is a minimal system of generators of $\mathfrak{m}_A$, $M$ is a nonzero finite
$A$-module, and $\mathfrak{m}_A M = (x_{\delta+1}, \dots, x_n) M$, then $\delta \le t_A(M)$. -/
theorem le_torsionRatio_of_maximalIdeal_smul_eq_span_drop
    {A M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Nontrivial M] {n δ : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A) (hn : (maximalIdeal A).spanFinrank = n)
    (hδ : δ ≤ n) (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    (δ : ℚ) ≤ torsionRatio A M := by
  set r := Module.finrank (ResidueField A) (ResidueField A ⊗[A] M)
  obtain ⟨π, hπ, hker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
  have hr : (⊤ : Submodule A M).spanFinrank = r := by
    rw [← torResidueFinrank_zero_eq_spanFinrank A M, torResidueFinrank_zero_eq_finrank_tensor]
  have hmul := mul_le_of_maximalIdeal_smul_eq_span_drop hx hn hδ hπ hr rfl hm
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [← torResidueFinrank_zero_eq_finrank_tensor A M]
    exact torResidueFinrank_zero_pos A M
  rw [(torsionRatio_eq_spanFinrank_ker_div A M π hπ hker).2, Submodule.spanFinrank_top,
    le_div_iff₀ (Nat.cast_pos.mpr hr_pos)]
  exact_mod_cast hmul

/-- **Equality case of the torsion ratio bound**: for a minimal presentation
$A^t \xrightarrow{D} A^r \xrightarrow{\pi} M \to 0$ of a nonzero finite $A$-module $M$ with
$t = \mu_A(\ker \pi)$, $D = \sum_{i=1}^n x_i D_i$, and
$\mathfrak{m}_A M = (x_{\delta+1}, \dots, x_n) M$, one has $t_A(M) = \delta$ if and only if
$(\overline{D}_1, \dots, \overline{D}_\delta) : \kappa(A)^t \to \kappa(A)^{\delta r}$ is
bijective. -/
theorem torsionRatio_eq_iff_bijective
    {A M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Nontrivial M] {n δ r t : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A) (hn : (maximalIdeal A).spanFinrank = n)
    (hδ : δ ≤ n) {π : (Fin r → A) →ₗ[A] M} (hπ : Function.Surjective π)
    (ht : (LinearMap.ker π).spanFinrank = t) {D : Matrix (Fin r) (Fin t) A}
    (hD : LinearMap.range (Matrix.mulVecLin D) = LinearMap.ker π)
    {D_part : Fin n → Matrix (Fin r) (Fin t) A} (hD_part : D = ∑ i, x i • D_part i)
    (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    torsionRatio A M = (δ : ℚ) ↔ Function.Bijective (LinearMap.pi fun i : Fin δ ↦
      Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A))) := by
  let L := LinearMap.pi fun i : Fin δ ↦ Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A))
  have hsurj := (maximalIdeal_smul_eq_span_drop_iff_surjective hx hn hδ hπ hD hD_part).mp hm
  obtain ⟨hr0, hratio⟩ := torsionRatio_eq_spanFinrank_ker_div A M π hπ
    (ker_le_maximalIdeal_smul_of_matrix_sum hx hD hD_part)
  rw [Submodule.spanFinrank_top, ht] at hratio
  have hr_pos : 0 < r := hr0 ▸ torResidueFinrank_zero_pos A M
  rw [hratio, div_eq_iff (Nat.cast_ne_zero.mpr hr_pos.ne')]
  have hcast : ((t : ℚ) = (δ : ℚ) * (r : ℚ)) ↔ t = δ * r := by exact_mod_cast Iff.rfl
  rw [hcast]; refine ⟨fun htr ↦ ?_, fun hbij ↦ ?_⟩
  · have hfin : Module.finrank (ResidueField A) (Fin t → ResidueField A) =
        Module.finrank (ResidueField A) (Fin δ → Fin r → ResidueField A) := by
      simp [Module.finrank_pi_fintype, htr]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  · simpa [Module.finrank_pi_fintype] using (LinearEquiv.ofBijective L hbij).finrank_eq
end QuotientsAndPresentations

section PowerSeriesExample
private theorem isNoetherianRing_mvPowerSeries_fin_two (k : Type u) [Field k] :
    IsNoetherianRing (MvPowerSeries (Fin 2) k) := by
  have : IsNoetherianRing (MvPowerSeries (Fin 0) k) :=
    isNoetherianRing_of_ringEquiv k (MvPowerSeries.isEmptyEquiv (Fin 0) k).symm.toRingEquiv
  have : IsNoetherianRing (MvPowerSeries (Fin 1) k) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.finSuccEquiv k 0).symm.toRingEquiv
  exact isNoetherianRing_of_ringEquiv _ (MvPowerSeries.finSuccEquiv k 1).symm.toRingEquiv

private theorem mem_maximalIdeal_mvPowerSeries_iff {k : Type u} [Field k] {σ : Type*}
    (f : MvPowerSeries σ k) :
    f ∈ maximalIdeal (MvPowerSeries σ k) ↔ MvPowerSeries.constantCoeff f = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun hnu ↦ ?_, fun hc ⟨u, hu⟩ ↦
    (hu ▸ u.isUnit.map MvPowerSeries.constantCoeff).ne_zero hc⟩
  by_contra hc; exact hnu (IsUnit.of_mul_eq_one f⁻¹ (MvPowerSeries.mul_inv_cancel f hc))

private theorem coeff_eq_zero_of_mem_maximalIdeal_pow {k : Type u} [Field k] {m : ℕ}
    {f : MvPowerSeries (Fin 2) k} (hf : f ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ m)
    (d : Fin 2 →₀ ℕ) (hd : d.degree < m) : MvPowerSeries.coeff d f = 0 := by
  induction m generalizing f d with
  | zero => omega
  | succ m ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun g hg h hh ↦ ?_)
      (fun _ _ hg₁ hg₂ ↦ by rw [map_add, hg₁, hg₂, add_zero])
    rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_eq : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        (mem_maximalIdeal_mvPowerSeries_iff h).mp hh, mul_zero]
    · obtain ⟨j, hj⟩ : ∃ j, x.2 j ≠ 0 := by by_contra! hall; exact hx2 (Finsupp.ext hall)
      have hdeg2 : x.2 j ≤ x.2.degree := Finset.single_le_sum (f := fun i ↦ x.2 i)
        (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
      have hdeg_sum : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx_eq]
      rw [ih hg x.1 (by omega), zero_mul]

private theorem maximalIdeal_mvPowerSeries_fin_two_eq_span (k : Type u) [Field k] :
    maximalIdeal (MvPowerSeries (Fin 2) k) =
      Ideal.span {MvPowerSeries.X (0 : Fin 2), MvPowerSeries.X (1 : Fin 2)} := by
  let A := MvPowerSeries (Fin 2) k
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [mem_maximalIdeal_mvPowerSeries_iff] at hf
    let f₀ : A := fun d ↦ MvPowerSeries.coeff (d + Finsupp.single 0 1) f
    let f₁ : A := fun d ↦ if d 0 = 0 then MvPowerSeries.coeff (d + Finsupp.single 1 1) f else 0
    have hf_eq : f = f₀ * MvPowerSeries.X 0 + f₁ * MvPowerSeries.X 1 := by
      ext e; symm
      rw [map_add, MvPowerSeries.X_def, MvPowerSeries.X_def,
        MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial]
      let s₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
      let s₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
      change (if s₀ ≤ e then MvPowerSeries.coeff (e - s₀) f₀ * 1 else 0) +
        (if s₁ ≤ e then MvPowerSeries.coeff (e - s₁) f₁ * 1 else 0) = MvPowerSeries.coeff e f
      by_cases he0 : 1 ≤ e 0
      · have hle0 : s₀ ≤ e := Finsupp.single_le_iff.mpr he0
        rw [ite_eq_left hle0, mul_one, show MvPowerSeries.coeff (e - s₀) f₀ =
          MvPowerSeries.coeff e f from congrArg (fun d ↦ MvPowerSeries.coeff d f)
          (tsub_add_cancel_of_le hle0)]
        split_ifs with hle1
        · have hnz : (e - s₁) 0 ≠ 0 := by
            simp only [s₁, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero]; omega
          rw [show MvPowerSeries.coeff (e - s₁) f₁ = 0 from ite_eq_right hnz, zero_mul, add_zero]
        · rw [add_zero]
      · have he0_eq : e 0 = 0 := by omega
        rw [ite_eq_right (mt Finsupp.single_le_iff.mp he0), zero_add]
        by_cases he1 : 1 ≤ e 1
        · have hle1 : s₁ ≤ e := Finsupp.single_le_iff.mpr he1
          have hz : (e - s₁) 0 = 0 := by
            simp [s₁, he0_eq, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          rw [ite_eq_left hle1, mul_one]
          change (if (e - s₁) 0 = 0 then MvPowerSeries.coeff (e - s₁ + s₁) f else 0) = _
          rw [ite_eq_left hz, tsub_add_cancel_of_le hle1]
        · have he_zero : e = 0 := by ext j; fin_cases j <;> simp <;> omega
          subst he_zero
          rw [ite_eq_right (mt Finsupp.single_le_iff.mp he1)]; simpa using hf.symm
    rw [hf_eq]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rintro _ (rfl | rfl) <;>
      rw [SetLike.mem_coe, mem_maximalIdeal_mvPowerSeries_iff, MvPowerSeries.constantCoeff_X]

/-- **Formal power series quotient example**: for $A = k\llbracket X, Y \rrbracket$ over a field
$k$ and every integer $n \ge 1$, the torsion ratio of $A / \mathfrak{m}_A^n$ over $A$ equals
$n + 1$. -/
theorem torsionRatio_mvPowerSeries_quotient_maximalIdeal_pow (k : Type u) [Field k] (n : ℕ)
    (hn : 1 ≤ n) :
    torsionRatio (MvPowerSeries (Fin 2) k)
      (MvPowerSeries (Fin 2) k ⧸ maximalIdeal (MvPowerSeries (Fin 2) k) ^ n) = (n + 1 : ℚ) := by
  classical
  let A := MvPowerSeries (Fin 2) k
  have : IsNoetherianRing A := isNoetherianRing_mvPowerSeries_fin_two k
  let I : Ideal A := maximalIdeal A ^ n
  have hI_le : I ≤ maximalIdeal A := Ideal.pow_le_self (by omega)
  let π : (Fin 1 → A) →ₗ[A] A ⧸ I := I.mkQ ∘ₗ LinearMap.proj 0
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; exact ⟨fun _ ↦ a, rfl⟩
  have hπ_ker : LinearMap.ker π ≤ maximalIdeal A • ⊤ := fun u hu ↦ by
    rw [mem_ideal_smul_pi_iff]; intro j; fin_cases j
    exact hI_le (Ideal.Quotient.eq_zero_iff_mem.mp hu)
  let eKer : LinearMap.ker π ≃ₗ[A] I :=
    { toFun := fun u ↦ ⟨u.1 0, Ideal.Quotient.eq_zero_iff_mem.mp u.2⟩
      invFun := fun a ↦ ⟨fun _ ↦ a.1, Ideal.Quotient.eq_zero_iff_mem.mpr a.2⟩
      left_inv := fun u ↦ by ext j; fin_cases j; rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan_eq :
      (⊤ : Submodule A (LinearMap.ker π)).spanFinrank = (⊤ : Submodule A I).spanFinrank := by
    have : Module.Finite A (LinearMap.ker π) := Module.IsNoetherian.finite A _
    have : Module.Finite A I := Module.IsNoetherian.finite A _
    rw [← torResidueFinrank_zero_eq_spanFinrank A (LinearMap.ker π),
      ← torResidueFinrank_zero_eq_spanFinrank A I,
      torResidueFinrank_zero_eq_finrank_tensor, torResidueFinrank_zero_eq_finrank_tensor]
    exact ((eKer.lTensor (ResidueField A)).extendScalarsOfSurjective residue_surjective).finrank_eq
  let monExp (i : Fin (n + 1)) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 i.1 + Finsupp.single 1 (n - i.1)
  have hmonExp_deg (i : Fin (n + 1)) : (monExp i).degree = n := by
    dsimp only [monExp]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
  have hmonExp_inj : Function.Injective monExp := fun i₁ i₂ h ↦ by
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    simp only [monExp, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
    exact Fin.ext h0
  let g (i : Fin (n + 1)) : A := MvPowerSeries.X 0 ^ i.1 * MvPowerSeries.X 1 ^ (n - i.1)
  have hg_eq_monomial (i : Fin (n + 1)) : g i = MvPowerSeries.monomial (monExp i) 1 := by
    ext d; dsimp only [g]
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
      MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
    by_cases hd : monExp i = d
    · subst hd; simp [monExp]
    · simp only [ite_eq_right (Ne.symm hd)]
      split_ifs with hle hsub
      · dsimp only [monExp] at hd
        exact (hd (by rw [← hsub, add_tsub_cancel_of_le hle])).elim
      · exact mul_zero 1
      · rfl
  have hX_mem (s : Fin 2) : (MvPowerSeries.X s : A) ∈ maximalIdeal A := by
    rw [mem_maximalIdeal_mvPowerSeries_iff, MvPowerSeries.constantCoeff_X]
  have hg_mem (i : Fin (n + 1)) : g i ∈ I := by
    have hmul : g i ∈ maximalIdeal A ^ (i.1 + (n - i.1)) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hX_mem 0) _) (Ideal.pow_mem_pow (hX_mem 1) _)
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)] at hmul
  have hspan_I : (⊤ : Submodule A I).spanFinrank = n + 1 := by
    have : Module.Finite A I := Module.IsNoetherian.finite A I
    refine le_antisymm ?_ ?_
    · have hpow_le : ∀ m : ℕ, maximalIdeal A ^ m ≤
          Ideal.span (Set.range fun i : Fin (m + 1) ↦
            (MvPowerSeries.X (0 : Fin 2) ^ i.1 * MvPowerSeries.X (1 : Fin 2) ^ (m - i.1) : A)) := by
        intro m; induction m with
        | zero =>
          rw [pow_zero]; intro a _
          have h1 : (1 : A) ∈ Ideal.span (Set.range fun i : Fin 1 ↦
              (MvPowerSeries.X (0 : Fin 2) ^ i.1 *
                MvPowerSeries.X (1 : Fin 2) ^ (0 - i.1) : A)) := Ideal.subset_span ⟨0, by simp⟩
          exact (mul_one a) ▸ Ideal.mul_mem_left _ a h1
        | succ m ih =>
          rw [pow_succ, Submodule.mul_le]; intro a ha b hb
          have hb' : b ∈ Ideal.span {MvPowerSeries.X (0 : Fin 2), MvPowerSeries.X (1 : Fin 2)} :=
            maximalIdeal_mvPowerSeries_fin_two_eq_span k ▸ hb
          refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [right_distrib]; exact add_mem h₁ h₂)
            (fun c u _ hu ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hu) (ih ha)
          obtain ⟨i, rfl⟩ := hu
          refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [left_distrib]; exact add_mem h₁ h₂)
            (fun c v _ hv ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c hv) hb'
          rcases hv with rfl | rfl
          · refine Ideal.subset_span ⟨⟨i.1 + 1, by omega⟩, ?_⟩
            dsimp; rw [show m + 1 - (i.1 + 1) = m - i.1 by omega, pow_succ]; ring
          · refine Ideal.subset_span ⟨⟨i.1, by omega⟩, ?_⟩
            dsimp; rw [show m + 1 - i.1 = (m - i.1) + 1 by omega, pow_succ]; ring
      rw [Submodule.spanFinrank_top]
      have hI_eq : I = Ideal.span (Set.range g) :=
        le_antisymm (hpow_le n) (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg_mem i))
      rw [hI_eq]
      exact (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
        (Submodule.fg_span (Set.finite_range g)) (n + 1)).mpr ⟨g, rfl⟩
    · set m := (⊤ : Submodule A I).spanFinrank
      obtain ⟨g', hg'⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
        (Module.Finite.fg_top (R := A) (M := I)) m).mp le_rfl
      let Ψ : I →ₗ[k] (Fin (n + 1) → k) :=
        { toFun := fun z i ↦ MvPowerSeries.coeff (monExp i) z.1
          map_add' := fun z₁ z₂ ↦ by ext i; exact map_add _ z₁.1 z₂.1
          map_smul' := fun c z ↦ by
            ext i; exact (MvPowerSeries.coeff (R := k) (monExp i)).map_smul c z.1 }
      have hΨ_smul (a : A) (z : I) : Ψ (a • z) = MvPowerSeries.constantCoeff a • Ψ z := by
        ext i
        change MvPowerSeries.coeff (monExp i) (a * z.1) =
          MvPowerSeries.constantCoeff a * MvPowerSeries.coeff (monExp i) z.1
        rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, monExp i)]
        · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        · intro x hx hne
          have hx_eq : x.1 + x.2 = monExp i := Finset.mem_antidiagonal.mp hx
          have hx1_ne : x.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using hx_eq))
          obtain ⟨j, hj⟩ : ∃ j, x.1 j ≠ 0 := by by_contra! hall; exact hx1_ne (Finsupp.ext hall)
          have hdeg1 : x.1 j ≤ x.1.degree :=
            Finset.single_le_sum (f := fun l ↦ x.1 l) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj)
          have hdeg_sum : x.1.degree + x.2.degree = n := by rw [← map_add, hx_eq, hmonExp_deg]
          rw [coeff_eq_zero_of_mem_maximalIdeal_pow z.2 x.2 (by omega), mul_zero]
        · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (zero_add _))).elim
      have hΨ_surj : Function.Surjective Ψ := fun v ↦ by
        refine ⟨∑ i : Fin (n + 1), v i • ⟨g i, hg_mem i⟩, ?_⟩
        ext j; rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · rw [map_smul, Pi.smul_apply, smul_eq_mul]
          change v j * MvPowerSeries.coeff (monExp j) (g j) = v j
          rw [hg_eq_monomial, MvPowerSeries.coeff_monomial_same, mul_one]
        · intro i _ hij; rw [map_smul, Pi.smul_apply, smul_eq_mul]
          change v i * MvPowerSeries.coeff (monExp j) (g i) = 0
          rw [hg_eq_monomial, MvPowerSeries.coeff_monomial_ne (hmonExp_inj.ne hij.symm), mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      have hcomb : LinearMap.range (Fintype.linearCombination k (Ψ ∘ g')) = ⊤ := by
        rw [Fintype.range_linearCombination, eq_top_iff]; intro v _
        obtain ⟨z, rfl⟩ := hΨ_surj v
        have hz : z ∈ Submodule.span A (Set.range g') := hg' ▸ Submodule.mem_top
        exact Submodule.span_induction
          (by rintro _ ⟨l, rfl⟩; exact Submodule.subset_span ⟨l, rfl⟩)
          (by rw [map_zero]; exact zero_mem _)
          (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
          (fun a _ _ hx ↦ by rw [hΨ_smul]; exact Submodule.smul_mem _ _ hx) hz
      calc n + 1 = Module.finrank k (Fin (n + 1) → k) := by simp
        _ = Module.finrank k (LinearMap.range (Fintype.linearCombination k (Ψ ∘ g'))) := by
          rw [hcomb, finrank_top]
        _ ≤ Module.finrank k (Fin m → k) := LinearMap.finrank_range_le _
        _ = m := by simp
  rw [(torsionRatio_eq_spanFinrank_ker_div A (A ⧸ I) π hπ_surj hπ_ker).2, hspan_eq, hspan_I]
  simp

end PowerSeriesExample

end TorsionRatio

end Papers.arxiv_2204_07006


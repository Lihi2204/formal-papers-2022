module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nate Harman, Christopher Ryba, "A
   Tensor-Cube Version of the Saxl Conjecture", arXiv:2206.13769,
   https://arxiv.org/abs/2206.13769, DOI: https://doi.org/10.5802/alco.267. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Modular.BrauerSimpleCount
public import PaperLib.RepresentationTheory.Modular.WittProjectiveLift
public import PaperLib.RepresentationTheory.SymmetricGroup.CoreSpecht
public import PaperLib.RepresentationTheory.SymmetricGroup.IntegralSpecht
public import PaperLib.RepresentationTheory.SymmetricGroup.ModularSimple
public import Papers.arxiv_2206_13769.Combinatorics

import PaperLib.Combinatorics.Young.DominanceKostka
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-!
# Modular Representation Theory Proof of the Tensor-Cube Version of the Saxl Conjecture

Section 3 (Lemma 7 parts (1)–(4), Lemma 8 parts (1)–(3), the second proof of Theorem 1 via
`2`-modular representation theory, and the closing Remark on the `2`-modular strengthened Saxl
tensor cube) of Nate Harman and Christopher Ryba, *"A Tensor-Cube Version of the Saxl Conjecture"*
(`arXiv:2206.13769`, Algebraic Combinatorics 2023, DOI `10.5802/alco.267`), proved under standard
Lean axioms independently of Section 2's combinatorial proof in `Combinatorics.lean`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_13769`:
* **Lemma 7**: `lemma_projectives_one_*`, `lemma_projectives_two_*`,
  `wittVectorResidue_surjective`, `wittVectorResidue_ker`, `lemma_projectives_three_*`,
  `lemma_projectives_four_*`.
* **Lemma 8**: `lemma_symmodular_one_*`, `lemma_symmodular_two_*`,
  `lemma_symmodular_three_*`.
* **Second Proof of Theorem 1 & Closing Remark**:
  `dominates_staircasePartition_of_isPRegular_two`, `modularSpechtSimple`,
  `jordanHolderMultiplicity_pos_*`, `exists_retract_spechtHead_tensor_staircase_cube`,
  `remark_two_modular_saxl_cube`, `staircaseCubeRep`,
  `projective_wittVector_staircase_cube_lattice`, `theorem_main_modular_*`.

## Source correspondence

* Section 3 (`\label{thm:projectives}`, Second Proof of
  `\label{thm:main}`, and Closing Remark) of `arXiv:2206.13769`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_13769

open CategoryTheory CategoryTheory.MonoidalCategory
open RepresentationTheory.Modular RepresentationTheory.SymmetricGroup
open scoped BigOperators MonoidAlgebra Pointwise

universe u v w

private noncomputable def fdRepOfRepEquiv {R : Type u} {G : Type v} {W : Type u} [CommRing R]
    [Monoid G] [AddCommGroup W] [Module R W] [Module.Finite R W] (ρ : Representation R G W) :
    Representation.Equiv (FDRep.of ρ).ρ ρ :=
  Representation.Equiv.mk (LinearEquiv.refl R _) fun g ↦ LinearMap.ext fun v ↦
    congrArg (fun σ ↦ σ g v) (FDRep.of_ρ' ρ)

private noncomputable def fdRepIsoOfAsModuleLinearEquivLocal {K : Type u} {G : Type v}
    [Field K] [Group G] {X Y : FDRep K G}
    (e : Representation.asModule X.ρ ≃ₗ[K[G]] Representation.asModule Y.ρ) : X ≅ Y where
  hom := fdRepHomOfAsModuleLinearMap e.toLinearMap
  inv := fdRepHomOfAsModuleLinearMap e.symm.toLinearMap
  hom_inv_id := asModuleLinearMap_injective (by ext x; simp)
  inv_hom_id := asModuleLinearMap_injective (by ext x; simp)

/-! ### 1. Lemma 7: Projectives in Modular Representation Theory -/

section Lemma7

/-- **Lemma 7(1), PIM–simple bijection (`SimpleClasses` form)**. -/
noncomputable def lemma_projectives_one_equiv_simpleClasses (k : Type u) (G : Type v) [Field k]
    [Group G] [Finite G] : ProjIndecClasses k G ≃ TauCeti.SimpleClasses (FDRep k G) :=
  projIndecClassesEquivSimpleClasses

/-- **Lemma 7(1), PIM–simple bijection (`SimpleFDRepClasses` form)**. -/
noncomputable def lemma_projectives_one_equiv_simpleFDRepClasses (k : Type u) (G : Type v) [Field k]
    [Group G] [Finite G] : ProjIndecClasses k G ≃ TauCeti.SimpleFDRepClasses k G :=
  projIndecClassesEquivSimpleFDRepClasses

/-- **Lemma 7(1), equality of PIM and simple counts**. -/
theorem lemma_projectives_one_card_simpleClasses (k : Type u) (G : Type v) [Field k] [Group G]
    [Finite G] : Nat.card (ProjIndecClasses k G) = Nat.card (TauCeti.SimpleClasses (FDRep k G)) :=
  card_projIndecClasses_eq_card_simpleClasses

/-- **Lemma 7(1), equality of PIM and `SimpleFDRepClasses` counts**. -/
theorem lemma_projectives_one_card_simpleFDRepClasses (k : Type u) (G : Type v) [Field k] [Group G]
    [Finite G] : Nat.card (ProjIndecClasses k G) = Nat.card (TauCeti.SimpleFDRepClasses k G) :=
  card_projIndecClasses_eq_card_simpleFDRepClasses

/-- **Lemma 7(1), Brauer PIM count**. -/
theorem lemma_projectives_one_card_pRegularConjClasses (k : Type u) (p : ℕ) (G : Type v) [Field k]
    [IsAlgClosed k] [CharP k p] [Fact p.Prime] [Group G] [Finite G] :
    Nat.card (ProjIndecClasses k G) = Nat.card (PRegularConjClasses p G) :=
  card_projIndecClasses_eq_card_pRegularConjClasses p

/-- **Lemma 7(1), three-way PIM / simple / `p`-regular class count**. -/
theorem lemma_projectives_one_counts (k : Type u) (p : ℕ) (G : Type v) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [Group G] [Finite G] :
    Nat.card (ProjIndecClasses k G) = Nat.card (TauCeti.SimpleClasses (FDRep k G)) ∧
      Nat.card (TauCeti.SimpleClasses (FDRep k G)) = Nat.card (PRegularConjClasses p G) :=
  ⟨card_projIndecClasses_eq_card_simpleClasses, card_simpleClasses_eq_card_pRegularConjClasses p⟩

/-- **Lemma 7(1), unique irreducible head quotient of a PIM**. -/
theorem lemma_projectives_one_unique_pim_quotient {k : Type u} {G : Type v} [Field k] [Group G]
    [Finite G] (S : FDRep k G) [Simple S] :
    ∃ P : FDRep k G, IsProjIndec P ∧ Nonempty (simpleHeadFDRep P ≅ S) ∧ (∃ π : P ⟶ S, Epi π) ∧
      ∀ Q : FDRep k G, IsProjIndec Q → (∃ f : Q ⟶ S, f ≠ 0) → Nonempty (Q ≅ P) := by
  obtain ⟨P, π, hπ⟩ := exists_projectiveCover_fdRep S
  have hP := isProjIndec_of_isProjectiveCover_simple hπ
  have hπ_ne : π ≠ 0 := fun h0 ↦ by
    have : Nontrivial (Representation.asModule S.ρ) := IsSimpleModule.nontrivial k[G] _
    obtain ⟨y, hy⟩ := exists_ne (0 : Representation.asModule S.ρ)
    obtain ⟨x, hx⟩ := hπ.surjective y
    rw [h0, asModuleLinearMap_zero, LinearMap.zero_apply] at hx; exact hy hx.symm
  obtain ⟨eHead⟩ := (iso_simpleHeadFDRep_of_ne_zero hP hπ_ne).2.2
  exact ⟨P, hP, ⟨eHead.symm⟩, ⟨π, (epi_fdRep_iff_surjective π).mpr hπ.surjective⟩,
    fun Q hQ ⟨f, hf⟩ ↦ ⟨(exists_iso_of_isProjectiveCover_fdRep
      (iso_simpleHeadFDRep_of_ne_zero hQ hf).2.1 hπ).choose⟩⟩

/-- **Lemma 7(2), left projective tensor ideal**. -/
theorem lemma_projectives_two_tensor_left {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    (P V : FDRep k G) [Projective P] : Projective (P ⊗ V) := projective_tensor_left P V

/-- **Lemma 7(2), right projective tensor ideal**. -/
theorem lemma_projectives_two_tensor_right {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    (V P : FDRep k G) [Projective P] : Projective (V ⊗ P) := projective_tensor_right V P

/-- **Lemma 7(2), PIM as a direct summand of `P ⊗ X`**. -/
theorem lemma_projectives_two_exists_simple_retract_left {k : Type u} {G : Type v} [Field k]
    [Group G] [Finite G] (P P' : FDRep k G) [Projective P] [Nontrivial P] (hP' : IsProjIndec P') :
    ∃ (X : FDRep k G) (_ : Simple X) (i : P' ⟶ P ⊗ X) (r : P ⊗ X ⟶ P'), i ≫ r = 𝟙 P' :=
  exists_simple_retract_tensor_left P P' hP'

/-- **Lemma 7(2), PIM as a direct summand of `X ⊗ P`**. -/
theorem lemma_projectives_two_exists_simple_retract_right {k : Type u} {G : Type v} [Field k]
    [Group G] [Finite G] (P P' : FDRep k G) [Projective P] [Nontrivial P] (hP' : IsProjIndec P') :
    ∃ (X : FDRep k G) (_ : Simple X) (i : P' ⟶ X ⊗ P) (r : X ⊗ P ⟶ P'), i ≫ r = 𝟙 P' :=
  exists_simple_retract_tensor_right P P' hP'

/-- **Lemma 7(2), extension-splitting on subquotients**. -/
theorem lemma_projectives_two_retract_of_subquotient {k : Type u} {G : Type v} [Field k] [Group G]
    [Finite G] {V S : FDRep k G} (P : FDRep k G) [Projective P]
    {W₁ W₂ : Submodule k[G] (Representation.asModule V.ρ)}
    (e : Representation.asModule S.ρ ≃ₗ[k[G]] (↥W₂ ⧸ W₁.submoduleOf W₂)) :
    ∃ (i : S ⊗ P ⟶ V ⊗ P) (r : V ⊗ P ⟶ S ⊗ P), i ≫ r = 𝟙 (S ⊗ P) :=
  exists_retract_tensor_right_of_subquotient P e

/-- **Lemma 7(2), extension-splitting from positive multiplicity**. -/
theorem lemma_projectives_two_retract_of_jordanHolderMultiplicity_pos {k : Type u} {G : Type v}
    [Field k] [Group G] [Finite G] {V S : FDRep k G} [Simple S] (P : FDRep k G) [Projective P]
    (hpos : let _ := Module.Finite.equiv (Representation.asModuleEquiv V.ρ).symm
      let _ : IsNoetherian k[G] (Representation.asModule V.ρ) :=
        isNoetherian_of_tower k inferInstance
      let _ : IsArtinian k[G] (Representation.asModule V.ρ) := isArtinian_of_tower k inferInstance
      0 < TauCeti.jordanHolderMultiplicity k[G] (Representation.asModule V.ρ)
        (Representation.asModule S.ρ)) :
    ∃ (i : S ⊗ P ⟶ V ⊗ P) (r : V ⊗ P ⟶ S ⊗ P), i ≫ r = 𝟙 (S ⊗ P) :=
  exists_retract_tensor_right_of_jordanHolderMultiplicity_pos P hpos

/-- Surjectivity of the canonical residue map `WittVector p k →+* k` for `IsAlgClosed k`. -/
theorem wittVectorResidue_surjective (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    [CharP k p] : let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
    Function.Surjective (algebraMap (WittVector p k) k) :=
  let _ : PerfectRing k p := perfectRing_of_isAlgClosed p k; WittVector.constantCoeff_surjective p

/-- Identification of `ker (algebraMap (WittVector p k) k)` with the maximal ideal of `W(k)`. -/
theorem wittVectorResidue_ker (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    [CharP k p] : let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
    RingHom.ker (algebraMap (WittVector p k) k) = IsLocalRing.maximalIdeal (WittVector p k) :=
  let _ : PerfectRing k p := perfectRing_of_isAlgClosed p k
  wittVector_ker_constantCoeff_eq_maximalIdeal p k

/-- **Lemma 7(3), Witt-vector projective lifting (`k[G]`-module)**. -/
theorem lemma_projectives_three_module_lift {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Group G] [Finite G] (P : Type u) [AddCommGroup P] [Module k[G] P]
    [Module.Finite k[G] P] [Module.Projective k[G] P] :
    let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
    ∃ (Ptilde : Type u) (_ : AddCommGroup Ptilde) (_ : Module (WittVector p k) Ptilde)
      (_ : Module (WittVector p k)[G] Ptilde)
      (_ : IsScalarTower (WittVector p k) (WittVector p k)[G] Ptilde),
      CharZero (WittVector p k) ∧ Module.Finite (WittVector p k)[G] Ptilde ∧
      Module.Projective (WittVector p k)[G] Ptilde ∧ Module.Finite (WittVector p k) Ptilde ∧
      Module.Free (WittVector p k) Ptilde ∧ Nonempty ((Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule ≃ₗ[k[G]] P) ∧
      (let _ : Module k[G] (Ptilde ⧸ (IsLocalRing.maximalIdeal (WittVector p k) •
          (⊤ : Submodule (WittVector p k) Ptilde))) := residueQuotientModule (WittVector p k) k G
            (wittVectorResidue_surjective p k) (wittVectorResidue_ker p k) Ptilde;
        Nonempty ((Ptilde ⧸ (IsLocalRing.maximalIdeal (WittVector p k) •
          (⊤ : Submodule (WittVector p k) Ptilde))) ≃ₗ[k[G]] P)) := by
  let _ : PerfectRing k p := perfectRing_of_isAlgClosed p k
  let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
  obtain ⟨Ptilde, _, _, _, _, hfinG, hprojG, hfinO, hfreeO, ⟨eBC⟩⟩ :=
    exists_projective_lift_wittVector (p := p) (k := k) (G := G) rfl P
  exact ⟨Ptilde, inferInstance, inferInstance, inferInstance, inferInstance,
    wittVector_charZero p k, hfinG, hprojG, hfinO, hfreeO, ⟨eBC⟩,
    ⟨(residueQuotientEquivBaseChange (WittVector p k) k G (wittVectorResidue_surjective p k)
      (wittVectorResidue_ker p k) Ptilde).trans eBC⟩⟩

/-- **Lemma 7(3), Witt-vector projective lifting (`FDRep` form)**. -/
theorem lemma_projectives_three_fdRep_lift {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Group G] [Finite G] (P : FDRep k G) [Projective P] :
    let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
    ∃ (Ptilde : Type u) (_ : AddCommGroup Ptilde) (_ : Module (WittVector p k) Ptilde)
      (_ : Module (WittVector p k)[G] Ptilde)
      (_ : IsScalarTower (WittVector p k) (WittVector p k)[G] Ptilde)
      (_ : Module.Finite (WittVector p k) Ptilde),
      Module.Finite (WittVector p k)[G] Ptilde ∧ Module.Projective (WittVector p k)[G] Ptilde ∧
      Module.Free (WittVector p k) Ptilde ∧ Nonempty (FDRep.of (Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)) ≅ P) ∧
      (let _ : Module k[G] (Ptilde ⧸ (IsLocalRing.maximalIdeal (WittVector p k) •
          (⊤ : Submodule (WittVector p k) Ptilde))) := residueQuotientModule (WittVector p k) k G
            (wittVectorResidue_surjective p k) (wittVectorResidue_ker p k) Ptilde;
        Nonempty ((Ptilde ⧸ (IsLocalRing.maximalIdeal (WittVector p k) •
          (⊤ : Submodule (WittVector p k) Ptilde))) ≃ₗ[k[G]] Representation.asModule P.ρ)) := by
  let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
  have : Module.Finite k[G] (Representation.asModule P.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have := (projective_fdRep_iff_moduleProjective P).mp inferInstance
  obtain ⟨Ptilde, _, _, _, _, _, hfinG, hprojG, hfinO, hfreeO, ⟨eBC⟩, ⟨eQuot⟩⟩ :=
    lemma_projectives_three_module_lift (p := p) (k := k) (G := G) (Representation.asModule P.ρ)
  exact ⟨Ptilde, inferInstance, inferInstance, inferInstance, inferInstance, hfinO, hfinG, hprojG,
    hfreeO, ⟨fdRepIsoOfAsModuleLinearEquivLocal ((TauCeti.Representation.asModuleLinearEquivOfEquiv
      (fdRepOfRepEquiv _)).trans eBC)⟩, ⟨eQuot⟩⟩

/-- **Lemma 7(3), indecomposability under Witt-vector reduction**. -/
theorem lemma_projectives_three_indecomposable_iff {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (WittVector p k) k] [Group G] [Finite G]
    (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff) {Ptilde P : Type u}
    [AddCommGroup Ptilde] [Module (WittVector p k) Ptilde] [Module (WittVector p k)[G] Ptilde]
    [IsScalarTower (WittVector p k) (WittVector p k)[G] Ptilde]
    [Module.Finite (WittVector p k)[G] Ptilde] [Module.Projective (WittVector p k)[G] Ptilde]
    [AddCommGroup P] [Module k[G] P] (eP : (Representation.baseChange k
      (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule ≃ₗ[k[G]] P) :
    TauCeti.IsIndecomposableModule (WittVector p k)[G] Ptilde ↔
      TauCeti.IsIndecomposableModule k[G] P :=
  let _ : PerfectRing k p := perfectRing_of_isAlgClosed p k
  isIndecomposableModule_iff_reduction_wittVector hAlg eP

/-- **Lemma 7(3), direct-summand lifting to `WittVector p k`**. -/
theorem lemma_projectives_three_lift_split {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (WittVector p k) k] [Group G] [Finite G]
    (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff) {Ptilde Qtilde P Q : Type u}
    [AddCommGroup Ptilde] [Module (WittVector p k) Ptilde] [Module (WittVector p k)[G] Ptilde]
    [IsScalarTower (WittVector p k) (WittVector p k)[G] Ptilde]
    [Module.Projective (WittVector p k)[G] Ptilde] [AddCommGroup Qtilde]
    [Module (WittVector p k) Qtilde] [Module (WittVector p k)[G] Qtilde]
    [IsScalarTower (WittVector p k) (WittVector p k)[G] Qtilde]
    [Module.Finite (WittVector p k)[G] Qtilde] [Module.Projective (WittVector p k)[G] Qtilde]
    [AddCommGroup P] [Module k[G] P] [AddCommGroup Q] [Module k[G] Q]
    (eP : (Representation.baseChange k
      (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule ≃ₗ[k[G]] P)
    (eQ : (Representation.baseChange k
      (Representation.ofModule' (k := WittVector p k) (G := G) Qtilde)).asModule ≃ₗ[k[G]] Q)
    (hsplit : ∃ (i : Q →ₗ[k[G]] P) (r : P →ₗ[k[G]] Q), r ∘ₗ i = LinearMap.id) :
    ∃ (iW : Qtilde →ₗ[(WittVector p k)[G]] Ptilde) (rW : Ptilde →ₗ[(WittVector p k)[G]] Qtilde),
      rW ∘ₗ iW = LinearMap.id :=
  let _ : PerfectRing k p := perfectRing_of_isAlgClosed p k
  exists_split_wittVector_of_reduction_split hAlg eP eQ hsplit

/-- **Lemma 7(3), generic-fiber direct-summand lifting**. -/
theorem lemma_projectives_three_lift_generic_split {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (WittVector p k) k] [Group G] [Finite G]
    (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff) {Ptilde Qtilde P Q : Type u}
    [AddCommGroup Ptilde] [Module (WittVector p k) Ptilde] [Module (WittVector p k)[G] Ptilde]
    [IsScalarTower (WittVector p k) (WittVector p k)[G] Ptilde]
    [Module.Projective (WittVector p k)[G] Ptilde] [AddCommGroup Qtilde]
    [Module (WittVector p k) Qtilde] [Module (WittVector p k)[G] Qtilde]
    [IsScalarTower (WittVector p k) (WittVector p k)[G] Qtilde]
    [Module.Finite (WittVector p k)[G] Qtilde] [Module.Projective (WittVector p k)[G] Qtilde]
    [AddCommGroup P] [Module k[G] P] [AddCommGroup Q] [Module k[G] Q]
    (eP : (Representation.baseChange k
      (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule ≃ₗ[k[G]] P)
    (eQ : (Representation.baseChange k
      (Representation.ofModule' (k := WittVector p k) (G := G) Qtilde)).asModule ≃ₗ[k[G]] Q)
    (hsplit : ∃ (i : Q →ₗ[k[G]] P) (r : P →ₗ[k[G]] Q), r ∘ₗ i = LinearMap.id) :
    ∃ (iK : (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) Qtilde)).asModule
        →ₗ[(FractionRing (WittVector p k))[G]]
        (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule)
      (rK : (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule
        →ₗ[(FractionRing (WittVector p k))[G]]
        (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) Qtilde)).asModule),
      rK ∘ₗ iK = LinearMap.id :=
  let _ : PerfectRing k p := perfectRing_of_isAlgClosed p k
  exists_generic_split_wittVector_of_reduction_split hAlg eP eQ hsplit

/-- **Lemma 7(4), ordinary irreducibles in generic fibers (`K[G]`)**. -/
theorem lemma_projectives_four_module {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Group G] [Finite G] (V : Type u) [AddCommGroup V]
    [Module (FractionRing (WittVector p k)) V] [Module (FractionRing (WittVector p k))[G] V]
    [IsScalarTower (FractionRing (WittVector p k)) (FractionRing (WittVector p k))[G] V]
    [Module.Finite (FractionRing (WittVector p k)) V]
    [IsSimpleModule (FractionRing (WittVector p k))[G] V] :
    let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
    ∃ (Ptilde : Type u) (_ : AddCommGroup Ptilde) (_ : Module (WittVector p k) Ptilde)
      (_ : Module (WittVector p k)[G] Ptilde)
      (_ : IsScalarTower (WittVector p k) (WittVector p k)[G] Ptilde),
      Module.Finite (WittVector p k)[G] Ptilde ∧ Module.Projective (WittVector p k)[G] Ptilde ∧
      Module.Finite (WittVector p k) Ptilde ∧ Module.Free (WittVector p k) Ptilde ∧
      TauCeti.IsIndecomposableModule (WittVector p k)[G] Ptilde ∧
      TauCeti.IsIndecomposableModule k[G] (Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule ∧
      ∃ (ι : V →ₗ[(FractionRing (WittVector p k))[G]]
          (Representation.baseChange (FractionRing (WittVector p k))
            (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule)
        (π : (Representation.baseChange (FractionRing (WittVector p k))
            (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule
          →ₗ[(FractionRing (WittVector p k))[G]] V),
        π ∘ₗ ι = LinearMap.id ∧ Function.Injective ι := by
  let _ : PerfectRing k p := perfectRing_of_isAlgClosed p k
  let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
  obtain ⟨Ptilde, _, _, _, _, hfinG, hprojG, hfinO, hfreeO, hindO, hindk, ι, π, hsplit⟩ :=
    exists_pim_lift_split_of_isSimpleModule_wittVector (p := p) (k := k) (G := G) rfl V
  exact ⟨Ptilde, inferInstance, inferInstance, inferInstance, inferInstance, hfinG, hprojG,
    hfinO, hfreeO, hindO, hindk, ι, π, hsplit,
    Function.HasLeftInverse.injective ⟨π, fun v ↦ LinearMap.congr_fun hsplit v⟩⟩

/-- **Lemma 7(4), generic-fiber summand (`FDRep` form)**. -/
theorem lemma_projectives_four_fdRep {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Group G] [Finite G]
    (V : FDRep (FractionRing (WittVector p k)) G) [Simple V] :
    let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
    ∃ (Ptilde : Type u) (_ : AddCommGroup Ptilde) (_ : Module (WittVector p k) Ptilde)
      (_ : Module (WittVector p k)[G] Ptilde)
      (_ : IsScalarTower (WittVector p k) (WittVector p k)[G] Ptilde)
      (_ : Module.Finite (WittVector p k) Ptilde),
      Module.Finite (WittVector p k)[G] Ptilde ∧ Module.Projective (WittVector p k)[G] Ptilde ∧
      Module.Free (WittVector p k) Ptilde ∧
      TauCeti.IsIndecomposableModule (WittVector p k)[G] Ptilde ∧
      TauCeti.IsIndecomposableModule k[G] (Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)).asModule ∧
      ∃ (i : V ⟶ FDRep.of (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)))
        (r : FDRep.of (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)) ⟶ V),
        i ≫ r = 𝟙 V ∧ Mono i := by
  let K := FractionRing (WittVector p k)
  let _ : Algebra (WittVector p k) k := wittVectorResidueAlgebra p k
  have : Module.Finite K (Representation.asModule V.ρ) :=
    Module.Finite.equiv (Representation.asModuleEquiv V.ρ).symm
  have : IsSimpleModule K[G] (Representation.asModule V.ρ) :=
    (Representation.irreducible_iff_isSimpleModule_asModule V.ρ).mp
      ((FDRep.simple_iff_isIrreducible V).mp inferInstance)
  obtain ⟨Ptilde, _, _, _, _, hfinG, hprojG, hfinO, hfreeO, hindO, hindk, ι, π, hsplit, _⟩ :=
    lemma_projectives_four_module (p := p) (k := k) (G := G) (Representation.asModule V.ρ)
  let ρK := Representation.baseChange K
    (Representation.ofModule' (k := WittVector p k) (G := G) Ptilde)
  let eAsMod := TauCeti.Representation.asModuleLinearEquivOfEquiv (fdRepOfRepEquiv ρK)
  let i : V ⟶ FDRep.of ρK := fdRepHomOfAsModuleLinearMap (eAsMod.symm.toLinearMap ∘ₗ ι)
  let r : FDRep.of ρK ⟶ V := fdRepHomOfAsModuleLinearMap (π ∘ₗ eAsMod.toLinearMap)
  have hir : i ≫ r = 𝟙 V := asModuleLinearMap_injective <| by
    rw [asModuleLinearMap_comp, asModuleLinearMap_id,
      asModuleLinearMap_fdRepHomOfAsModuleLinearMap, asModuleLinearMap_fdRepHomOfAsModuleLinearMap]
    ext v; rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, eAsMod.apply_symm_apply]
    exact LinearMap.congr_fun hsplit v
  refine ⟨Ptilde, inferInstance, inferInstance, inferInstance, inferInstance, hfinO, hfinG,
    hprojG, hfreeO, hindO, hindk, i, r, hir, ⟨fun _ _ hg ↦ ?_⟩⟩
  have h := hg =≫ r
  rwa [Category.assoc, Category.assoc, hir, Category.comp_id, Category.comp_id] at h

end Lemma7

/-! ### 2. Lemma 8: Modular Representations of Symmetric Groups -/

section Lemma8

/-- **Lemma 8(1), bijection (`SimpleClasses` form)**. -/
noncomputable def lemma_symmodular_one_equiv_simpleClasses (k : Type u) (p n : ℕ) [Field k]
    [IsAlgClosed k] [CharP k p] [Fact p.Prime] :
    {lam : n.Partition // IsPRegular p lam} ≃
      TauCeti.SimpleClasses (FDRep k (Equiv.Perm (Fin n))) :=
  simpleSpechtEquivSimpleClasses k p n

/-- **Lemma 8(1), bijection (`SimpleFDRepClasses` form)**. -/
noncomputable def lemma_symmodular_one_equiv_simpleFDRepClasses (k : Type u) (p n : ℕ) [Field k]
    [IsAlgClosed k] [CharP k p] [Fact p.Prime] :
    {lam : n.Partition // IsPRegular p lam} ≃
      TauCeti.SimpleFDRepClasses k (Equiv.Perm (Fin n)) :=
  simpleSpechtEquivSimpleFDRepClasses k p n

/-- **Lemma 8(1), unique `p`-regular label for every simple object**. -/
theorem lemma_symmodular_one_existsUnique {k : Type u} {p n : ℕ} [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] (X : FDRep k (Equiv.Perm (Fin n))) [Simple X] :
    ∃! lam : n.Partition, IsPRegular p lam ∧ Nonempty (X ≅ spechtHeadFDRep k lam) :=
  existsUnique_isPRegular_iso_spechtHeadFDRep X

/-- **Lemma 8(1), module-level classification**. -/
theorem lemma_symmodular_one_existsUnique_module {k : Type u} {p n : ℕ} [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] (M : Type w) [AddCommGroup M] [Module k[Equiv.Perm (Fin n)] M]
    [IsSimpleModule k[Equiv.Perm (Fin n)] M] :
    ∃! lam : n.Partition, IsPRegular p lam ∧
      Nonempty (M ≃ₗ[k[Equiv.Perm (Fin n)]] Representation.asModule (spechtHead k lam)) :=
  existsUnique_isPRegular_linearEquiv_spechtHead M

/-- **Lemma 8(2), multiplicity one in `S_k^λ`**. -/
theorem lemma_symmodular_two_spechtModule {k : Type u} {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {lam : n.Partition} (hlam : IsPRegular p lam) :
    have : IsNoetherian k[Equiv.Perm (Fin n)]
        (Representation.asModule (TauCeti.spechtModule (R := k) lam).ρ) :=
      isNoetherian_of_tower k inferInstance
    have : IsArtinian k[Equiv.Perm (Fin n)]
        (Representation.asModule (TauCeti.spechtModule (R := k) lam).ρ) :=
      isArtinian_of_tower k inferInstance
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (Representation.asModule (TauCeti.spechtModule (R := k) lam).ρ)
      (Representation.asModule (spechtHead k lam)) = 1 :=
  jordanHolderMultiplicity_spechtHead_spechtModule_eq_one hlam

/-- **Lemma 8(2), multiplicity one in DVR lattice (`k ⊗_R L`)**. -/
theorem lemma_symmodular_two_lattice_baseChange {R K k : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field k] [Algebra R k]
    {p n : ℕ} [Fact p.Prime] [CharP k p] (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {lam : n.Partition} (hlam : IsPRegular p lam) (L : Type w) [AddCommGroup L] [Module R L]
    [Module R[Equiv.Perm (Fin n)] L] [IsScalarTower R R[Equiv.Perm (Fin n)] L]
    [Module.Finite R L] [Module.IsTorsionFree R L]
    (eK : (Representation.baseChange K (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n))
      L)).asModule ≃ₗ[K[Equiv.Perm (Fin n)]]
      Representation.asModule (TauCeti.spechtModule (R := K) lam).ρ) :
    let _ := isNoetherian_baseChange R k (Equiv.Perm (Fin n)) L
    let _ := isArtinian_baseChange R k (Equiv.Perm (Fin n)) L
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule
      (Representation.asModule (spechtHead k lam)) = 1 := by
  intro _ _; let G := Equiv.Perm (Fin n)
  let L₀ := Representation.asModule (TauCeti.spechtModule (R := R) lam).ρ
  have : Module.Finite R L₀ := moduleFinite_spechtModule R lam
  have : Module.Free R L₀ := moduleFree_spechtModule R lam
  let _ := isNoetherian_baseChange R k G L₀; let _ := isArtinian_baseChange R k G L₀
  let eL₀_rep := TauCeti.Representation.equivOfAsModuleLinearEquiv
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := G) L₀)
  let eK₀ := (TauCeti.Representation.asModuleLinearEquivOfEquiv (eL₀_rep.baseChange K)).trans
    (spechtModuleBaseChangeEquiv R K lam)
  let ek₀ := (TauCeti.Representation.asModuleLinearEquivOfEquiv (eL₀_rep.baseChange k)).trans
    (spechtModuleBaseChangeEquiv R k lam)
  have : IsNoetherian k[G] (Representation.asModule (TauCeti.spechtModule (R := k) lam).ρ) :=
    isNoetherian_of_tower k inferInstance
  have : IsArtinian k[G] (Representation.asModule (TauCeti.spechtModule (R := k) lam).ρ) :=
    isArtinian_of_tower k inferInstance
  exact (jordanHolderMultiplicity_baseChange_eq_of_generic_equiv
      hπ_surj hπ_ker (eK.trans eK₀.symm) _).trans
    ((TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv ek₀ _).trans
      (jordanHolderMultiplicity_spechtHead_spechtModule_eq_one hlam))

/-- **Lemma 8(2), multiplicity one in DVR quotient**. -/
theorem lemma_symmodular_two_lattice_quotient {R K k : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field k] [Algebra R k]
    {p n : ℕ} [Fact p.Prime] [CharP k p] (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {lam : n.Partition} (hlam : IsPRegular p lam) (L : Type w) [AddCommGroup L] [Module R L]
    [Module R[Equiv.Perm (Fin n)] L] [IsScalarTower R R[Equiv.Perm (Fin n)] L]
    [Module.Finite R L] [Module.IsTorsionFree R L]
    (eK : (Representation.baseChange K (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n))
      L)).asModule ≃ₗ[K[Equiv.Perm (Fin n)]]
      Representation.asModule (TauCeti.spechtModule (R := K) lam).ρ) :
    let _ := residueQuotientModule R k (Equiv.Perm (Fin n)) hπ_surj hπ_ker L
    let _ := isNoetherian_residueQuotient R k (Equiv.Perm (Fin n)) hπ_surj hπ_ker L
    let _ := isArtinian_residueQuotient R k (Equiv.Perm (Fin n)) hπ_surj hπ_ker L
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L)))
      (Representation.asModule (spechtHead k lam)) = 1 := by
  intro _ _ _
  let _ := isNoetherian_baseChange R k (Equiv.Perm (Fin n)) L
  let _ := isArtinian_baseChange R k (Equiv.Perm (Fin n)) L
  rw [TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
    (residueQuotientEquivBaseChange R k (Equiv.Perm (Fin n)) hπ_surj hπ_ker L)]
  exact lemma_symmodular_two_lattice_baseChange hπ_surj hπ_ker hlam L eK

/-- **Lemma 8(3), `p`-core Specht modules (`FDRep` form)**. -/
theorem lemma_symmodular_three_spechtModule_fdRep {k : Type u} [Field k] {n p : ℕ} [Fact p.Prime]
    [CharP k p] {lam : n.Partition} (hlam : lam.IsCore p) :
    Simple (TauCeti.spechtModule (R := k) lam) ∧ Projective (TauCeti.spechtModule (R := k) lam) :=
  ⟨simple_spechtModule_of_isCore hlam, categoricalProjective_spechtModule_of_isCore hlam⟩

/-- **Lemma 8(3), `p`-core Specht modules (`k[S_n]`-module form)**. -/
theorem lemma_symmodular_three_spechtModule_module {k : Type u} [Field k] {n p : ℕ} [Fact p.Prime]
    [CharP k p] {lam : n.Partition} (hlam : lam.IsCore p) :
    IsSimpleModule k[Equiv.Perm (Fin n)]
        (Representation.asModule (TauCeti.spechtModule (R := k) lam).ρ) ∧
      Module.Projective k[Equiv.Perm (Fin n)]
        (Representation.asModule (TauCeti.spechtModule (R := k) lam).ρ) :=
  ⟨isSimpleModule_spechtModule_of_isCore hlam, projective_spechtModule_of_isCore hlam⟩

/-- **Lemma 8(3), DVR lattice reduction (`k ⊗_R L` form)**. -/
theorem lemma_symmodular_three_lattice_baseChange {R K k : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field k] [Algebra R k] {n p : ℕ} [Fact p.Prime] [CharP k p]
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {lam : n.Partition} (hlam : lam.IsCore p) (L : Type w) [AddCommGroup L] [Module R L]
    [Module R[Equiv.Perm (Fin n)] L] [IsScalarTower R R[Equiv.Perm (Fin n)] L]
    [Module.Finite R L] [Module.Free R L]
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule
      ≃ₗ[K[Equiv.Perm (Fin n)]] Representation.asModule (TauCeti.spechtModule (R := K) lam).ρ) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule ∧
      Module.Projective k[Equiv.Perm (Fin n)] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule :=
  isSimpleModule_and_projective_reduction_specht_lattice hπ_ker hlam L eK

/-- **Lemma 8(3), DVR lattice reduction (`L ⧸ (𝔪_R • ⊤)` form)**. -/
theorem lemma_symmodular_three_lattice_quotient {R K k : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field k] [Algebra R k] {n p : ℕ} [Fact p.Prime] [CharP k p]
    (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {lam : n.Partition} (hlam : lam.IsCore p) (L : Type w) [AddCommGroup L] [Module R L]
    [Module R[Equiv.Perm (Fin n)] L] [IsScalarTower R R[Equiv.Perm (Fin n)] L]
    [Module.Finite R L] [Module.Free R L]
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule
      ≃ₗ[K[Equiv.Perm (Fin n)]] Representation.asModule (TauCeti.spechtModule (R := K) lam).ρ) :
    let _ := residueQuotientModule R k (Equiv.Perm (Fin n)) hπ_surj hπ_ker L
    IsSimpleModule k[Equiv.Perm (Fin n)] (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) ∧
      Module.Projective k[Equiv.Perm (Fin n)]
        (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) :=
  isSimpleModule_and_projective_quotient_specht_lattice hπ_ker hlam hπ_surj L eK

/-- **Lemma 8(3), Witt-vector lattice reduction**. -/
theorem lemma_symmodular_three_lattice_wittVector {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (WittVector p k) k]
    (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff)
    {n : ℕ} {lam : n.Partition} (hlam : lam.IsCore p) (L : Type w) [AddCommGroup L]
    [Module (WittVector p k) L] [Module (WittVector p k)[Equiv.Perm (Fin n)] L]
    [IsScalarTower (WittVector p k) (WittVector p k)[Equiv.Perm (Fin n)] L]
    [Module.Finite (WittVector p k) L] [Module.Free (WittVector p k) L]
    (eK : (Representation.baseChange (FractionRing (WittVector p k))
        (Representation.ofModule' (k := WittVector p k) (G := Equiv.Perm (Fin n)) L)).asModule
      ≃ₗ[(FractionRing (WittVector p k))[Equiv.Perm (Fin n)]]
      Representation.asModule (TauCeti.spechtModule (R := FractionRing (WittVector p k)) lam).ρ) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k) (G := Equiv.Perm (Fin n)) L)).asModule ∧
      Module.Projective k[Equiv.Perm (Fin n)] (Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k) (G := Equiv.Perm (Fin n)) L)).asModule :=
  let _ : PerfectRing k p := perfectRing_of_isAlgClosed p k
  isSimpleModule_and_projective_reduction_specht_lattice_wittVector hAlg hlam L eK

end Lemma8

/-! ### 3. Step A: Every `2`-Regular Partition of `N = (n + 1).choose 2` Dominates `ρ_n` -/

section DominanceStaircase

/-- **Step A of the Second Proof of Theorem 1**: every `2`-regular partition of
`N = (n + 1).choose 2` dominates the staircase partition `ρ_n = staircasePartition n`. -/
theorem dominates_staircasePartition_of_isPRegular_two {n : ℕ}
    {lam : Nat.Partition ((n + 1).choose 2)} (hlam : IsPRegular 2 lam) :
    lam.Dominates (staircasePartition n) := by
  have hnodup : lam.parts.Nodup := (isPRegular_two_iff_nodup lam).mp hlam
  let D := YoungDiagram.ofPartition lam; let R := YoungDiagram.ofPartition (staircasePartition n)
  have hdec : ∀ j : ℕ, 0 < D.rowLen j → D.rowLen (j + 1) + 1 ≤ D.rowLen j := fun j hjpos ↦ by
    rcases Nat.eq_zero_or_pos (D.rowLen (j + 1)) with hj1 | hj1
    · omega
    · have hj1_lt : j + 1 < (lam.parts.sort (· ≥ ·)).length := by
        rw [Multiset.length_sort, ← YoungDiagram.colLen_zero_ofPartition]
        exact YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hj1)
      have hj_lt := Nat.lt_of_succ_lt hj1_lt
      have hsort_nodup : (lam.parts.sort (· ≥ ·)).Nodup :=
        Multiset.coe_nodup.mp ((Multiset.sort_eq lam.parts (· ≥ ·)).symm ▸ hnodup)
      have hne : D.rowLen j ≠ D.rowLen (j + 1) := by
        rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
          List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ hj1_lt]
        exact fun h ↦ by
          have := (hsort_nodup.getElem_inj_iff (hi := hj_lt) (hj := hj1_lt)).mp h; omega
      have hle := D.rowLen_anti j (j + 1) (Nat.le_succ j); omega
  have hshift : ∀ j d : ℕ, D.rowLen (j + d) ≤ D.rowLen j - d := fun j d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rcases Nat.eq_zero_or_pos (D.rowLen (j + d)) with h0 | hpos
      · have hnext := D.rowLen_anti (j + d) (j + (d + 1)) (by omega); omega
      · have hstep := hdec (j + d) hpos; rw [show j + (d + 1) = j + d + 1 by omega]; omega
  have hsc_col (m : ℕ) : (YoungDiagram.ofPartition (staircasePartition m)).colLen 0 ≤ m := by
    by_contra hc
    have hr := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hc))
    rw [rowLen_ofPartition_staircasePartition] at hr; omega
  have hcol_le : D.colLen 0 ≤ n := by
    by_contra hlt
    have hn_pos : 0 < D.rowLen n :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt))
    have hrow_lb : ∀ j ∈ Finset.range (n + 1), (n + 1) - j ≤ D.rowLen j := fun j hj ↦ by
      have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := hshift j (n - j); rw [Nat.add_sub_of_le hjn] at h1; omega
    have hsum_R1 : ∑ j ∈ Finset.range (n + 1), ((n + 1) - j) = (n + 1) + (n + 1).choose 2 := by
      have hc1 := (YoungDiagram.card_eq_sum_range_rowLen
        (YoungDiagram.ofPartition (staircasePartition (n + 1))) (hsc_col (n + 1))).symm.trans
        (YoungDiagram.card_ofPartition _)
      simp only [rowLen_ofPartition_staircasePartition] at hc1
      exact hc1.trans ((Nat.choose_succ_succ (n + 1) 1).trans
        (congrArg (· + (n + 1).choose 2) (Nat.choose_one_right (n + 1))))
    have hsum_D : ∑ j ∈ Finset.range (n + 1), D.rowLen j ≤ (n + 1).choose 2 :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans
        ((YoungDiagram.card_eq_sum_range_rowLen D le_rfl).symm.trans
          (YoungDiagram.card_ofPartition lam)).le
    have hle_tot := (Finset.sum_le_sum hrow_lb).trans hsum_D; omega
  have hR_col : R.colLen 0 ≤ n := hsc_col n
  have hsum_D_n := (YoungDiagram.card_eq_sum_range_rowLen D hcol_le).symm.trans
    (YoungDiagram.card_ofPartition lam)
  have hsum_R_n := (YoungDiagram.card_eq_sum_range_rowLen R hR_col).symm.trans
    (YoungDiagram.card_ofPartition (staircasePartition n))
  rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]; intro k
  by_cases hkn : k < n
  · by_contra hlt_sum; have hlt_sum' := Nat.lt_of_not_le hlt_sum
    obtain ⟨j₀, hj₀_mem, hj₀_lt⟩ : ∃ j₀ ∈ Finset.range k, D.rowLen j₀ < R.rowLen j₀ := by
      by_contra hall; push Not at hall
      exact (lt_irrefl _) (hlt_sum'.trans_le (Finset.sum_le_sum hall))
    have hj₀_k := Finset.mem_range.mp hj₀_mem
    rw [show R.rowLen j₀ = n - j₀ from rowLen_ofPartition_staircasePartition n j₀] at hj₀_lt
    have htail : ∀ j ∈ Finset.Ico k n, D.rowLen j ≤ R.rowLen j := fun j hj ↦ by
      have hj_bounds := Finset.mem_Ico.mp hj
      have h1 := hshift j₀ (j - j₀); rw [Nat.add_sub_of_le (by omega)] at h1
      rw [show R.rowLen j = n - j from rowLen_ofPartition_staircasePartition n j]; omega
    have htot : ∑ j ∈ Finset.range n, D.rowLen j < ∑ j ∈ Finset.range n, R.rowLen j := by
      rw [← Finset.sum_range_add_sum_Ico _ hkn.le, ← Finset.sum_range_add_sum_Ico _ hkn.le]
      exact add_lt_add_of_lt_of_le hlt_sum' (Finset.sum_le_sum htail)
    omega
  · have hnk := Nat.le_of_not_lt hkn
    rw [← YoungDiagram.card_eq_sum_range_rowLen D (hcol_le.trans hnk),
      ← YoungDiagram.card_eq_sum_range_rowLen R (hR_col.trans hnk),
      YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]

end DominanceStaircase

/-! ### 4. Mod-`2` Composition Factors and the `2`-Modular Strengthened Saxl Remark -/

section ModularCubeAndRemark

section TensorHelpers
open scoped TensorProduct

private noncomputable def baseChangeTprodEquivLocal {R S G V W : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Monoid G] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W) :
    Representation.Equiv (Representation.baseChange S (Representation.tprod ρ σ))
      (Representation.tprod (Representation.baseChange S ρ) (Representation.baseChange S σ)) :=
  Representation.Equiv.mk (TensorProduct.AlgebraTensorModule.distribBaseChange R S V W) fun g ↦ by
    apply LinearMap.ext; intro z
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      induction x using TensorProduct.inductionOn with
      | tmul p q =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.baseChange_apply,
          Representation.tprod_apply, LinearMap.baseChange_tmul, TensorProduct.map_tmul,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
      | add _ _ hp hq => simp only [TensorProduct.tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
    | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

private noncomputable def tprodEquivCongr {S G V₁ V₂ W₁ W₂ : Type*} [CommRing S] [Monoid G]
    [AddCommGroup V₁] [Module S V₁] [AddCommGroup V₂] [Module S V₂]
    [AddCommGroup W₁] [Module S W₁] [AddCommGroup W₂] [Module S W₂]
    {ρ₁ : Representation S G V₁} {ρ₂ : Representation S G V₂}
    {σ₁ : Representation S G W₁} {σ₂ : Representation S G W₂}
    (e₁ : Representation.Equiv ρ₁ σ₁) (e₂ : Representation.Equiv ρ₂ σ₂) :
    Representation.Equiv (Representation.tprod ρ₁ ρ₂) (Representation.tprod σ₁ σ₂) :=
  Representation.Equiv.mk (TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv) fun g ↦ by
    apply TensorProduct.ext'; intro v₁ v₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
      TensorProduct.map_tmul, TensorProduct.congr_tmul]
    exact congrArg₂ (· ⊗ₜ[S] ·) (LinearMap.congr_fun (e₁.isIntertwining' g) v₁)
      (LinearMap.congr_fun (e₂.isIntertwining' g) v₂)

end TensorHelpers

private noncomputable def baseChangeTprodCongr {R S G V₁ V₂ W₁ W₂ : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Monoid G] [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂]
    [Module R V₂] [AddCommGroup W₁] [Module S W₁] [AddCommGroup W₂] [Module S W₂]
    {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    {σ₁ : Representation S G W₁} {σ₂ : Representation S G W₂}
    (e₁ : Representation.Equiv (Representation.baseChange S ρ₁) σ₁)
    (e₂ : Representation.Equiv (Representation.baseChange S ρ₂) σ₂) :
    Representation.Equiv (Representation.baseChange S (Representation.tprod ρ₁ ρ₂))
      (Representation.tprod σ₁ σ₂) :=
  (baseChangeTprodEquivLocal ρ₁ ρ₂).trans (tprodEquivCongr e₁ e₂)

private def fdRepTensorEquivTprod {k : Type u} {G : Type v} [Field k] [Group G] (A B : FDRep k G) :
    Representation.Equiv (A ⊗ B).ρ (Representation.tprod A.ρ B.ρ) where
  toLinearEquiv := LinearEquiv.refl k _
  isIntertwining' g := LinearMap.ext fun x ↦
    congrFun (congrArg DFunLike.coe (FDRep.tensor_ρ A B g)) x

private noncomputable def spechtBaseChangeToSpechtEquiv (K : Type u) [Field K] [CharZero K] {N : ℕ}
    (μ : Nat.Partition N) : Representation.Equiv (TauCeti.spechtModuleBaseChange K μ).ρ
      (TauCeti.spechtModule (R := K) μ).ρ := by
  rw [TauCeti.spechtModuleBaseChange_def]
  exact (fdRepOfRepEquiv _).trans (spechtModuleBaseChangeRepEquiv ℚ K μ)

/-- The modular head `D_k^lam = FDRep.of (spechtHead k lam)` bundled in `FDRep k S_n`. -/
noncomputable def modularSpechtSimple (k : Type u) [Field k] {n : ℕ} (lam : n.Partition) :
    FDRep k (Equiv.Perm (Fin n)) :=
  have : Module.Finite k
      ((TauCeti.spechtModule (R := k) lam).V ⧸ (spechtModuleRadical k lam).toSubmodule) :=
    Module.Finite.quotient k _
  FDRep.of (spechtHead k lam)

private theorem simple_modularSpechtSimple_of_isPRegular {k : Type u} {p n : ℕ} [Field k]
    [CharP k p] [Fact p.Prime] {lam : n.Partition} (hlam : IsPRegular p lam) :
    Simple (modularSpechtSimple k lam) := by
  have : Module.Finite k
      ((TauCeti.spechtModule (R := k) lam).V ⧸ (spechtModuleRadical k lam).toSubmodule) :=
    Module.Finite.quotient k _
  have : Representation.IsIrreducible (modularSpechtSimple k lam).ρ :=
    (FDRep.of_ρ' (spechtHead k lam)).symm ▸ isIrreducible_spechtHead_of_isPRegular k hlam
  exact FDRep.simple_of_isIrreducible (modularSpechtSimple k lam)

private noncomputable def modularSpechtSimpleAsModuleEquiv (k : Type u) [Field k] {n : ℕ}
    (lam : n.Partition) :
    Representation.asModule (modularSpechtSimple k lam).ρ ≃ₗ[k[Equiv.Perm (Fin n)]]
      Representation.asModule (spechtHead k lam) :=
  have : Module.Finite k
      ((TauCeti.spechtModule (R := k) lam).V ⧸ (spechtModuleRadical k lam).toSubmodule) :=
    Module.Finite.quotient k _
  TauCeti.Representation.asModuleLinearEquivOfEquiv (fdRepOfRepEquiv (spechtHead k lam))

/-- **Step B of the Second Proof of Theorem 1 (general DVR lattice reduction, `k ⊗_R L` form)**. -/
theorem jordanHolderMultiplicity_pos_reduction_staircase_square {R K k : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K]
    [IsFractionRing R K] [Field k] [Algebra R k] [CharP k 2]
    (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {n : ℕ} {lam : Nat.Partition ((n + 1).choose 2)} (hlam : IsPRegular 2 lam) (L_sq : Type w)
    [AddCommGroup L_sq] [Module R L_sq] [Module R[Equiv.Perm (Fin ((n + 1).choose 2))] L_sq]
    [IsScalarTower R R[Equiv.Perm (Fin ((n + 1).choose 2))] L_sq] [Module.Finite R L_sq]
    [Module.IsTorsionFree R L_sq]
    (eK : (Representation.baseChange K (Representation.ofModule' (k := R)
        (G := Equiv.Perm (Fin ((n + 1).choose 2))) L_sq)).asModule
      ≃ₗ[K[Equiv.Perm (Fin ((n + 1).choose 2))]]
      Representation.asModule (Representation.tprod
        (TauCeti.spechtModule (R := K) (staircasePartition n)).ρ
        (TauCeti.spechtModule (R := K) (staircasePartition n)).ρ)) :
    let _ := isNoetherian_baseChange R k (Equiv.Perm (Fin ((n + 1).choose 2))) L_sq
    let _ := isArtinian_baseChange R k (Equiv.Perm (Fin ((n + 1).choose 2))) L_sq
    0 < TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin ((n + 1).choose 2))]
      (Representation.baseChange k (Representation.ofModule' (k := R)
        (G := Equiv.Perm (Fin ((n + 1).choose 2))) L_sq)).asModule
      (Representation.asModule (spechtHead k lam)) := by
  intro _ _; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := Equiv.Perm (Fin ((n + 1).choose 2))
  obtain ⟨fLS, hfLS⟩ := lemma_luoSellke_charZero K (staircasePartition_parts_nodup n)
    (dominates_staircasePartition_of_isPRegular_two hlam)
  let eLam := spechtBaseChangeToSpechtEquiv K lam
  let eRho := spechtBaseChangeToSpechtEquiv K (staircasePartition n)
  let eSqK := tprodEquivCongr eRho eRho
  let fInt := (eSqK.toIntertwiningMap.comp fLS).comp eLam.symm.toIntertwiningMap
  have hfInt : Function.Injective fInt :=
    eSqK.toLinearEquiv.injective.comp (hfLS.comp eLam.symm.toLinearEquiv.injective)
  let fMod := Representation.IntertwiningMap.equivLinearMapAsModule _ _ fInt
  have hfMod : Function.Injective fMod := fun _ _ h ↦
    (Representation.asModuleEquiv _).injective (hfInt (congrArg (Representation.asModuleEquiv _) h))
  let L₁ := Representation.asModule (TauCeti.spechtModule (R := R) lam).ρ
  have : Module.Finite R L₁ := moduleFinite_spechtModule R lam
  have : Module.Free R L₁ := moduleFree_spechtModule R lam
  let _ := isNoetherian_baseChange R k G L₁; let _ := isArtinian_baseChange R k G L₁
  let eL₁_rep := TauCeti.Representation.equivOfAsModuleLinearEquiv
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := G) L₁)
  let eK₁ := (TauCeti.Representation.asModuleLinearEquivOfEquiv (eL₁_rep.baseChange K)).trans
    (spechtModuleBaseChangeEquiv R K lam)
  let fK := eK.symm.toLinearMap ∘ₗ fMod ∘ₗ eK₁.toLinearMap
  have hfK : Function.Injective fK := eK.symm.injective.comp (hfMod.comp eK₁.injective)
  have hmult1 := lemma_symmodular_two_lattice_baseChange hπ_surj hπ_ker hlam L₁ eK₁
  have hle := jordanHolderMultiplicity_baseChange_le_of_generic_injective
    hπ_surj hπ_ker fK hfK (Representation.asModule (spechtHead k lam))
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hmult1.symm.trans_le hle)

/-- **Step B of the Second Proof of Theorem 1 (quotient reduction `L_sq ⧸ (𝔪_R • ⊤)` form)**. -/
theorem jordanHolderMultiplicity_pos_quotient_staircase_square {R K k : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K]
    [IsFractionRing R K] [Field k] [Algebra R k] [CharP k 2]
    (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {n : ℕ} {lam : Nat.Partition ((n + 1).choose 2)} (hlam : IsPRegular 2 lam) (L_sq : Type w)
    [AddCommGroup L_sq] [Module R L_sq] [Module R[Equiv.Perm (Fin ((n + 1).choose 2))] L_sq]
    [IsScalarTower R R[Equiv.Perm (Fin ((n + 1).choose 2))] L_sq] [Module.Finite R L_sq]
    [Module.IsTorsionFree R L_sq]
    (eK : (Representation.baseChange K (Representation.ofModule' (k := R)
        (G := Equiv.Perm (Fin ((n + 1).choose 2))) L_sq)).asModule
      ≃ₗ[K[Equiv.Perm (Fin ((n + 1).choose 2))]]
      Representation.asModule (Representation.tprod
        (TauCeti.spechtModule (R := K) (staircasePartition n)).ρ
        (TauCeti.spechtModule (R := K) (staircasePartition n)).ρ)) :
    let _ := residueQuotientModule R k (Equiv.Perm (Fin ((n + 1).choose 2))) hπ_surj hπ_ker L_sq
    let _ := isNoetherian_residueQuotient R k (Equiv.Perm (Fin ((n + 1).choose 2)))
      hπ_surj hπ_ker L_sq
    let _ := isArtinian_residueQuotient R k (Equiv.Perm (Fin ((n + 1).choose 2)))
      hπ_surj hπ_ker L_sq
    0 < TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin ((n + 1).choose 2))]
      (L_sq ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L_sq)))
      (Representation.asModule (spechtHead k lam)) := by
  intro _ _ _; let G := Equiv.Perm (Fin ((n + 1).choose 2))
  let _ := isNoetherian_baseChange R k G L_sq; let _ := isArtinian_baseChange R k G L_sq
  rw [TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
    (residueQuotientEquivBaseChange R k G hπ_surj hπ_ker L_sq)]
  exact jordanHolderMultiplicity_pos_reduction_staircase_square hπ_surj hπ_ker hlam L_sq eK

/-- **Step B of the Second Proof of Theorem 1 (canonical `S_k^{ρ_n} ⊗ S_k^{ρ_n}` form)**. -/
theorem jordanHolderMultiplicity_pos_specht_staircase_square {k : Type u} [Field k] [IsAlgClosed k]
    [CharP k 2] {n : ℕ} {lam : Nat.Partition ((n + 1).choose 2)} (hlam : IsPRegular 2 lam) :
    have : IsNoetherian k[Equiv.Perm (Fin ((n + 1).choose 2))] (Representation.asModule
        (TauCeti.spechtModule (R := k) (staircasePartition n) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n)).ρ) :=
      isNoetherian_of_tower k inferInstance
    have : IsArtinian k[Equiv.Perm (Fin ((n + 1).choose 2))] (Representation.asModule
        (TauCeti.spechtModule (R := k) (staircasePartition n) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n)).ρ) :=
      isArtinian_of_tower k inferInstance
    0 < TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin ((n + 1).choose 2))]
      (Representation.asModule (TauCeti.spechtModule (R := k) (staircasePartition n) ⊗
        TauCeti.spechtModule (R := k) (staircasePartition n)).ρ)
      (Representation.asModule (spechtHead k lam)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let O := WittVector 2 k; let K := FractionRing O
  have : CharZero K := wittVector_fractionRing_charZero 2 k
  let _ : Algebra O k := wittVectorResidueAlgebra 2 k
  let G := Equiv.Perm (Fin ((n + 1).choose 2)); let μ := staircasePartition n
  let bO := spechtModuleStandardBasisRing O μ
  let ρO_sq := Representation.tprod (TauCeti.spechtModule (R := O) μ).ρ
    (TauCeti.spechtModule (R := O) μ).ρ
  let L_sq := ρO_sq.asModule
  let bL_sq := (bO.tensorProduct bO).map ρO_sq.asModuleEquiv.symm
  have : Module.Finite O L_sq := Module.Finite.of_basis bL_sq
  have : Module.Free O L_sq := Module.Free.of_basis bL_sq
  let eRep_sq := TauCeti.Representation.equivOfAsModuleLinearEquiv
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := O) (G := G) L_sq)
  let eSq (S : Type u) [CommRing S] [Algebra O S] := (eRep_sq.baseChange S).trans
    (baseChangeTprodCongr (spechtModuleBaseChangeRepEquiv O S μ)
      (spechtModuleBaseChangeRepEquiv O S μ))
  let _ := isNoetherian_baseChange O k G L_sq; let _ := isArtinian_baseChange O k G L_sq
  have hpos_L := jordanHolderMultiplicity_pos_reduction_staircase_square
    (R := O) (K := K) (k := k) (wittVectorResidue_surjective 2 k) (wittVectorResidue_ker 2 k)
    hlam L_sq (TauCeti.Representation.asModuleLinearEquivOfEquiv (eSq K))
  let S_rho := TauCeti.spechtModule (R := k) μ
  have : IsNoetherian k[G] (Representation.asModule (S_rho ⊗ S_rho).ρ) :=
    isNoetherian_of_tower k inferInstance
  have : IsArtinian k[G] (Representation.asModule (S_rho ⊗ S_rho).ρ) :=
    isArtinian_of_tower k inferInstance
  let ek_sq := TauCeti.Representation.asModuleLinearEquivOfEquiv
    ((eSq k).trans (fdRepTensorEquivTprod S_rho S_rho).symm)
  suffices hgoal : 0 < TauCeti.jordanHolderMultiplicity k[G]
      (Representation.asModule (S_rho ⊗ S_rho).ρ) (Representation.asModule (spechtHead k lam)) from
    hgoal
  rwa [← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv ek_sq]

/-- **Step C of the Second Proof of Theorem 1**: `modularSpechtSimple k lam ⊗ S_k^{ρ_n}` is a
direct summand of `(S_k^{ρ_n} ⊗ S_k^{ρ_n}) ⊗ S_k^{ρ_n}` for every `2`-regular `lam`. -/
theorem exists_retract_spechtHead_tensor_staircase_cube {k : Type u} [Field k] [IsAlgClosed k]
    [CharP k 2] {n : ℕ} {lam : Nat.Partition ((n + 1).choose 2)} (hlam : IsPRegular 2 lam) :
    ∃ (i : modularSpechtSimple k lam ⊗ TauCeti.spechtModule (R := k) (staircasePartition n) ⟶
        (TauCeti.spechtModule (R := k) (staircasePartition n) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n)) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n))
      (r : (TauCeti.spechtModule (R := k) (staircasePartition n) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n)) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n) ⟶
        modularSpechtSimple k lam ⊗ TauCeti.spechtModule (R := k) (staircasePartition n)),
      i ≫ r = 𝟙 _ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Simple (modularSpechtSimple k lam) := simple_modularSpechtSimple_of_isPRegular hlam
  let S_rho := TauCeti.spechtModule (R := k) (staircasePartition n)
  have : Projective S_rho :=
    (lemma_symmodular_three_spechtModule_fdRep (k := k) (staircasePartition_isTwoCore n)).2
  have : IsNoetherian k[Equiv.Perm (Fin ((n + 1).choose 2))]
      (Representation.asModule (S_rho ⊗ S_rho).ρ) := isNoetherian_of_tower k inferInstance
  have : IsArtinian k[Equiv.Perm (Fin ((n + 1).choose 2))]
      (Representation.asModule (S_rho ⊗ S_rho).ρ) := isArtinian_of_tower k inferInstance
  have hpos : 0 < TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin ((n + 1).choose 2))]
      (Representation.asModule (S_rho ⊗ S_rho).ρ) (Representation.asModule (spechtHead k lam)) :=
    jordanHolderMultiplicity_pos_specht_staircase_square (k := k) hlam
  rw [← TauCeti.jordanHolderMultiplicity_congr (modularSpechtSimpleAsModuleEquiv k lam)] at hpos
  exact lemma_projectives_two_retract_of_jordanHolderMultiplicity_pos S_rho hpos

/-- **Closing Remark (`main.tex`, lines 190–191) — `2`-Modular Strengthened Saxl Tensor Cube**:
over any algebraically closed field `k` of characteristic `2`, every PIM `P'` of
`FDRep k (Equiv.Perm (Fin N))` (`N = (n + 1).choose 2`) is a direct summand of
`(S_k^{ρ_n} ⊗ S_k^{ρ_n}) ⊗ S_k^{ρ_n}`. -/
theorem remark_two_modular_saxl_cube {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] (n : ℕ)
    (P' : FDRep k (Equiv.Perm (Fin ((n + 1).choose 2)))) (hP' : IsProjIndec P') :
    ∃ (i : P' ⟶ (TauCeti.spechtModule (R := k) (staircasePartition n) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n)) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n))
      (r : (TauCeti.spechtModule (R := k) (staircasePartition n) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n)) ⊗
          TauCeti.spechtModule (R := k) (staircasePartition n) ⟶ P'), i ≫ r = 𝟙 P' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S_rho := TauCeti.spechtModule (R := k) (staircasePartition n)
  obtain ⟨_, _⟩ :=
    lemma_symmodular_three_spechtModule_fdRep (k := k) (staircasePartition_isTwoCore n)
  have : Nontrivial S_rho := (FDRep.isIrreducible_of_simple S_rho).nontrivial
  obtain ⟨X, _, i₁, r₁, hir₁⟩ := lemma_projectives_two_exists_simple_retract_right S_rho P' hP'
  have : IsSimpleModule k[Equiv.Perm (Fin ((n + 1).choose 2))] (Representation.asModule X.ρ) :=
    (Representation.irreducible_iff_isSimpleModule_asModule X.ρ).mp
      ((FDRep.simple_iff_isIrreducible X).mp inferInstance)
  obtain ⟨lam, ⟨hlam, ⟨eMod⟩⟩, _⟩ := lemma_symmodular_one_existsUnique_module (k := k) (p := 2)
    (n := (n + 1).choose 2) (Representation.asModule X.ρ)
  let eX : X ≅ modularSpechtSimple k lam :=
    fdRepIsoOfAsModuleLinearEquivLocal (eMod.trans (modularSpechtSimpleAsModuleEquiv k lam).symm)
  obtain ⟨i₂, r₂, hir₂⟩ := exists_retract_spechtHead_tensor_staircase_cube (k := k) hlam
  let eTens := tensorIso eX (Iso.refl S_rho)
  refine ⟨i₁ ≫ eTens.hom ≫ i₂, r₂ ≫ eTens.inv ≫ r₁, ?_⟩
  simp only [Category.assoc]; rw [reassoc_of% hir₂, Iso.hom_inv_id_assoc, hir₁]

end ModularCubeAndRemark

/-! ### 5. Step E: Witt-Vector Lifting & Second Proof of Theorem 1 -/

section SecondProofTheorem1

/-- The canonical tensor-cube representation `(S_R^{ρ_n} ⊗_R S_R^{ρ_n}) ⊗_R S_R^{ρ_n}` over `R`. -/
noncomputable abbrev staircaseCubeRep (R : Type u) [CommRing R] (n : ℕ) :=
  Representation.tprod (Representation.tprod
    (TauCeti.spechtModule (R := R) (staircasePartition n)).ρ
    (TauCeti.spechtModule (R := R) (staircasePartition n)).ρ)
    (TauCeti.spechtModule (R := R) (staircasePartition n)).ρ

private abbrev repComp {R G' G₀ W : Type*} [CommRing R] [Monoid G'] [Monoid G₀]
    [AddCommGroup W] [Module R W] (ρ : Representation R G₀ W) (φ : G' →* G₀) :
    Representation R G' W := ρ.comp φ

private noncomputable def groupAlgMapDomainEquiv (R : Type u) [CommRing R] {G₀ : Type}
    [Group G₀] : R[ULift.{u} G₀] ≃+* R[G₀] :=
  MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.ulift : ULift.{u} G₀ ≃* G₀)

private def repEquivComp {R G' G₀ V W : Type*} [CommRing R] [Monoid G'] [Monoid G₀]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {ρ : Representation R G₀ V} {σ : Representation R G₀ W}
    (e : Representation.Equiv ρ σ) (φ : G' →* G₀) :
    Representation.Equiv (repComp ρ φ) (repComp σ φ) :=
  Representation.Equiv.mk e.toLinearEquiv fun g' ↦ e.isIntertwining' (φ g')

private def intertwiningMapUncompMulEquiv {R G' G₀ V W : Type*} [CommRing R] [Group G'] [Group G₀]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {ρ : Representation R G₀ V} {σ : Representation R G₀ W} (eG : G' ≃* G₀)
    (f : Representation.IntertwiningMap (repComp ρ eG.toMonoidHom) (repComp σ eG.toMonoidHom)) :
    Representation.IntertwiningMap ρ σ where
  toLinearMap := f.toLinearMap
  isIntertwining' g₀ := by simpa [eG.apply_symm_apply] using f.isIntertwining' (eG.symm g₀)

private theorem projective_of_ringEquiv_smul {A : Type u} {B : Type v} {M : Type w}
    [Ring A] [Ring B] [AddCommGroup M] [Module A M] [Module B M] (e : A ≃+* B)
    (hsmul : ∀ (a : A) (x : M), a • x = e a • x) (hproj : Module.Projective B M) :
    Module.Projective A M := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hproj
  let s' : M →ₗ[A] M →₀ A :=
    { toFun := fun x ↦ (s x).mapRange e.symm e.symm.map_zero
      map_add' := fun x y ↦ Finsupp.ext fun z ↦ by
        rw [map_add, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
          Finsupp.mapRange_apply, Finsupp.add_apply, map_add]
      map_smul' := fun a x ↦ Finsupp.ext fun z ↦ by
        rw [RingHom.id_apply, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, Finsupp.mapRange_apply, hsmul a x, s.map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_mul, e.symm_apply_apply] }
  refine Module.projective_def'.mpr ⟨s', LinearMap.ext fun x ↦ ?_⟩
  have hx := LinearMap.congr_fun hs x
  rw [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_apply] at hx ⊢
  conv_rhs => rw [← hx]
  change ((s x).mapRange e.symm e.symm.map_zero).sum (fun i a ↦ a • id i) = _
  rw [Finsupp.sum_mapRange_index (by simp)]; exact Finset.sum_congr rfl fun z _ ↦ by
    dsimp only [id]; rw [hsmul, e.apply_symm_apply]

private theorem projective_compHom_of_ringEquiv {A : Type u} {B : Type v} {M : Type w}
    [Ring A] [Ring B] [AddCommGroup M] [Module B M] (e : A ≃+* B) (hproj : Module.Projective B M) :
    let _ : Module A M := Module.compHom M e.toRingHom; Module.Projective A M :=
  let _ : Module A M := Module.compHom M e.toRingHom
  projective_of_ringEquiv_smul e (fun _ _ ↦ rfl) hproj

private theorem projective_of_compHom_ringEquiv {A : Type u} {B : Type v} {M : Type w}
    [Ring A] [Ring B] [AddCommGroup M] [Module B M] (e : A ≃+* B)
    (hproj : let _ : Module A M := Module.compHom M e.toRingHom; Module.Projective A M) :
    Module.Projective B M :=
  let _ : Module A M := Module.compHom M e.toRingHom
  projective_of_ringEquiv_smul e.symm
    (fun b x ↦ by symm; change e (e.symm b) • x = b • x; rw [e.apply_symm_apply]) hproj

private noncomputable def compUliftAsModuleLinearEquiv {R : Type u} [CommRing R] {G₀ : Type}
    [Group G₀] {W : Type u} [AddCommGroup W] [Module R W] (ρ : Representation R G₀ W) :
    let _ : Module R[ULift.{u} G₀] ρ.asModule :=
      Module.compHom ρ.asModule (groupAlgMapDomainEquiv R (G₀ := G₀)).toRingHom
    Representation.asModule (repComp ρ (MulEquiv.ulift : ULift.{u} G₀ ≃* G₀).toMonoidHom)
      ≃ₗ[R[ULift.{u} G₀]] ρ.asModule :=
  let _ : Module R[ULift.{u} G₀] ρ.asModule :=
    Module.compHom ρ.asModule (groupAlgMapDomainEquiv R (G₀ := G₀)).toRingHom
  (Representation.linearEquivAsModuleComp ρ (MulEquiv.ulift : ULift.{u} G₀ ≃* G₀).toMonoidHom
    (fun a q ↦ by
      change (groupAlgMapDomainEquiv R a) • q = _
      rw [groupAlgMapDomainEquiv, MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain]; rfl)
    (LinearEquiv.refl R[G₀] ρ.asModule)).symm

private theorem projective_of_reduction_projective_dvr {R k G : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field k]
    [Algebra R k] [Group G] [Finite G] (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) (L : Type u)
    [AddCommGroup L] [Module R L] [Module R[G] L] [IsScalarTower R R[G] L] [Module.Finite R L]
    [Module.Free R L] (hproj_k : Module.Projective k[G]
      (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule) :
    Module.Projective R[G] L := by
  open scoped TensorProduct in
  let ρLk := Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)
  let Lk := ρLk.asModule
  have : Module.Finite k Lk := Module.Finite.equiv ρLk.asModuleEquiv.symm
  have : Module.Finite k[G] Lk := Module.Finite.of_restrictScalars_finite k k[G] Lk
  obtain ⟨Q, _, _, _, _, _, hQ_proj, hQ_finR, hQ_freeR, ⟨eQ⟩⟩ :=
    exists_projective_lift (R := R) (k := k) (G := G) hπ_surj hπ_ker Lk
  let ρQk := Representation.baseChange k (Representation.ofModule' (k := R) (G := G) Q)
  let π := MonoidAlgebra.mapRingHom G (algebraMap R k)
  let _ : Module R[G] Lk := Module.compHom Lk π
  let qMap (M : Type u) [AddCommGroup M] [Module R M] [Module R[G] M] [IsScalarTower R R[G] M]
      (θ : let _ := residueQuotientModule R k G hπ_surj hπ_ker M
        (M ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M))) ≃ₗ[k[G]] Lk) : M →ₗ[R[G]] Lk :=
    let _ := residueQuotientModule R k G hπ_surj hπ_ker M
    { toFun := fun x ↦ θ (Submodule.Quotient.mk x)
      map_add' := fun _ _ ↦ by rw [Submodule.Quotient.mk_add, map_add]
      map_smul' := fun a x ↦ by
        change θ (Submodule.Quotient.mk (a • x)) = π a • θ (Submodule.Quotient.mk x)
        rw [← residueQuotientModule_smul R k G hπ_surj hπ_ker M a x]
        exact θ.map_smul (π a) (Submodule.Quotient.mk x) }
  let _ := residueQuotientModule R k G hπ_surj hπ_ker L
  let _ := residueQuotientModule R k G hπ_surj hπ_ker Q
  let θL := residueQuotientEquivBaseChange R k G hπ_surj hπ_ker L
  let θQ := (residueQuotientEquivBaseChange R k G hπ_surj hπ_ker Q).trans eQ
  let qL := qMap L θL; let qQ := qMap Q θQ
  obtain ⟨f, hf⟩ := Module.projective_lifting_property qL qQ
    (θL.surjective.comp (Submodule.Quotient.mk_surjective _))
  have hf_surj : Function.Surjective f := fun x ↦ by
    have htop : (⊤ : Submodule R L) ≤ LinearMap.range (f.restrictScalars R) := by
      refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge fun w _ ↦ ?_
      obtain ⟨y, hy⟩ := (θQ.surjective.comp (Submodule.Quotient.mk_surjective _)) (qL w)
      have hqf : qL (f y) = qQ y := LinearMap.congr_fun hf y
      have hmk0 : (Submodule.Quotient.mk (w - f y) :
          L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) = 0 :=
        θL.injective (by
          change qL (w - f y) = θL 0
          rw [map_sub, hqf, map_zero, sub_eq_zero]; exact hy.symm)
      rw [← add_sub_cancel (f y) w]
      exact Submodule.add_mem_sup ⟨y, rfl⟩ ((Submodule.Quotient.mk_eq_zero _).mp hmk0)
    exact htop (Submodule.mem_top : x ∈ ⊤)
  have hrank : Module.finrank R Q = Module.finrank R L :=
    calc Module.finrank R Q
        = Module.finrank k (TensorProduct R k Q) := Module.finrank_baseChange.symm
      _ = Module.finrank k ρQk.asModule := ρQk.asModuleEquiv.symm.finrank_eq
      _ = Module.finrank k Lk := (eQ.restrictScalars k).finrank_eq
      _ = Module.finrank k (TensorProduct R k L) := ρLk.asModuleEquiv.finrank_eq
      _ = Module.finrank R L := Module.finrank_baseChange
  let bQ := Module.Free.chooseBasis R Q; let bL := Module.Free.chooseBasis R L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R L) =
      Fintype.card (Module.Free.ChooseBasisIndex R Q) := by
    rw [← Module.finrank_eq_card_basis bL, ← Module.finrank_eq_card_basis bQ, hrank]
  let eLQ : L ≃ₗ[R] Q := bL.equiv bQ (Fintype.equivOfCardEq hcard)
  have hbij_end := IsNoetherian.bijective_of_surjective_endomorphism
    ((f.restrictScalars R) ∘ₗ eLQ.toLinearMap) (hf_surj.comp eLQ.surjective)
  refine Module.Projective.of_equiv (LinearEquiv.ofBijective f ⟨fun y₁ y₂ hy ↦ ?_, hf_surj⟩)
  obtain ⟨x₁, rfl⟩ := eLQ.surjective y₁; obtain ⟨x₂, rfl⟩ := eLQ.surjective y₂
  exact congrArg eLQ (hbij_end.1 hy)

private noncomputable def staircaseCubeUliftBaseChangeEquiv (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    let eG : ULift.{u} (Equiv.Perm (Fin ((n + 1).choose 2))) ≃*
      Equiv.Perm (Fin ((n + 1).choose 2)) := MulEquiv.ulift
    let ρCube' := repComp (staircaseCubeRep R n) eG.toMonoidHom
    (Representation.baseChange S (Representation.ofModule' (k := R)
      (G := ULift.{u} (Equiv.Perm (Fin ((n + 1).choose 2)))) ρCube'.asModule)).asModule
      ≃ₗ[S[ULift.{u} (Equiv.Perm (Fin ((n + 1).choose 2)))]]
      Representation.asModule (repComp (Representation.baseChange S (staircaseCubeRep R n))
        eG.toMonoidHom) := by
  let G₀ := Equiv.Perm (Fin ((n + 1).choose 2)); let eG : ULift.{u} G₀ ≃* G₀ := MulEquiv.ulift
  let ρCube := staircaseCubeRep R n; let ρCube' := repComp ρCube eG.toMonoidHom
  let eRep := TauCeti.Representation.equivOfAsModuleLinearEquiv
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := ULift.{u} G₀) ρCube'.asModule)
  exact (TauCeti.Representation.asModuleLinearEquivOfEquiv (eRep.baseChange S)).trans
    (TauCeti.Representation.asModuleLinearEquivOfEquiv
      (Representation.Equiv.mk (LinearEquiv.refl S _) fun g ↦ LinearMap.ext fun v ↦
        congrArg (fun ρ ↦ ρ g v) (Representation.baseChange_comp ρCube eG.toMonoidHom)))

private noncomputable def staircaseCubeFDRepBaseChangeEquiv {R S : Type u} [CommRing R] [Field S]
    [Algebra R S] (n : ℕ) (A : FDRep S (Equiv.Perm (Fin ((n + 1).choose 2))))
    (eRS : Representation.Equiv
      (Representation.baseChange S (TauCeti.spechtModule (R := R) (staircasePartition n)).ρ) A.ρ) :
    Representation.Equiv (Representation.baseChange S (staircaseCubeRep R n)) (((A ⊗ A) ⊗ A).ρ) :=
  (baseChangeTprodCongr (baseChangeTprodCongr eRS eRS) eRS).trans
    ((tprodEquivCongr (fdRepTensorEquivTprod A A).symm (Representation.Equiv.refl _)).trans
      (fdRepTensorEquivTprod (A ⊗ A) A).symm)

private theorem projective_wittVector_staircase_cube_ulift (k : Type u) [Field k] [IsAlgClosed k]
    [CharP k 2] (n : ℕ) :
    Module.Projective (WittVector 2 k)[ULift.{u} (Equiv.Perm (Fin ((n + 1).choose 2)))]
      (Representation.asModule (repComp (staircaseCubeRep (WittVector 2 k) n)
        (MulEquiv.ulift : ULift.{u} (Equiv.Perm (Fin ((n + 1).choose 2))) ≃*
          Equiv.Perm (Fin ((n + 1).choose 2))).toMonoidHom)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : PerfectRing k 2 := perfectRing_of_isAlgClosed 2 k; let O := WittVector 2 k
  have : IsAdicComplete (IsLocalRing.maximalIdeal O) O := wittVector_isAdicComplete_maximalIdeal 2 k
  let _ : Algebra O k := wittVectorResidueAlgebra 2 k
  let G₀ := Equiv.Perm (Fin ((n + 1).choose 2)); let G' := ULift.{u} G₀
  let eG : G' ≃* G₀ := MulEquiv.ulift; let μ := staircasePartition n
  let bO := spechtModuleStandardBasisRing O μ; let ρCubeO := staircaseCubeRep O n
  let ρCubeO' := repComp ρCubeO eG.toMonoidHom; let L_cube' := ρCubeO'.asModule
  let bCube' := ((bO.tensorProduct bO).tensorProduct bO).map ρCubeO'.asModuleEquiv.symm
  have : Module.Finite O L_cube' := Module.Finite.of_basis bCube'
  have : Module.Free O L_cube' := Module.Free.of_basis bCube'
  let S_rho_k := TauCeti.spechtModule (R := k) μ
  have : Projective S_rho_k :=
    (lemma_symmodular_three_spechtModule_fdRep (k := k) (staircasePartition_isTwoCore n)).2
  have : Projective ((S_rho_k ⊗ S_rho_k) ⊗ S_rho_k) :=
    lemma_projectives_two_tensor_right (S_rho_k ⊗ S_rho_k) S_rho_k
  have hproj_kG₀ : Module.Projective k[G₀]
      (Representation.asModule ((S_rho_k ⊗ S_rho_k) ⊗ S_rho_k).ρ) :=
    (projective_fdRep_iff_moduleProjective _).mp inferInstance
  let eCube_kG₀ := staircaseCubeFDRepBaseChangeEquiv n S_rho_k
    (spechtModuleBaseChangeRepEquiv O k μ)
  have hproj_bc_kG₀ : Module.Projective k[G₀] (Representation.baseChange k ρCubeO).asModule :=
    Module.Projective.of_equiv (TauCeti.Representation.asModuleLinearEquivOfEquiv eCube_kG₀).symm
  let _ : Module k[G'] (Representation.baseChange k ρCubeO).asModule :=
    Module.compHom _ (groupAlgMapDomainEquiv k (G₀ := G₀)).toRingHom
  have : Module.Projective k[G'] (Representation.baseChange k ρCubeO).asModule :=
    projective_compHom_of_ringEquiv (groupAlgMapDomainEquiv k (G₀ := G₀)) hproj_bc_kG₀
  have : Module.Projective k[G']
      (Representation.asModule (repComp (Representation.baseChange k ρCubeO) eG.toMonoidHom)) :=
    Module.Projective.of_equiv
      (compUliftAsModuleLinearEquiv (Representation.baseChange k ρCubeO)).symm
  have hproj_bc_kG' : Module.Projective k[G'] (Representation.baseChange k
      (Representation.ofModule' (k := O) (G := G') L_cube')).asModule :=
    Module.Projective.of_equiv (staircaseCubeUliftBaseChangeEquiv O k n).symm
  exact projective_of_reduction_projective_dvr (R := O) (k := k) (G := G')
    (wittVectorResidue_surjective 2 k) (wittVectorResidue_ker 2 k) L_cube' hproj_bc_kG'

/-- **Witt-vector projectivity of the staircase Specht tensor-cube lattice**. -/
theorem projective_wittVector_staircase_cube_lattice (k : Type u) [Field k] [IsAlgClosed k]
    [CharP k 2] (n : ℕ) :
    Module.Finite (WittVector 2 k)[Equiv.Perm (Fin ((n + 1).choose 2))]
        (Representation.asModule (staircaseCubeRep (WittVector 2 k) n)) ∧
      Module.Projective (WittVector 2 k)[Equiv.Perm (Fin ((n + 1).choose 2))]
        (Representation.asModule (staircaseCubeRep (WittVector 2 k) n)) := by
  let O := WittVector 2 k; let G₀ := Equiv.Perm (Fin ((n + 1).choose 2))
  let bO := spechtModuleStandardBasisRing O (staircasePartition n)
  let ρCubeO := staircaseCubeRep O n
  have : Module.Finite O ρCubeO.asModule :=
    Module.Finite.of_basis (((bO.tensorProduct bO).tensorProduct bO).map ρCubeO.asModuleEquiv.symm)
  have hfin_G₀ : Module.Finite O[G₀] ρCubeO.asModule :=
    Module.Finite.of_restrictScalars_finite O O[G₀] _
  have := projective_wittVector_staircase_cube_ulift k n
  let _ : Module O[ULift.{u} G₀] ρCubeO.asModule :=
    Module.compHom _ (groupAlgMapDomainEquiv O (G₀ := G₀)).toRingHom
  have hproj_comp_O : Module.Projective O[ULift.{u} G₀] ρCubeO.asModule :=
    Module.Projective.of_equiv (compUliftAsModuleLinearEquiv ρCubeO)
  exact ⟨hfin_G₀, projective_of_compHom_ringEquiv (groupAlgMapDomainEquiv O) hproj_comp_O⟩

private theorem isSimpleModule_ulift_of_simple_fdRep {K : Type u} [Field K] {G₀ : Type} [Group G₀]
    (V : FDRep K G₀) [Simple V] :
    IsSimpleModule K[ULift.{u} G₀] (Representation.asModule
      (repComp V.ρ (MulEquiv.ulift : ULift.{u} G₀ ≃* G₀).toMonoidHom)) := by
  let eG : ULift.{u} G₀ ≃* G₀ := MulEquiv.ulift; let ρV' := repComp V.ρ eG.toMonoidHom
  have hV0 : Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
  have : Nontrivial V := hV0.nontrivial
  refine (Representation.irreducible_iff_isSimpleModule_asModule ρV').mp ⟨fun W ↦ ?_⟩
  let W₀ : Subrepresentation V.ρ :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun g₀ _ hv ↦ by
        simpa [ρV', repComp] using W.apply_mem_toSubmodule (eG.symm g₀) hv }
  rcases hV0.eq_bot_or_eq_top W₀ with hbot | htop
  · exact Or.inl (Subrepresentation.toSubmodule_injective (congrArg (·.toSubmodule) hbot))
  · exact Or.inr (Subrepresentation.toSubmodule_injective (congrArg (·.toSubmodule) htop))

private theorem exists_fdRep_pim_of_ulift_pim {R k : Type u} [CommRing R] [Field k] [Algebra R k]
    {G₀ : Type} [Group G₀] [Finite G₀] (Ptilde' : Type u) [AddCommGroup Ptilde'] [Module R Ptilde']
    [Module R[ULift.{u} G₀] Ptilde'] [IsScalarTower R R[ULift.{u} G₀] Ptilde']
    [Module.Finite R Ptilde'] [Module.Projective R[ULift.{u} G₀] Ptilde']
    (hindk : TauCeti.IsIndecomposableModule k[ULift.{u} G₀] (Representation.baseChange k
      (Representation.ofModule' (k := R) (G := ULift.{u} G₀) Ptilde')).asModule) :
    ∃ (PkFD : FDRep k G₀), IsProjIndec PkFD ∧
      Nonempty ((Representation.baseChange k
        (Representation.ofModule' (k := R) (G := ULift.{u} G₀) Ptilde')).asModule
          ≃ₗ[k[ULift.{u} G₀]] Representation.asModule
            (repComp PkFD.ρ (MulEquiv.ulift : ULift.{u} G₀ ≃* G₀).toMonoidHom)) := by
  open scoped TensorProduct in
  let G' := ULift.{u} G₀; let eG : G' ≃* G₀ := MulEquiv.ulift
  let ρPk' := Representation.baseChange k (Representation.ofModule' (k := R) (G := G') Ptilde')
  let ρPk₀ := repComp ρPk' eG.symm.toMonoidHom; let PkFD : FDRep k G₀ := FDRep.of ρPk₀
  let e1 : Representation.Equiv ρPk' (repComp ρPk₀ eG.toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.refl k _) fun g' ↦ LinearMap.ext fun z ↦ by
      change ρPk' g' z = ρPk' (eG.symm (eG g')) z; rw [eG.symm_apply_apply]
  let ePk : ρPk'.asModule ≃ₗ[k[G']] Representation.asModule (repComp PkFD.ρ eG.toMonoidHom) :=
    TauCeti.Representation.asModuleLinearEquivOfEquiv
      (e1.trans (repEquivComp (fdRepOfRepEquiv ρPk₀).symm eG.toMonoidHom))
  let ekRing : k[G'] ≃+* k[G₀] := groupAlgMapDomainEquiv k
  let _ : Module k[G'] (Representation.asModule PkFD.ρ) := Module.compHom _ ekRing.toRingHom
  let ePk_comp := ePk.trans (compUliftAsModuleLinearEquiv PkFD.ρ)
  have : Module.Projective k[G'] ρPk'.asModule := Module.Projective.of_equiv
    (balancedExtensionEquivBaseChangeAsModule (R := R) (G := G') k Ptilde')
  have hPkFD_proj : Projective PkFD := (projective_fdRep_iff_moduleProjective PkFD).mpr
    (projective_of_compHom_ringEquiv ekRing (Module.Projective.of_equiv ePk_comp))
  have hPkFD_indec : Indecomposable PkFD := by
    rw [indecomposable_fdRep_iff_isIndecomposableModule,
      TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem]
    obtain ⟨hnt', hidem'⟩ :=
      TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem.mp
        (hindk.of_linearEquiv ePk_comp)
    refine ⟨hnt', fun f hf ↦ ?_⟩
    let f' : Module.End k[G'] (Representation.asModule PkFD.ρ) :=
      { toFun := f, map_add' := f.map_add
        map_smul' := fun a x ↦ by rw [RingHom.id_apply]; exact f.map_smul (ekRing a) x }
    rcases hidem' f' (LinearMap.ext fun x ↦ DFunLike.congr_fun hf x) with h0 | h1
    · exact Or.inl (LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x)
    · exact Or.inr (LinearMap.ext fun x ↦ DFunLike.congr_fun h1 x)
  exact ⟨PkFD, (isProjIndec_iff PkFD).mpr ⟨hPkFD_proj, hPkFD_indec⟩, ⟨ePk⟩⟩

private theorem exists_comp_asModule_retract_of_fdRep_retract {k : Type u} [Field k] {G₀ : Type}
    [Group G₀] {G' : Type u} [Group G'] (φ : G' →* G₀) {X Y : FDRep k G₀} {i : X ⟶ Y} {r : Y ⟶ X}
    (hir : i ≫ r = 𝟙 X) :
    ∃ (ik : Representation.asModule (repComp X.ρ φ) →ₗ[k[G']]
          Representation.asModule (repComp Y.ρ φ))
      (rk : Representation.asModule (repComp Y.ρ φ) →ₗ[k[G']]
          Representation.asModule (repComp X.ρ φ)), rk ∘ₗ ik = LinearMap.id := by
  let ψ := MonoidAlgebra.mapDomainRingHom k φ
  let _ : Module k[G'] (Representation.asModule X.ρ) := Module.compHom _ ψ
  let _ : Module k[G'] (Representation.asModule Y.ρ) := Module.compHom _ ψ
  let eX := Representation.linearEquivAsModuleComp X.ρ φ (fun _ _ ↦ rfl) (LinearEquiv.refl _ _)
  let eY := Representation.linearEquivAsModuleComp Y.ρ φ (fun _ _ ↦ rfl) (LinearEquiv.refl _ _)
  let i' : Representation.asModule X.ρ →ₗ[k[G']] Representation.asModule Y.ρ :=
    { toFun := asModuleLinearMap i, map_add' := (asModuleLinearMap i).map_add
      map_smul' := fun a x ↦ (asModuleLinearMap i).map_smul (ψ a) x }
  let r' : Representation.asModule Y.ρ →ₗ[k[G']] Representation.asModule X.ρ :=
    { toFun := asModuleLinearMap r, map_add' := (asModuleLinearMap r).map_add
      map_smul' := fun a y ↦ (asModuleLinearMap r).map_smul (ψ a) y }
  refine ⟨eY.toLinearMap ∘ₗ i' ∘ₗ eX.symm.toLinearMap,
    eX.toLinearMap ∘ₗ r' ∘ₗ eY.symm.toLinearMap, LinearMap.ext fun x ↦ ?_⟩
  have hri : asModuleLinearMap r (asModuleLinearMap i (eX.symm x)) = eX.symm x :=
    LinearMap.congr_fun
      (show asModuleLinearMap r ∘ₗ asModuleLinearMap i = LinearMap.id by
        rw [← asModuleLinearMap_comp, hir, asModuleLinearMap_id])
      (eX.symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eY.symm_apply_apply, LinearMap.id_apply]
  change eX (asModuleLinearMap r (asModuleLinearMap i (eX.symm x))) = x
  rw [hri, eX.apply_symm_apply]

/-- **Theorem 1, second (modular) proof over
`K = FractionRing (WittVector 2 k)` (arbitrary irreducible representation)**. -/
theorem theorem_main_modular_wittFrac (k : Type u) [Field k] [IsAlgClosed k] [CharP k 2] (n : ℕ)
    (V : FDRep (FractionRing (WittVector 2 k)) (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    have : CharZero (FractionRing (WittVector 2 k)) := wittVector_fractionRing_charZero 2 k
    ∃ f : Representation.IntertwiningMap V.ρ
        (((TauCeti.spechtModuleBaseChange (FractionRing (WittVector 2 k)) (staircasePartition n) ⊗
            TauCeti.spechtModuleBaseChange (FractionRing (WittVector 2 k)) (staircasePartition n)) ⊗
          TauCeti.spechtModuleBaseChange (FractionRing (WittVector 2 k)) (staircasePartition n)).ρ),
      Function.Injective f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let O := WittVector 2 k; let K := FractionRing O
  have : CharZero K := wittVector_fractionRing_charZero 2 k
  let _ : Algebra O k := wittVectorResidueAlgebra 2 k
  let G₀ := Equiv.Perm (Fin ((n + 1).choose 2)); let G' := ULift.{u} G₀
  let eG : G' ≃* G₀ := MulEquiv.ulift; let μ := staircasePartition n
  let ρV' := repComp V.ρ eG.toMonoidHom
  have : Module.Finite K ρV'.asModule := Module.Finite.equiv ρV'.asModuleEquiv.symm
  have : IsSimpleModule K[G'] ρV'.asModule := isSimpleModule_ulift_of_simple_fdRep V
  obtain ⟨Ptilde', _, _, _, _, _, _, _, _, _, hPk'_indec, ιV, _, _, hιV_inj⟩ :=
    lemma_projectives_four_module (p := 2) (k := k) (G := G') ρV'.asModule
  obtain ⟨PkFD, hPkFD_pim, ⟨ePk_asMod⟩⟩ := exists_fdRep_pim_of_ulift_pim (k := k) Ptilde' hPk'_indec
  obtain ⟨iCube_k, rCube_k, hirCube_k⟩ := remark_two_modular_saxl_cube (k := k) n PkFD hPkFD_pim
  have := projective_wittVector_staircase_cube_ulift k n
  let S_rho_k := TauCeti.spechtModule (R := k) μ
  let eCube_bc_kG' := (staircaseCubeUliftBaseChangeEquiv O k n).trans
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (repEquivComp
      (staircaseCubeFDRepBaseChangeEquiv n S_rho_k (spechtModuleBaseChangeRepEquiv O k μ))
      eG.toMonoidHom))
  obtain ⟨ik', rk', hrk_ik⟩ :=
    exists_comp_asModule_retract_of_fdRep_retract eG.toMonoidHom hirCube_k
  obtain ⟨iK', rK', hsplitK'⟩ := lemma_projectives_three_lift_generic_split (p := 2) (k := k)
    (G := G') rfl eCube_bc_kG' ePk_asMod ⟨ik', rk', hrk_ik⟩
  have hiK'_inj : Function.Injective iK' :=
    Function.HasLeftInverse.injective ⟨rK', fun x ↦ LinearMap.congr_fun hsplitK' x⟩
  let S_rho_K := TauCeti.spechtModuleBaseChange K μ; let Cube_K := (S_rho_K ⊗ S_rho_K) ⊗ S_rho_K
  let eOK := (spechtModuleBaseChangeRepEquiv O K μ).trans (spechtBaseChangeToSpechtEquiv K μ).symm
  let eCube_KG' := (staircaseCubeUliftBaseChangeEquiv O K n).trans
    (TauCeti.Representation.asModuleLinearEquivOfEquiv
      (repEquivComp (staircaseCubeFDRepBaseChangeEquiv n S_rho_K eOK) eG.toMonoidHom))
  let φ' : ρV'.asModule →ₗ[K[G']] Representation.asModule (repComp Cube_K.ρ eG.toMonoidHom) :=
    eCube_KG'.toLinearMap ∘ₗ iK' ∘ₗ ιV
  have hφ'_inj : Function.Injective φ' := eCube_KG'.injective.comp (hiK'_inj.comp hιV_inj)
  let fInt' := (Representation.IntertwiningMap.equivLinearMapAsModule ρV'
    (repComp Cube_K.ρ eG.toMonoidHom)).symm φ'
  refine ⟨intertwiningMapUncompMulEquiv eG fInt', fun _ _ hxy ↦ ?_⟩
  exact ρV'.asModuleEquiv.symm.injective
    (hφ'_inj ((repComp Cube_K.ρ eG.toMonoidHom).asModuleEquiv.injective hxy))

/-- **Theorem 1, second (modular) proof over
`K = FractionRing (WittVector 2 k)` (Specht form)**. -/
theorem theorem_main_modular_specht_wittFrac (k : Type u) [Field k] [IsAlgClosed k] [CharP k 2]
    (n : ℕ) (lam : Nat.Partition ((n + 1).choose 2)) :
    have : CharZero (FractionRing (WittVector 2 k)) := wittVector_fractionRing_charZero 2 k
    ∃ f : Representation.IntertwiningMap
        (TauCeti.spechtModuleBaseChange (FractionRing (WittVector 2 k)) lam).ρ
        (Representation.tprod (Representation.tprod
          (TauCeti.spechtModuleBaseChange (FractionRing (WittVector 2 k)) (staircasePartition n)).ρ
          (TauCeti.spechtModuleBaseChange (FractionRing (WittVector 2 k)) (staircasePartition n)).ρ)
          (TauCeti.spechtModuleBaseChange (FractionRing (WittVector 2 k))
            (staircasePartition n)).ρ), Function.Injective f := by
  let K := FractionRing (WittVector 2 k); have : CharZero K := wittVector_fractionRing_charZero 2 k
  let S_lam := TauCeti.spechtModuleBaseChange K lam
  have hirr : Representation.IsIrreducible S_lam.ρ :=
    Representation.isIrreducible_of_linearEquiv
      (spechtBaseChangeToSpechtEquiv K lam).symm.toLinearEquiv
      (fun g v ↦ LinearMap.congr_fun
        ((spechtBaseChangeToSpechtEquiv K lam).symm.isIntertwining' g) v)
      (isIrreducible_spechtModule_of_charZero K lam)
  have : Simple S_lam := (FDRep.simple_iff_isIrreducible S_lam).mpr hirr
  obtain ⟨f, hf⟩ := theorem_main_modular_wittFrac k n S_lam
  let S_rho := TauCeti.spechtModuleBaseChange K (staircasePartition n)
  let eCube := (fdRepTensorEquivTprod (S_rho ⊗ S_rho) S_rho).trans
    (tprodEquivCongr (fdRepTensorEquivTprod S_rho S_rho) (Representation.Equiv.refl _))
  exact ⟨eCube.toIntertwiningMap.comp f, eCube.toLinearEquiv.injective.comp hf⟩

/-- **Theorem 1, second (modular) proof (rational Specht form)**. -/
theorem theorem_main_modular_specht_rat (n : ℕ) (lam : Nat.Partition ((n + 1).choose 2)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) lam).ρ
        (staircaseCubeRep ℚ n), Function.Injective f := by
  let k₀ := AlgebraicClosure (ZMod 2)
  have : CharP k₀ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) k₀).injective 2
  let K₀ := FractionRing (WittVector 2 k₀)
  have : CharZero K₀ := wittVector_fractionRing_charZero 2 k₀
  obtain ⟨fK₀, hfK₀⟩ := theorem_main_modular_specht_wittFrac k₀ n lam
  let ρLamQ := (TauCeti.spechtModule (R := ℚ) lam).ρ
  let ρRhoQ := (TauCeti.spechtModule (R := ℚ) (staircasePartition n)).ρ
  let ρCubeQ := staircaseCubeRep ℚ n
  have hpos_dim : 0 < Module.finrank K₀ (TauCeti.spechtModuleBaseChange K₀ lam) := by
    rw [TauCeti.finrank_spechtModuleBaseChange]; exact TauCeti.finrank_spechtModule_pos lam
  have : Nontrivial (TauCeti.spechtModuleBaseChange K₀ lam) :=
    Module.nontrivial_of_finrank_pos hpos_dim
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TauCeti.spechtModuleBaseChange K₀ lam)
  let eLamBC : Representation.Equiv (Representation.baseChange K₀ ρLamQ)
      (TauCeti.spechtModuleBaseChange K₀ lam).ρ := by
    rw [TauCeti.spechtModuleBaseChange_def]; exact (fdRepOfRepEquiv _).symm
  let eRhoBC : Representation.Equiv (Representation.baseChange K₀ ρRhoQ)
      (TauCeti.spechtModuleBaseChange K₀ (staircasePartition n)).ρ := by
    rw [TauCeti.spechtModuleBaseChange_def]; exact (fdRepOfRepEquiv _).symm
  let eCubeBC := baseChangeTprodCongr (baseChangeTprodCongr eRhoBC eRhoBC) eRhoBC
  let fBC := (eCubeBC.symm.toIntertwiningMap.comp fK₀).comp eLamBC.toIntertwiningMap
  have hfBC_ne : fBC ≠ 0 := fun h0 ↦ hv₀ <| hfK₀ <| eCubeBC.symm.toLinearEquiv.injective <| by
    simpa [fBC] using congrArg (fun φ : Representation.IntertwiningMap _ _ ↦ φ (eLamBC.symm v₀)) h0
  have hfin_K₀ : 0 < Module.finrank K₀ (Representation.IntertwiningMap
      (Representation.baseChange K₀ ρLamQ) (Representation.baseChange K₀ ρCubeQ)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨fBC, hfBC_ne⟩
  have hfin_Q : 0 < Module.finrank ℚ (Representation.IntertwiningMap ρLamQ ρCubeQ) := by
    rwa [Representation.finrank_intertwiningMap_baseChange] at hfin_K₀
  have : Nontrivial (Representation.IntertwiningMap ρLamQ ρCubeQ) :=
    Module.nontrivial_of_finrank_pos hfin_Q
  obtain ⟨fQ, hfQ⟩ := exists_ne (0 : Representation.IntertwiningMap ρLamQ ρCubeQ)
  have : Representation.IsIrreducible ρLamQ := TauCeti.isIrreducible_spechtModule lam
  exact ⟨fQ, (Representation.IsIrreducible.injective_or_eq_zero fQ).resolve_right hfQ⟩

private theorem baseChange_intertwiningMap_injective_field {F : Type u} {G : Type v} {V W : Type}
    [Field F] [Algebra ℚ F] [Monoid G] [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {ρ : Representation ℚ G V} {σ : Representation ℚ G W}
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Function.Injective (f.baseChange F) := by
  open scoped TensorProduct in
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap
    (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have hcomp : ∀ z, (r.baseChange F) ((f.baseChange F) z) = z := fun z ↦
    TensorProduct.inductionOn (motive := fun z ↦ (r.baseChange F) ((f.baseChange F) z) = z) z
      (fun _ v ↦ by
        have hrv : r (f v) = v := LinearMap.congr_fun hr v
        rw [Representation.IntertwiningMap.baseChange_tmul, LinearMap.baseChange_tmul, hrv])
      (fun _ _ hu hv ↦ by simp only [map_add, hu, hv])
  simpa only [hcomp] using congrArg (r.baseChange F) hxy

/-- **Theorem 1, second (modular) proof (characteristic-zero Specht form)**. -/
theorem theorem_main_modular_specht_charZero (F : Type u) [Field F] [CharZero F] (n : ℕ)
    (lam : Nat.Partition ((n + 1).choose 2)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange F lam).ρ
        (Representation.tprod (Representation.tprod
          (TauCeti.spechtModuleBaseChange F (staircasePartition n)).ρ
          (TauCeti.spechtModuleBaseChange F (staircasePartition n)).ρ)
          (TauCeti.spechtModuleBaseChange F (staircasePartition n)).ρ), Function.Injective f := by
  obtain ⟨fQ, hfQ⟩ := theorem_main_modular_specht_rat n lam
  rw [TauCeti.spechtModuleBaseChange_def, TauCeti.spechtModuleBaseChange_def]
  let ρRhoQ := (TauCeti.spechtModule (R := ℚ) (staircasePartition n)).ρ
  let eRho := (fdRepOfRepEquiv (Representation.baseChange F ρRhoQ)).symm
  let eLam := fdRepOfRepEquiv (Representation.baseChange F (TauCeti.spechtModule (R := ℚ) lam).ρ)
  let eCube := baseChangeTprodCongr (baseChangeTprodCongr eRho eRho) eRho
  exact ⟨(eCube.toIntertwiningMap.comp (fQ.baseChange F)).comp eLam.toIntertwiningMap,
    eCube.toLinearEquiv.injective.comp
      ((baseChange_intertwiningMap_injective_field fQ hfQ).comp eLam.toLinearEquiv.injective)⟩

/-- **Theorem 1, second (modular) proof (complex Specht form)**. -/
theorem theorem_main_modular_specht_complex (n : ℕ) (lam : Nat.Partition ((n + 1).choose 2)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleℂ lam).ρ
        (Representation.tprod (Representation.tprod (TauCeti.spechtModuleℂ (staircasePartition n)).ρ
          (TauCeti.spechtModuleℂ (staircasePartition n)).ρ)
          (TauCeti.spechtModuleℂ (staircasePartition n)).ρ), Function.Injective f := by
  have h := theorem_main_modular_specht_charZero ℂ n lam
  rw [TauCeti.spechtModuleBaseChange_def, TauCeti.spechtModuleBaseChange_def] at h
  rw [TauCeti.spechtModuleℂ_def, TauCeti.spechtModuleℂ_def]; exact h

/-- **Theorem 1, second (modular) proof (rational irreducible `FDRep`)**. -/
theorem theorem_main_modular_rat (n : ℕ)
    (V : FDRep ℚ (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    ∃ f : Representation.IntertwiningMap V.ρ
        (((TauCeti.spechtModule (R := ℚ) (staircasePartition n) ⊗
            TauCeti.spechtModule (R := ℚ) (staircasePartition n)) ⊗
          TauCeti.spechtModule (R := ℚ) (staircasePartition n)).ρ), Function.Injective f := by
  obtain ⟨lam, ⟨e⟩, _⟩ := TauCeti.existsUnique_nonempty_iso_spechtModule V
  obtain ⟨f, hf⟩ := theorem_main_modular_specht_rat n lam
  exact ⟨f.comp (FDRep.isoToEquiv e).toIntertwiningMap,
    hf.comp (FDRep.isoToEquiv e).toLinearEquiv.injective⟩

/-- **Theorem 1, second (modular) proof (complex irreducible `FDRep`)**. -/
theorem theorem_main_modular_complex (n : ℕ)
    (V : FDRep ℂ (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    ∃ f : Representation.IntertwiningMap V.ρ
        (((TauCeti.spechtModuleℂ (staircasePartition n) ⊗
            TauCeti.spechtModuleℂ (staircasePartition n)) ⊗
          TauCeti.spechtModuleℂ (staircasePartition n)).ρ), Function.Injective f := by
  obtain ⟨lam, ⟨e⟩, _⟩ := TauCeti.existsUnique_nonempty_iso_spechtModuleℂ V
  obtain ⟨f, hf⟩ := theorem_main_modular_specht_complex n lam
  exact ⟨f.comp (FDRep.isoToEquiv e).toIntertwiningMap,
    hf.comp (FDRep.isoToEquiv e).toLinearEquiv.injective⟩

/-- **Theorem 1, second (modular) proof (char-zero irreducible `FDRep`)**. -/
theorem theorem_main_modular_charZero (F : Type u) [Field F] [CharZero F] (n : ℕ)
    (V : FDRep F (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    ∃ f : Representation.IntertwiningMap V.ρ
        (((TauCeti.spechtModuleBaseChange F (staircasePartition n) ⊗
            TauCeti.spechtModuleBaseChange F (staircasePartition n)) ⊗
          TauCeti.spechtModuleBaseChange F (staircasePartition n)).ρ), Function.Injective f := by
  obtain ⟨lam, ⟨e⟩, _⟩ := existsUnique_nonempty_iso_spechtModuleBaseChange F V
  obtain ⟨f, hf⟩ := theorem_main_modular_specht_charZero F n lam
  exact ⟨f.comp (FDRep.isoToEquiv e).toIntertwiningMap,
    hf.comp (FDRep.isoToEquiv e).toLinearEquiv.injective⟩

/-- **Theorem 1, second (modular) proof (`FDRep` monomorphism form)**. -/
theorem theorem_main_modular_fdRep_charZero (F : Type u) [Field F] [CharZero F] (n : ℕ)
    (V : FDRep F (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    ∃ f : V ⟶ (TauCeti.spechtModuleBaseChange F (staircasePartition n) ⊗
        TauCeti.spechtModuleBaseChange F (staircasePartition n)) ⊗
        TauCeti.spechtModuleBaseChange F (staircasePartition n), Mono f := by
  obtain ⟨f, hf⟩ := theorem_main_modular_charZero F n V
  let G := Equiv.Perm (Fin ((n + 1).choose 2))
  let Y : FDRep F G := (TauCeti.spechtModuleBaseChange F (staircasePartition n) ⊗
    TauCeti.spechtModuleBaseChange F (staircasePartition n)) ⊗
    TauCeti.spechtModuleBaseChange F (staircasePartition n)
  let φ : (forget₂ (FDRep F G) (Rep F G)).obj V ⟶ (forget₂ (FDRep F G) (Rep F G)).obj Y :=
    Rep.ofHom f
  refine ⟨FDRep.forget₂HomLinearEquiv V Y φ, (forget₂ (FDRep F G) (Rep F G)).mono_of_mono_map ?_⟩
  rw [FDRep.forget₂_map_forget₂HomLinearEquiv V Y φ, Rep.mono_iff_injective]; exact hf

/-- **Theorem 1, second (modular) proof (positive-multiplicity form)**. -/
theorem theorem_main_modular_finrank_pos (F : Type u) [Field F] [CharZero F] (n : ℕ)
    (V : FDRep F (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    0 < Module.finrank F (Representation.IntertwiningMap V.ρ
      (((TauCeti.spechtModuleBaseChange F (staircasePartition n) ⊗
          TauCeti.spechtModuleBaseChange F (staircasePartition n)) ⊗
        TauCeti.spechtModuleBaseChange F (staircasePartition n)).ρ)) := by
  obtain ⟨f, hf⟩ := theorem_main_modular_charZero F n V
  have : Nontrivial V := (FDRep.isIrreducible_of_simple V).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨f, fun h0 ↦ hv <| hf <| by rw [h0, map_zero]; rfl⟩

end SecondProofTheorem1

end Papers.arxiv_2206_13769

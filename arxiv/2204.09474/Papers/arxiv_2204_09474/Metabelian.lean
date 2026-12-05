module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "Crossed products of
   4-algebras. Applications", arXiv:2204.09474, https://arxiv.org/abs/2204.09474, DOI:
   https://doi.org/10.1016/j.jalgebra.2022.10.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09474.NonAbelianCohomology
public import Papers.arxiv_2204_09474.Preliminaries
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Metabelian $4$-Algebras, Finite-Dimensional Classification, and Cohomology

Section 3c (`\selabel{exappl}`, lines 886–972) and `\exlabel{dimmici}` (3) (lines 213–215) of
G. Militaru, *Crossed products of $4$-algebras. Applications* (`arXiv:2204.09474`).
All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Main results: `quotient_abelian_iff_squareIdeal_le`, `isMetabelianAlg_iff_exists_abelian_exact_seq`,
`metabelian_structure_iff`, `exists_algEquiv_metabelianAlg`, `exists_pos_algEquiv_metabelianAlg`,
`not_exists_pos_algEquiv_metabelianAlg_of_finrank_le_one`, `H2Metabelian`,
`nonAbelianH2MetabelianEquiv`, `nonAbelianH2KVEquiv`, `codimOne_abelian_ideal_structure`,
`nonAbelianH2AKEquiv`, `dimOne_derived_algebra_structure`, and rational witnesses.
-/

public section

namespace Papers.arxiv_2204_09474
open FourAlgebra
open NonAssocAlg (IsMetabelianAlg isMetabelianAlg_iff)
universe u

/-! ### 1. Exact sequence & structure of metabelian $4$-algebras -/

private def idealEquivSubmodule {R E : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring E]
    [Module R E] (I : NonAssocAlgebra.Ideal R E) : I ≃ₗ[R] I.toSubmodule where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
private def quotientIdealEquivSubmoduleQuotient {R E : Type*} [CommRing R]
    [NonUnitalNonAssocRing E] [Module R E] (I : NonAssocAlgebra.Ideal R E) :
    (E ⧸ I) ≃ₗ[R] (E ⧸ I.toSubmodule) where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
private theorem squareIdeal_mul_eq_zero {k E : Type*} [Field k] [NonUnitalNonAssocRing E]
    [Module k E] [IsScalarTower k E E] [SMulCommClass k E E] (hmet : IsMetabelianAlg E)
    (x y : squareIdeal k E) : x * y = 0 :=
  Subtype.ext ((isMetabelianAlg_iff_derived_abelian (R := k)).mp hmet x.1
    ((mem_squareIdeal_iff).mp x.2) y.1 ((mem_squareIdeal_iff).mp y.2))

/-- For any ideal `I` of `E`, `E ⧸ I` is abelian iff `squareIdeal R E ≤ I` (lines 890–891). -/
theorem quotient_abelian_iff_squareIdeal_le {R E : Type*} [CommRing R]
    [NonUnitalNonAssocRing E] [Module R E] (I : NonAssocAlgebra.Ideal R E) :
    (∀ x y : E ⧸ I, x * y = 0) ↔ squareIdeal R E ≤ I :=
  quotient_mul_eq_zero_iff_squareIdeal_le I

/-- Exact sequence characterization of metabelian `4`-algebras (`\eqlabel{sirexmetab}`,
lines 891–906): `E` is metabelian iff it fits into `0 → B → E → A → 0` with `B, A` abelian. -/
theorem isMetabelianAlg_iff_exists_abelian_exact_seq {k : Type*} {E : Type u} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] : IsMetabelianAlg E ↔
      ∃ (B A : Type u) (_ : NonUnitalNonAssocRing B) (_ : Module k B)
        (_ : IsScalarTower k B B) (_ : SMulCommClass k B B) (_ : IsFourAlgebra B)
        (_ : NonUnitalNonAssocRing A) (_ : Module k A)
        (_ : IsScalarTower k A A) (_ : SMulCommClass k A A) (_ : IsFourAlgebra A)
        (i : B →ₙₐ[k] E) (π : E →ₙₐ[k] A),
        (∀ x y : B, x * y = 0) ∧ (∀ x y : A, x * y = 0) ∧
        Function.Injective i ∧ Function.Surjective π ∧
        LinearMap.range (i : B →ₗ[k] E) = LinearMap.ker (π : E →ₗ[k] A) := by
  refine ⟨fun hmet ↦ ?_, fun ⟨B, A, _, _, _, _, _, _, _, _, _, _, i, π, hB, hA, _, _, hex⟩ ↦ ?_⟩
  · let I := squareIdeal k E; let _ : IsFourAlgebra (E ⧸ I) := isFourAlgebra_quotient_squareIdeal
    refine ⟨I, E ⧸ I, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, I.subtype, I.mkQ,
      squareIdeal_mul_eq_zero hmet, quotient_squareIdeal_mul_eq_zero, I.subtype_injective,
      I.mkQ_surjective, SetLike.ext fun x ↦ ?_⟩
    change (∃ y : I, y.1 = x) ↔ I.mkQ x = 0; rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  · rw [isMetabelianAlg_iff]; intro a b c d
    have hmem (u v : E) : u * v ∈ LinearMap.range (i : B →ₗ[k] E) := hex ▸
      (NonAssocAlgebra.Ideal.mem_ker (f := π)).mp
        (squareIdeal_le_ker_of_mul_eq_zero π hA (mul_mem_squareIdeal u v))
    obtain ⟨x, hx⟩ := hmem a b; obtain ⟨y, hy⟩ := hmem c d
    rw [← hx, ← hy]; change i x * i y = 0; rw [← map_mul, hB, map_zero]

section AbelianCrossed
variable {R A V : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
/-- On `AbelianAlg A` with `mulV = 0`, `(act, f, 0)` is a crossed triple iff `f` is symmetric. -/
theorem isCrossedTriple_abelian_zero (act : AbelianAlg A →ₗ[R] V →ₗ[R] V)
    (f : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V) (hf : ∀ a b : AbelianAlg A, f a b = f b a) :
    IsCrossedTriple act f (0 : V →ₗ[R] V →ₗ[R] V) :=
  (isCrossedTriple_iff _ _ _).mpr ⟨⟨(isFourAlgMul_iff _).mpr ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩, hf⟩,
    fun _ ↦ by simp [AbelianAlg.mul_eq_zero], fun _ _ ↦ by simp [AbelianAlg.mul_eq_zero]⟩
/-- `CrossedProduct act f 0` over `AbelianAlg A` is a `4`-algebra when `f` is symmetric. -/
theorem isFourAlgebra_crossedProduct_abelian_zero (act : AbelianAlg A →ₗ[R] V →ₗ[R] V)
    (f : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V) (hf : ∀ a b : AbelianAlg A, f a b = f b a) :
    IsFourAlgebra (CrossedProduct act f (0 : V →ₗ[R] V →ₗ[R] V)) :=
  (isCrossedTriple_abelian_zero act f hf).isFourAlgebra_crossedProduct
/-- `CrossedProduct act f 0` over an abelian base `AbelianAlg A` is always metabelian. -/
theorem isMetabelianAlg_crossedProduct_abelian_zero (act : AbelianAlg A →ₗ[R] V →ₗ[R] V)
    (f : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V) :
    IsMetabelianAlg (CrossedProduct act f (0 : V →ₗ[R] V →ₗ[R] V)) :=
  (isMetabelianAlg_iff _).mpr fun _ _ _ _ ↦ CrossedProduct.ext (by simp) rfl
end AbelianCrossed

private theorem crossedProductEquivOfAbelianIdeal {k E V A : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (I : NonAssocAlgebra.Ideal k E) (hI : ∀ x y : I, x * y = 0)
    (hQ : ∀ x y : E ⧸ I, x * y = 0) (eV : I ≃ₗ[k] V) (eA : (E ⧸ I) ≃ₗ[k] A) :
    ∃ (act : AbelianAlg A →ₗ[k] V →ₗ[k] V) (f : AbelianAlg A →ₗ[k] AbelianAlg A →ₗ[k] V),
      (∀ a b : AbelianAlg A, f a b = f b a) ∧
      Nonempty (E ≃ₙₐ[k] CrossedProduct act f (0 : V →ₗ[k] V →ₗ[k] V)) := by
  let π₀ : E →ₙₐ[k] AbelianAlg A :=
    { toFun := fun x ↦ toAbelianAlg k A (eA (I.mkQ x)), map_zero' := by simp only [map_zero]
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, MonoidHom.id_apply]
      map_mul' := fun x y ↦ by change toAbelianAlg k A (eA (I.mkQ x * I.mkQ y)) = _
                               rw [hQ, map_zero, map_zero, AbelianAlg.mul_eq_zero] }
  obtain ⟨s, hs⟩ := (π₀ : E →ₗ[k] AbelianAlg A).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((toAbelianAlg k A).surjective.comp
      (eA.surjective.comp I.mkQ_surjective)))
  have hs' : ∀ a : AbelianAlg A, π₀ (s a) = a := LinearMap.congr_fun hs
  have hker (x : E) : x ∈ LinearMap.ker (π₀ : E →ₗ[k] AbelianAlg A) ↔ x ∈ I := by
    change toAbelianAlg k A (eA (I.mkQ x)) = 0 ↔ x ∈ I
    simp only [map_eq_zero_iff _ (toAbelianAlg k A).injective,
      map_eq_zero_iff _ eA.injective, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff]
  let eK := (LinearEquiv.ofEq _ I.toSubmodule (SetLike.ext hker)).trans
    ((idealEquivSubmodule I).symm.trans eV)
  let act : AbelianAlg A →ₗ[k] V →ₗ[k] V :=
    { toFun := fun a ↦ eK.toLinearMap ∘ₗ actOfSection π₀ s a ∘ₗ eK.symm.toLinearMap
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  let f : AbelianAlg A →ₗ[k] AbelianAlg A →ₗ[k] V :=
    { toFun := fun a ↦ eK.toLinearMap ∘ₗ fOfSection π₀ s hs' a
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  refine ⟨act, f, fun a b ↦ congrArg eK <| Subtype.ext <| by
    simpa only [fOfSection_apply, AbelianAlg.mul_eq_zero, map_zero, sub_zero] using
      IsFourAlgebra.mul_comm (s a) (s b), ⟨(sectionEquiv π₀ s hs').symm.trans
      { toFun := fun u ↦ ⟨eK u.fst, u.snd⟩, invFun := fun u ↦ ⟨eK.symm u.fst, u.snd⟩
        left_inv := fun u ↦ CrossedProduct.ext (eK.symm_apply_apply u.fst) rfl
        right_inv := fun u ↦ CrossedProduct.ext (eK.apply_symm_apply u.fst) rfl
        map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp
        map_mul' := fun x y ↦ CrossedProduct.ext (by
          have hmulK : mulKer π₀ x.1 y.1 = 0 := Subtype.ext <| mulKer_apply π₀ x.1 y.1 ▸
            congrArg Subtype.val (hI ⟨_, (hker _).mp x.1.2⟩ ⟨_, (hker _).mp y.1.2⟩)
          simp only [CrossedProduct.mul_fst, hmulK, zero_add, LinearMap.zero_apply, map_add,
            act, f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe,
            eK.symm_apply_apply]) rfl }⟩⟩

/-- Structure theorem for metabelian `4`-algebras (`\colabel{metstucture}`, `\eqlabel{inmetab}`,
lines 907–914): `E` is metabelian iff `E ≃ₙₐ[k] CrossedProduct act f 0` over abelian `V, A`
with `f` symmetric. -/
theorem metabelian_structure_iff {k : Type*} {E : Type u} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] : IsMetabelianAlg E ↔
      ∃ (V A : Type u) (_ : AddCommGroup V) (_ : Module k V)
        (_ : AddCommGroup A) (_ : Module k A)
        (act : AbelianAlg A →ₗ[k] V →ₗ[k] V) (f : AbelianAlg A →ₗ[k] AbelianAlg A →ₗ[k] V),
        (∀ a b : AbelianAlg A, f a b = f b a) ∧
          Nonempty (E ≃ₙₐ[k] CrossedProduct act f (0 : V →ₗ[k] V →ₗ[k] V)) := by
  refine ⟨fun hmet ↦ ?_, fun ⟨V, A, _, _, _, _, act, f, _, ⟨e⟩⟩ ↦
    (isMetabelianAlg_congr e).mpr (isMetabelianAlg_crossedProduct_abelian_zero act f)⟩
  exact ⟨squareIdeal k E, E ⧸ squareIdeal k E, _, _, _, _,
    crossedProductEquivOfAbelianIdeal (squareIdeal k E) (squareIdeal_mul_eq_zero hmet)
      quotient_squareIdeal_mul_eq_zero (LinearEquiv.refl k _) (LinearEquiv.refl k _)⟩

/-! ### 2. Finite-dimensional classification via `metabelianAlg` (`\exlabel{dimmici}` (3)) -/

private def crossedProductAbelianEquivMetabelianAlg {R : Type*} [CommRing R] {n m : ℕ}
    (act : AbelianAlg (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
    (f : AbelianAlg (Fin m → R) →ₗ[R] AbelianAlg (Fin m → R) →ₗ[R] (Fin n → R)) :
    CrossedProduct act f (0 : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) ≃ₙₐ[R]
      metabelianAlg (act.comp (toAbelianAlg R (Fin m → R)).toLinearMap)
        (LinearMap.compl₂ (f.comp (toAbelianAlg R (Fin m → R)).toLinearMap)
          (toAbelianAlg R (Fin m → R)).toLinearMap) where
  toFun u := ⟨(u.fst, (toAbelianAlg R (Fin m → R)).symm u.snd)⟩
  invFun v := ⟨v.val.1, toAbelianAlg R (Fin m → R) v.val.2⟩
  left_inv u := CrossedProduct.ext rfl (LinearEquiv.apply_symm_apply _ _)
  right_inv _ := LinearMap.BilinAlg.ext (Prod.ext rfl (LinearEquiv.symm_apply_apply _ _))
  map_add' _ _ := LinearMap.BilinAlg.ext (Prod.ext rfl (map_add _ _ _))
  map_smul' _ _ := LinearMap.BilinAlg.ext (Prod.ext rfl (map_smul _ _ _))
  map_mul' _ _ := LinearMap.BilinAlg.ext <| Prod.ext (by simp only [LinearMap.BilinAlg.mul_val,
    metabelianMul_apply, CrossedProduct.mul_fst, LinearMap.zero_apply, zero_add,
    LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]) (by simp only [LinearMap.BilinAlg.mul_val, metabelianMul_apply,
      CrossedProduct.mul_snd, AbelianAlg.mul_eq_zero, map_zero])

private theorem exists_algEquiv_metabelianAlg_of_ideal {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] (I : NonAssocAlgebra.Ideal k E) {n m : ℕ}
    (hI : ∀ x y : I, x * y = 0) (hQ : ∀ x y : E ⧸ I, x * y = 0)
    (eV : I ≃ₗ[k] (Fin n → k)) (eA : (E ⧸ I) ≃ₗ[k] (Fin m → k)) :
    ∃ (act : (Fin m → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
      (f : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin n → k)),
      (∀ a b, f a b = f b a) ∧ Nonempty (E ≃ₙₐ[k] metabelianAlg act f) := by
  obtain ⟨act₀, f₀, hsymm₀, ⟨e⟩⟩ := crossedProductEquivOfAbelianIdeal I hI hQ eV eA
  exact ⟨_, _, fun a b ↦ hsymm₀ (toAbelianAlg k (Fin m → k) a) (toAbelianAlg k (Fin m → k) b),
    ⟨e.trans (crossedProductAbelianEquivMetabelianAlg act₀ f₀)⟩⟩

/-- Repaired finite-dimensional classification (`\exlabel{dimmici}` (3), lines 205–215): every
finite-dimensional metabelian `4`-algebra `E` is isomorphic to `metabelianAlg act f` for
`n = dim_k E'` and `m = dim_k (E / E')` (allowing `n = 0` or `m = 0`). -/
theorem exists_algEquiv_metabelianAlg {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] [Module.Finite k E] (hmet : IsMetabelianAlg E) :
    let n := Module.finrank k (NonAssocAlgebra.squareSubmodule k E)
    let m := Module.finrank k (E ⧸ squareIdeal k E)
    ∃ (act : (Fin m → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
      (f : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin n → k)),
      (∀ a b, f a b = f b a) ∧ Nonempty (E ≃ₙₐ[k] metabelianAlg act f) := by
  let I := squareIdeal k E
  have : Module.Finite k (E ⧸ I) :=
    Module.Finite.equiv (quotientIdealEquivSubmoduleQuotient I).symm
  exact exists_algEquiv_metabelianAlg_of_ideal I (squareIdeal_mul_eq_zero hmet)
    quotient_squareIdeal_mul_eq_zero ((idealEquivSubmodule I).trans
      ((LinearEquiv.ofEq _ _ (toSubmodule_squareIdeal k E)).trans
        (Module.finBasisOfFinrankEq k (NonAssocAlgebra.squareSubmodule k E) rfl).equivFun))
    (Module.finBasisOfFinrankEq k (E ⧸ I) rfl).equivFun

/-- Sharp positive-dimension classification (`\exlabel{dimmici}` (3), lines 205–215): when
`2 ≤ Module.finrank k E`, every finite-dimensional metabelian `4`-algebra `E` is isomorphic to
`metabelianAlg act f` with `0 < n` and `0 < m` (handling abelian `E` via a codim-`1` subspace). -/
theorem exists_pos_algEquiv_metabelianAlg {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] [Module.Finite k E] (hmet : IsMetabelianAlg E)
    (hdim : 2 ≤ Module.finrank k E) : ∃ n m, 0 < n ∧ 0 < m ∧
      ∃ (act : (Fin m → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
        (f : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin n → k)),
        (∀ a b, f a b = f b a) ∧ Nonempty (E ≃ₙₐ[k] metabelianAlg act f) := by
  by_cases hab : ∀ x y : E, x * y = 0
  · let b := Module.finBasisOfFinrankEq k E rfl; let φ : E →ₗ[k] k := b.coord ⟨0, by omega⟩
    have hφ : Function.Surjective φ := fun c ↦ ⟨c • b ⟨0, by omega⟩, by simp [φ]⟩
    let I := NonAssocAlgebra.Ideal.ofMulMem (LinearMap.ker φ)
      (fun a x _ ↦ hab a x ▸ Submodule.zero_mem _) (fun x _ a ↦ hab x a ▸ Submodule.zero_mem _)
    have : Module.Finite k I := Module.Finite.equiv (idealEquivSubmodule I).symm
    have : Module.Finite k (E ⧸ I) :=
      Module.Finite.equiv (quotientIdealEquivSubmoduleQuotient I).symm
    have hm : Module.finrank k (E ⧸ I) = 1 := ((quotientIdealEquivSubmoduleQuotient I).trans
      (φ.quotKerEquivOfSurjective hφ)).finrank_eq.trans (Module.finrank_self k)
    have hn : 0 < Module.finrank k I := by
      have hadd := Submodule.finrank_quotient_add_finrank I.toSubmodule
      rw [← (idealEquivSubmodule I).finrank_eq,
        ← (quotientIdealEquivSubmoduleQuotient I).finrank_eq] at hadd; omega
    exact ⟨_, _, hn, hm ▸ Nat.one_pos, exists_algEquiv_metabelianAlg_of_ideal I
      (fun x y ↦ Subtype.ext (hab x.1 y.1)) (fun x y ↦ Quotient.inductionOn₂ x y fun a c ↦ by
        change I.mkQ (a * c) = 0; rw [hab a c, map_zero])
      (Module.finBasisOfFinrankEq k I rfl).equivFun
      (Module.finBasisOfFinrankEq k (E ⧸ I) rfl).equivFun⟩
  · push Not at hab; obtain ⟨x, y, hxy⟩ := hab; let I := squareIdeal k E
    have : Module.Finite k (E ⧸ I) :=
      Module.Finite.equiv (quotientIdealEquivSubmoduleQuotient I).symm
    have : Nontrivial (NonAssocAlgebra.squareSubmodule k E) := ⟨⟨⟨x * y,
      NonAssocAlgebra.mul_mem_squareSubmodule x y⟩, 0, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
    have hn := Module.finrank_pos (R := k) (M := NonAssocAlgebra.squareSubmodule k E)
    have hm : 0 < Module.finrank k (E ⧸ I) := Nat.pos_of_ne_zero fun h0 ↦ hxy <| by
      have hmem (z : E) : z ∈ I := NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mp (@Subsingleton.elim _
        ((Module.finrank_zero_iff (R := k) (M := E ⧸ I)).mp h0) (I.mkQ z) 0)
      exact congrArg Subtype.val (squareIdeal_mul_eq_zero hmet ⟨x, hmem x⟩ ⟨y, hmem y⟩)
    exact ⟨_, _, hn, hm, exists_algEquiv_metabelianAlg (k := k) hmet⟩

/-- Necessity of `2 ≤ Module.finrank k E` for Erratum 3 (`\exlabel{dimmici}` (3), lines 205–215):
no `4`-algebra of dimension `≤ 1` is isomorphic to `metabelianAlg act f` with `0 < n, m`. -/
theorem not_exists_pos_algEquiv_metabelianAlg_of_finrank_le_one {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] (hdim : Module.finrank k E ≤ 1) :
    ¬ ∃ n m, 0 < n ∧ 0 < m ∧
      ∃ (act : (Fin m → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
        (f : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin n → k)),
        Nonempty (E ≃ₙₐ[k] metabelianAlg act f) := by
  rintro ⟨n, m, hn, hm, act, f, ⟨e⟩⟩
  rw [({ e.toEquiv with map_add' := map_add e, map_smul' := map_smul e } :
    E ≃ₗ[k] metabelianAlg act f).finrank_eq, metabelianModel_finrank] at hdim; omega

/-! ### 3. Metabelian cohomology decomposition (`\colabel{cazulmeatabclas}`) -/

/-- Symmetric `R`-bilinear maps `Sym(A × A; V)` on `AbelianAlg A` (lines 920–921). -/
def symBilinMaps (R A V : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] : Set (AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V) :=
  {f | ∀ a b : AbelianAlg A, f a b = f b a}
@[simp, grind =] theorem mem_symBilinMaps_iff (R A V : Type*) [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid V] [Module R V] (f : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V) :
    f ∈ symBilinMaps R A V ↔ ∀ a b : AbelianAlg A, f a b = f b a := Iff.rfl

section CohomologyDefs
variable {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommGroup V] [Module R V]
/-- Two maps `f, f' ∈ symBilinMaps R A V` are `act`-cohomologous (`\eqlabel{100}`). -/
def IsMetabelianCohomologous (act : AbelianAlg A →ₗ[R] V →ₗ[R] V)
    (f f' : symBilinMaps R A V) : Prop :=
  ∃ r : AbelianAlg A →ₗ[R] V, ∀ a b : AbelianAlg A, f.1 a b = f'.1 a b + act a (r b) + act b (r a)
@[simp, grind =] theorem isMetabelianCohomologous_iff (act : AbelianAlg A →ₗ[R] V →ₗ[R] V)
    (f f' : symBilinMaps R A V) : IsMetabelianCohomologous act f f' ↔
      ∃ r : AbelianAlg A →ₗ[R] V,
        ∀ a b : AbelianAlg A, f.1 a b = f'.1 a b + act a (r b) + act b (r a) := Iff.rfl
/-- `IsMetabelianCohomologous act` is an equivalence relation on `symBilinMaps R A V`. -/
theorem equivalence_isMetabelianCohomologous (act : AbelianAlg A →ₗ[R] V →ₗ[R] V) :
    Equivalence (IsMetabelianCohomologous (R := R) (A := A) (V := V) act) where
  refl _ := ⟨0, fun _ _ ↦ by simp⟩
  symm := fun ⟨r, hr⟩ ↦ ⟨-r, fun a b ↦ by simp only [LinearMap.neg_apply, map_neg]; rw [hr]; abel⟩
  trans := fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦
    ⟨r₁ + r₂, fun a b ↦ by simp only [LinearMap.add_apply, map_add]; rw [h₁, h₂]; abel⟩
end CohomologyDefs

/-- Setoid of `act`-cohomologous symmetric bilinear maps on `symBilinMaps R A V`. -/
def symBilinMapsSetoid (R A V : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup V] [Module R V] (act : AbelianAlg A →ₗ[R] V →ₗ[R] V) :
    Setoid (symBilinMaps R A V) :=
  ⟨IsMetabelianCohomologous act, equivalence_isMetabelianCohomologous act⟩
/-- Metabelian second cohomology group `H²_▷(A₀, V₀)` (line 926). -/
@[expose] def H2Metabelian (R A V : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup V] [Module R V] (act : AbelianAlg A →ₗ[R] V →ₗ[R] V) : Type _ :=
  Quotient (symBilinMapsSetoid R A V act)

@[simp] theorem symBilinMapsSetoid_r {R A V : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommGroup V] [Module R V] (act : AbelianAlg A →ₗ[R] V →ₗ[R] V)
    (f₁ f₂ : symBilinMaps R A V) :
    (symBilinMapsSetoid R A V act).r f₁ f₂ ↔ IsMetabelianCohomologous act f₁ f₂ := Iff.rfl
/-- Two maps represent the same class in `H2Metabelian` iff `act`-cohomologous. -/
theorem h2Metabelian_mk_eq_iff {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup V] [Module R V] (act : AbelianAlg A →ₗ[R] V →ₗ[R] V)
    (f₁ f₂ : symBilinMaps R A V) :
    Quotient.mk (symBilinMapsSetoid R A V act) f₁ =
      Quotient.mk (symBilinMapsSetoid R A V act) f₂ ↔ IsMetabelianCohomologous act f₁ f₂ :=
  Quotient.eq (r := symBilinMapsSetoid R A V act)

/-- `(act, f)` on `(AbelianAlg A, V)` with `mulV = 0` is a crossed pair iff `f` is symmetric. -/
theorem isCrossedPair_abelian_zero_iff {R A V : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] [AddCommGroup V] [Module R V] [SMulCommClass R R V]
    (act : AbelianAlg A →ₗ[R] V →ₗ[R] V) (f : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V) :
    IsCrossedPair (0 : V →ₗ[R] V →ₗ[R] V) (act, f) ↔ ∀ a b : AbelianAlg A, f a b = f b a :=
  ⟨fun h ↦ ((isCrossedTriple_iff _ _ _).mp ((isCrossedPair_iff _ _).mp h)).1.2,
    fun hf ↦ (isCrossedPair_iff _ _).mpr (isCrossedTriple_abelian_zero act f hf)⟩

section MetabelianEquivRing
variable {R A V : Type*} [CommRing R] [AddCommMonoid A] [Module R A] [AddCommGroup V] [Module R V]
/-- Classification of metabelian extensions (`\colabel{cazulmeatabclas}`, `\eqlabel{metcalsex}`):
`\mathbb{H}^2_{\mathrm{nab}}(A_0, V_0) ≃ \amalg_{\triangleright}`
`\mathrm{H}^2_{\triangleright}(A_0, V_0)`. -/
def nonAbelianH2MetabelianEquiv : NonAbelianH2 R (AbelianAlg A) (0 : V →ₗ[R] V →ₗ[R] V) ≃
    Σ act : AbelianAlg A →ₗ[R] V →ₗ[R] V, H2Metabelian R A V act where
  toFun := Quotient.lift (fun p ↦ ⟨p.1.1, Quotient.mk (symBilinMapsSetoid R A V p.1.1) ⟨p.1.2,
    (mem_symBilinMaps_iff R A V _).mpr ((isCrossedPair_abelian_zero_iff _ _).mp
      ((mem_crossedPairs_iff _ _ _ _).mp p.2))⟩⟩)
    (fun ⟨⟨act₁, _⟩, _⟩ ⟨⟨act₂, _⟩, _⟩ h ↦ by
      obtain ⟨r, h1, h2⟩ := (isMulVCohomologous_iff _ _ _).mp ((crossedPairsSetoid_r _ _ _).mp h)
      have hact : act₁ = act₂ := LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by
        simpa using h1 a x
      subst hact; congr 1; exact Quotient.sound ⟨r, fun a b ↦ by
        simpa only [AbelianAlg.mul_eq_zero, LinearMap.zero_apply, add_zero, map_zero,
          sub_zero] using h2 a b⟩)
  invFun s := Quotient.lift (fun f : symBilinMaps R A V ↦
    Quotient.mk (crossedPairsSetoid R (AbelianAlg A) (0 : V →ₗ[R] V →ₗ[R] V))
      ⟨(s.1, f.1), (mem_crossedPairs_iff _ _ _ _).mpr
        ((isCrossedPair_abelian_zero_iff s.1 f.1).mpr f.2)⟩)
    (fun f₁ f₂ h ↦ Quotient.sound <| (crossedPairsSetoid_r _ _ _).mpr <|
      (isMulVCohomologous_iff _ _ _).mpr <| by
        obtain ⟨r, hr⟩ := (symBilinMapsSetoid_r s.1 f₁ f₂).mp h
        exact ⟨r, fun _ _ ↦ by simp, fun a b ↦ by simpa only [AbelianAlg.mul_eq_zero,
          LinearMap.zero_apply, add_zero, map_zero, sub_zero] using hr a b⟩) s.2
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv s := by rcases s with ⟨_, q⟩; exact Quotient.inductionOn q fun _ ↦ rfl
@[simp, grind =] theorem nonAbelianH2MetabelianEquiv_apply
    (p : crossedPairs R (AbelianAlg A) (0 : V →ₗ[R] V →ₗ[R] V)) :
    nonAbelianH2MetabelianEquiv (Quotient.mk (crossedPairsSetoid R (AbelianAlg A) _) p) =
      ⟨p.1.1, Quotient.mk (symBilinMapsSetoid R A V p.1.1) ⟨p.1.2,
        (mem_symBilinMaps_iff R A V _).mpr ((isCrossedPair_abelian_zero_iff _ _).mp
          ((mem_crossedPairs_iff _ _ _ _).mp p.2))⟩⟩ := by rfl
@[simp, grind =] theorem nonAbelianH2MetabelianEquiv_symm_apply
    (act : AbelianAlg A →ₗ[R] V →ₗ[R] V) (f : symBilinMaps R A V) :
    (nonAbelianH2MetabelianEquiv (R := R) (A := A) (V := V)).symm
        ⟨act, Quotient.mk (symBilinMapsSetoid R A V act) f⟩ =
      Quotient.mk (crossedPairsSetoid R (AbelianAlg A) (0 : V →ₗ[R] V →ₗ[R] V))
        ⟨(act, f.1), (mem_crossedPairs_iff _ _ _ _).mpr ((isCrossedPair_abelian_zero_iff _ _).mpr
          ((mem_symBilinMaps_iff R A V _).mp f.2))⟩ := by rfl
end MetabelianEquivRing

/-! ### 4. Codimension-$1$ abelian ideal & $1$-dim derived algebra (`\exlabel{calcexpb}`) -/

section EndKV
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
/-- Bilinear action `AbelianAlg R →ₗ[R] V →ₗ[R] V` induced by `g : Module.End R V`. -/
def actOfEnd (g : Module.End R V) : AbelianAlg R →ₗ[R] V →ₗ[R] V :=
  ((toAbelianAlg R R).symm.toLinearMap).smulRight g
theorem actOfEnd_def (g : Module.End R V) (a : AbelianAlg R) :
    actOfEnd g a = ((toAbelianAlg R R).symm a) • g := by rfl
@[simp, grind =] theorem actOfEnd_apply (g : Module.End R V) (a : AbelianAlg R) (x : V) :
    actOfEnd g a x = ((toAbelianAlg R R).symm a) • g x := by rfl

/-- Symmetric bilinear map `AbelianAlg R →ₗ[R] AbelianAlg R →ₗ[R] V` attached to `v : V`. -/
def symBilinOfVec (v : V) : AbelianAlg R →ₗ[R] AbelianAlg R →ₗ[R] V :=
  LinearMap.mk₂ R (fun a b ↦ ((toAbelianAlg R R).symm a * (toAbelianAlg R R).symm b) • v)
    (fun _ _ _ ↦ by rw [map_add, add_mul, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_assoc, mul_smul])
    (fun _ _ _ ↦ by rw [map_add, mul_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_left_comm, mul_smul])
@[simp, grind =] theorem symBilinOfVec_apply (v : V) (a b : AbelianAlg R) :
    symBilinOfVec v a b = ((toAbelianAlg R R).symm a * (toAbelianAlg R R).symm b) • v := by rfl
/-- `symBilinOfVec v` belongs to `symBilinMaps R R V`. -/
theorem symBilinOfVec_mem (v : V) : symBilinOfVec (R := R) v ∈ symBilinMaps R R V :=
  fun _ _ ↦ by simp only [symBilinOfVec_apply, mul_comm]
private theorem abelianAlg_self_eq_smul_one (c : AbelianAlg R) :
    c = ((toAbelianAlg R R).symm c) • toAbelianAlg R R 1 :=
  (toAbelianAlg R R).symm.injective <| by
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one]
private theorem act_self_apply (act : AbelianAlg R →ₗ[R] V →ₗ[R] V) (a : AbelianAlg R) (x : V) :
    act a x = ((toAbelianAlg R R).symm a) • act (toAbelianAlg R R 1) x := by
  conv_lhs => rw [abelianAlg_self_eq_smul_one a, map_smul, LinearMap.smul_apply]
private theorem symBilinOfVec_eq (f : AbelianAlg R →ₗ[R] AbelianAlg R →ₗ[R] V) :
    symBilinOfVec (f (toAbelianAlg R R 1) (toAbelianAlg R R 1)) = f := by
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  rw [symBilinOfVec_apply, mul_smul]; conv_rhs => rw [abelianAlg_self_eq_smul_one a, map_smul,
    LinearMap.smul_apply, abelianAlg_self_eq_smul_one b, map_smul]
end EndKV

/-- Bijection between actions `AbelianAlg R →ₗ[R] V →ₗ[R] V` and `Module.End R V`. -/
def actEndEquiv (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V] :
    (AbelianAlg R →ₗ[R] V →ₗ[R] V) ≃ Module.End R V where
  toFun act := act (toAbelianAlg R R 1); invFun := actOfEnd
  left_inv act := LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by
    rw [actOfEnd_apply, ← act_self_apply]
  right_inv g := LinearMap.ext fun _ ↦ by
    rw [actOfEnd_apply, LinearEquiv.symm_apply_apply, one_smul]
@[simp, grind =] theorem actEndEquiv_apply {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (act : AbelianAlg R →ₗ[R] V →ₗ[R] V) :
    actEndEquiv R V act = act (toAbelianAlg R R 1) := by rfl
@[simp, grind =] theorem actEndEquiv_symm_apply {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (g : Module.End R V) : (actEndEquiv R V).symm g = actOfEnd g := by rfl

section H2KVSection
variable {k V : Type*} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
private def h2MetabelianKVEquiv (act : AbelianAlg k →ₗ[k] V →ₗ[k] V) :
    H2Metabelian k k V act ≃ (V ⧸ LinearMap.range (act (toAbelianAlg k k 1))) where
  toFun := Quotient.lift
    (fun f ↦ Submodule.Quotient.mk (f.1 (toAbelianAlg k k 1) (toAbelianAlg k k 1)))
    (fun f₁ f₂ h ↦ (Submodule.Quotient.eq _).mpr <| by
      obtain ⟨r, hr⟩ := (symBilinMapsSetoid_r act f₁ f₂).mp h
      exact ⟨r (toAbelianAlg k k 1) + r (toAbelianAlg k k 1), by rw [map_add, hr]; abel⟩)
  invFun := Quotient.lift (fun v ↦ Quotient.mk _ ⟨symBilinOfVec v, symBilinOfVec_mem v⟩)
    (fun _ _ h ↦ Quotient.sound <| by
      rcases (Submodule.quotientRel_def _).mp h with ⟨w, hw⟩
      refine ⟨((toAbelianAlg k k).symm.toLinearMap).smulRight ((⅟(2 : k)) • w), fun a b ↦ ?_⟩
      have h2 (x y : k) : x * (y * ⅟(2 : k)) + y * (x * ⅟(2 : k)) = x * y := by
        rw [show x * (y * ⅟(2 : k)) + y * (x * ⅟(2 : k)) = (x * y) * (2 * ⅟(2 : k)) by ring,
          mul_invOf_self, mul_one]
      simp only [symBilinOfVec_apply, act_self_apply act a, act_self_apply act b,
        LinearMap.smulRight_apply, LinearEquiv.coe_coe, map_smul, add_assoc, smul_smul]
      rw [← add_smul, h2, hw, smul_sub, add_sub_cancel])
  left_inv := Quotient.ind fun f ↦ congrArg (Quotient.mk _) (Subtype.ext (symBilinOfVec_eq f.1))
  right_inv := Quotient.ind fun _ ↦ congrArg Submodule.Quotient.mk <| by
    simp only [symBilinOfVec_apply, LinearEquiv.symm_apply_apply, one_mul, one_smul]

/-- Explicit computation of `\mathbb{H}^2_{\mathrm{nab}}(k_0, V_0)` (`\exlabel{calcexpb}` (1)):
`\mathbb{H}^2_{\mathrm{nab}}(k_0, V_0) ≃ \amalg_{g ∈ End_k(V)} V / Im(g)`. -/
def nonAbelianH2KVEquiv : NonAbelianH2 k (AbelianAlg k) (0 : V →ₗ[k] V →ₗ[k] V) ≃
    Σ g : Module.End k V, V ⧸ LinearMap.range g :=
  nonAbelianH2MetabelianEquiv.trans (Equiv.sigmaCongr (actEndEquiv k V) h2MetabelianKVEquiv)
@[simp, grind =] theorem nonAbelianH2KVEquiv_apply
    (p : crossedPairs k (AbelianAlg k) (0 : V →ₗ[k] V →ₗ[k] V)) :
    nonAbelianH2KVEquiv (Quotient.mk (crossedPairsSetoid k (AbelianAlg k) _) p) =
      ⟨p.1.1 (toAbelianAlg k k 1),
        Submodule.Quotient.mk (p.1.2 (toAbelianAlg k k 1) (toAbelianAlg k k 1))⟩ := by rfl
@[simp, grind =] theorem nonAbelianH2KVEquiv_symm_apply (g : Module.End k V) (v : V) :
    (nonAbelianH2KVEquiv (k := k) (V := V)).symm ⟨g, Submodule.Quotient.mk v⟩ =
      Quotient.mk (crossedPairsSetoid k (AbelianAlg k) (0 : V →ₗ[k] V →ₗ[k] V))
        ⟨(actOfEnd g, symBilinOfVec v), (mem_crossedPairs_iff _ _ _ _).mpr
          ((isCrossedPair_abelian_zero_iff _ _).mpr
            ((mem_symBilinMaps_iff _ _ _ _).mp (symBilinOfVec_mem v)))⟩ := by
  apply (nonAbelianH2KVEquiv (k := k) (V := V)).injective
  rw [Equiv.apply_symm_apply, nonAbelianH2KVEquiv_apply]
  have hg : actOfEnd g (toAbelianAlg k k 1) = g := (actEndEquiv k V).apply_symm_apply g
  generalize actOfEnd g (toAbelianAlg k k 1) = g' at hg ⊢; subst hg; congr 2
  simp only [symBilinOfVec_apply, LinearEquiv.symm_apply_apply, one_mul, one_smul]
end H2KVSection

section CrossedBasis
variable {k V A ιV ιA ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommMonoid A] [Module k A] (act : AbelianAlg A →ₗ[k] V →ₗ[k] V)
  (f : AbelianAlg A →ₗ[k] AbelianAlg A →ₗ[k] V) (mulV : V →ₗ[k] V →ₗ[k] V)
  (bV : Module.Basis ιV k V) (bA : Module.Basis ιA k A) (e : (ιV ⊕ ιA) ≃ ι)
private noncomputable def crossedProductBasis : Module.Basis ι k (CrossedProduct act f mulV) :=
  ((bV.prod bA).map
    { toFun := fun p ↦ ⟨p.1, toAbelianAlg k A p.2⟩
      invFun := fun u ↦ (u.fst, (toAbelianAlg k A).symm u.snd)
      left_inv := fun _ ↦ Prod.ext rfl (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ CrossedProduct.ext rfl (LinearEquiv.apply_symm_apply _ _)
      map_add' := fun _ _ ↦ CrossedProduct.ext rfl (map_add _ _ _)
      map_smul' := fun _ _ ↦ CrossedProduct.ext rfl (map_smul _ _ _) }).reindex e
private theorem crossedProductBasis_inl (i : ιV) :
    crossedProductBasis act f mulV bV bA e (e (Sum.inl i)) = ⟨bV i, 0⟩ := by
  rw [crossedProductBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl]
  exact CrossedProduct.ext rfl (map_zero _)
private theorem crossedProductBasis_inr (j : ιA) :
    crossedProductBasis act f mulV bV bA e (e (Sum.inr j)) = ⟨0, toAbelianAlg k A (bA j)⟩ := by
  rw [crossedProductBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]; rfl
end CrossedBasis

/-- Codimension-`1` abelian ideal structure theorem (`\exlabel{calcexpb}` (1), lines 946–954):
any `4`-algebra `E` containing an abelian ideal `I` of codimension `1` is metabelian and
isomorphic to a crossed product `I #_{(g, f₀)} k₀` with basis `{e, eᵢ}`. -/
theorem codimOne_abelian_ideal_structure {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] (I : NonAssocAlgebra.Ideal k E) (hI : ∀ x y : I, x * y = 0)
    (hcodim : Module.finrank k (E ⧸ I) = 1) : IsMetabelianAlg E ∧
      ∃ (g : Module.End k I) (f₀ : I),
        let CP := CrossedProduct (actOfEnd (R := k) g) (symBilinOfVec (R := k) f₀)
          (0 : I →ₗ[k] I →ₗ[k] I)
        Nonempty (E ≃ₙₐ[k] CP) ∧ ∀ {ι : Type*} (b : Module.Basis ι k I),
          ∃ B : Module.Basis (Option ι) k CP,
            B none = ⟨0, toAbelianAlg k k 1⟩ ∧ (∀ i, B (some i) = ⟨b i, 0⟩) ∧
            (∀ i, B none * B (some i) = ⟨g (b i), 0⟩) ∧
            (∀ i, B (some i) * B none = ⟨g (b i), 0⟩) ∧
            B none * B none = ⟨f₀, 0⟩ ∧ (∀ i j, B (some i) * B (some j) = 0) := by
  have hQ : ∀ x y : E ⧸ I, x * y = 0 := eq_zero_of_finrank_eq_one hcodim
  have hmet : IsMetabelianAlg E := (isMetabelianAlg_iff _).mpr fun a b c d ↦ congrArg Subtype.val
    (hI ⟨a * b, (quotient_abelian_iff_squareIdeal_le I).mp hQ (mul_mem_squareIdeal a b)⟩
      ⟨c * d, (quotient_abelian_iff_squareIdeal_le I).mp hQ (mul_mem_squareIdeal c d)⟩)
  have : Module.Finite k (E ⧸ I) := Module.finite_of_finrank_pos (hcodim ▸ Nat.one_pos)
  obtain ⟨act₀, f₀, _, ⟨e⟩⟩ := crossedProductEquivOfAbelianIdeal I hI hQ
    (LinearEquiv.refl k I) ((Module.finBasisOfFinrankEq k (E ⧸ I) hcodim).equivFun.trans
      (LinearEquiv.funUnique (Fin 1) k k))
  let g := act₀ (toAbelianAlg k k 1); let v₀ := f₀ (toAbelianAlg k k 1) (toAbelianAlg k k 1)
  rw [← (actEndEquiv k I).left_inv act₀, ← symBilinOfVec_eq f₀] at e
  refine ⟨hmet, g, v₀, ⟨e⟩, fun {ι} b ↦ ?_⟩
  let eIdx : (ι ⊕ Unit) ≃ Option ι := ⟨Sum.elim some (fun _ ↦ none),
    fun | none => Sum.inr () | some i => Sum.inl i,
    by rintro (_ | ⟨⟨⟩⟩) <;> rfl, by rintro (_ | _) <;> rfl⟩
  let B := crossedProductBasis (actOfEnd (R := k) g) (symBilinOfVec (R := k) v₀) 0 b
    (Module.Basis.singleton Unit k) eIdx
  have hBnone : B none = ⟨0, toAbelianAlg k k 1⟩ :=
    (crossedProductBasis_inr _ _ _ _ _ eIdx ()).trans (by rw [Module.Basis.singleton_apply])
  have hBsome (i : ι) : B (some i) = ⟨b i, 0⟩ := crossedProductBasis_inl _ _ _ _ _ eIdx i
  have hmul (i : ι) : B none * B (some i) = ⟨g (b i), 0⟩ := by
    rw [hBnone, hBsome]; exact CrossedProduct.ext (by simp only [CrossedProduct.mul_fst,
      LinearMap.zero_apply, zero_add, map_zero, add_zero, actOfEnd_apply,
      LinearEquiv.symm_apply_apply, one_smul]) (AbelianAlg.mul_eq_zero _ _)
  have := isFourAlgebra_crossedProduct_abelian_zero (actOfEnd (R := k) g)
    (symBilinOfVec (R := k) v₀) (symBilinOfVec_mem v₀)
  refine ⟨B, hBnone, hBsome, hmul, fun i ↦ by rw [IsFourAlgebra.mul_comm, hmul],
    by rw [hBnone]; exact CrossedProduct.ext (by simp only [CrossedProduct.mul_fst, zero_add,
      map_zero, add_zero, symBilinOfVec_apply, LinearEquiv.symm_apply_apply, one_mul,
      one_smul]) (AbelianAlg.mul_eq_zero _ _),
    fun i j ↦ by rw [hBsome, hBsome]; apply CrossedProduct.ext <;> simp⟩

/-- Symmetric `R`-bilinear forms `Sym(A × A; R)` (line 960). -/
def symBilinForms (R A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A] :
    Set (A →ₗ[R] A →ₗ[R] R) := {f | ∀ a b : A, f a b = f b a}
@[simp, grind =] theorem mem_symBilinForms_iff (R A : Type*) [CommSemiring R] [AddCommMonoid A]
    [Module R A] (f : A →ₗ[R] A →ₗ[R] R) :
    f ∈ symBilinForms R A ↔ ∀ a b : A, f a b = f b a := Iff.rfl

section DualCohomology
variable {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
/-- Equivalence relation `≈_λ` on `symBilinForms R A` (lines 960–965). -/
def IsSymBilinFormCohomologous (lam : Module.Dual R A) (f f' : symBilinForms R A) : Prop :=
  ∃ r : Module.Dual R A, ∀ a b : A, f.1 a b = f'.1 a b + r a * lam b + r b * lam a
@[simp, grind =] theorem isSymBilinFormCohomologous_iff (lam : Module.Dual R A)
    (f f' : symBilinForms R A) : IsSymBilinFormCohomologous lam f f' ↔
      ∃ r : Module.Dual R A, ∀ a b : A, f.1 a b = f'.1 a b + r a * lam b + r b * lam a := Iff.rfl
/-- `IsSymBilinFormCohomologous lam` is an equivalence relation on `symBilinForms R A`. -/
theorem equivalence_isSymBilinFormCohomologous (lam : Module.Dual R A) :
    Equivalence (IsSymBilinFormCohomologous (R := R) (A := A) lam) where
  refl _ := ⟨0, fun _ _ ↦ by simp⟩
  symm := fun ⟨r, hr⟩ ↦ ⟨-r, fun a b ↦ by simp only [LinearMap.neg_apply, neg_mul]; rw [hr]; ring⟩
  trans := fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦
    ⟨r₁ + r₂, fun a b ↦ by simp only [LinearMap.add_apply, add_mul]; rw [h₁, h₂]; ring⟩
end DualCohomology

/-- Setoid of `λ`-cohomologous symmetric bilinear forms on `symBilinForms R A`. -/
def symBilinFormSetoid (R A : Type*) [CommRing R] [AddCommMonoid A] [Module R A]
    (lam : Module.Dual R A) : Setoid (symBilinForms R A) :=
  ⟨IsSymBilinFormCohomologous lam, equivalence_isSymBilinFormCohomologous lam⟩
@[simp] theorem symBilinFormSetoid_r {R A : Type*} [CommRing R] [AddCommMonoid A]
    [Module R A] (lam : Module.Dual R A) (f₁ f₂ : symBilinForms R A) :
    (symBilinFormSetoid R A lam).r f₁ f₂ ↔ IsSymBilinFormCohomologous lam f₁ f₂ := Iff.rfl

/-- Bilinear action `AbelianAlg A →ₗ[R] R →ₗ[R] R` induced by `lam : Module.Dual R A`. -/
def actOfDual {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (lam : Module.Dual R A) : AbelianAlg A →ₗ[R] R →ₗ[R] R :=
  ((lam.comp (toAbelianAlg R A).symm.toLinearMap)).smulRight (LinearMap.id : R →ₗ[R] R)
theorem actOfDual_def {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (lam : Module.Dual R A) (a : AbelianAlg A) :
    actOfDual lam a = lam ((toAbelianAlg R A).symm a) • LinearMap.id := by rfl
@[simp, grind =] theorem actOfDual_apply {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (lam : Module.Dual R A) (a : AbelianAlg A) (x : R) :
    actOfDual lam a x = lam ((toAbelianAlg R A).symm a) * x := by rfl

/-- Bijection between actions `AbelianAlg A →ₗ[R] R →ₗ[R] R` and `Module.Dual R A`. -/
def actDualEquiv (R A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A] :
    (AbelianAlg A →ₗ[R] R →ₗ[R] R) ≃ Module.Dual R A where
  toFun act :=
    { toFun := fun a ↦ act (toAbelianAlg R A a) 1
      map_add' := fun _ _ ↦ by rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ by rw [map_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  invFun := actOfDual
  left_inv act := LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by
    conv_rhs => rw [show x = x • (1 : R) by simp, map_smul]
    simp only [actOfDual_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_comm]
  right_inv lam := LinearMap.ext fun a ↦ by
    change actOfDual lam (toAbelianAlg R A a) 1 = lam a
    rw [actOfDual_apply, LinearEquiv.symm_apply_apply, mul_one]

section BilinTransport
variable {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
@[simp, grind =] theorem actDualEquiv_apply (act : AbelianAlg A →ₗ[R] R →ₗ[R] R) (a : A) :
    actDualEquiv R A act a = act (toAbelianAlg R A a) 1 := by rfl
@[simp, grind =] theorem actDualEquiv_symm_apply (lam : Module.Dual R A) :
    (actDualEquiv R A).symm lam = actOfDual lam := by rfl
variable [AddCommMonoid V] [Module R V]
/-- Transport `A →ₗ[R] A →ₗ[R] V` to `AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V`. -/
def symBilinToAbelian (f : A →ₗ[R] A →ₗ[R] V) : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V :=
  LinearMap.compl₂ (f.comp (toAbelianAlg R A).symm.toLinearMap)
    (toAbelianAlg R A).symm.toLinearMap
theorem symBilinToAbelian_def (f : A →ₗ[R] A →ₗ[R] V) : symBilinToAbelian f =
    LinearMap.compl₂ (f.comp (toAbelianAlg R A).symm.toLinearMap)
      (toAbelianAlg R A).symm.toLinearMap := by rfl
@[simp, grind =] theorem symBilinToAbelian_apply (f : A →ₗ[R] A →ₗ[R] V) (a b : AbelianAlg A) :
    symBilinToAbelian f a b = f ((toAbelianAlg R A).symm a) ((toAbelianAlg R A).symm b) := by rfl
/-- Transport `AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V` to `A →ₗ[R] A →ₗ[R] V`. -/
def symBilinFromAbelian (f : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V) : A →ₗ[R] A →ₗ[R] V :=
  LinearMap.compl₂ (f.comp (toAbelianAlg R A).toLinearMap) (toAbelianAlg R A).toLinearMap
theorem symBilinFromAbelian_def (f : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V) :
    symBilinFromAbelian f = LinearMap.compl₂ (f.comp (toAbelianAlg R A).toLinearMap)
      (toAbelianAlg R A).toLinearMap := by rfl
@[simp, grind =] theorem symBilinFromAbelian_apply (f : AbelianAlg A →ₗ[R] AbelianAlg A →ₗ[R] V)
    (a b : A) : symBilinFromAbelian f a b = f (toAbelianAlg R A a) (toAbelianAlg R A b) := by rfl
end BilinTransport

section H2AKSection
variable {k A : Type*} [CommRing k] [AddCommMonoid A] [Module k A]
private theorem act_dual_eq (act : AbelianAlg A →ₗ[k] k →ₗ[k] k) (c : AbelianAlg A) (x : k) :
    act c x = x * actDualEquiv k A act ((toAbelianAlg k A).symm c) := by
  conv_lhs => rw [show x = x • (1 : k) by simp, map_smul, smul_eq_mul]
  rw [actDualEquiv_apply, LinearEquiv.apply_symm_apply]
private def h2MetabelianAKEquiv (act : AbelianAlg A →ₗ[k] k →ₗ[k] k) :
    H2Metabelian k A k act ≃ Quotient (symBilinFormSetoid k A (actDualEquiv k A act)) where
  toFun := Quotient.lift (fun f ↦ Quotient.mk _ ⟨symBilinFromAbelian f.1,
    fun a b ↦ f.2 (toAbelianAlg k A a) (toAbelianAlg k A b)⟩) fun f₁ f₂ h ↦ Quotient.sound <| by
      obtain ⟨r, hr⟩ := (symBilinMapsSetoid_r act f₁ f₂).mp h
      refine ⟨r.comp (toAbelianAlg k A).toLinearMap, fun a b ↦ ?_⟩
      simp only [symBilinFromAbelian_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hr,
        act_dual_eq act (toAbelianAlg k A _), LinearEquiv.symm_apply_apply]; ring
  invFun := Quotient.lift (fun f ↦ Quotient.mk _ ⟨symBilinToAbelian f.1,
    fun a b ↦ f.2 ((toAbelianAlg k A).symm a) ((toAbelianAlg k A).symm b)⟩)
    (fun f₁ f₂ h ↦ Quotient.sound <| by
      obtain ⟨r, hr⟩ := (symBilinFormSetoid_r (actDualEquiv k A act) f₁ f₂).mp h
      refine ⟨r.comp (toAbelianAlg k A).symm.toLinearMap, fun a b ↦ ?_⟩
      simp only [symBilinToAbelian_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hr,
        act_dual_eq act _]; ring)
  left_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) <| Subtype.ext <| by
    ext _ _; simp only [symBilinToAbelian_apply, symBilinFromAbelian_apply,
      LinearEquiv.apply_symm_apply]
  right_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) <| Subtype.ext <| by
    ext _ _; simp only [symBilinFromAbelian_apply, symBilinToAbelian_apply,
      LinearEquiv.symm_apply_apply]

/-- Explicit computation of `\mathbb{H}^2_{\mathrm{nab}}(A_0, k_0)` (`\exlabel{calcexpb}` (2)):
`\mathbb{H}^2_{\mathrm{nab}}(A_0, k_0) ≃ \amalg_{\lambda ∈ A^*}`
`\mathrm{Sym}(A \times A; k) / \approx_\lambda`. -/
def nonAbelianH2AKEquiv : NonAbelianH2 k (AbelianAlg A) (0 : k →ₗ[k] k →ₗ[k] k) ≃
    Σ lam : Module.Dual k A, Quotient (symBilinFormSetoid k A lam) :=
  nonAbelianH2MetabelianEquiv.trans (Equiv.sigmaCongr (actDualEquiv k A) h2MetabelianAKEquiv)
@[simp, grind =] theorem nonAbelianH2AKEquiv_apply
    (p : crossedPairs k (AbelianAlg A) (0 : k →ₗ[k] k →ₗ[k] k)) :
    nonAbelianH2AKEquiv (Quotient.mk (crossedPairsSetoid k (AbelianAlg A) _) p) =
      ⟨actDualEquiv k A p.1.1, Quotient.mk (symBilinFormSetoid k A (actDualEquiv k A p.1.1))
        ⟨symBilinFromAbelian p.1.2, (mem_symBilinForms_iff k A _).mpr fun a b ↦ by
          simpa only [symBilinFromAbelian_apply] using ((isCrossedPair_abelian_zero_iff
            p.1.1 p.1.2).mp ((mem_crossedPairs_iff _ _ _ _).mp p.2))
            (toAbelianAlg k A a) (toAbelianAlg k A b)⟩⟩ := by rfl
@[simp, grind =] theorem nonAbelianH2AKEquiv_symm_apply (lam : Module.Dual k A)
    (f : symBilinForms k A) : (nonAbelianH2AKEquiv (k := k) (A := A)).symm
      ⟨lam, Quotient.mk (symBilinFormSetoid k A lam) f⟩ =
      Quotient.mk (crossedPairsSetoid k (AbelianAlg A) (0 : k →ₗ[k] k →ₗ[k] k))
        ⟨(actOfDual lam, symBilinToAbelian f.1), (mem_crossedPairs_iff _ _ _ _).mpr
          ((isCrossedPair_abelian_zero_iff _ _).mpr fun _ _ ↦ by
            simp only [symBilinToAbelian_apply]
            exact (mem_symBilinForms_iff k A f.1).mp f.2 _ _)⟩ := by
  apply (nonAbelianH2AKEquiv (k := k) (A := A)).injective
  rw [Equiv.apply_symm_apply, nonAbelianH2AKEquiv_apply]
  have hl : actDualEquiv k A (actOfDual lam) = lam := (actDualEquiv k A).apply_symm_apply lam
  generalize actDualEquiv k A (actOfDual lam) = l' at hl ⊢; subst hl; congr 2; ext _ _
  simp only [symBilinFromAbelian_apply, symBilinToAbelian_apply, LinearEquiv.symm_apply_apply]
end H2AKSection

/-- `1`-dimensional derived algebra structure theorem (`\exlabel{calcexpb}` (2), lines 966–972):
any `4`-algebra `E` with `Module.finrank k (NonAssocAlgebra.squareSubmodule k E) = 1` is
metabelian and isomorphic to a crossed product `k₀ #_{(λ, f₀)} A₀` (`A = E / E'`). -/
theorem dimOne_derived_algebra_structure {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] (hdim : Module.finrank k (NonAssocAlgebra.squareSubmodule k E) = 1) :
    IsMetabelianAlg E ∧ ∃ (lam : Module.Dual k (E ⧸ squareIdeal k E))
        (f₀ : (E ⧸ squareIdeal k E) →ₗ[k] (E ⧸ squareIdeal k E) →ₗ[k] k),
        (∀ a b, f₀ a b = f₀ b a) ∧
        let CP := CrossedProduct (R := k) (A := AbelianAlg (E ⧸ squareIdeal k E)) (V := k)
          (actOfDual lam) (symBilinToAbelian f₀) (0 : k →ₗ[k] k →ₗ[k] k)
        Nonempty (E ≃ₙₐ[k] CP) ∧ ∀ {ι : Type*} (bA : Module.Basis ι k (E ⧸ squareIdeal k E)),
          ∃ B : Module.Basis (Option ι) k CP,
            B none = ⟨1, 0⟩ ∧ (∀ j, B (some j) = ⟨0, toAbelianAlg k _ (bA j)⟩) ∧
            B none * B none = 0 ∧ (∀ j, B none * B (some j) = lam (bA j) • B none) ∧
            (∀ j, B (some j) * B none = lam (bA j) • B none) ∧
            (∀ j l, B (some j) * B (some l) = f₀ (bA j) (bA l) • B none) := by
  let I := squareIdeal k E
  have hdimI : Module.finrank k I = 1 := (idealEquivSubmodule I).finrank_eq.trans
    ((LinearEquiv.ofEq _ _ (toSubmodule_squareIdeal k E)).finrank_eq.trans hdim)
  have hI : ∀ x y : I, x * y = 0 := eq_zero_of_finrank_eq_one hdimI
  have hmet : IsMetabelianAlg E := (isMetabelianAlg_iff_derived_abelian (R := k)).mpr
    fun x hx y hy ↦ congrArg Subtype.val
      (hI ⟨x, (mem_squareIdeal_iff).mpr hx⟩ ⟨y, (mem_squareIdeal_iff).mpr hy⟩)
  have : Module.Finite k I := Module.finite_of_finrank_pos (hdimI ▸ Nat.one_pos)
  obtain ⟨act₀, f₀, hsymm₀, ⟨e⟩⟩ := crossedProductEquivOfAbelianIdeal I hI
    quotient_squareIdeal_mul_eq_zero ((Module.finBasisOfFinrankEq k I hdimI).equivFun.trans
      (LinearEquiv.funUnique (Fin 1) k k)) (LinearEquiv.refl k (E ⧸ I))
  let lam := actDualEquiv k (E ⧸ I) act₀; let f₁ := symBilinFromAbelian f₀
  have hf : symBilinToAbelian f₁ = f₀ := by ext _ _; simp only
    [symBilinToAbelian_apply, f₁, symBilinFromAbelian_apply, LinearEquiv.apply_symm_apply]
  have hf₁symm (a b : E ⧸ I) : f₁ a b = f₁ b a := hsymm₀ (toAbelianAlg k _ a) (toAbelianAlg k _ b)
  rw [← (actDualEquiv k (E ⧸ I)).left_inv act₀, ← hf] at e
  refine ⟨hmet, lam, f₁, hf₁symm, ⟨e⟩, fun {ι} bA ↦ ?_⟩
  let eIdx : (Unit ⊕ ι) ≃ Option ι := ⟨Sum.elim (fun _ ↦ none) some,
    fun | none => Sum.inl () | some j => Sum.inr j,
    by rintro (⟨⟨⟩⟩ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩
  let B := crossedProductBasis (actOfDual lam) (symBilinToAbelian f₁) 0
    (Module.Basis.singleton Unit k) bA eIdx
  have hBnone : B none = ⟨1, 0⟩ :=
    (crossedProductBasis_inl _ _ _ _ _ eIdx ()).trans (by rw [Module.Basis.singleton_apply])
  have hBsome (j : ι) : B (some j) = ⟨0, toAbelianAlg k _ (bA j)⟩ :=
    crossedProductBasis_inr _ _ _ _ _ eIdx j
  have hmul (j : ι) : B none * B (some j) = lam (bA j) • B none := by
    rw [hBnone, hBsome]; exact CrossedProduct.ext (by simp only [CrossedProduct.mul_fst,
      LinearMap.zero_apply, zero_add, map_zero, add_zero, actOfDual_apply, mul_one,
      CrossedProduct.smul_fst, smul_eq_mul, I, LinearEquiv.symm_apply_apply])
      (by rw [CrossedProduct.mul_snd, CrossedProduct.smul_snd, AbelianAlg.mul_eq_zero, smul_zero])
  have := isFourAlgebra_crossedProduct_abelian_zero (actOfDual lam) (symBilinToAbelian f₁)
    fun a b ↦ by simp only [symBilinToAbelian_apply]; exact hf₁symm _ _
  refine ⟨B, hBnone, hBsome, by rw [hBnone]; apply CrossedProduct.ext <;> simp, hmul,
    fun j ↦ by rw [IsFourAlgebra.mul_comm, hmul], fun j l ↦ by
      rw [hBnone, hBsome, hBsome]; exact CrossedProduct.ext (by simp only [CrossedProduct.mul_fst,
        zero_add, map_zero, add_zero, symBilinToAbelian_apply, CrossedProduct.smul_fst,
        smul_eq_mul, mul_one, I, LinearEquiv.symm_apply_apply]) (by rw [CrossedProduct.mul_snd,
          CrossedProduct.smul_snd, AbelianAlg.mul_eq_zero, smul_zero])⟩

/-! ### 5. Positive nontriviality witnesses over `ℚ` -/

/-- Zero symmetric bilinear map in `symBilinMaps ℚ ℚ ℚ`. -/
def witnessSymBilinZeroRat : symBilinMaps ℚ ℚ ℚ := ⟨0, fun _ _ ↦ rfl⟩
/-- Nonzero symmetric bilinear map `(a, b) ↦ a * b` in `symBilinMaps ℚ ℚ ℚ`. -/
def witnessSymBilinNonzeroRat : symBilinMaps ℚ ℚ ℚ := ⟨symBilinOfVec 1, symBilinOfVec_mem 1⟩
/-- `witnessSymBilinNonzeroRat` and `witnessSymBilinZeroRat` are not `0`-cohomologous. -/
theorem witnessSymBilin_not_cohomologous_rat :
    ¬ IsMetabelianCohomologous (0 : AbelianAlg ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)
      witnessSymBilinNonzeroRat witnessSymBilinZeroRat := fun ⟨_, hr⟩ ↦ by
  have h1 := hr (toAbelianAlg ℚ ℚ 1) (toAbelianAlg ℚ ℚ 1)
  simp only [witnessSymBilinNonzeroRat, witnessSymBilinZeroRat, symBilinOfVec_apply,
    LinearEquiv.symm_apply_apply, mul_one, smul_eq_mul, LinearMap.zero_apply, add_zero] at h1
  norm_num at h1
/-- `H2Metabelian ℚ ℚ ℚ 0` has at least two distinct cohomology classes. -/
theorem nontrivial_h2Metabelian_rat :
    Nontrivial (H2Metabelian ℚ ℚ ℚ (0 : AbelianAlg ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)) :=
  ⟨⟨_, _, (ne_eq _ _).symm ▸
    (h2Metabelian_mk_eq_iff _ _ _).not.mpr witnessSymBilin_not_cohomologous_rat⟩⟩
/-- `NonAbelianH2 ℚ (AbelianAlg ℚ) 0` has at least two distinct metabelian extension classes. -/
theorem nontrivial_nonAbelianH2_metabelian_rat :
    Nontrivial (NonAbelianH2 ℚ (AbelianAlg ℚ) (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)) := by
  let e := nonAbelianH2MetabelianEquiv (R := ℚ) (A := ℚ) (V := ℚ)
  refine ⟨⟨e.symm ⟨0, Quotient.mk _ witnessSymBilinNonzeroRat⟩,
    e.symm ⟨0, Quotient.mk _ witnessSymBilinZeroRat⟩, fun h ↦ ?_⟩⟩
  have hq := congrArg e h; simp only [Equiv.apply_symm_apply] at hq
  exact witnessSymBilin_not_cohomologous_rat
    ((h2Metabelian_mk_eq_iff _ _ _).mp (eq_of_heq (Sigma.ext_iff.mp hq).2))
end Papers.arxiv_2204_09474

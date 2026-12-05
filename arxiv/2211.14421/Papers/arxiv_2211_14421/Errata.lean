module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Sánchez-Guevara, R. A. Zúñiga-Rojas,
   "Introducci\'on a la teor\'ia de categor\'ias, l\'ogica y topos elementales para una mente
   curiosa", arXiv:2211.14421, https://arxiv.org/abs/2211.14421. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.CategoryTheory.Types.Basic
public import Papers.arxiv_2211_14421.ElementaryTopoi

import Papers.arxiv_2211_14421.Categories

/-!
# Counterexample Witnesses and Repaired Statements (arXiv:2211.14421)

Formalization under standard Lean axioms of compiling counterexamples on genuine carriers,
together with the repaired mathematical statements, for the three compiled-source discrepancies in
J. E. Sánchez-Guevara and R. A. Zúñiga-Rojas, *"Introducci\'on a la teor\'ia de categor\'ias,
l\'ogica y topos elementales para una mente curiosa"* (`arXiv:2211.14421`,
`Sanchez-Zunniga-Articulo-Teoria-de-Cat-y-Topos-para-Filo-Arxiv.tex`).

## Main declarations

- **Ring multiplication vs. group axiom (`Section 2`, `line 475`)**:
  `zero_eq_one_of_ring_with_mul_inv`, `subsingleton_of_ring_with_mul_inv`,
  `not_mul_group_of_nontrivial_ring`, `int_ring_not_mul_group`, `ring_mul_monoid`, and
  `ring_addCommGroup_and_mul_monoid`.
- **Isomorphisms vs. monomorphisms in `Set` (`Subsection 2.1`, `line 614`)**:
  `natSucc_mono_not_isIso`, `set_mono_iff_injective`, and `set_isIso_iff_bijective`.
- **Prouté's elementary topos condition (`Subsection 3.1`, `line 964`)**:
  `erratum_initialProd_not_topos`, `isElementaryTopos_iff_forall_powerSubobject_isRepresentable`,
  and (via `Papers.arxiv_2211_14421.ElementaryTopoi`)
  `isElementaryTopos_iff_hasPowerObjects`.

## Source correspondence

- `line 475` (`\textbf{La categoría de los anillos $Rng$:}`): the text states that a ring is a
  group separately under addition (`+`) and under multiplication (`*`). In fact, any ring in which
  every element has a multiplicative inverse satisfies `0 = 1`
  (`subsingleton_of_ring_with_mul_inv`), contradicted by `ℤ` (`int_ring_not_mul_group`). Under the
  repaired ring axioms (`ring_addCommGroup_and_mul_monoid`), addition forms an `AddCommGroup` and
  multiplication forms a `Monoid` (`ring_mul_monoid`).
- `line 614` (`Subsection 2.1`, `Morfismos especiales`): immediately after defining monomorphisms in
  $\mathrm{Set}$, the text prints *"En $Set$, los isomorfismos son exactamente las funciones
  inyectivas"*. The successor map `Nat.succ : ℕ → ℕ` is a monomorphism in `Type 0` yet not an
  isomorphism (`natSucc_mono_not_isIso`). The repaired statements are `set_mono_iff_injective` and
  `set_isIso_iff_bijective`.
- `lines 963–965` (`Subsection 3.1`, `Funtores de subobjetos`): the summary of Prouté's definition
  writes *"el conjunto de subobjetos del producto cartesiano de él con el objeto inicial"* instead
  of quantifying over an arbitrary parameter object `B` (`X ↦ Subobject (B ⨯ X)`). On `Fin 2`,
  `X ↦ Subobject (X ⨯ ⊥_ (Fin 2))` is representable alongside finite limits and an initial object,
  yet `Fin 2` is not an elementary topos (`erratum_initialProd_not_topos`). Quantifying
  representability of `powerSubobjectPresheaf C B` over all `B : C` recovers Prouté's equivalence
  (`isElementaryTopos_iff_hasPowerObjects`,
  `isElementaryTopos_iff_forall_powerSubobject_isRepresentable`).

-/

@[expose] public section

namespace Papers.arxiv_2211_14421

open CategoryTheory CategoryTheory.Limits

universe v u

/-! ### 1. Ring multiplication vs. group axiom (`line 475`) -/

section RingMultiplicationErratum

/-- If every element of a ring `R` has a right multiplicative inverse, then `(0 : R) = 1`. -/
theorem zero_eq_one_of_ring_with_mul_inv {R : Type u} [Ring R]
    (hinv : ∀ x : R, ∃ y : R, x * y = 1) : (0 : R) = 1 := by
  obtain ⟨y, hy⟩ := hinv 0
  rwa [zero_mul] at hy

/-- If every element of a ring `R` has a right multiplicative inverse, then `R` collapses to a
subsingleton (`0 = 1`). -/
theorem subsingleton_of_ring_with_mul_inv {R : Type u} [Ring R]
    (hinv : ∀ x : R, ∃ y : R, x * y = 1) : Subsingleton R := by
  have h01 : (0 : R) = 1 := zero_eq_one_of_ring_with_mul_inv hinv
  refine ⟨fun a b ↦ ?_⟩
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * 0 := by rw [← h01]
    _ = 0 := mul_zero a
    _ = b * 0 := (mul_zero b).symm
    _ = b * 1 := by rw [← h01]
    _ = b := mul_one b

/-- No nontrivial ring `R` admits a `Group R` structure sharing the ring's multiplication and
multiplicative identity `1`. -/
theorem not_mul_group_of_nontrivial_ring (R : Type u) [Ring R] [Nontrivial R] :
    ¬ ∃ G : Group R,
      G.toMul = (inferInstance : Mul R) ∧ G.toOne = (inferInstance : One R) := by
  rintro ⟨G, hmul, hone⟩
  have hsub : Subsingleton R := subsingleton_of_ring_with_mul_inv fun x ↦ by
    refine ⟨@Inv.inv R G.toInv x, ?_⟩
    have hmul' : @Mul.mul R G.toMul x (@Inv.inv R G.toInv x) = @One.one R G.toOne :=
      @mul_inv_cancel R G x
    rwa [hmul, hone] at hmul'
  exact false_of_nontrivial_of_subsingleton R

/-- Counterexample on the genuine ring `ℤ`: `ℤ` is a nontrivial `Ring` (`(0 : ℤ) ≠ 1`) in which
`0` has no multiplicative inverse (`∀ x : ℤ, 0 * x ≠ 1`). -/
theorem int_ring_not_mul_group :
    Nonempty (Ring ℤ) ∧ Nontrivial ℤ ∧ (0 : ℤ) ≠ 1 ∧ ∀ x : ℤ, 0 * x ≠ 1 := by
  refine ⟨⟨inferInstance⟩, inferInstance, zero_ne_one, fun x hx ↦ ?_⟩
  rw [zero_mul] at hx
  exact zero_ne_one hx

/-- Repaired multiplicative ring axiom: in any ring `R`, multiplication and `1` form a `Monoid R`
(associative and unital, without requiring multiplicative inverses for `0`). -/
theorem ring_mul_monoid (R : Type u) [Ring R] :
    ∃ M : Monoid R, M.toMul = (inferInstance : Mul R) ∧ M.toOne = (inferInstance : One R) :=
  ⟨inferInstance, rfl, rfl⟩

/-- Repaired additive and multiplicative ring axioms: in any ring `R`, `(R, +, 0)` forms an
abelian group `AddCommGroup R` and `(R, *, 1)` forms a monoid `Monoid R`. -/
theorem ring_addCommGroup_and_mul_monoid (R : Type u) [Ring R] :
    (∃ G : AddCommGroup R,
        G.toAdd = (inferInstance : Add R) ∧ G.toZero = (inferInstance : Zero R)) ∧
      (∃ M : Monoid R,
        M.toMul = (inferInstance : Mul R) ∧ M.toOne = (inferInstance : One R)) :=
  ⟨⟨inferInstance, rfl, rfl⟩, ⟨inferInstance, rfl, rfl⟩⟩

end RingMultiplicationErratum

/-! ### 2. Isomorphisms vs. monomorphisms in `Set` (`line 614`) -/

section SetMonoIsoErratum

/-- Counterexample in `Type 0` ($\mathrm{Set}$): `TypeCat.ofHom Nat.succ : (ℕ : Type 0) ⟶ ℕ` is a
monomorphism (since `Nat.succ` is injective), yet it is not an isomorphism (since `0` has no
preimage). -/
theorem natSucc_mono_not_isIso :
    Mono (TypeCat.ofHom Nat.succ) ∧ ¬ IsIso (TypeCat.ofHom Nat.succ) := by
  refine ⟨(types_mono_iff_injective _).mpr Nat.succ_injective, fun hiso ↦ ?_⟩
  have hbij : Function.Bijective (TypeCat.ofHom Nat.succ) :=
    (types_isIso_iff_bijective _).mp hiso
  obtain ⟨n, hn⟩ := hbij.2 0
  exact Nat.succ_ne_zero n hn

/-- Repaired characterization of monomorphisms in `Set` (`Type u`): `f : X ⟶ Y` is a
monomorphism if and only if its underlying function is injective. -/
theorem set_mono_iff_injective {X Y : Type u} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f :=
  types_mono_iff_injective f

/-- Repaired characterization of isomorphisms in `Set` (`Type u`): `f : X ⟶ Y` is an isomorphism
if and only if its underlying function is bijective. -/
theorem set_isIso_iff_bijective {X Y : Type u} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f :=
  types_isIso_iff_bijective f

end SetMonoIsoErratum

/-! ### 3. Prouté's elementary topos condition (`line 964`) -/

section ProuteToposErratum

/-- Counterexample refuting the initial-object formulation of Prouté's elementary topos axiom:
the two-element thin category `Fin 2` has finite limits, an initial object `⊥_ (Fin 2)`, and
makes `X ↦ Subobject (X ⨯ ⊥_ (Fin 2))` (`initialProdSubobjectPresheaf (Fin 2)`) representable,
yet `Fin 2` has no subobject classifier and is not an elementary topos. -/
theorem erratum_initialProd_not_topos :
    HasFiniteLimits (Fin 2) ∧ HasInitial (Fin 2) ∧
      (initialProdSubobjectPresheaf (Fin 2)).IsRepresentable ∧
      ¬ HasSubobjectClassifier (Fin 2) ∧ ¬ IsElementaryTopos (Fin 2) :=
  ⟨fin2_not_isElementaryTopos_of_initialProd_representable.1, inferInstance,
    fin2_not_isElementaryTopos_of_initialProd_representable.2⟩

/-- Repaired Prouté equivalence in terms of power-object presheaves: `C` is an elementary topos
if and only if `C` has finite limits and `powerSubobjectPresheaf C B` (`X ↦ Subobject (B ⨯ X)`)
is representable for every parameter object `B : C` (equivalent to
`isElementaryTopos_iff_hasPowerObjects`). -/
theorem isElementaryTopos_iff_forall_powerSubobject_isRepresentable
    (C : Type u) [Category.{v} C] :
    IsElementaryTopos C ↔
      ∃ (_ : HasFiniteLimits C), ∀ B : C, (powerSubobjectPresheaf C B).IsRepresentable := by
  rw [isElementaryTopos_iff_hasPowerObjects]
  constructor
  · rintro ⟨hlim, hpow⟩
    exact ⟨hlim, fun B ↦
      (nonempty_powerObject_iff_isRepresentable B).mp ((hasPowerObjects_iff C).mp hpow B)⟩
  · rintro ⟨hlim, hrep⟩
    exact ⟨hlim, (hasPowerObjects_iff C).mpr fun B ↦
      (nonempty_powerObject_iff_isRepresentable B).mpr (hrep B)⟩

end ProuteToposErratum

end Papers.arxiv_2211_14421

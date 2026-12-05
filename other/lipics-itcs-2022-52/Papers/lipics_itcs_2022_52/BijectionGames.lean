module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_52.PermutationSupport
public import Papers.lipics_itcs_2022_52.SymmetricCircuits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

/-!
# Indexed Functions, Restricted Bijection Games, and Support Theorems (Section 4)

This module formalizes Section 4 of the paper:

* **Definition 7** (`IndexedSet`, `IndexedFun`, `IndexedSet.IsIso`, `IndexedFun.IsIso`).
* **Definition 8** (`IndexedSet.lift`) and **Definition 9** (`restSubgroup`,
  `InducesLiteralPartialIso`, `CanonicalPartialIso`).
* **Definition 10** (`DuplicatorStrategy`, `cosetBijections`).
* **Definition 12** (`IsObjSupport`, `minSupp`, `maxSupp`, `maxOrbit`).
* **Theorem 14** (`eval_eq_of_duplicatorWins` for arbitrary indexed sets under the canonical
  action-induced partial isomorphism condition; `counterexample_literal_def9_directed_graph`
  witnessing that literal Definition 9 permits edge-reversal on directed graphs).
* **Theorem 16** (`maxSupp_isLittleO_of_maxOrbit_alt`), **Corollary 17**
  (`maxSupp_isLittleO_of_maxOrbit_altProd`), and **Theorem 18**
  (`no_subexp_altProd_circuits_of_bijectionGame`).
-/

namespace Papers.lipics_itcs_2022_52

open Equiv Equiv.Perm Finset Filter MulAction

public section

/-! ### Definitions 7, 8, 9: Indexed Sets, Lifts, Restrictions, and Partial Isomorphisms -/

/-- **Definition 7 (Indexed set)**: a triple `(X, A, G)` consisting of a permutation group
`G ≤ Sym_A` together with a left action of `G` on `X`. -/
structure IndexedSet (X A : Type*) where
  /-- The symmetry group `G ≤ Sym_A`. -/
  G : Subgroup (Perm A)
  /-- The left action of `G` on `X`. -/
  act : MulAction G X

/-- Explicit action `π • x` of `π : I.G` on `x : X` in an indexed set `I`. -/
@[expose] def IndexedSet.smul {X A : Type*} (I : IndexedSet X A) (π : I.G) (x : X) : X :=
  let _ := I.act
  π • x

/-- **Definition 7 (Indexed function)**: an indexed set `(X, A, G)` equipped with a function
`val : X → K`. -/
structure IndexedFun (X A K : Type*) extends IndexedSet X A where
  /-- The underlying function `X → K`. -/
  val : X → K

/-- **Definition 7 (Isomorphism of indexed sets)**: bijections `f : X ≃ Y` and `g : A ≃ B`
conjugating `G` onto `H` and intertwining the actions. -/
@[expose] def IndexedSet.IsIso {X Y A B : Type*} (I₁ : IndexedSet X A) (I₂ : IndexedSet Y B)
    (f : X ≃ Y) (g : A ≃ B) : Prop :=
  (∀ π : Perm A, π ∈ I₁.G ↔ g.permCongr π ∈ I₂.G) ∧
  ∀ (π : I₁.G) (π' : I₂.G), π'.1 = g.permCongr π.1 →
    ∀ x : X, f (I₁.smul π x) = I₂.smul π' (f x)

/-- **Definition 7 (Isomorphism of indexed functions)**. -/
@[expose] def IndexedFun.IsIso {X Y A B K : Type*} (F₁ : IndexedFun X A K) (F₂ : IndexedFun Y B K)
    (f : X ≃ Y) (g : A ≃ B) : Prop :=
  F₁.toIndexedSet.IsIso F₂.toIndexedSet f g ∧ ∀ x : X, F₂.val (f x) = F₁.val x

/-- **Definition 8 (Lift of a subset `S ⊆ A`)**: the set of `x ∈ X` fixed by every `π ∈ G`
fixing `S` pointwise. -/
@[expose] def IndexedSet.lift {X A : Type*} (I : IndexedSet X A) (S : Set A) : Set X :=
  {x : X | ∀ π : I.G, (∀ a ∈ S, π.1 a = a) → I.smul π x = x}

/-- **Section 4.2 (`S`-restriction `Rest_G(S)`)**: the subgroup of `Perm S` whose extension by
the identity on `Sᶜ` belongs to `G`. -/
@[expose] noncomputable def restSubgroup {A : Type*} (G : Subgroup (Perm A)) (S : Set A) :
    Subgroup (Perm S) :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  { carrier := {π : Perm S | Perm.ofSubtype π ∈ G}
    mul_mem' := fun {π₁ π₂} h₁ h₂ => by
      change Perm.ofSubtype (π₁ * π₂) ∈ G; rw [map_mul]; exact G.mul_mem h₁ h₂
    one_mem' := by
      change Perm.ofSubtype (1 : Perm S) ∈ G; rw [map_one]; exact G.one_mem
    inv_mem' := fun {π} h => by
      change Perm.ofSubtype π⁻¹ ∈ G; rw [map_inv]; exact G.inv_mem h }

/-- The induced indexed set `(X_S, S, Rest_G(S))` on the lift `X_S` of `S ⊆ A`. -/
@[expose] noncomputable def IndexedSet.restrict {X A : Type*} (I : IndexedSet X A) (S : Set A) :
    IndexedSet (I.lift S) S :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  { G := restSubgroup I.G S
    act :=
      { smul := fun π x =>
          let _ := I.act
          let g : I.G := ⟨Perm.ofSubtype π.1, π.2⟩
          ⟨g • x.1, by
            intro τ hτ
            have hfix : ∀ a ∈ S, (g⁻¹ * τ * g).1 a = a := by
              intro a ha
              change (Perm.ofSubtype π.1)⁻¹ (τ.1 (Perm.ofSubtype π.1 a)) = a
              have hpa : Perm.ofSubtype π.1 a = (π.1 ⟨a, ha⟩).1 :=
                Perm.ofSubtype_apply_coe π.1 ⟨a, ha⟩
              rw [hpa, hτ _ (π.1 ⟨a, ha⟩).2, ← hpa]
              simp
            have hact : (g⁻¹ * τ * g) • x.1 = x.1 := x.2 (g⁻¹ * τ * g) hfix
            rw [mul_smul, mul_smul] at hact
            have := congrArg (fun z => g • z) hact
            simpa [IndexedSet.smul, mul_smul] using this⟩
        one_smul := fun x => by
          let _ := I.act
          apply Subtype.ext
          change (⟨Perm.ofSubtype (1 : Perm S), _⟩ : I.G) • x.1 = x.1
          have h1 : (⟨Perm.ofSubtype (1 : Perm S), (restSubgroup I.G S).one_mem⟩ : I.G) = 1 :=
            Subtype.ext (map_one _)
          rw [h1, one_smul]
        mul_smul := fun π₁ π₂ x => by
          let _ := I.act
          apply Subtype.ext
          change (⟨Perm.ofSubtype (π₁.1 * π₂.1), _⟩ : I.G) • x.1 =
            (⟨Perm.ofSubtype π₁.1, π₁.2⟩ : I.G) • ((⟨Perm.ofSubtype π₂.1, π₂.2⟩ : I.G) • x.1)
          rw [← mul_smul]; congr 1; exact Subtype.ext (map_mul _ _ _) } }

/-- The restricted indexed function `(M|_{X_S}, S, Rest_G(S))`. -/
noncomputable def IndexedFun.restrict {X A K : Type*} (F : IndexedFun X A K) (S : Set A) :
    IndexedFun (F.toIndexedSet.lift S) S K where
  toIndexedSet := F.toIndexedSet.restrict S
  val x := F.val x.1

/-- **Definition 9 (Literal partial isomorphism)**: `g : C ≃ D` induces a partial isomorphism
from `F₁` to `F₂` if there exists `f : X_C ≃ Y_D` such that `(f, g)` is an isomorphism from
`F₁.restrict C` to `F₂.restrict D`. -/
@[expose] def InducesLiteralPartialIso {X Y A B K : Type*}
    (F₁ : IndexedFun X A K) (F₂ : IndexedFun Y B K) {C : Set A} {D : Set B} (g : C ≃ D) : Prop :=
  ∃ f : F₁.toIndexedSet.lift C ≃ F₂.toIndexedSet.lift D,
    (F₁.restrict C).IsIso (F₂.restrict D) f g

/-! ### Definition 10: Restricted Bijection Games -/

/-- The coset of bijections `T(G, α) := { α ∘ π | π ∈ G }`. -/
@[expose] def cosetBijections {A B : Type*} (G : Subgroup (Perm A)) (α : A ≃ B) : Set (A ≃ B) :=
  {γ : A ≃ B | ∃ π ∈ G, γ = π.trans α}

/-- When `α = Equiv.refl A`, `T(G, id)` is simply `G` viewed as a set of bijections `A ≃ A`. -/
@[simp]
theorem mem_cosetBijections_refl {A : Type*} {G : Subgroup (Perm A)} {γ : Perm A} :
    γ ∈ cosetBijections G (Equiv.refl A) ↔ γ ∈ G := by
  simp [cosetBijections]

/-- The set of elements of `A` currently pebbled in a game position `pos`. -/
@[expose] def pebbledLeft {A B : Type*} {k : ℕ} (pos : Fin k → Option (A × B)) : Set A :=
  {a : A | ∃ j : Fin k, ∃ b : B, pos j = some (a, b)}

/-- The set of elements of `B` currently pebbled in a game position `pos`. -/
@[expose] def pebbledRight {A B : Type*} {k : ℕ} (pos : Fin k → Option (A × B)) : Set B :=
  {b : B | ∃ j : Fin k, ∃ a : A, pos j = some (a, b)}

/-- **Definition 10 (Duplicator winning strategy for the `(T, k)`-bijection game)**:
characterized via a winning invariant `Inv` on pebble positions `Fin k → Option (A × B)`. -/
structure DuplicatorStrategy {A B : Type*} (T : Set (A ≃ B)) (k : ℕ)
    (Win : (Fin k → Option (A × B)) → Prop) where
  /-- Duplicator's winning invariant on pebble configurations. -/
  Inv : (Fin k → Option (A × B)) → Prop
  /-- The empty initial configuration lies in `Inv`. -/
  init : Inv (fun _ => none)
  /-- Every configuration in `Inv` satisfies the partial-isomorphism winning condition. -/
  sound : ∀ pos, Inv pos → Win pos
  /-- Round transition: for any `pos ∈ Inv` and pebble index `i`, Duplicator provides `γ ∈ T`
  agreeing with all remaining pebbles `j ≠ i` so that every Spoiler choice `a : A` keeps the
  resulting configuration in `Inv`. -/
  step : ∀ pos, Inv pos → ∀ i : Fin k,
    ∃ γ ∈ T,
      (∀ j : Fin k, j ≠ i → ∀ p, pos j = some p → γ p.1 = p.2) ∧
      ∀ a : A, Inv (Function.update pos i (some (a, γ a)))

/-- Canonical (action-induced) winning condition on a common indexed set `(X, A, G)` for
`(M, N)`: the placed pebbles extend to some `π ∈ G` satisfying `M x = N (π • x)` on
`lift (pebbledLeft pos)`. -/
@[expose] def canonicalWin {X A K : Type*} (I : IndexedSet X A) (M N : X → K) {k : ℕ}
    (pos : Fin k → Option (A × A)) : Prop :=
  ∃ π : I.G,
    (∀ j : Fin k, ∀ p, pos j = some p → π.1 p.1 = p.2) ∧
    ∀ x ∈ I.lift (pebbledLeft pos), M x = N (I.smul π x)

/-- Literal Definition-9 winning condition for `(F₁, F₂)`. -/
@[expose] def literalWin {X Y A B K : Type*} (F₁ : IndexedFun X A K) (F₂ : IndexedFun Y B K) {k : ℕ}
    (pos : Fin k → Option (A × B)) : Prop :=
  ∃ g : pebbledLeft pos ≃ pebbledRight pos,
    (∀ j : Fin k, ∀ a b, (hj : pos j = some (a, b)) →
      (g ⟨a, j, b, hj⟩).1 = b) ∧
    InducesLiteralPartialIso F₁ F₂ g

/-- Note that `canonicalWin` always implies `literalWin` on the same indexed set `(X, A, G)`. -/
theorem literalWin_of_canonicalWin {X A K : Type*} (I : IndexedSet X A) (M N : X → K) {k : ℕ}
    {pos : Fin k → Option (A × A)} (h : canonicalWin I M N pos) :
    literalWin ⟨I, M⟩ ⟨I, N⟩ pos := by
  classical
  let _ := I.act
  obtain ⟨π, hπpos, hπval⟩ := h
  have hmap : ∀ a, a ∈ pebbledLeft pos ↔ π.1 a ∈ pebbledRight pos := by
    intro a
    constructor
    · rintro ⟨j, b, hj⟩; exact ⟨j, a, hπpos j (a, b) hj ▸ hj⟩
    · rintro ⟨j, a', hj⟩
      have ha' : a' = a := π.1.injective (hπpos j (a', π.1 a) hj)
      exact ⟨j, π.1 a, ha' ▸ hj⟩
  let g : pebbledLeft pos ≃ pebbledRight pos :=
    { toFun := fun a => ⟨π.1 a.1, (hmap a.1).mp a.2⟩
      invFun := fun b => ⟨(π.1⁻¹ : Perm A) b.1,
        (hmap ((π.1⁻¹ : Perm A) b.1)).mpr (by simp)⟩
      left_inv := fun a => Subtype.ext (Equiv.symm_apply_apply π.1 a.1)
      right_inv := fun b => Subtype.ext (Equiv.apply_symm_apply π.1 b.1) }
  refine ⟨g, fun j a b hj => hπpos j (a, b) hj, ?_⟩
  have hlift_map : ∀ x : X, x ∈ I.lift (pebbledLeft pos) ↔ π • x ∈ I.lift (pebbledRight pos) := by
    intro x
    constructor
    · intro hx τ hτ
      have hfix : ∀ a ∈ pebbledLeft pos, (π⁻¹ * τ * π).1 a = a := by
        intro a ha
        change (π.1⁻¹ : Perm A) (τ.1 (π.1 a)) = a
        rw [hτ (π.1 a) ((hmap a).mp ha)]; exact Equiv.symm_apply_apply π.1 a
      have hact : ((π⁻¹ * τ * π) • x) = x := hx (π⁻¹ * τ * π) hfix
      rw [mul_smul, mul_smul] at hact
      have := congrArg (fun z => π • z) hact
      simpa [IndexedSet.smul, mul_smul] using this
    · intro hx τ hτ
      have hfix : ∀ b ∈ pebbledRight pos, (π * τ * π⁻¹).1 b = b := by
        intro b hb
        change π.1 (τ.1 ((π.1⁻¹ : Perm A) b)) = b
        have hb' : (π.1⁻¹ : Perm A) b ∈ pebbledLeft pos := (hmap _).mpr (by simpa using hb)
        rw [hτ ((π.1⁻¹ : Perm A) b) hb']; exact Equiv.apply_symm_apply π.1 b
      have hact : ((π * τ * π⁻¹) • (π • x)) = π • x := hx (π * τ * π⁻¹) hfix
      rw [mul_smul, mul_smul] at hact
      have := congrArg (fun z => π⁻¹ • z) hact
      simpa [IndexedSet.smul, mul_smul] using this
  let f : I.lift (pebbledLeft pos) ≃ I.lift (pebbledRight pos) :=
    { toFun := fun x => ⟨π • x.1, (hlift_map x.1).mp x.2⟩
      invFun := fun y => ⟨π⁻¹ • y.1, (hlift_map (π⁻¹ • y.1)).mpr (by simp)⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul π x.1)
      right_inv := fun y => Subtype.ext (smul_inv_smul π y.1) }
  refine ⟨f, ⟨?_, ?_⟩, fun x => (hπval x.1 x.2).symm⟩
  · intro σ
    change Perm.ofSubtype σ ∈ I.G ↔ Perm.ofSubtype (g.permCongr σ) ∈ I.G
    have hconj : Perm.ofSubtype (g.permCongr σ) = π.1 * Perm.ofSubtype σ * π.1⁻¹ := by
      ext y
      simp only [Perm.mul_apply]
      by_cases hy : y ∈ pebbledRight pos
      · have hy' : (π.1⁻¹ : Perm A) y ∈ pebbledLeft pos := (hmap _).mpr (by simpa using hy)
        rw [Perm.ofSubtype_apply_coe _ ⟨y, hy⟩,
          Perm.ofSubtype_apply_coe _ ⟨(π.1⁻¹ : Perm A) y, hy'⟩]
        rfl
      · have hy' : (π.1⁻¹ : Perm A) y ∉ pebbledLeft pos := fun h =>
          hy (by simpa using (hmap _).mp h)
        rw [Perm.ofSubtype_apply_of_not_mem _ hy, Perm.ofSubtype_apply_of_not_mem _ hy']
        exact (Equiv.apply_symm_apply π.1 y).symm
    rw [hconj]
    constructor
    · intro hσ; exact I.G.mul_mem (I.G.mul_mem π.2 hσ) (I.G.inv_mem π.2)
    · intro hσ
      have : Perm.ofSubtype σ = π.1⁻¹ * (π.1 * Perm.ofSubtype σ * π.1⁻¹) * π.1 := by
        simp [mul_assoc]
      rw [this]; exact I.G.mul_mem (I.G.mul_mem (I.G.inv_mem π.2) hσ) π.2
  · intro σ σ' hσ' x
    apply Subtype.ext
    change π • ((⟨Perm.ofSubtype σ.1, σ.2⟩ : I.G) • x.1) =
      (⟨Perm.ofSubtype σ'.1, σ'.2⟩ : I.G) • (π • x.1)
    rw [← mul_smul, ← mul_smul]; congr 1; apply Subtype.ext
    change π.1 * Perm.ofSubtype σ.1 = Perm.ofSubtype σ'.1 * π.1
    rw [hσ']; ext a; simp only [Perm.mul_apply]
    by_cases ha : a ∈ pebbledLeft pos
    · rw [Perm.ofSubtype_apply_coe _ ⟨a, ha⟩,
        Perm.ofSubtype_apply_coe _ ⟨π.1 a, (hmap a).mp ha⟩]
      simp [g, Equiv.permCongr_apply]
    · have ha' : π.1 a ∉ pebbledRight pos := fun h => ha ((hmap a).mpr h)
      rw [Perm.ofSubtype_apply_of_not_mem _ ha, Perm.ofSubtype_apply_of_not_mem _ ha']

/-! ### Definition 12: Supports and Orbits in Indexed Sets and Rigid Circuits -/

/-- **Definition 12 (Support of an object `x ∈ X` in an indexed set `(X, A, G)`)**:
`S ⊆ A` is a support of `x` iff every `π ∈ G` fixing `S` pointwise fixes `x`. -/
@[expose] def IsObjSupport {X A : Type*} (I : IndexedSet X A) (x : X) (S : Finset A) : Prop :=
  ∀ π : I.G, (∀ a ∈ S, π.1 a = a) → I.smul π x = x

/-- Every `x` has `Finset.univ` as a support (for finite `A`). -/
theorem isObjSupport_univ {X A : Type*} [Fintype A] (I : IndexedSet X A) (x : X) :
    IsObjSupport I x Finset.univ := by
  let _ := I.act
  intro π hπ
  have h1 : π = 1 := Subtype.ext (Equiv.ext fun a => hπ a (Finset.mem_univ a))
  change π • x = x; rw [h1, one_smul]

/-- Orbit translation of supports: if `S` supports `x`, then `S.image π.1` supports `π • x`. -/
theorem IsObjSupport.image {X A : Type*} [DecidableEq A] {I : IndexedSet X A} {x : X}
    {S : Finset A} (hS : IsObjSupport I x S) (π : I.G) :
    IsObjSupport I (I.smul π x) (S.image π.1) := by
  let _ := I.act
  intro τ hτ
  have hfix : ∀ a ∈ S, (π⁻¹ * τ * π).1 a = a := by
    intro a ha
    change (π.1⁻¹ : Perm A) (τ.1 (π.1 a)) = a
    rw [hτ (π.1 a) (Finset.mem_image_of_mem _ ha)]; exact Equiv.symm_apply_apply π.1 a
  have hact : ((π⁻¹ * τ * π) • x) = x := hS (π⁻¹ * τ * π) hfix
  rw [mul_smul, mul_smul] at hact
  have := congrArg (fun z => π • z) hact
  simpa [IndexedSet.smul, mul_smul] using this

/-- Minimum support size `min-supp(x)` of an element `x ∈ X`. -/
noncomputable def minSupp {X A : Type*} [Fintype A] (I : IndexedSet X A) (x : X) : ℕ :=
  @Nat.find _ (Classical.decPred _)
    (⟨Fintype.card A, Finset.univ, Finset.card_univ, isObjSupport_univ I x⟩ :
      ∃ n, ∃ S : Finset A, S.card = n ∧ IsObjSupport I x S)

/-- Every `x` admits a support of size `minSupp I x`. -/
theorem exists_support_card_eq_minSupp {X A : Type*} [Fintype A] (I : IndexedSet X A) (x : X) :
    ∃ S : Finset A, S.card = minSupp I x ∧ IsObjSupport I x S :=
  @Nat.find_spec _ (Classical.decPred _)
    (⟨Fintype.card A, Finset.univ, Finset.card_univ, isObjSupport_univ I x⟩ :
      ∃ n, ∃ S : Finset A, S.card = n ∧ IsObjSupport I x S)

/-- `minSupp I x ≤ S.card` for any support `S` of `x`. -/
theorem minSupp_le_card {X A : Type*} [Fintype A] (I : IndexedSet X A) {x : X}
    {S : Finset A} (hS : IsObjSupport I x S) : minSupp I x ≤ S.card :=
  @Nat.find_min' _ (Classical.decPred _) _ _ ⟨S, rfl, hS⟩

/-- Maximum support size `max-supp(X)` over a finite indexed set `(X, A, G)`. -/
noncomputable def maxSupp {X A : Type*} [Fintype X] [Fintype A] (I : IndexedSet X A) : ℕ :=
  Finset.univ.sup (fun x : X => minSupp I x)

/-- Every `x : X` has a support of size `≤ maxSupp I`. -/
theorem exists_support_le_maxSupp {X A : Type*} [Fintype X] [Fintype A]
    (I : IndexedSet X A) (x : X) :
    ∃ S : Finset A, S.card ≤ maxSupp I ∧ IsObjSupport I x S := by
  obtain ⟨S, hcard, hS⟩ := exists_support_card_eq_minSupp I x
  exact ⟨S, hcard ▸ Finset.le_sup (f := fun y : X => minSupp I y) (Finset.mem_univ x), hS⟩

/-- Maximum orbit size `max-orbit(X)` over a finite indexed set `(X, A, G)`. -/
noncomputable def maxOrbit {X A : Type*} [Fintype X] (I : IndexedSet X A) : ℕ :=
  Finset.univ.sup (fun x : X => Nat.card (@MulAction.orbit I.G X I.act.toSMul x))

/-- The orbit size of every `x : X` is at most `maxOrbit I`. -/
theorem orbit_card_le_maxOrbit {X A : Type*} [Fintype X] (I : IndexedSet X A) (x : X) :
    Nat.card (@MulAction.orbit I.G X I.act.toSMul x) ≤ maxOrbit I :=
  Finset.le_sup (f := fun y : X => Nat.card (@MulAction.orbit I.G X I.act.toSMul y))
    (Finset.mem_univ x)

/-- `maxOrbit I ≤ Fintype.card X`. -/
theorem maxOrbit_le_card {X A : Type*} [Fintype X] (I : IndexedSet X A) :
    maxOrbit I ≤ Fintype.card X := by
  let _ := I.act
  refine Finset.sup_le fun x _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Convenience wrapper: a `MultiCircuit` is symmetric for an indexed set `I`. -/
@[expose] def IndexedSet.IsMultiSym {B X A K : Type*} (I : IndexedSet X A)
    (C : MultiCircuit B X K) : Prop :=
  @MultiCircuit.IsSymmetric I.G B X K _ I.act C

/-- Convenience wrapper: a `Circuit` is symmetric for an indexed set `I`. -/
@[expose] def IndexedSet.IsCircuitSym {B X A K : Type*} (I : IndexedSet X A)
    (C : Circuit B X K) : Prop :=
  @Circuit.IsSymmetric I.G B X K _ I.act C

/-- The indexed set of gates `(C.Gate, A, G)` of a rigid `G`-symmetric `MultiCircuit`. -/
@[expose] noncomputable def MultiCircuit.gateIndexedSet {B X A K : Type*} (I : IndexedSet X A)
    (C : MultiCircuit B X K) (hsym : I.IsMultiSym C)
    (hrig : C.IsRigid) : IndexedSet C.Gate A where
  G := I.G
  act := @MultiCircuit.gateAction I.G B X K _ I.act C hsym hrig

/-! ### Theorem 14: Bijection Games vs Support Size -/

/-- Multi-round play lemma: starting from an invariant position `pos` matching some `γ₀ ∈ G`,
successively playing `r` rounds on distinct pebble slots `slots : Fin r → Fin m` yields a
bijection `Φ : (Fin r → A) ≃ (Fin r → A)` together with invariant end-positions and matching
group elements `γ_end xs ∈ G`. -/
private theorem play_rounds_equiv {A : Type*} {G : Subgroup (Perm A)} {m : ℕ}
    {Win : (Fin m → Option (A × A)) → Prop}
    (strat : DuplicatorStrategy (cosetBijections G (Equiv.refl A)) m Win) :
    ∀ (r : ℕ) (slots : Fin r → Fin m), Function.Injective slots →
      ∀ (pos : Fin m → Option (A × A)), strat.Inv pos →
      (∃ γ₀ : G, ∀ j p, pos j = some p → γ₀.1 p.1 = p.2) →
      ∃ (Φ : (Fin r → A) ≃ (Fin r → A)) (endPos : (Fin r → A) → (Fin m → Option (A × A)))
        (γ_end : (Fin r → A) → G),
        (∀ xs, strat.Inv (endPos xs)) ∧
        (∀ xs j, (∀ t, j ≠ slots t) → endPos xs j = pos j) ∧
        (∀ xs t, endPos xs (slots t) = some (xs t, Φ xs t)) ∧
        (∀ xs j p, endPos xs j = some p → (γ_end xs).1 p.1 = p.2) := by
  intro r
  induction r with
  | zero =>
    intro slots _ pos hpos ⟨γ₀, hγ₀⟩
    exact ⟨Equiv.refl _, fun _ => pos, fun _ => γ₀,
      fun _ => hpos, fun _ _ _ => rfl, fun _ t => Fin.elim0 t, fun _ => hγ₀⟩
  | succ r ih =>
    intro slots hinj pos hpos _
    obtain ⟨γ₁, hγ₁T, hγ₁match, hγ₁inv⟩ := strat.step pos hpos (slots 0)
    have hγ₁G : γ₁ ∈ G := mem_cosetBijections_refl.mp hγ₁T
    let slots' : Fin r → Fin m := fun t => slots t.succ
    have hslots'_inj : Function.Injective slots' :=
      fun t₁ t₂ h => Fin.succ_injective _ (hinj h)
    have hstep : ∀ a : A,
        ∃ (Φa : (Fin r → A) ≃ (Fin r → A)) (endP : (Fin r → A) → (Fin m → Option (A × A)))
          (γa : (Fin r → A) → G),
          (∀ xs, strat.Inv (endP xs)) ∧
          (∀ xs j, (∀ t, j ≠ slots' t) →
            endP xs j = Function.update pos (slots 0) (some (a, γ₁ a)) j) ∧
          (∀ xs t, endP xs (slots' t) = some (xs t, Φa xs t)) ∧
          (∀ xs j p, endP xs j = some p → (γa xs).1 p.1 = p.2) := by
      intro a
      refine ih slots' hslots'_inj (Function.update pos (slots 0) (some (a, γ₁ a))) (hγ₁inv a)
        ⟨⟨γ₁, hγ₁G⟩, fun j p hj => ?_⟩
      by_cases hji : j = slots 0
      · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj]
      · rw [Function.update_of_ne hji] at hj; exact hγ₁match j hji p hj
    choose Φa endP γa hinv_a hkeep_a hslot_a hmatch_a using hstep
    let Φ : (Fin (r + 1) → A) ≃ (Fin (r + 1) → A) :=
      { toFun := fun xs => Fin.cons (γ₁ (xs 0)) (Φa (xs 0) (xs ∘ Fin.succ))
        invFun := fun ys =>
          Fin.cons ((γ₁⁻¹ : Perm A) (ys 0)) ((Φa ((γ₁⁻¹ : Perm A) (ys 0))).symm (ys ∘ Fin.succ))
        left_inv := fun xs => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro t
            have h0 : (γ₁⁻¹ : Perm A) (γ₁ (xs 0)) = xs 0 := Equiv.symm_apply_apply γ₁ (xs 0)
            have htail : (Fin.cons (γ₁ (xs 0)) (Φa (xs 0) (xs ∘ Fin.succ))) ∘ Fin.succ =
                Φa (xs 0) (xs ∘ Fin.succ) := funext fun _ => rfl
            simp [htail, h0]
        right_inv := fun ys => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro t; simp }
    refine ⟨Φ, fun xs => endP (xs 0) (xs ∘ Fin.succ), fun xs => γa (xs 0) (xs ∘ Fin.succ),
      fun xs => hinv_a (xs 0) (xs ∘ Fin.succ), ?_, ?_, fun xs => hmatch_a (xs 0) (xs ∘ Fin.succ)⟩
    · intro xs j hj
      dsimp only
      rw [hkeep_a (xs 0) (xs ∘ Fin.succ) j (fun t => hj t.succ)]
      exact Function.update_of_ne (hj 0) _ _
    · intro xs t
      refine Fin.cases ?_ ?_ t
      · dsimp only
        rw [hkeep_a (xs 0) (xs ∘ Fin.succ) (slots 0)
          (fun u h => Fin.succ_ne_zero u (hinj h.symm))]
        simp [Φ]
      · intro u
        simpa [Φ, slots'] using hslot_a (xs 0) (xs ∘ Fin.succ) u

/-- **Theorem 14**: Let `(X, A, G)` be a finite indexed set, `C` a rigid `G`-symmetric
`MultiCircuit` with maximum gate support size `≤ k`, and `M, N : X → K`. If Duplicator has a
winning strategy for the `(T(G, id), 2k)`-bijection game on `(M, N)` (under the canonical
action-induced partial isomorphism condition), then `C[M] = C[N]`. -/
theorem eval_eq_of_duplicatorWins {B X A K : Type*} [Fintype A]
    (I : IndexedSet X A) (C : MultiCircuit B X K) (interp : B → Multiset K → K)
    (hsym : I.IsMultiSym C) (hrig : C.IsRigid)
    {k : ℕ} (hsupp : maxSupp (C.gateIndexedSet I hsym hrig) ≤ k)
    (M N : X → K)
    (hwin : Nonempty (DuplicatorStrategy (cosetBijections I.G (Equiv.refl A)) (2 * k)
      (canonicalWin I M N))) :
    C.eval interp M = C.eval interp N := by
  classical
  let _ := I.act
  obtain ⟨strat⟩ := hwin
  let GI := C.gateIndexedSet I hsym hrig
  let actG : I.G →* Perm C.Gate := C.autHom hsym hrig
  have hmain : ∀ g : C.Gate, ∀ (S_g : Finset A),
      IsObjSupport GI g S_g → S_g.card ≤ k →
      ∀ (pos : Fin (2 * k) → Option (A × A)), strat.Inv pos →
      ∀ (π : I.G), (∀ a ∈ S_g, ∃ j, pos j = some (a, π.1 a)) →
      C.evalGate interp M g = C.evalGate interp N (actG π g) := by
    intro g
    refine C.acyclic.induction (C := fun g => ∀ (S_g : Finset A),
        IsObjSupport GI g S_g → S_g.card ≤ k →
        ∀ (pos : Fin (2 * k) → Option (A × A)), strat.Inv pos →
        ∀ (π : I.G), (∀ a ∈ S_g, ∃ j, pos j = some (a, π.1 a)) →
        C.evalGate interp M g = C.evalGate interp N (actG π g)) g fun g ih => ?_
    intro S_g hSg hSg_card pos hpos π hπpeb
    obtain ⟨γ₀, hγ₀pos, hγ₀val⟩ := strat.sound pos hpos
    have hπaut : C.IsAut (MulAction.toPerm π) (actG π) := C.autOf_spec hsym π
    rw [C.evalGate_eq, C.evalGate_eq]
    cases hlab : C.label g with
    | const c => simp only [hπaut.1 g c hlab, hlab]
    | var x =>
      rw [hπaut.2.1 g x hlab]
      have hx_lift : x ∈ I.lift (pebbledLeft pos) := by
        intro τ hτ
        have hτSg : ∀ a ∈ S_g, τ.1 a = a := fun a ha => by
          obtain ⟨j, hj⟩ := hπpeb a ha; exact hτ a ⟨j, π.1 a, hj⟩
        have hfix_g : actG τ g = g := hSg τ hτSg
        have h1 : C.label (actG τ g) = .var (τ • x) := (C.autOf_spec hsym τ).2.1 g x hlab
        rw [hfix_g, hlab] at h1
        exact (GateLabel.var.inj h1).symm
      have hMN : M x = N (γ₀ • x) := hγ₀val x hx_lift
      have hdiff_fix : ∀ a ∈ S_g, (π⁻¹ * γ₀).1 a = a := by
        intro a ha
        obtain ⟨j, hj⟩ := hπpeb a ha
        change (π.1⁻¹ : Perm A) (γ₀.1 a) = a
        rw [hγ₀pos j (a, π.1 a) hj]; exact Equiv.symm_apply_apply π.1 a
      have hdiff_g : actG (π⁻¹ * γ₀) g = g := hSg (π⁻¹ * γ₀) hdiff_fix
      have hdiff_x : (π⁻¹ * γ₀) • x = x := by
        have h1 : C.label (actG (π⁻¹ * γ₀) g) = .var ((π⁻¹ * γ₀) • x) :=
          (C.autOf_spec hsym (π⁻¹ * γ₀)).2.1 g x hlab
        rw [hdiff_g, hlab] at h1; exact (GateLabel.var.inj h1).symm
      have hγ₀_eq_π : γ₀ • x = π • x := by
        have := congrArg (fun z => π • z) hdiff_x; simpa [mul_smul] using this
      dsimp only; rw [hMN, hγ₀_eq_π]; rfl
    | op b =>
      rw [hπaut.2.2.2.1 g b hlab]
      dsimp only; congr 1
      let H : Subgroup I.G :=
        { carrier := {τ | ∀ a ∈ S_g, τ.1 a = a}
          mul_mem' := fun {τ₁ τ₂} h₁ h₂ a ha => by
            change τ₁.1 (τ₂.1 a) = a; rw [h₂ a ha, h₁ a ha]
          one_mem' := fun _ _ => rfl
          inv_mem' := fun {τ} hτ a ha => by
            change (τ.1⁻¹ : Perm A) a = a
            exact τ.1.injective (by simp [hτ a ha]) }
      let _ : MulAction H C.Gate := MulAction.compHom C.Gate (actG.comp H.subtype)
      rw [← Equiv.sum_comp (actG π) (fun h => Multiset.replicate (C.mult h (actG π g))
        (C.evalGate interp N h))]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (MulAction.orbitRel H C.Gate))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      conv_rhs =>
        rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (MulAction.orbitRel H C.Gate))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun o _ => ?_
      obtain ⟨h₀, rfl⟩ := Quotient.exists_rep o
      let orb : Finset C.Gate :=
        Finset.univ.filter (fun h => Quotient.mk (MulAction.orbitRel H C.Gate) h =
          Quotient.mk (MulAction.orbitRel H C.Gate) h₀)
      have horb_mem : ∀ h : C.Gate, h ∈ orb ↔ ∃ τ : H, actG τ.1 h₀ = h := by
        intro h
        simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact ⟨fun ⟨τ, hτ⟩ => ⟨τ, hτ⟩, fun ⟨τ, hτ⟩ => ⟨τ, hτ⟩⟩
      have hmult_const : ∀ h ∈ orb, C.mult h g = C.mult h₀ g := by
        intro h hh
        obtain ⟨τ, rfl⟩ := (horb_mem h).mp hh
        have hfix : actG τ.1 g = g := hSg τ.1 τ.2
        have := (C.autOf_spec hsym τ.1).2.2.1 h₀ g
        change C.mult (actG τ.1 h₀) (actG τ.1 g) = C.mult h₀ g at this
        rwa [hfix] at this
      by_cases hm0 : C.mult h₀ g = 0
      · have hL : ∑ h ∈ orb, Multiset.replicate (C.mult h g) (C.evalGate interp M h) = 0 :=
          Finset.sum_eq_zero fun h hh => by rw [hmult_const h hh, hm0]; rfl
        have hR : ∑ h ∈ orb, Multiset.replicate (C.mult (actG π h) (actG π g))
            (C.evalGate interp N (actG π h)) = 0 :=
          Finset.sum_eq_zero fun h hh => by rw [hπaut.2.2.1 h g, hmult_const h hh, hm0]; rfl
        exact hL.trans hR.symm
      · have hmpos : 0 < C.mult h₀ g := Nat.pos_of_ne_zero hm0
        obtain ⟨Sh, hSh_card, hSh_supp⟩ := exists_support_le_maxSupp GI h₀
        have hSh_le : Sh.card ≤ k := hSh_card.trans hsupp
        let T : Finset A := Sh \ S_g
        let r : ℕ := T.card
        have hr_le : r ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hSh_le
        let eT : Fin r ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
        let s : Fin r → A := fun t => (eT t).1
        choose pebIdx hpebIdx using hπpeb
        let used : Finset (Fin (2 * k)) := S_g.attach.image fun a => pebIdx a.1 a.2
        have hused_card : used.card ≤ k :=
          Finset.card_image_le.trans (by simpa using hSg_card)
        have hfree_card : r ≤ usedᶜ.card := by
          rw [Finset.card_compl, Fintype.card_fin]; omega
        let eFree : Fin usedᶜ.card ≃ {i // i ∈ usedᶜ} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe usedᶜ)).symm
        let slots : Fin r → Fin (2 * k) :=
          fun t => (eFree ⟨t.1, lt_of_lt_of_le t.2 hfree_card⟩).1
        have hslots_inj : Function.Injective slots := fun t₁ t₂ h =>
          Fin.ext (Fin.mk.inj (eFree.injective (Subtype.ext h)))
        have hslots_disj : ∀ a (ha : a ∈ S_g), ∀ t : Fin r, pebIdx a ha ≠ slots t := by
          intro a ha t heq
          have hmem_used : pebIdx a ha ∈ used :=
            Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
          have hmem' : slots t ∈ used := heq ▸ hmem_used
          exact Finset.mem_compl.mp (eFree ⟨t.1, lt_of_lt_of_le t.2 hfree_card⟩).2 hmem'
        obtain ⟨Φ, endPos, γ_end, hendInv, hendKeep, hendSlot, hendMatch⟩ :=
          play_rounds_equiv strat r slots hslots_inj pos hpos ⟨γ₀, hγ₀pos⟩
        have hγ_agrees : ∀ xs, ∀ a ∈ S_g, (γ_end xs).1 a = π.1 a := fun xs a ha =>
          hendMatch xs (pebIdx a ha) (a, π.1 a)
            (by rw [hendKeep xs (pebIdx a ha) (hslots_disj a ha), hpebIdx a ha])
        have hγ_H : ∀ xs, π⁻¹ * γ_end xs ∈ H := fun xs a ha => by
          change (π.1⁻¹ : Perm A) ((γ_end xs).1 a) = a
          rw [hγ_agrees xs a ha]; exact Equiv.symm_apply_apply π.1 a
        let U : Finset (Fin r → A) :=
          Finset.univ.filter fun xs => ∃ τ : H, xs = fun t => τ.1.1 (s t)
        let U' : Finset (Fin r → A) :=
          Finset.univ.filter fun ys => ∃ τ : H, ys = fun t => (π * τ.1).1 (s t)
        have hΦ_maps : ∀ xs ∈ U, Φ xs ∈ U' := by
          intro xs hxs
          obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hxs).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨(π⁻¹ * γ_end (fun t => τ.1.1 (s t))) * τ.1, H.mul_mem (hγ_H _) τ.2⟩, ?_⟩
          funext t
          have hst : (γ_end (fun u => τ.1.1 (s u))).1 (τ.1.1 (s t)) =
              Φ (fun u => τ.1.1 (s u)) t :=
            hendMatch _ (slots t) _ (hendSlot _ t)
          change Φ (fun u => τ.1.1 (s u)) t = π.1 ((π.1⁻¹ : Perm A)
            ((γ_end (fun u => τ.1.1 (s u))).1 (τ.1.1 (s t))))
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hst]
        have hΦ_surj : ∀ ys ∈ U', ∃ xs ∈ U, Φ xs = ys := by
          intro ys hys
          obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hys).2
          let xs := Φ.symm (fun t => (π * τ.1).1 (s t))
          have hΦxs : Φ xs = fun t => (π * τ.1).1 (s t) := Φ.apply_symm_apply _
          refine ⟨xs, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨(γ_end xs)⁻¹ * π * τ.1, ?_⟩, ?_⟩, hΦxs⟩
          · rw [show (γ_end xs)⁻¹ * π = (π⁻¹ * γ_end xs)⁻¹ by group]
            exact H.mul_mem (H.inv_mem (hγ_H xs)) τ.2
          · funext t
            have hst : (γ_end xs).1 (xs t) = Φ xs t := hendMatch xs (slots t) _ (hendSlot xs t)
            rw [hΦxs] at hst
            change xs t = ((γ_end xs).1⁻¹ : Perm A) ((π * τ.1).1 (s t))
            exact (γ_end xs).1.injective (by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hst])
        have hq_wd : ∀ τ₁ τ₂ : H, (∀ t, τ₁.1.1 (s t) = τ₂.1.1 (s t)) →
            actG τ₁.1 h₀ = actG τ₂.1 h₀ := by
          intro τ₁ τ₂ heq
          have hfix : ∀ a ∈ Sh, (τ₁.1⁻¹ * τ₂.1).1 a = a := by
            intro a ha
            by_cases haSg : a ∈ S_g
            · exact (H.mul_mem (H.inv_mem τ₁.2) τ₂.2) a haSg
            · have haT : a ∈ T := Finset.mem_sdiff.mpr ⟨ha, haSg⟩
              let t := eT.symm ⟨a, haT⟩
              have hst : s t = a := congrArg Subtype.val (eT.apply_symm_apply ⟨a, haT⟩)
              change (τ₁.1.1⁻¹ : Perm A) (τ₂.1.1 a) = a
              rw [← hst, ← heq t]; exact Equiv.symm_apply_apply τ₁.1.1 _
          have hact : actG (τ₁.1⁻¹ * τ₂.1) h₀ = h₀ := hSh_supp (τ₁.1⁻¹ * τ₂.1) hfix
          have hact' := congrArg (actG τ₁.1) hact
          rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel_left] at hact'
          exact hact'.symm
        let q : (xs : Fin r → A) → xs ∈ U → C.Gate := fun xs hxs =>
          actG ((Finset.mem_filter.mp hxs).2.choose).1 h₀
        have hq_eq : ∀ (xs : Fin r → A) (hxs : xs ∈ U) (τ : H),
            (xs = fun t => τ.1.1 (s t)) → q xs hxs = actG τ.1 h₀ := fun xs hxs τ hτ =>
          hq_wd _ τ fun t => by rw [← congrFun (Finset.mem_filter.mp hxs).2.choose_spec t,
            ← congrFun hτ t]
        have hq_mem : ∀ xs hxs, q xs hxs ∈ orb := fun xs hxs =>
          (horb_mem _).mpr ⟨(Finset.mem_filter.mp hxs).2.choose, rfl⟩
        let fib (h : C.Gate) : Finset (Fin r → A) :=
          U.filter fun xs => ∃ hxs : xs ∈ U, q xs hxs = h
        have hfib_card : ∀ h ∈ orb, (fib h).card = (fib h₀).card := by
          intro h hh
          obtain ⟨τ, rfl⟩ := (horb_mem h).mp hh
          refine Finset.card_bij (fun xs _ => fun t => (τ.1⁻¹ : I.G).1 (xs t)) ?_ ?_ ?_
          · intro xs hxs
            rw [Finset.mem_filter] at hxs ⊢
            obtain ⟨hxsU, _, hqxs⟩ := hxs
            obtain ⟨σ, rfl⟩ := (Finset.mem_filter.mp hxsU).2
            have hnewU : (fun t => (τ.1⁻¹ : I.G).1 (σ.1.1 (s t))) ∈ U :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨τ.1⁻¹ * σ.1, H.mul_mem (H.inv_mem τ.2) σ.2⟩, rfl⟩
            refine ⟨hnewU, hnewU, ?_⟩
            rw [hq_eq _ hnewU ⟨τ.1⁻¹ * σ.1, H.mul_mem (H.inv_mem τ.2) σ.2⟩ rfl]
            have h1 : actG σ.1 h₀ = actG τ.1 h₀ := by rw [← hq_eq _ hxsU σ rfl, hqxs]
            rw [map_mul, map_inv, Perm.mul_apply, h1]; exact Equiv.symm_apply_apply _ _
          · intro _ _ _ _ heq; funext t; exact (τ.1⁻¹ : I.G).1.injective (congrFun heq t)
          · intro xs hxs
            rw [Finset.mem_filter] at hxs
            obtain ⟨hxsU, _, hqxs⟩ := hxs
            obtain ⟨σ, rfl⟩ := (Finset.mem_filter.mp hxsU).2
            have hpreU : (fun t => τ.1.1 (σ.1.1 (s t))) ∈ U :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨τ.1 * σ.1, H.mul_mem τ.2 σ.2⟩, rfl⟩
            refine ⟨fun t => τ.1.1 (σ.1.1 (s t)), Finset.mem_filter.mpr ⟨hpreU, hpreU, ?_⟩, ?_⟩
            · rw [hq_eq _ hpreU ⟨τ.1 * σ.1, H.mul_mem τ.2 σ.2⟩ rfl, map_mul, Perm.mul_apply,
                ← hq_eq _ hxsU σ rfl, hqxs]
            · funext t; exact Equiv.symm_apply_apply τ.1.1 (σ.1.1 (s t))
        have hfib_pos : 0 < (fib h₀).card := by
          refine Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ?_⟩
          have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, H.one_mem⟩, rfl⟩
          exact ⟨hsU, hsU, by rw [hq_eq s hsU ⟨1, H.one_mem⟩ rfl]; simp⟩
        let shiftInv : (Fin r → A) → (Fin r → A) := fun ys t => (π.1⁻¹ : Perm A) (ys t)
        have hshift_U : ∀ ys ∈ U', shiftInv ys ∈ U := by
          intro ys hys
          obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hys).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, funext fun t => ?_⟩
          change (π.1⁻¹ : Perm A) (π.1 (τ.1.1 (s t))) = τ.1.1 (s t)
          rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        have hval_match : ∀ xs (hxs : xs ∈ U),
            C.evalGate interp M (q xs hxs) =
            C.evalGate interp N
              (actG π (q (shiftInv (Φ xs)) (hshift_U (Φ xs) (hΦ_maps xs hxs)))) := by
          intro xs hxs
          obtain ⟨τ, hτ⟩ := (Finset.mem_filter.mp hxs).2
          have hqxs : q xs hxs = actG τ.1 h₀ := hq_eq xs hxs τ hτ
          have hsupp_q : IsObjSupport GI (q xs hxs) (Sh.image τ.1.1) := by
            rw [hqxs]; exact hSh_supp.image τ.1
          have hcard_q : (Sh.image τ.1.1).card ≤ k := Finset.card_image_le.trans hSh_le
          have hpeb_q : ∀ a ∈ Sh.image τ.1.1, ∃ j, endPos xs j = some (a, (γ_end xs).1 a) := by
            intro a ha
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            by_cases ha₀Sg : a₀ ∈ S_g
            · refine ⟨pebIdx a₀ ha₀Sg, ?_⟩
              rw [hendKeep xs (pebIdx a₀ ha₀Sg) (hslots_disj a₀ ha₀Sg), hpebIdx a₀ ha₀Sg,
                τ.2 a₀ ha₀Sg, hγ_agrees xs a₀ ha₀Sg]
            · have ha₀T : a₀ ∈ T := Finset.mem_sdiff.mpr ⟨ha₀, ha₀Sg⟩
              let t := eT.symm ⟨a₀, ha₀T⟩
              have hst : s t = a₀ := congrArg Subtype.val (eT.apply_symm_apply ⟨a₀, ha₀T⟩)
              have hxst : xs t = τ.1.1 a₀ := by rw [congrFun hτ t, hst]
              refine ⟨slots t, ?_⟩
              rw [hendSlot xs t, ← hxst]
              congr 2; exact (hendMatch xs (slots t) _ (hendSlot xs t)).symm
          have hmult_q : 0 < C.mult (q xs hxs) g := by
            rw [hmult_const (q xs hxs) (hq_mem xs hxs)]; exact hmpos
          have heval := ih (q xs hxs) hmult_q (Sh.image τ.1.1) hsupp_q hcard_q
            (endPos xs) (hendInv xs) (γ_end xs) hpeb_q
          have hτ' : shiftInv (Φ xs) = fun t => ((π⁻¹ * γ_end xs) * τ.1).1 (s t) := by
            funext t
            have hst : (γ_end xs).1 (xs t) = Φ xs t := hendMatch xs (slots t) _ (hendSlot xs t)
            change (π.1⁻¹ : Perm A) (Φ xs t) = (π.1⁻¹ : Perm A) ((γ_end xs).1 (τ.1.1 (s t)))
            rw [← hst, ← congrFun hτ t]
          have hq' := hq_eq (shiftInv (Φ xs)) (hshift_U (Φ xs) (hΦ_maps xs hxs))
            ⟨(π⁻¹ * γ_end xs) * τ.1, H.mul_mem (hγ_H xs) τ.2⟩ hτ'
          rw [hq', ← Perm.mul_apply, ← map_mul,
            show π * (π⁻¹ * γ_end xs * τ.1) = γ_end xs * τ.1 by group,
            map_mul, Perm.mul_apply, ← hqxs]
          exact heval
        have hmult_eq_all : ∀ h ∈ orb, C.mult (actG π h) (actG π g) = C.mult h₀ g := fun h hh => by
          rw [hπaut.2.2.1 h g, hmult_const h hh]
        suffices hvals : orb.val.map (C.evalGate interp M) =
            orb.val.map (fun h => C.evalGate interp N (actG π h)) by
          have hsum_rep : ∀ (f : C.Gate → K),
              (∑ h ∈ orb, Multiset.replicate (C.mult h₀ g) (f h)) =
              C.mult h₀ g • (orb.val.map f) := fun f => by
            clear hvals
            induction orb using Finset.induction with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, ihs, Finset.insert_val_of_notMem ha,
                Multiset.map_cons, ← Multiset.singleton_add, smul_add, Multiset.nsmul_singleton]
          calc ∑ h ∈ orb, Multiset.replicate (C.mult h g) (C.evalGate interp M h)
              = ∑ h ∈ orb, Multiset.replicate (C.mult h₀ g) (C.evalGate interp M h) :=
                Finset.sum_congr rfl fun h hh => by rw [hmult_const h hh]
            _ = C.mult h₀ g • (orb.val.map (C.evalGate interp M)) := hsum_rep _
            _ = C.mult h₀ g • (orb.val.map (fun h => C.evalGate interp N (actG π h))) := by
                rw [hvals]
            _ = ∑ h ∈ orb, Multiset.replicate (C.mult h₀ g) (C.evalGate interp N (actG π h)) :=
                (hsum_rep _).symm
            _ = ∑ h ∈ orb, Multiset.replicate (C.mult (actG π h) (actG π g))
                  (C.evalGate interp N (actG π h)) :=
                Finset.sum_congr rfl fun h hh => by rw [hmult_eq_all h hh]
        ext v
        rw [Multiset.count_map, Multiset.count_map]
        have hcount : ∀ (val : C.Gate → K),
            (fib h₀).card * (Multiset.filter (fun h => v = val h) orb.val).card =
            (U.filter fun xs => ∃ hxs : xs ∈ U, v = val (q xs hxs)).card := by
          intro val
          have hpart : U.filter (fun xs => ∃ hxs : xs ∈ U, v = val (q xs hxs)) =
              (orb.filter fun h => v = val h).biUnion fib := by
            ext xs
            simp only [Finset.mem_filter, Finset.mem_biUnion, fib]
            exact ⟨fun ⟨hxsU, _, hv⟩ => ⟨q xs hxsU, ⟨hq_mem xs hxsU, hv⟩, hxsU, hxsU, rfl⟩,
              fun ⟨_, ⟨_, hv⟩, hxsU, _, hqeq⟩ => ⟨hxsU, hxsU, hqeq ▸ hv⟩⟩
          rw [hpart, Finset.card_biUnion]
          · rw [Finset.sum_congr rfl fun h hh => hfib_card h (Finset.mem_filter.mp hh).1,
              Finset.sum_const, smul_eq_mul, mul_comm]; rfl
          · intro h₁ _ h₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro xs h₁m h₂m
            obtain ⟨_, _, rfl⟩ := Finset.mem_filter.mp h₁m
            obtain ⟨_, _, h2eq⟩ := Finset.mem_filter.mp h₂m
            exact hne h2eq
        have hL := hcount (C.evalGate interp M)
        have hR : (fib h₀).card *
            (Multiset.filter (fun h => v = C.evalGate interp N (actG π h)) orb.val).card =
            (U'.filter fun ys => ∃ hys : ys ∈ U',
              v = C.evalGate interp N (actG π (q (shiftInv ys) (hshift_U ys hys)))).card := by
          rw [hcount (fun h => C.evalGate interp N (actG π h))]
          symm
          refine Finset.card_bij (fun ys _ => shiftInv ys) ?_ ?_ ?_
          · intro ys hys
            rw [Finset.mem_filter] at hys ⊢
            exact ⟨hshift_U ys hys.1, hshift_U ys hys.1, hys.2.2⟩
          · intro _ _ _ _ heq; funext t; exact (π.1⁻¹ : Perm A).injective (congrFun heq t)
          · intro xs hxs
            rw [Finset.mem_filter] at hxs
            obtain ⟨hxsU, w, hv⟩ := hxs
            obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hxsU).2
            let ys := fun t => (π * τ.1).1 (s t)
            have hysU' : ys ∈ U' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, rfl⟩
            have hsh : shiftInv ys = fun t => τ.1.1 (s t) := funext fun t => by
              change (π.1⁻¹ : Perm A) (π.1 (τ.1.1 (s t))) = τ.1.1 (s t)
              rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
            refine ⟨ys, Finset.mem_filter.mpr ⟨hysU', hysU', ?_⟩, hsh⟩
            have hqsame : q (shiftInv ys) (hshift_U ys hysU') = q (fun t => τ.1.1 (s t)) w := by
              rw [hq_eq (shiftInv ys) (hshift_U ys hysU') τ hsh,
                hq_eq (fun t => τ.1.1 (s t)) w τ rfl]
            rw [hqsame]; exact hv
        have hΦ_eq : (U.filter fun xs => ∃ hxs : xs ∈ U, v = C.evalGate interp M (q xs hxs)).card =
            (U'.filter fun ys => ∃ hys : ys ∈ U',
              v = C.evalGate interp N (actG π (q (shiftInv ys) (hshift_U ys hys)))).card := by
          refine Finset.card_bij (fun xs _ => Φ xs) ?_ (fun _ _ _ _ h => Φ.injective h) ?_
          · intro xs hxs
            rw [Finset.mem_filter] at hxs ⊢
            obtain ⟨hxsU, _, hv⟩ := hxs
            refine ⟨hΦ_maps xs hxsU, hΦ_maps xs hxsU, by rw [← hval_match xs hxsU]; exact hv⟩
          · intro ys hys
            rw [Finset.mem_filter] at hys
            obtain ⟨hysU', w, hv⟩ := hys
            obtain ⟨xs, hxsU, hΦxs⟩ := hΦ_surj ys hysU'
            refine ⟨xs, Finset.mem_filter.mpr ⟨hxsU, hxsU, ?_⟩, hΦxs⟩
            rw [hval_match xs hxsU]
            obtain ⟨τ', hτ'⟩ := (Finset.mem_filter.mp (hshift_U ys hysU')).2
            have hqsame : q (shiftInv (Φ xs)) (hshift_U (Φ xs) (hΦ_maps xs hxsU)) =
                q (shiftInv ys) (hshift_U ys w) := by
              rw [hq_eq (shiftInv (Φ xs)) (hshift_U (Φ xs) (hΦ_maps xs hxsU)) τ'
                    (by rw [hΦxs]; exact hτ'),
                  hq_eq (shiftInv ys) (hshift_U ys w) τ' hτ']
            rw [hqsame]; exact hv
        exact Nat.eq_of_mul_eq_mul_left hfib_pos (hL.trans (hΦ_eq.trans hR.symm))
  have hout_supp : IsObjSupport GI C.output ∅ := fun τ _ => (C.autOf_spec hsym τ).2.2.2.2
  have hres := hmain C.output ∅ hout_supp (by simp) (fun _ => none) strat.init 1
    (fun a ha => absurd ha (Finset.notMem_empty a))
  simpa [MultiCircuit.eval_eq, actG] using hres

/-! ### Compiling Counterexample to Literal Definition 9 on Directed Graphs -/

/-- The directed-graph indexed set `(Fin 3 × Fin 3, Fin 3, Sym_3)` with simultaneous action. -/
def dirGraph3IndexedSet : IndexedSet (Fin 3 × Fin 3) (Fin 3) where
  G := ⊤
  act :=
    { smul := fun σ p => (σ.1 p.1, σ.1 p.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }

/-- Out-star directed graph on 3 vertices: edges `(0, 1)` and `(0, 2)`. -/
def dirStarOut : Fin 3 × Fin 3 → ℕ :=
  fun p => if p.1 = 0 ∧ p.2 ≠ 0 then 1 else 0

/-- In-star directed graph on 3 vertices (edge-reversal of `dirStarOut`): edges `(1, 0)` and
`(2, 0)`. -/
def dirStarIn : Fin 3 × Fin 3 → ℕ :=
  fun p => dirStarOut (p.2, p.1)

/-- **Source Note Counterexample (Definition 9 & Theorem 14)**: Under the literal existential
wording of Definition 9, for the directed-graph indexed set `(Fin 3 × Fin 3, Fin 3, Sym_3)`,
Duplicator has a winning strategy for the literal `(Sym_3, 4)`-bijection game on `(dirStarOut,
dirStarIn)` (always playing `γ = 1` and taking the transpose `f(i, j) = (j, i)` as the
existential bijection on `X_C`), yet there is a rigid `Sym_3`-symmetric arithmetic circuit `C`
of `maxSupp ≤ 2` computing `∑_i (∑_j M(i, j))^2` with `C[dirStarOut] = 4 ≠ 2 = C[dirStarIn]`. -/
theorem counterexample_literal_def9_directed_graph :
    let F₁ : IndexedFun (Fin 3 × Fin 3) (Fin 3) ℕ := ⟨dirGraph3IndexedSet, dirStarOut⟩
    let F₂ : IndexedFun (Fin 3 × Fin 3) (Fin 3) ℕ := ⟨dirGraph3IndexedSet, dirStarIn⟩
    Nonempty (DuplicatorStrategy (cosetBijections dirGraph3IndexedSet.G (Equiv.refl (Fin 3))) 4
      (literalWin F₁ F₂)) ∧
    ∃ (C : MultiCircuit ArithBasis (Fin 3 × Fin 3) ℕ)
      (hsym : dirGraph3IndexedSet.IsMultiSym C)
      (hrig : C.IsRigid),
      maxSupp (C.gateIndexedSet dirGraph3IndexedSet hsym hrig) ≤ 2 ∧
      C.eval arithInterp dirStarOut ≠ C.eval arithInterp dirStarIn := by
  classical
  dsimp only
  constructor
  · refine ⟨{
      Inv := fun pos => ∀ j p, pos j = some p → p.1 = p.2
      init := fun _ _ h => by simp at h
      sound := fun pos hpos => by
        have hLR : pebbledLeft pos = pebbledRight pos := by
          ext a
          simp only [pebbledLeft, pebbledRight, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j, b, hj⟩
            have hEq : a = b := hpos j (a, b) hj
            subst hEq; exact ⟨j, a, hj⟩
          · rintro ⟨j, a', hj⟩
            have hEq : a' = a := hpos j (a', a) hj
            subst hEq; exact ⟨j, a', hj⟩
        let g : pebbledLeft pos ≃ pebbledRight pos :=
          { toFun := fun a => ⟨a.1, hLR ▸ a.2⟩
            invFun := fun b => ⟨b.1, hLR.symm ▸ b.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine ⟨g, fun j a b hj => hpos j (a, b) hj, ?_⟩
        have hswap_lift : ∀ p : Fin 3 × Fin 3,
            p ∈ dirGraph3IndexedSet.lift (pebbledLeft pos) →
            (p.2, p.1) ∈ dirGraph3IndexedSet.lift (pebbledRight pos) := by
          intro p hp τ hτ
          have hτL : ∀ a ∈ pebbledLeft pos, τ.1 a = a := fun a ha => hτ a (hLR ▸ ha)
          have hfix := hp τ hτL
          exact Prod.ext (congrArg Prod.snd hfix) (congrArg Prod.fst hfix)
        let f : dirGraph3IndexedSet.lift (pebbledLeft pos) ≃
            dirGraph3IndexedSet.lift (pebbledRight pos) :=
          { toFun := fun p => ⟨(p.1.2, p.1.1), hswap_lift p.1 p.2⟩
            invFun := fun p => ⟨(p.1.2, p.1.1), by
              rw [hLR]; exact hswap_lift p.1 (hLR.symm ▸ p.2)⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        refine ⟨f, ⟨?_, ?_⟩, fun _ => rfl⟩
        · intro π
          change Perm.ofSubtype π ∈ (⊤ : Subgroup _) ↔
            Perm.ofSubtype (g.permCongr π) ∈ (⊤ : Subgroup _)
          simp
        · intro π π' hπ' p
          apply Subtype.ext
          have hπeq : ∀ a : Fin 3, Perm.ofSubtype π'.1 a = Perm.ofSubtype π.1 a := by
            intro a
            rw [hπ']
            by_cases ha : a ∈ pebbledRight pos
            · have haL : a ∈ pebbledLeft pos := hLR ▸ ha
              rw [Perm.ofSubtype_apply_coe _ ⟨a, ha⟩, Perm.ofSubtype_apply_coe _ ⟨a, haL⟩]
              rfl
            · have haL : a ∉ pebbledLeft pos := fun h => ha (hLR ▸ h)
              rw [Perm.ofSubtype_apply_of_not_mem _ ha, Perm.ofSubtype_apply_of_not_mem _ haL]
          exact Prod.ext (hπeq p.1.2).symm (hπeq p.1.1).symm
      step := fun pos hpos i =>
        ⟨1, by simp [dirGraph3IndexedSet],
          fun j _ p hj => hpos j p hj,
          fun a j p hj => by
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj]; rfl
            · rw [Function.update_of_ne hji] at hj; exact hpos j p hj⟩
    }⟩
  · let GType := (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit
    let multC : GType → GType → ℕ
      | .inl (i, _), .inr (.inl i') => if i = i' then 1 else 0
      | .inr (.inl i), .inr (.inr (.inl i')) => if i = i' then 2 else 0
      | .inr (.inr (.inl _)), .inr (.inr (.inr ())) => 1
      | _, _ => 0
    let layer : GType → ℕ
      | .inl _ => 0
      | .inr (.inl _) => 1
      | .inr (.inr (.inl _)) => 2
      | .inr (.inr (.inr ())) => 3
    have hacycC : WellFounded (fun h g : GType => 0 < multC h g) := by
      refine Subrelation.wf (r := InvImage (· < ·) layer) ?_ (InvImage.wf _ wellFounded_lt)
      intro h g hpos
      change layer h < layer g
      rcases h with ⟨i, j⟩ | i | i | ⟨⟩ <;> rcases g with ⟨i', j'⟩ | i' | i' | ⟨⟩ <;>
        simp [multC, layer] at hpos ⊢
    let labC : GType → GateLabel ArithBasis (Fin 3 × Fin 3) ℕ
      | .inl p => .var p
      | .inr (.inl _) => .op .add
      | .inr (.inr (.inl _)) => .op .mul
      | .inr (.inr (.inr ())) => .op .add
    let C : MultiCircuit ArithBasis (Fin 3 × Fin 3) ℕ :=
      { Gate := GType
        fintypeGate := inferInstance
        decEqGate := inferInstance
        mult := multC
        acyclic := hacycC
        label := labC
        label_input := fun g => by
          rcases g with ⟨i, j⟩ | i | i | ⟨⟩
          · simp [labC, GateLabel.isOp_var, multC]
          · simp only [labC, GateLabel.isOp_op, not_true_eq_false, iff_false, not_forall]
            exact ⟨.inl (i, 0), by simp [multC]⟩
          · simp only [labC, GateLabel.isOp_op, not_true_eq_false, iff_false, not_forall]
            exact ⟨.inr (.inl i), by simp [multC]⟩
          · simp only [labC, GateLabel.isOp_op, not_true_eq_false, iff_false, not_forall]
            exact ⟨.inr (.inr (.inl 0)), by simp [multC]⟩
        output := .inr (.inr (.inr ())) }
    let actGate (σ : Perm (Fin 3)) : Perm GType :=
      { toFun := fun g => match g with
          | .inl (i, j) => .inl (σ i, σ j)
          | .inr (.inl i) => .inr (.inl (σ i))
          | .inr (.inr (.inl i)) => .inr (.inr (.inl (σ i)))
          | .inr (.inr (.inr ())) => .inr (.inr (.inr ()))
        invFun := fun g => match g with
          | .inl (i, j) => .inl (σ⁻¹ i, σ⁻¹ j)
          | .inr (.inl i) => .inr (.inl (σ⁻¹ i))
          | .inr (.inr (.inl i)) => .inr (.inr (.inl (σ⁻¹ i)))
          | .inr (.inr (.inr ())) => .inr (.inr (.inr ()))
        left_inv := fun g => by rcases g with ⟨i, j⟩ | i | i | ⟨⟩ <;> simp
        right_inv := fun g => by rcases g with ⟨i, j⟩ | i | i | ⟨⟩ <;> simp }
    have hact_aut : ∀ σ : dirGraph3IndexedSet.G,
        let _ := dirGraph3IndexedSet.act
        C.IsAut (MulAction.toPerm σ) (actGate σ.1) := by
      let _ := dirGraph3IndexedSet.act
      intro σ
      refine ⟨?_, ?_, ?_, ?_, rfl⟩
      · intro g k hk; rcases g with ⟨i, j⟩ | i | i | ⟨⟩ <;> simp [C, labC] at hk
      · intro g x hx
        rcases g with ⟨i, j⟩ | i | i | ⟨⟩
        · cases hx; rfl
        · cases hx
        · cases hx
        · cases hx
      · intro h g
        rcases h with ⟨i, j⟩ | i | i | ⟨⟩ <;> rcases g with ⟨i', j'⟩ | i' | i' | ⟨⟩ <;>
          simp [C, multC, actGate]
      · intro g b hb
        rcases g with ⟨i, j⟩ | i | i | ⟨⟩
        · cases hb
        · exact hb
        · exact hb
        · exact hb
    have hsym : dirGraph3IndexedSet.IsMultiSym C := fun σ => ⟨actGate σ.1, hact_aut σ⟩
    have hrig : C.IsRigid := by
      intro σ π₁ π₂ h₁ h₂
      have hcomp : C.IsAut 1 (π₁⁻¹ * π₂) := by simpa using C.isAut_mul (C.isAut_inv h₁) h₂
      set τ := π₁⁻¹ * π₂
      have hfix_var : ∀ p : Fin 3 × Fin 3, τ (.inl p) = .inl p := by
        intro p
        have hlab := hcomp.2.1 (.inl p) p rfl
        cases hres : τ (.inl p) with
        | inl q => simp [C, labC, hres] at hlab; simp [hlab]
        | inr q => rcases q with _ | _ | ⟨⟩ <;> simp [C, labC, hres] at hlab
      have hfix_row : ∀ i : Fin 3, τ (.inr (.inl i)) = .inr (.inl i) := by
        intro i
        have hm := hcomp.2.2.1 (.inl (i, 0)) (.inr (.inl i))
        rw [hfix_var] at hm
        cases hres : τ (.inr (.inl i)) with
        | inl _ => simp [C, multC, hres] at hm
        | inr q =>
          rcases q with i' | i' | ⟨⟩
          · simp [C, multC, hres] at hm; simp [hm]
          · simp [C, multC, hres] at hm
          · simp [C, multC, hres] at hm
      have hfix_sq : ∀ i : Fin 3, τ (.inr (.inr (.inl i))) = .inr (.inr (.inl i)) := by
        intro i
        have hm := hcomp.2.2.1 (.inr (.inl i)) (.inr (.inr (.inl i)))
        rw [hfix_row] at hm
        cases hres : τ (.inr (.inr (.inl i))) with
        | inl _ => simp [C, multC, hres] at hm
        | inr q =>
          rcases q with i' | i' | ⟨⟩
          · simp [C, multC, hres] at hm
          · simp [C, multC, hres] at hm; simp [hm]
          · simp [C, multC, hres] at hm
      have hfix_all : ∀ g : GType, τ g = g := fun g => by
        rcases g with p | i | i | ⟨⟩
        · exact hfix_var p
        · exact hfix_row i
        · exact hfix_sq i
        · exact hcomp.2.2.2.2
      ext g
      have h1 := congrArg π₁ (hfix_all g)
      dsimp only [τ] at h1
      rw [← Perm.mul_apply, mul_inv_cancel_left] at h1
      exact h1.symm
    have hsupp2 : maxSupp (C.gateIndexedSet dirGraph3IndexedSet hsym hrig) ≤ 2 := by
      let _ := dirGraph3IndexedSet.act
      refine Finset.sup_le fun g _ => ?_
      have haut_eq : ∀ σ : dirGraph3IndexedSet.G, C.autHom hsym hrig σ = actGate σ.1 := fun σ =>
        hrig (MulAction.toPerm σ) _ _ (C.autOf_spec hsym σ) (hact_aut σ)
      rcases g with ⟨i, j⟩ | i | i | ⟨⟩
      · refine (minSupp_le_card _ (S := {i, j}) ?_).trans (Finset.card_le_two)
        intro σ hσ
        change (C.autHom hsym hrig σ) (.inl (i, j)) = .inl (i, j)
        rw [haut_eq σ]; simp [actGate, hσ i (by simp), hσ j (by simp)]
      · refine (minSupp_le_card _ (S := {i}) ?_).trans (by simp)
        intro σ hσ
        change (C.autHom hsym hrig σ) (.inr (.inl i)) = .inr (.inl i)
        rw [haut_eq σ]; simp [actGate, hσ i (by simp)]
      · refine (minSupp_le_card _ (S := {i}) ?_).trans (by simp)
        intro σ hσ
        change (C.autHom hsym hrig σ) (.inr (.inr (.inl i))) = .inr (.inr (.inl i))
        rw [haut_eq σ]; simp [actGate, hσ i (by simp)]
      · refine (minSupp_le_card _ (S := ∅) ?_).trans (by simp)
        intro σ _
        change (C.autHom hsym hrig σ) (.inr (.inr (.inr ()))) = .inr (.inr (.inr ()))
        rw [haut_eq σ]; rfl
    have heval_formula : ∀ M : Fin 3 × Fin 3 → ℕ,
        C.eval arithInterp M = ∑ i : Fin 3, (∑ j : Fin 3, M (i, j)) ^ 2 := by
      intro M
      have hv : ∀ i j : Fin 3, C.evalGate arithInterp M (.inl (i, j)) = M (i, j) := fun i j => by
        rw [C.evalGate_eq]
      have hr : ∀ i : Fin 3,
          C.evalGate arithInterp M (.inr (.inl i)) = ∑ j : Fin 3, M (i, j) := by
        intro i
        rw [C.evalGate_eq]
        change (Finset.univ.sum fun h : GType =>
          Multiset.replicate (multC h (.inr (.inl i))) (C.evalGate arithInterp M h)).sum = _
        rw [Multiset.sum_sum]
        simp only [Multiset.sum_replicate, smul_eq_mul]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_prod_type]
        simp [multC, hv]
      have hsq : ∀ i : Fin 3, C.evalGate arithInterp M (.inr (.inr (.inl i))) =
          (∑ j : Fin 3, M (i, j)) ^ 2 := by
        intro i
        rw [C.evalGate_eq]
        change (Finset.univ.sum fun h : GType =>
          Multiset.replicate (multC h (.inr (.inr (.inl i))))
            (C.evalGate arithInterp M h)).prod = _
        rw [Multiset.prod_sum]
        simp only [Multiset.prod_replicate]
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp [multC, hr, Finset.prod_ite_eq']
      rw [MultiCircuit.eval_eq, C.evalGate_eq]
      change (Finset.univ.sum fun h : GType =>
        Multiset.replicate (multC h (.inr (.inr (.inr ()))))
          (C.evalGate arithInterp M h)).sum = _
      rw [Multiset.sum_sum]
      simp only [Multiset.sum_replicate, smul_eq_mul]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [multC, hsq]
    refine ⟨C, hsym, hrig, hsupp2, ?_⟩
    rw [heval_formula dirStarOut, heval_formula dirStarIn]
    decide

/-! ### Theorem 16, Corollary 17, and Theorem 18: Subexponential Orbits → Sublinear Supports -/

/-- Elementary lower bound `2^k ≤ n.choose k` for `2 * k ≤ n`. -/
private theorem two_pow_le_choose {n k : ℕ} (hk : 2 * k ≤ n) : 2 ^ k ≤ n.choose k := by
  suffices h : 2 ^ k * k.factorial ≤ n.choose k * k.factorial from
    Nat.le_of_mul_le_mul_right h (Nat.factorial_pos k)
  rw [mul_comm (n.choose k), ← Nat.descFactorial_eq_factorial_mul_choose]
  have hsucc : ∀ m j, (m + 1).descFactorial (j + 1) = (m + 1) * m.descFactorial j := by
    intro m j
    induction j with
    | zero => simp
    | succ j ih =>
      conv_lhs => rw [Nat.descFactorial_succ]
      conv_rhs => rw [Nat.descFactorial_succ]
      rw [ih]
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]; ring
  have hdesc : ∀ m j, 2 * j ≤ m → 2 ^ j * j.factorial ≤ m.descFactorial j := by
    intro m j
    induction j generalizing m with
    | zero => intro _; simp
    | succ j ih =>
      intro h2j
      cases m with
      | zero => omega
      | succ m =>
        rw [hsucc, pow_succ, Nat.factorial_succ]
        have hprev := ih m (by omega)
        have hfactor : 2 * (j + 1) ≤ m + 1 := by omega
        calc 2 ^ j * 2 * ((j + 1) * j.factorial)
            = (2 * (j + 1)) * (2 ^ j * j.factorial) := by ring
          _ ≤ (m + 1) * m.descFactorial j := Nat.mul_le_mul hfactor hprev
  exact hdesc n k hk

/-- A sequence `f : ℕ → ℕ` has growth `2^{o(n)}`: for every `ε > 0`, eventually
`f n < 2^(ε * n)`. -/
@[expose] def IsSubexp (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ))

/-- A sequence `f : ℕ → ℕ` is `o(n)`: for every `c > 0`, eventually `f n ≤ c * n`. -/
@[expose] def IsSublinear (f : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ c * (n : ℝ)

/-- **Theorem 16**: Let `(C_n)` be a family of rigid `Alt_n`-symmetric `MultiCircuit`s (acting
on a domain `X_n` indexed by `Fin n`). If `maxOrbit(C_n) = 2^{o(n)}`, then `maxSupp(C_n) = o(n)`. -/
theorem maxSupp_isLittleO_of_maxOrbit_alt {B K : Type*}
    {X : ℕ → Type*} (I : ∀ n, IndexedSet (X n) (Fin n))
    (hG : ∀ n, (I n).G = alternatingGroup (Fin n))
    (C : ∀ n, MultiCircuit B (X n) K)
    (hsym : ∀ n, (I n).IsMultiSym (C n))
    (hrig : ∀ n, (C n).IsRigid)
    (horb : IsSubexp fun n => maxOrbit ((C n).gateIndexedSet (I n) (hsym n) (hrig n))) :
    IsSublinear fun n => maxSupp ((C n).gateIndexedSet (I n) (hsym n) (hrig n)) := by
  classical
  intro c hc
  set c' : ℝ := min c (1 / 4)
  have hc'pos : 0 < c' := lt_min hc (by norm_num)
  have hc'le_c : c' ≤ c := min_le_left _ _
  have hc'le_q : c' ≤ 1 / 4 := min_le_right _ _
  have hev := horb (c' / 2) (by linarith)
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / c')
  refine ⟨max (max N₀ N₁) 9, fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn8 : 8 < n := by omega
  set k : ℕ := Nat.floor (c' * (n : ℝ))
  have hk_le_real : (k : ℝ) ≤ c' * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_gt_real : c' * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hcn_gt2 : 2 < c' * (n : ℝ) := by
    have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN₁
    have : 2 / c' < (n : ℝ) := lt_of_lt_of_le hN₁ hN1_le
    rw [mul_comm]; exact (div_lt_iff₀ hc'pos).mp this
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hk4 : 4 * k ≤ n := by
    have : (4 * k : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hhalf : (c' / 2) * (n : ℝ) ≤ (k : ℝ) := by linarith
  have horb_lt : maxOrbit ((C n).gateIndexedSet (I n) (hsym n) (hrig n)) < n.choose k := by
    have h1 : (maxOrbit ((C n).gateIndexedSet (I n) (hsym n) (hrig n)) : ℝ) <
        (2 : ℝ) ^ ((c' / 2) * (n : ℝ)) := hN₀ n hnN₀
    have h2 : (2 : ℝ) ^ ((c' / 2) * (n : ℝ)) ≤ (2 : ℝ) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
    have h3 : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_cast
    have h4 : ((2 ^ k : ℕ) : ℝ) ≤ (n.choose k : ℝ) :=
      Nat.cast_le.mpr (two_pow_le_choose (by omega))
    exact_mod_cast lt_of_lt_of_le h1 (h2.trans (h3.le.trans h4))
  suffices hsup : maxSupp ((C n).gateIndexedSet (I n) (hsym n) (hrig n)) ≤ k by
    exact (Nat.cast_le.mpr hsup).trans (hk_le_real.trans (mul_le_mul_of_nonneg_right hc'le_c
      (Nat.cast_nonneg n)))
  refine Finset.sup_le fun g _ => ?_
  let GI := (C n).gateIndexedSet (I n) (hsym n) (hrig n)
  let _ : MulAction (I n).G (C n).Gate := GI.act
  let H : Subgroup (Perm (Fin n)) := (MulAction.stabilizer (I n).G g).map (I n).G.subtype
  have hHle : H ≤ alternatingGroup (Fin n) := by
    intro σ hσ
    obtain ⟨τ, _, rfl⟩ := Subgroup.mem_map.mp hσ
    exact (hG n) ▸ τ.2
  have hidx_eq : (H.subgroupOf (alternatingGroup (Fin n))).index =
      Nat.card (@MulAction.orbit (I n).G (C n).Gate GI.act.toSMul g) := by
    let eG : (I n).G ≃* alternatingGroup (Fin n) := MulEquiv.subgroupCongr (hG n)
    have hcomap : (H.subgroupOf (alternatingGroup (Fin n))).comap eG.toMonoidHom =
        MulAction.stabilizer (I n).G g := by
      ext τ; simp [H, eG, Subgroup.mem_subgroupOf]
    rw [← Subgroup.index_comap_of_surjective _ (f := eG.toMonoidHom) eG.surjective, hcomap]
    have heq := MulAction.orbitEquivQuotientStabilizer (I n).G g
    rw [Subgroup.index_eq_card, Nat.card_congr heq]
  have hidx_lt : (H.subgroupOf (alternatingGroup (Fin n))).index <
      (Fintype.card (Fin n)).choose k := by
    rw [Fintype.card_fin, hidx_eq]
    exact lt_of_le_of_lt (orbit_card_le_maxOrbit GI g) horb_lt
  obtain ⟨S, hScard, hSstab⟩ :=
    dixon_mortimer_5_2B (by simpa using hn8) hk1 (by simpa using hk4) hHle hidx_lt
  have hS_supp : IsObjSupport GI g S := by
    intro τ hτ
    have hmem : τ.1 ∈ (MulAction.stabilizer (I n).G g).map (I n).G.subtype :=
      hSstab (mem_pointwiseStab.mpr ⟨(hG n) ▸ τ.2, hτ⟩)
    obtain ⟨τ', hτ'stab, hτ'eq⟩ := Subgroup.mem_map.mp hmem
    have : τ' = τ := Subtype.ext hτ'eq
    subst this; exact hτ'stab
  exact (minSupp_le_card GI hS_supp).trans (le_of_lt hScard)

/-! ### Matrix `Alt_n × Alt_n` Indexed Set, Corollary 17, and Theorem 18 -/

/-- Embed `Perm (Fin n) × Perm (Fin n)` into `Perm (Fin n ⊕ Fin n)` acting independently on
rows (`Sum.inl`) and columns (`Sum.inr`). -/
@[expose] def sumPermHom (n : ℕ) : Perm (Fin n) × Perm (Fin n) →* Perm (Fin n ⊕ Fin n) where
  toFun p := Equiv.sumCongr p.1 p.2
  map_one' := by ext x; cases x <;> rfl
  map_mul' p q := by ext x; cases x <;> rfl

/-- `sumPermHom n` is injective. -/
theorem sumPermHom_injective (n : ℕ) : Function.Injective (sumPermHom n) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun i => ?_)
  · simpa [sumPermHom] using Equiv.ext_iff.mp h (Sum.inl i)
  · simpa [sumPermHom] using Equiv.ext_iff.mp h (Sum.inr i)

/-- The subgroup `Alt_n × Alt_n` realized as a permutation subgroup of `Perm (Fin n ⊕ Fin n)`. -/
@[expose] def altProdPermSubgroup (n : ℕ) : Subgroup (Perm (Fin n ⊕ Fin n)) :=
  (altProdSubgroup n).map (sumPermHom n)

/-- Canonical isomorphism `altProdSubgroup n ≃* altProdPermSubgroup n`. -/
@[expose] noncomputable def altProdEquiv (n : ℕ) : altProdSubgroup n ≃* altProdPermSubgroup n :=
  MulEquiv.ofBijective
    ((sumPermHom n).subgroupMap (altProdSubgroup n))
    ⟨fun _ _ h => Subtype.ext (sumPermHom_injective n (congrArg Subtype.val h)),
     fun ⟨_, p, hp, rfl⟩ => ⟨⟨p, hp⟩, rfl⟩⟩

/-- The indexed set `(Fin n × Fin n, Fin n ⊕ Fin n, Alt_n × Alt_n)` for `n × n` matrices. -/
@[expose] noncomputable def matrixAltIndexedSet (n : ℕ) :
    IndexedSet (Fin n × Fin n) (Fin n ⊕ Fin n) where
  G := altProdPermSubgroup n
  act :=
    let _ := matrixAct n
    MulAction.compHom (Fin n × Fin n)
      ((altProdSubgroup n).subtype.comp (altProdEquiv n).symm.toMonoidHom)

/-- Explicit action of `(σ, τ) ∈ Alt_n × Alt_n` in `matrixAltIndexedSet n`. -/
theorem matrixAltIndexedSet_smul (n : ℕ) (p : altProdSubgroup n) (ij : Fin n × Fin n) :
    (matrixAltIndexedSet n).smul (altProdEquiv n p) ij = (p.1.1 ij.1, p.1.2 ij.2) := by
  let _ := matrixAct n
  change ((altProdSubgroup n).subtype ((altProdEquiv n).symm (altProdEquiv n p))) • ij = _
  rw [MulEquiv.symm_apply_apply]; rfl

/-- **Corollary 17**: Let `(C_n)` be a family of rigid `Alt_n × Alt_n`-symmetric `MultiCircuit`s
over `Fin n × Fin n` indexed by `Fin n ⊕ Fin n`. If `maxOrbit(C_n) = 2^{o(n)}`, then
`maxSupp(C_n) = o(n)`. -/
theorem maxSupp_isLittleO_of_maxOrbit_altProd {B K : Type*}
    (C : ∀ n, MultiCircuit B (Fin n × Fin n) K)
    (hsym : ∀ n, (matrixAltIndexedSet n).IsMultiSym (C n))
    (hrig : ∀ n, (C n).IsRigid)
    (horb : IsSubexp fun n =>
      maxOrbit ((C n).gateIndexedSet (matrixAltIndexedSet n) (hsym n) (hrig n))) :
    IsSublinear fun n =>
      maxSupp ((C n).gateIndexedSet (matrixAltIndexedSet n) (hsym n) (hrig n)) := by
  classical
  intro c hc
  set c' : ℝ := min (c / 2) (1 / 4)
  have hc'pos : 0 < c' := lt_min (by linarith) (by norm_num)
  have hc'le_c : 2 * c' ≤ c := by linarith [min_le_left (c / 2) (1 / 4 : ℝ)]
  have hc'le_q : c' ≤ 1 / 4 := min_le_right _ _
  have hev := horb (c' / 2) (by linarith)
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / c')
  refine ⟨max (max N₀ N₁) 9, fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn8 : 8 < n := by omega
  set k : ℕ := Nat.floor (c' * (n : ℝ))
  have hk_le_real : (k : ℝ) ≤ c' * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_gt_real : c' * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hcn_gt2 : 2 < c' * (n : ℝ) := by
    have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN₁
    rw [mul_comm]; exact (div_lt_iff₀ hc'pos).mp (lt_of_lt_of_le hN₁ hN1_le)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hk4 : 4 * k ≤ n := by
    have : (4 * k : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hhalf : (c' / 2) * (n : ℝ) ≤ (k : ℝ) := by linarith
  have horb_lt : maxOrbit ((C n).gateIndexedSet (matrixAltIndexedSet n) (hsym n) (hrig n)) <
      n.choose k := by
    have h1 : (maxOrbit ((C n).gateIndexedSet (matrixAltIndexedSet n) (hsym n) (hrig n)) : ℝ) <
        (2 : ℝ) ^ ((c' / 2) * (n : ℝ)) := hN₀ n hnN₀
    have h2 : (2 : ℝ) ^ ((c' / 2) * (n : ℝ)) ≤ (2 : ℝ) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
    have h3 : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    have h4 : ((2 ^ k : ℕ) : ℝ) ≤ (n.choose k : ℝ) :=
      Nat.cast_le.mpr (two_pow_le_choose (by omega))
    exact_mod_cast lt_of_lt_of_le h1 (h2.trans (h3.le.trans h4))
  suffices hsup :
      maxSupp ((C n).gateIndexedSet (matrixAltIndexedSet n) (hsym n) (hrig n)) ≤ 2 * k by
    have h1 : (maxSupp ((C n).gateIndexedSet (matrixAltIndexedSet n) (hsym n) (hrig n)) : ℝ) ≤
        2 * (k : ℝ) := by exact_mod_cast hsup
    nlinarith
  refine Finset.sup_le fun g _ => ?_
  let GI := (C n).gateIndexedSet (matrixAltIndexedSet n) (hsym n) (hrig n)
  let _ : MulAction (altProdPermSubgroup n) (C n).Gate := GI.act
  let ιL : alternatingGroup (Fin n) →* altProdPermSubgroup n :=
    (altProdEquiv n).toMonoidHom.comp
      { toFun := fun σ => ⟨(σ.1, 1), σ.2, (alternatingGroup (Fin n)).one_mem⟩
        map_one' := rfl
        map_mul' := fun _ _ => by ext <;> simp }
  let ιR : alternatingGroup (Fin n) →* altProdPermSubgroup n :=
    (altProdEquiv n).toMonoidHom.comp
      { toFun := fun τ => ⟨(1, τ.1), (alternatingGroup (Fin n)).one_mem, τ.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => by ext <;> simp }
  have hfactor : ∀ (ι : alternatingGroup (Fin n) →* altProdPermSubgroup n),
      ∃ S : Finset (Fin n), S.card < k ∧
        ∀ σ : alternatingGroup (Fin n), (∀ i ∈ S, σ.1 i = i) → ι σ • g = g := by
    intro ι
    let H' : Subgroup (alternatingGroup (Fin n)) :=
      (MulAction.stabilizer (altProdPermSubgroup n) g).comap ι
    let H : Subgroup (Perm (Fin n)) := H'.map (alternatingGroup (Fin n)).subtype
    have hHle : H ≤ alternatingGroup (Fin n) := by
      intro σ hσ; obtain ⟨τ, _, rfl⟩ := Subgroup.mem_map.mp hσ; exact τ.2
    have hHsub : H.subgroupOf (alternatingGroup (Fin n)) = H' := by
      ext σ; simp [H, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    have hidx_le : H'.index ≤
        Nat.card (@MulAction.orbit (altProdPermSubgroup n) (C n).Gate GI.act.toSMul g) := by
      let stab := MulAction.stabilizer (altProdPermSubgroup n) g
      have h1 : H'.index ≤ stab.index := by
        rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
        let f : (alternatingGroup (Fin n) ⧸ H') → (altProdPermSubgroup n ⧸ stab) :=
          Quotient.lift (fun x => QuotientGroup.mk (ι x)) fun x y hxy => by
            rw [QuotientGroup.eq]
            have hrel : x⁻¹ * y ∈ H' := QuotientGroup.leftRel_apply.mp hxy
            change ι (x⁻¹ * y) ∈ stab at hrel
            simpa [map_mul, map_inv] using hrel
        refine Nat.card_le_card_of_injective f fun a b hab => ?_
        obtain ⟨x, rfl⟩ := Quotient.exists_rep a; obtain ⟨y, rfl⟩ := Quotient.exists_rep b
        change QuotientGroup.mk (ι x) = QuotientGroup.mk (ι y) at hab
        rw [QuotientGroup.eq] at hab ⊢; change ι (x⁻¹ * y) ∈ stab
        simpa [map_mul, map_inv] using hab
      have heq := MulAction.orbitEquivQuotientStabilizer (altProdPermSubgroup n) g
      rw [Subgroup.index_eq_card] at h1; rw [Nat.card_congr heq]; exact h1
    have hidx_lt : (H.subgroupOf (alternatingGroup (Fin n))).index <
        (Fintype.card (Fin n)).choose k := by
      rw [hHsub, Fintype.card_fin]
      exact lt_of_le_of_lt hidx_le (lt_of_le_of_lt (orbit_card_le_maxOrbit GI g) horb_lt)
    obtain ⟨S, hScard, hSstab⟩ :=
      dixon_mortimer_5_2B (by simpa using hn8) hk1 (by simpa using hk4) hHle hidx_lt
    refine ⟨S, hScard, fun σ hσ => ?_⟩
    have hmemH : σ.1 ∈ H'.map (alternatingGroup (Fin n)).subtype :=
      hSstab (mem_pointwiseStab.mpr ⟨σ.2, hσ⟩)
    obtain ⟨σ', hσ'mem, hσ'eq⟩ := Subgroup.mem_map.mp hmemH
    have : σ' = σ := Subtype.ext hσ'eq; subst this; exact hσ'mem
  obtain ⟨S₁, hS₁card, hS₁fix⟩ := hfactor ιL
  obtain ⟨S₂, hS₂card, hS₂fix⟩ := hfactor ιR
  let inlF : Fin n → Fin n ⊕ Fin n := Sum.inl
  let inrF : Fin n → Fin n ⊕ Fin n := Sum.inr
  let S : Finset (Fin n ⊕ Fin n) := S₁.image inlF ∪ S₂.image inrF
  have hS_card : S.card ≤ 2 * k := by
    dsimp only [S]
    have := Finset.card_union_le (S₁.image inlF) (S₂.image inrF)
    have := Finset.card_image_le (s := S₁) (f := inlF)
    have := Finset.card_image_le (s := S₂) (f := inrF); omega
  have hS_supp : IsObjSupport GI g S := by
    intro π hπ
    obtain ⟨⟨⟨σ, τ⟩, hσ, hτ⟩, rfl⟩ := (altProdEquiv n).surjective π
    have hσfix : ∀ i ∈ S₁, σ i = i := fun i hi =>
      Sum.inl.inj (hπ (Sum.inl i) (Finset.mem_union_left _ (Finset.mem_image_of_mem inlF hi)))
    have hτfix : ∀ j ∈ S₂, τ j = j := fun j hj =>
      Sum.inr.inj (hπ (Sum.inr j) (Finset.mem_union_right _ (Finset.mem_image_of_mem inrF hj)))
    have hdecomp : altProdEquiv n ⟨(σ, τ), hσ, hτ⟩ = ιL ⟨σ, hσ⟩ * ιR ⟨τ, hτ⟩ := by
      apply Subtype.ext; ext x; cases x <;> rfl
    change ((altProdEquiv n ⟨(σ, τ), hσ, hτ⟩ : altProdPermSubgroup n)) • g = g
    rw [hdecomp, mul_smul, hS₂fix ⟨τ, hτ⟩ hτfix, hS₁fix ⟨σ, hσ⟩ hσfix]
  exact (minSupp_le_card GI hS_supp).trans hS_card

/-- **Theorem 18**: Let `P_n : (Fin n × Fin n → K) → K` be a family of functions. Suppose
there exist `t : ℕ → ℕ` with `t n = O(n)` (`∃ c, ∀ n, t n ≤ c * n`) and for all `n ≥ 1`,
`M_n, N_n : Fin (t n) × Fin (t n) → K` such that `P (t n) M_n ≠ P (t n) N_n` and Duplicator
has a winning strategy for the `(Alt_{t n} × Alt_{t n}, n)`-bijection game on `(M_n, N_n)`.
Then there is no family of `Alt_n × Alt_n`-symmetric circuits `(C_n)` (simple or multiset-wire)
computing `P_n` of size `2^{o(n)}`. -/
theorem no_subexp_altProd_circuits_of_bijectionGame {B K : Type*}
    (interp : B → Multiset K → K)
    (P : ∀ n, (Fin n × Fin n → K) → K)
    {t : ℕ → ℕ} {c : ℕ} (ht : ∀ n, t n ≤ c * n)
    (hgame : ∀ n : ℕ, 1 ≤ n →
      ∃ M N : Fin (t n) × Fin (t n) → K,
        P (t n) M ≠ P (t n) N ∧
        Nonempty (DuplicatorStrategy
          (cosetBijections (matrixAltIndexedSet (t n)).G (Equiv.refl _)) n
          (canonicalWin (matrixAltIndexedSet (t n)) M N))) :
    ¬ ∃ (C : ∀ n, Circuit B (Fin n × Fin n) K),
        (∀ n, @Circuit.IsSymmetric (altProdSubgroup n) B (Fin n × Fin n) K _
          (subgroupMatrixAct (altProdSubgroup n)) (C n)) ∧
        (∀ n, (C n).Computes interp (P n)) ∧
        IsSubexp (fun n => (C n).size) := by
  rintro ⟨C, hsym, hcomp, hsize⟩
  have hsym' : ∀ n, (matrixAltIndexedSet n).IsCircuitSym (C n) := by
    intro n; let _ := (matrixAltIndexedSet n).act; intro π
    obtain ⟨p, rfl⟩ := (altProdEquiv n).surjective π
    obtain ⟨φ, hφ⟩ := hsym n p; refine ⟨φ, ?_⟩
    have hperm : (@MulAction.toPerm (matrixAltIndexedSet n).G _ _ (matrixAltIndexedSet n).act
        (altProdEquiv n p)) =
        (@MulAction.toPerm (altProdSubgroup n) _ _ (subgroupMatrixAct (altProdSubgroup n)) p) :=
      Equiv.ext fun ij => matrixAltIndexedSet_smul n p ij
    rw [hperm]; exact hφ
  have hrig_ex : ∀ n, ∃ C' : MultiCircuit B (Fin n × Fin n) K,
      C'.IsRigid ∧
      (matrixAltIndexedSet n).IsMultiSym C' ∧
      C'.size ≤ (C n).size ∧
      C'.Computes interp (P n) := by
    intro n
    let _ := (matrixAltIndexedSet n).act
    obtain ⟨C', hrig, hsymC', hsz, heval⟩ :=
      (C n).exists_rigid_equiv (G := (matrixAltIndexedSet n).G) (hsym' n)
    exact ⟨C', hrig, hsymC', hsz, fun M => (heval interp M).trans (hcomp n M)⟩
  choose C' hrig' hsymC' hsz' hcomp' using hrig_ex
  have horb' : IsSubexp fun n =>
      maxOrbit ((C' n).gateIndexedSet (matrixAltIndexedSet n) (hsymC' n) (hrig' n)) := by
    intro ε hε
    filter_upwards [hsize ε hε] with n hn
    have hle : maxOrbit ((C' n).gateIndexedSet (matrixAltIndexedSet n) (hsymC' n) (hrig' n)) ≤
        (C n).size := (maxOrbit_le_card _).trans (hsz' n)
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hn
  have hsupp' : IsSublinear fun n =>
      maxSupp ((C' n).gateIndexedSet (matrixAltIndexedSet n) (hsymC' n) (hrig' n)) :=
    maxSupp_isLittleO_of_maxOrbit_altProd C' hsymC' hrig' horb'
  have hcpos : (0 : ℝ) < (4 * (c + 1) : ℝ) := by positivity
  have hev := hsupp' (1 / (4 * (c + 1) : ℝ)) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  set k : ℕ := max (2 * M₀) 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have h2k1 : 1 ≤ 2 * k := by omega
  obtain ⟨M, N, hPne, hstrat⟩ := hgame (2 * k) h2k1
  have hsupp_le_k : maxSupp ((C' (t (2 * k))).gateIndexedSet (matrixAltIndexedSet (t (2 * k)))
      (hsymC' (t (2 * k))) (hrig' (t (2 * k)))) ≤ k := by
    by_cases htm : t (2 * k) < M₀
    · refine Finset.sup_le fun g _ => ?_
      have htriv := minSupp_le_card ((C' (t (2 * k))).gateIndexedSet
        (matrixAltIndexedSet (t (2 * k))) (hsymC' (t (2 * k))) (hrig' (t (2 * k))))
        (isObjSupport_univ _ g)
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at htriv
      omega
    · have hge : M₀ ≤ t (2 * k) := not_lt.mp htm
      have hreal := hM₀ (t (2 * k)) hge
      have ht_le : (t (2 * k) : ℝ) ≤ (c : ℝ) * ((2 * k : ℕ) : ℝ) := by
        exact_mod_cast ht (2 * k)
      have hlt_k : (maxSupp ((C' (t (2 * k))).gateIndexedSet (matrixAltIndexedSet (t (2 * k)))
          (hsymC' (t (2 * k))) (hrig' (t (2 * k)))) : ℝ) ≤ (k : ℝ) := by
        have h1 : (1 / (4 * (c + 1) : ℝ)) * (t (2 * k) : ℝ) ≤ (k : ℝ) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hcpos]
          push_cast at ht_le
          nlinarith
        exact hreal.trans h1
      exact_mod_cast hlt_k
  have heq := eval_eq_of_duplicatorWins (matrixAltIndexedSet (t (2 * k))) (C' (t (2 * k)))
    interp (hsymC' (t (2 * k))) (hrig' (t (2 * k))) hsupp_le_k M N hstrat
  rw [hcomp' (t (2 * k)) M, hcomp' (t (2 * k)) N] at heq
  exact hPne heq

end

end Papers.lipics_itcs_2022_52

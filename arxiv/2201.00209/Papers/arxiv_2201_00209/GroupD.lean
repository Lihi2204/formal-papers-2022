module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "Cobordism
   invariants for knots with two indices", arXiv:2201.00209, https://arxiv.org/abs/2201.00209.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Data.Fintype.Defs
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# The Eight-Generator Knot Invariant Group `D`

This module formalizes the group `D` introduced in Section 2 of Manturov's paper
*Cobordism invariants for knots with two indices* (`arXiv:2201.00209`).

## Main declarations

* `Papers.arxiv_2201_00209.Gen8`: the eight generators `a, b, a', b', A, B, A', B'`, with
  `Gen8.isCapital` and `Gen8.flipPrime`.
* `Papers.arxiv_2201_00209.groupDRels` and `Papers.arxiv_2201_00209.GroupD`: the finitely
  presented group `D` encoding the Reidemeister II and Reidemeister III moves on two-parity
  Gauss words.
* `Papers.arxiv_2201_00209.coxeterI2MulEquivDihedral4`: the explicit isomorphism between the
  rank-2 Coxeter group `(CoxeterMatrix.I 2).Group` and `DihedralGroup 4`.
* `Papers.arxiv_2201_00209.mulEquivCoxeterProd` and
  `Papers.arxiv_2201_00209.mulEquivDihedralProd`: explicit group isomorphisms
  `D ≃* (CoxeterMatrix.I 2).Group × (CoxeterMatrix.I 2).Group` and
  `D ≃* DihedralGroup 4 × DihedralGroup 4`, yielding `Nat.card GroupD = 64`.
* `Papers.arxiv_2201_00209.phi`, `Papers.arxiv_2201_00209.psi`,
  `Papers.arxiv_2201_00209.chi`: the commuting involutive automorphisms of `D` arising from
  moving the basepoint across a chord of index `c` or `C` in `c`-even knots.

## Source correspondence

* Section 2.1 (Reidemeister moves and group relations): `Gen8`, `groupDRels`, `GroupD`, and the
  defining relation lemmas (`gen_mul_gen`, `commute_of_isCapital_ne`, `a_mul_b_eq_b'_mul_a`, etc.).
  In the informal display of Section 2.1, `BA = AB' = AB' = B'A'` repeats `AB'` in place of
  `A'B`; the full presentation in Section 2.2 gives `BA = AB' = A'B = B'A'`, which is formalized
  verbatim (and `BA = A'B` is already entailed by the other relations).
* Section 2.2 (Simplifying the group): `a'_eq_b_mul_a_mul_b`, `b'_eq_a_mul_b_mul_a`,
  `A'_eq_B_mul_A_mul_B`, `B'_eq_A_mul_B_mul_A`, `a_mul_b_pow_four`, `A_mul_B_pow_four`,
  `liftHomOfReduced`, and `mulEquivCoxeterProd`.
* Section 2.3 (Compact knots, second theorem): `phi`, `psi`, `chi`, `phi_sq`, `psi_sq`,
  `phi_comm_psi`, `chi_eq_phi_mul_psi`, `chi_eq_psi_mul_phi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_00209

open scoped commutatorElement

/-! ### Generators -/

/-- The eight generators `a, b, a', b', A, B, A', B'` of the knot-invariant group `D`.
Small letters correspond to undercrossing chord ends and capital letters to overcrossing chord
ends, for chords of nontrivial indices `a` and `b`. -/
inductive Gen8 : Type
  | a
  | b
  | a'
  | b'
  | A
  | B
  | A'
  | B'
  deriving DecidableEq, Repr

namespace Gen8

/-- `Gen8` is finite with eight elements. -/
instance : Fintype Gen8 :=
  ⟨⟨([Gen8.a, .b, .a', .b', .A, .B, .A', .B'] : List Gen8), by decide⟩,
    fun x => by cases x <;> simp⟩

/-- There are exactly eight generators in `Gen8`. -/
@[simp]
theorem card_eq : Fintype.card Gen8 = 8 := by rfl

/-- Whether a generator is a capital letter (`A, B, A', B'`), representing an overcrossing end. -/
@[expose] def isCapital : Gen8 → Bool
  | .a | .b | .a' | .b' => false
  | .A | .B | .A' | .B' => true

/-- `a` is a small generator. -/
@[simp] theorem isCapital_a : isCapital .a = false := rfl
/-- `b` is a small generator. -/
@[simp] theorem isCapital_b : isCapital .b = false := rfl
/-- `a'` is a small generator. -/
@[simp] theorem isCapital_a' : isCapital .a' = false := rfl
/-- `b'` is a small generator. -/
@[simp] theorem isCapital_b' : isCapital .b' = false := rfl
/-- `A` is a capital generator. -/
@[simp] theorem isCapital_A : isCapital .A = true := rfl
/-- `B` is a capital generator. -/
@[simp] theorem isCapital_B : isCapital .B = true := rfl
/-- `A'` is a capital generator. -/
@[simp] theorem isCapital_A' : isCapital .A' = true := rfl
/-- `B'` is a capital generator. -/
@[simp] theorem isCapital_B' : isCapital .B' = true := rfl

/-- Swap each generator with its primed counterpart (`a ↔ a'`, `b ↔ b'`, `A ↔ A'`, `B ↔ B'`). -/
@[expose] def flipPrime : Gen8 → Gen8
  | .a => .a'
  | .b => .b'
  | .a' => .a
  | .b' => .b
  | .A => .A'
  | .B => .B'
  | .A' => .A
  | .B' => .B

/-- Flipping the prime on `a` gives `a'`. -/
@[simp] theorem flipPrime_a : flipPrime .a = .a' := rfl
/-- Flipping the prime on `b` gives `b'`. -/
@[simp] theorem flipPrime_b : flipPrime .b = .b' := rfl
/-- Flipping the prime on `a'` gives `a`. -/
@[simp] theorem flipPrime_a' : flipPrime .a' = .a := rfl
/-- Flipping the prime on `b'` gives `b`. -/
@[simp] theorem flipPrime_b' : flipPrime .b' = .b := rfl
/-- Flipping the prime on `A` gives `A'`. -/
@[simp] theorem flipPrime_A : flipPrime .A = .A' := rfl
/-- Flipping the prime on `B` gives `B'`. -/
@[simp] theorem flipPrime_B : flipPrime .B = .B' := rfl
/-- Flipping the prime on `A'` gives `A`. -/
@[simp] theorem flipPrime_A' : flipPrime .A' = .A := rfl
/-- Flipping the prime on `B'` gives `B`. -/
@[simp] theorem flipPrime_B' : flipPrime .B' = .B := rfl

/-- Flipping the prime twice is the identity. -/
@[simp]
theorem flipPrime_flipPrime (x : Gen8) : x.flipPrime.flipPrime = x := by
  cases x <;> rfl

/-- `Gen8.flipPrime` is an involution. -/
theorem flipPrime_involutive : Function.Involutive flipPrime :=
  flipPrime_flipPrime

/-- Flipping the prime preserves whether a generator is capital. -/
@[simp]
theorem isCapital_flipPrime (x : Gen8) : x.flipPrime.isCapital = x.isCapital := by
  cases x <;> rfl

end Gen8

/-! ### Defining relations and the presented group `D` -/

/-- The Reidemeister II involution relations `x * x = 1` for every generator `x : Gen8`. -/
@[expose] def r2Rels : Set (FreeGroup Gen8) :=
  Set.range fun x : Gen8 => FreeGroup.of x * FreeGroup.of x

/-- The Reidemeister III Case II commutator relations among generators of the same knot index. -/
@[expose] def r3CaseIIRels : Set (FreeGroup Gen8) :=
  { r | ∃ p ∈ ([ (.a, .a'), (.A, .A'), (.a, .A), (.a, .A'), (.a', .A), (.a', .A'),
      (.b, .b'), (.B, .B'), (.b, .B), (.b, .B'), (.b', .B), (.b', .B') ] :
      List (Gen8 × Gen8)),
    r = ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆ }

/-- The Reidemeister III Case III.a commutator relations between small and capital generators of
distinct knot indices. -/
@[expose] def r3CaseIIIaRels : Set (FreeGroup Gen8) :=
  { r | ∃ p ∈ ([ (.a, .B), (.a, .B'), (.a', .B), (.a', .B'),
      (.b, .A), (.b, .A'), (.b', .A), (.b', .A') ] : List (Gen8 × Gen8)),
    r = ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆ }

/-- The Reidemeister III Case III.b prime-flipping braid relations for pairs of small or pairs of
capital generators of distinct knot indices. -/
@[expose] def r3CaseIIIbRels : Set (FreeGroup Gen8) :=
  { r | ∃ q ∈ ([ (.a, .b, .b', .a), (.a, .b, .b, .a'), (.a, .b, .a', .b'),
      (.b, .a, .a, .b'), (.b, .a, .a', .b), (.b, .a, .b', .a'),
      (.A, .B, .B', .A), (.A, .B, .B, .A'), (.A, .B, .A', .B'),
      (.B, .A, .A, .B'), (.B, .A, .A', .B), (.B, .A, .B', .A') ] :
      List (Gen8 × Gen8 × Gen8 × Gen8)),
    r = FreeGroup.of q.1 * FreeGroup.of q.2.1 *
      (FreeGroup.of q.2.2.1 * FreeGroup.of q.2.2.2)⁻¹ }

/-- The complete set of defining relators of the group `D`. -/
@[expose] def groupDRels : Set (FreeGroup Gen8) :=
  r2Rels ∪ r3CaseIIRels ∪ r3CaseIIIaRels ∪ r3CaseIIIbRels

/-- The eight-generator knot-invariant group `D`, presented on `Gen8` modulo `groupDRels`. -/
def GroupD : Type :=
  PresentedGroup groupDRels
  deriving Group

/-- `GroupD` is inhabited by its identity element. -/
instance : Inhabited GroupD := ⟨1⟩

/-- Definitional unfolding lemma for `GroupD`. -/
theorem GroupD_def : GroupD = PresentedGroup groupDRels := by rfl

/-- The canonical quotient homomorphism from `FreeGroup Gen8` to `GroupD`. -/
def mk : FreeGroup Gen8 →* GroupD :=
  PresentedGroup.mk groupDRels

/-- The canonical homomorphism `mk : FreeGroup Gen8 →* GroupD` is surjective. -/
theorem mk_surjective : Function.Surjective mk :=
  PresentedGroup.mk_surjective groupDRels

/-- The image in `GroupD` of a generator `x : Gen8`. -/
def gen (x : Gen8) : GroupD :=
  mk (FreeGroup.of x)

/-- Definitional unfolding lemma for `gen`. -/
theorem gen_def (x : Gen8) : gen x = mk (FreeGroup.of x) := by rfl

/-- Evaluating `mk` on a free-group generator yields `gen x`. -/
@[simp]
theorem mk_of (x : Gen8) : mk (FreeGroup.of x) = gen x := by rfl

/-- Any element of `groupDRels` maps to `1` in `GroupD`. -/
theorem mk_one_of_mem {w : FreeGroup Gen8} (hw : w ∈ groupDRels) : mk w = 1 :=
  PresentedGroup.one_of_mem hw

/-- Induction principle for `GroupD` via representatives in `FreeGroup Gen8`. -/
@[induction_eliminator]
theorem GroupD.induction_on {C : GroupD → Prop} (g : GroupD)
    (h : ∀ w : FreeGroup Gen8, C (mk w)) : C g :=
  PresentedGroup.induction_on g h

/-- The eight generators `gen x` generate `GroupD`. -/
theorem closure_range_gen : Subgroup.closure (Set.range gen) = ⊤ :=
  PresentedGroup.closure_range_of groupDRels

/-- Two group homomorphisms out of `GroupD` agree if they agree on all eight generators. -/
@[ext]
theorem GroupD.hom_ext {G : Type*} [Group G] {f g : GroupD →* G}
    (h : ∀ x : Gen8, f (gen x) = g (gen x)) : f = g :=
  PresentedGroup.ext h

/-- Two automorphisms of `GroupD` agree if they agree on all eight generators. -/
theorem GroupD.mulAut_ext {f g : MulAut GroupD}
    (h : ∀ x : Gen8, f (gen x) = g (gen x)) : f = g :=
  MulEquiv.toMonoidHom_injective (GroupD.hom_ext h)

/-- Universal property of `GroupD`: a map `f : Gen8 → G` satisfying all relators in `groupDRels`
extends to a group homomorphism `GroupD →* G`. -/
def liftHom {G : Type*} [Group G] (f : Gen8 → G)
    (hf : ∀ r ∈ groupDRels, FreeGroup.lift f r = 1) : GroupD →* G :=
  PresentedGroup.toGroup hf

/-- `liftHom` agrees with `f` on every generator. -/
@[simp]
theorem liftHom_gen {G : Type*} [Group G] (f : Gen8 → G)
    (hf : ∀ r ∈ groupDRels, FreeGroup.lift f r = 1) (x : Gen8) :
    liftHom f hf (gen x) = f x :=
  PresentedGroup.toGroup.of hf

/-- `liftHom` is the unique homomorphism extending `f`. -/
theorem liftHom_unique {G : Type*} [Group G] (f : Gen8 → G)
    (hf : ∀ r ∈ groupDRels, FreeGroup.lift f r = 1) (g : GroupD →* G)
    (hg : ∀ x : Gen8, g (gen x) = f x) : g = liftHom f hf :=
  GroupD.hom_ext fun x => (hg x).trans (liftHom_gen f hf x).symm

/-- Extend images `fa, fb, fA, fB` of `a, b, A, B` to all eight generators by
`a' = b * a * b`, `b' = a * b * a`, `A' = B * A * B`, `B' = A * B * A`. -/
@[expose] def reducedGenMap {G : Type*} [Mul G] (fa fb fA fB : G) : Gen8 → G
  | .a => fa
  | .b => fb
  | .a' => fb * fa * fb
  | .b' => fa * fb * fa
  | .A => fA
  | .B => fB
  | .A' => fB * fA * fB
  | .B' => fA * fB * fA

/-- `reducedGenMap` sends `.a` to `fa`. -/
@[simp] theorem reducedGenMap_a {G : Type*} [Mul G] (fa fb fA fB : G) :
    reducedGenMap fa fb fA fB .a = fa := rfl
/-- `reducedGenMap` sends `.b` to `fb`. -/
@[simp] theorem reducedGenMap_b {G : Type*} [Mul G] (fa fb fA fB : G) :
    reducedGenMap fa fb fA fB .b = fb := rfl
/-- `reducedGenMap` sends `.a'` to `fb * fa * fb`. -/
@[simp] theorem reducedGenMap_a' {G : Type*} [Mul G] (fa fb fA fB : G) :
    reducedGenMap fa fb fA fB .a' = fb * fa * fb := rfl
/-- `reducedGenMap` sends `.b'` to `fa * fb * fa`. -/
@[simp] theorem reducedGenMap_b' {G : Type*} [Mul G] (fa fb fA fB : G) :
    reducedGenMap fa fb fA fB .b' = fa * fb * fa := rfl
/-- `reducedGenMap` sends `.A` to `fA`. -/
@[simp] theorem reducedGenMap_A {G : Type*} [Mul G] (fa fb fA fB : G) :
    reducedGenMap fa fb fA fB .A = fA := rfl
/-- `reducedGenMap` sends `.B` to `fB`. -/
@[simp] theorem reducedGenMap_B {G : Type*} [Mul G] (fa fb fA fB : G) :
    reducedGenMap fa fb fA fB .B = fB := rfl
/-- `reducedGenMap` sends `.A'` to `fB * fA * fB`. -/
@[simp] theorem reducedGenMap_A' {G : Type*} [Mul G] (fa fb fA fB : G) :
    reducedGenMap fa fb fA fB .A' = fB * fA * fB := rfl
/-- `reducedGenMap` sends `.B'` to `fA * fB * fA`. -/
@[simp] theorem reducedGenMap_B' {G : Type*} [Mul G] (fa fb fA fB : G) :
    reducedGenMap fa fb fA fB .B' = fA * fB * fA := rfl

private lemma dihedralPair_rel_helper {G : Type*} [Group G] {u v : G}
    (hu : u * u = 1) (hv : v * v = 1) (huv : (u * v) ^ 4 = 1) :
    ((v * u * v) * (v * u * v) = 1) ∧
    ((u * v * u) * (u * v * u) = 1) ∧
    Commute u (v * u * v) ∧
    Commute v (u * v * u) ∧
    u * v = (u * v * u) * u ∧
    u * v = v * (v * u * v) ∧
    u * v = (v * u * v) * (u * v * u) ∧
    v * u = u * (u * v * u) ∧
    v * u = (v * u * v) * v ∧
    v * u = (u * v * u) * (v * u * v) := by
  have hvu4 : (v * u) ^ 4 = 1 := by
    have hinv : (u * v)⁻¹ = v * u := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hv, inv_eq_of_mul_eq_one_right hu]
    rw [← hinv, inv_pow, huv, inv_one]
  have hsq : (u * v) ^ 2 = (v * u) ^ 2 := by
    have hinv : ((u * v) ^ 2)⁻¹ = (v * u) ^ 2 := by
      rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_right hv, inv_eq_of_mul_eq_one_right hu]
    rw [← hinv, eq_inv_iff_mul_eq_one, ← pow_add, show (2 : ℕ) + 2 = 4 from rfl, huv]
  have h3uv : (u * v) ^ 3 = v * u := by
    have hinv : (u * v)⁻¹ = v * u := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hv, inv_eq_of_mul_eq_one_right hu]
    rw [← hinv, eq_inv_iff_mul_eq_one, ← pow_succ, huv]
  have h3vu : (v * u) ^ 3 = u * v := by
    have hinv : (v * u)⁻¹ = u * v := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hu, inv_eq_of_mul_eq_one_right hv]
    rw [← hinv, eq_inv_iff_mul_eq_one, ← pow_succ, hvu4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (v * u * v) * (v * u * v)
        = v * u * (v * v) * u * v := by simp only [mul_assoc]
    _ = v * (u * u) * v := by rw [hv, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hu, mul_one, hv]
  · calc (u * v * u) * (u * v * u)
        = u * v * (u * u) * v * u := by simp only [mul_assoc]
    _ = u * (v * v) * u := by rw [hu, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hv, mul_one, hu]
  · rw [commute_iff_eq]
    simpa only [pow_two, mul_assoc] using hsq
  · rw [commute_iff_eq]
    simpa only [pow_two, mul_assoc] using hsq.symm
  · rw [mul_assoc (u * v), hu, mul_one]
  · calc u * v = (v * v) * u * v := by rw [hv, one_mul]
      _ = v * (v * u * v) := by simp only [mul_assoc]
  · have h : (v * u * v) * (u * v * u) = (v * u) ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h, h3vu]
  · calc v * u = (u * u) * v * u := by rw [hu, one_mul]
      _ = u * (u * v * u) := by simp only [mul_assoc]
  · rw [mul_assoc (v * u), hv, mul_one]
  · have h : (u * v * u) * (v * u * v) = (u * v) ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h, h3uv]

/-- Four elements `fa, fb, fA, fB` satisfying the reduced dihedral-product relations satisfy all
defining relators of `groupDRels` under `reducedGenMap`. -/
theorem reducedGenMap_respects_groupDRels {G : Type*} [Group G] {fa fb fA fB : G}
    (hfa : fa * fa = 1) (hfb : fb * fb = 1) (hfab : (fa * fb) ^ 4 = 1)
    (hfA : fA * fA = 1) (hfB : fB * fB = 1) (hfAB : (fA * fB) ^ 4 = 1)
    (hc1 : Commute fa fA) (hc2 : Commute fa fB)
    (hc3 : Commute fb fA) (hc4 : Commute fb fB) :
    ∀ r ∈ groupDRels, FreeGroup.lift (reducedGenMap fa fb fA fB) r = 1 := by
  have hs := dihedralPair_rel_helper hfa hfb hfab
  have hc := dihedralPair_rel_helper hfA hfB hfAB
  have hcommSC : ∀ x y : Gen8, x.isCapital = false → y.isCapital = true →
      Commute (reducedGenMap fa fb fA fB x) (reducedGenMap fa fb fA fB y) := by
    intro x y hx hy
    have hc1' : Commute fa (fB * fA * fB) := (hc2.mul_right hc1).mul_right hc2
    have hc2' : Commute fa (fA * fB * fA) := (hc1.mul_right hc2).mul_right hc1
    have hc3' : Commute fb (fB * fA * fB) := (hc4.mul_right hc3).mul_right hc4
    have hc4' : Commute fb (fA * fB * fA) := (hc3.mul_right hc4).mul_right hc3
    cases x <;> cases y <;>
      simp only [Gen8.isCapital_a, Gen8.isCapital_b, Gen8.isCapital_a', Gen8.isCapital_b',
        Gen8.isCapital_A, Gen8.isCapital_B, Gen8.isCapital_A', Gen8.isCapital_B',
        reducedGenMap] at hx hy ⊢
    all_goals first
      | exact absurd hx (by decide)
      | exact absurd hy (by decide)
      | exact hc1
      | exact hc2
      | exact hc1'
      | exact hc2'
      | exact hc3
      | exact hc4
      | exact hc3'
      | exact hc4'
      | exact (hc3.mul_left hc1).mul_left hc3
      | exact (hc4.mul_left hc2).mul_left hc4
      | exact (hc3'.mul_left hc1').mul_left hc3'
      | exact (hc4'.mul_left hc2').mul_left hc4'
      | exact (hc1.mul_left hc3).mul_left hc1
      | exact (hc2.mul_left hc4).mul_left hc2
      | exact (hc1'.mul_left hc3').mul_left hc1'
      | exact (hc2'.mul_left hc4').mul_left hc2'
  intro r hr
  rcases hr with ((hr | hr) | hr) | hr
  · rcases hr with ⟨x, rfl⟩
    rw [map_mul, FreeGroup.lift_apply_of]
    cases x <;> simp only [reducedGenMap_a, reducedGenMap_b, reducedGenMap_a', reducedGenMap_b',
      reducedGenMap_A, reducedGenMap_B, reducedGenMap_A', reducedGenMap_B']
    · exact hfa
    · exact hfb
    · exact hs.1
    · exact hs.2.1
    · exact hfA
    · exact hfB
    · exact hc.1
    · exact hc.2.1
  · rcases hr with ⟨⟨x, y⟩, hmem, rfl⟩
    rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_mul_comm]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h
    · exact hs.2.2.1.eq
    · exact hc.2.2.1.eq
    · exact (hcommSC .a .A rfl rfl).eq
    · exact (hcommSC .a .A' rfl rfl).eq
    · exact (hcommSC .a' .A rfl rfl).eq
    · exact (hcommSC .a' .A' rfl rfl).eq
    · exact hs.2.2.2.1.eq
    · exact hc.2.2.2.1.eq
    · exact (hcommSC .b .B rfl rfl).eq
    · exact (hcommSC .b .B' rfl rfl).eq
    · exact (hcommSC .b' .B rfl rfl).eq
    · exact (hcommSC .b' .B' rfl rfl).eq
  · rcases hr with ⟨⟨x, y⟩, hmem, rfl⟩
    rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_mul_comm]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h <;> cases h
    · exact (hcommSC .a .B rfl rfl).eq
    · exact (hcommSC .a .B' rfl rfl).eq
    · exact (hcommSC .a' .B rfl rfl).eq
    · exact (hcommSC .a' .B' rfl rfl).eq
    · exact (hcommSC .b .A rfl rfl).eq
    · exact (hcommSC .b .A' rfl rfl).eq
    · exact (hcommSC .b' .A rfl rfl).eq
    · exact (hcommSC .b' .A' rfl rfl).eq
  · rcases hr with ⟨⟨x₁, x₂, y₁, y₂⟩, hmem, rfl⟩
    rw [map_mul, map_inv, map_mul, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, mul_inv_eq_one]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
    · exact hs.2.2.2.2.1
    · exact hs.2.2.2.2.2.1
    · exact hs.2.2.2.2.2.2.1
    · exact hs.2.2.2.2.2.2.2.1
    · exact hs.2.2.2.2.2.2.2.2.1
    · exact hs.2.2.2.2.2.2.2.2.2
    · exact hc.2.2.2.2.1
    · exact hc.2.2.2.2.2.1
    · exact hc.2.2.2.2.2.2.1
    · exact hc.2.2.2.2.2.2.2.1
    · exact hc.2.2.2.2.2.2.2.2.1
    · exact hc.2.2.2.2.2.2.2.2.2

/-- Construct a homomorphism `GroupD →* G` from four elements representing `a, b, A, B` that
satisfy the reduced dihedral-product relations. -/
def liftHomOfReduced {G : Type*} [Group G] {fa fb fA fB : G}
    (hfa : fa * fa = 1) (hfb : fb * fb = 1) (hfab : (fa * fb) ^ 4 = 1)
    (hfA : fA * fA = 1) (hfB : fB * fB = 1) (hfAB : (fA * fB) ^ 4 = 1)
    (hc1 : Commute fa fA) (hc2 : Commute fa fB)
    (hc3 : Commute fb fA) (hc4 : Commute fb fB) : GroupD →* G :=
  liftHom (reducedGenMap fa fb fA fB)
    (reducedGenMap_respects_groupDRels hfa hfb hfab hfA hfB hfAB hc1 hc2 hc3 hc4)

/-- Evaluating `liftHomOfReduced` on any generator gives `reducedGenMap`. -/
@[simp]
theorem liftHomOfReduced_gen {G : Type*} [Group G] {fa fb fA fB : G}
    (hfa : fa * fa = 1) (hfb : fb * fb = 1) (hfab : (fa * fb) ^ 4 = 1)
    (hfA : fA * fA = 1) (hfB : fB * fB = 1) (hfAB : (fA * fB) ^ 4 = 1)
    (hc1 : Commute fa fA) (hc2 : Commute fa fB)
    (hc3 : Commute fb fA) (hc4 : Commute fb fB) (x : Gen8) :
    liftHomOfReduced hfa hfb hfab hfA hfB hfAB hc1 hc2 hc3 hc4 (gen x) =
      reducedGenMap fa fb fA fB x :=
  liftHom_gen _ _ x

/-! ### Defining relations and reduced identities in `GroupD` -/

/-- Every generator of `GroupD` squares to `1` (`x * x = 1`). -/
@[simp]
theorem gen_mul_gen (x : Gen8) : gen x * gen x = 1 := by
  rw [← mk_of, ← map_mul]
  exact mk_one_of_mem (Or.inl (Or.inl (Or.inl ⟨x, rfl⟩)))

/-- Every generator of `GroupD` satisfies `x ^ 2 = 1`. -/
@[simp]
theorem gen_sq (x : Gen8) : gen x ^ 2 = 1 := by
  rw [pow_two, gen_mul_gen]

/-- Every generator of `GroupD` is its own inverse. -/
@[simp]
theorem inv_gen (x : Gen8) : (gen x)⁻¹ = gen x :=
  (eq_inv_of_mul_eq_one_right (gen_mul_gen x)).symm

/-- Right-canceling a generator appearing twice consecutively. -/
@[simp]
theorem gen_mul_cancel_right (g : GroupD) (x : Gen8) : g * gen x * gen x = g := by
  rw [mul_assoc, gen_mul_gen, mul_one]

/-- Left-canceling a generator appearing twice consecutively. -/
@[simp]
theorem gen_mul_cancel_left (x : Gen8) (g : GroupD) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, gen_mul_gen, one_mul]

private lemma commute_of_commRel_mem {x y : Gen8}
    (hmem : ⁅FreeGroup.of x, FreeGroup.of y⁆ ∈ groupDRels) : Commute (gen x) (gen y) := by
  rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm]
  simpa only [← mk_of, ← map_commutatorElement] using mk_one_of_mem hmem

/-- `a` and `a'` commute in `GroupD`. -/
theorem commute_a_a' : Commute (gen .a) (gen .a') :=
  commute_of_commRel_mem (Or.inl (Or.inl (Or.inr ⟨(.a, .a'), by simp, rfl⟩)))

/-- `b` and `b'` commute in `GroupD`. -/
theorem commute_b_b' : Commute (gen .b) (gen .b') :=
  commute_of_commRel_mem (Or.inl (Or.inl (Or.inr ⟨(.b, .b'), by simp, rfl⟩)))

/-- `A` and `A'` commute in `GroupD`. -/
theorem commute_A_A' : Commute (gen .A) (gen .A') :=
  commute_of_commRel_mem (Or.inl (Or.inl (Or.inr ⟨(.A, .A'), by simp, rfl⟩)))

/-- `B` and `B'` commute in `GroupD`. -/
theorem commute_B_B' : Commute (gen .B) (gen .B') :=
  commute_of_commRel_mem (Or.inl (Or.inl (Or.inr ⟨(.B, .B'), by simp, rfl⟩)))

private lemma commute_II_of_mem {x y : Gen8}
    (h : (x, y) ∈ ([(.a, .a'), (.A, .A'), (.a, .A), (.a, .A'), (.a', .A), (.a', .A'),
      (.b, .b'), (.B, .B'), (.b, .B), (.b, .B'), (.b', .B), (.b', .B')] :
      List (Gen8 × Gen8))) : Commute (gen x) (gen y) :=
  commute_of_commRel_mem (Or.inl (Or.inl (Or.inr ⟨(x, y), h, rfl⟩)))

private lemma commute_IIIa_of_mem {x y : Gen8}
    (h : (x, y) ∈ ([(.a, .B), (.a, .B'), (.a', .B), (.a', .B'),
      (.b, .A), (.b, .A'), (.b', .A), (.b', .A')] : List (Gen8 × Gen8))) :
    Commute (gen x) (gen y) :=
  commute_of_commRel_mem (Or.inl (Or.inr ⟨(x, y), h, rfl⟩))

/-- `a` and `A` commute in `GroupD`. -/
theorem commute_a_A : Commute (gen .a) (gen .A) := commute_II_of_mem (by decide)
/-- `a` and `A'` commute in `GroupD`. -/
theorem commute_a_A' : Commute (gen .a) (gen .A') := commute_II_of_mem (by decide)
/-- `a'` and `A` commute in `GroupD`. -/
theorem commute_a'_A : Commute (gen .a') (gen .A) := commute_II_of_mem (by decide)
/-- `a'` and `A'` commute in `GroupD`. -/
theorem commute_a'_A' : Commute (gen .a') (gen .A') := commute_II_of_mem (by decide)
/-- `b` and `B` commute in `GroupD`. -/
theorem commute_b_B : Commute (gen .b) (gen .B) := commute_II_of_mem (by decide)
/-- `b` and `B'` commute in `GroupD`. -/
theorem commute_b_B' : Commute (gen .b) (gen .B') := commute_II_of_mem (by decide)
/-- `b'` and `B` commute in `GroupD`. -/
theorem commute_b'_B : Commute (gen .b') (gen .B) := commute_II_of_mem (by decide)
/-- `b'` and `B'` commute in `GroupD`. -/
theorem commute_b'_B' : Commute (gen .b') (gen .B') := commute_II_of_mem (by decide)
/-- `a` and `B` commute in `GroupD`. -/
theorem commute_a_B : Commute (gen .a) (gen .B) := commute_IIIa_of_mem (by decide)
/-- `a` and `B'` commute in `GroupD`. -/
theorem commute_a_B' : Commute (gen .a) (gen .B') := commute_IIIa_of_mem (by decide)
/-- `a'` and `B` commute in `GroupD`. -/
theorem commute_a'_B : Commute (gen .a') (gen .B) := commute_IIIa_of_mem (by decide)
/-- `a'` and `B'` commute in `GroupD`. -/
theorem commute_a'_B' : Commute (gen .a') (gen .B') := commute_IIIa_of_mem (by decide)
/-- `b` and `A` commute in `GroupD`. -/
theorem commute_b_A : Commute (gen .b) (gen .A) := commute_IIIa_of_mem (by decide)
/-- `b` and `A'` commute in `GroupD`. -/
theorem commute_b_A' : Commute (gen .b) (gen .A') := commute_IIIa_of_mem (by decide)
/-- `b'` and `A` commute in `GroupD`. -/
theorem commute_b'_A : Commute (gen .b') (gen .A) := commute_IIIa_of_mem (by decide)
/-- `b'` and `A'` commute in `GroupD`. -/
theorem commute_b'_A' : Commute (gen .b') (gen .A') := commute_IIIa_of_mem (by decide)

private lemma commute_small_cap {x y : Gen8} (hx : x.isCapital = false)
    (hy : y.isCapital = true) : Commute (gen x) (gen y) := by
  have h1 : x = .a ∨ x = .b ∨ x = .a' ∨ x = .b' :=
    (by decide : ∀ g : Gen8, g.isCapital = false →
      g = .a ∨ g = .b ∨ g = .a' ∨ g = .b') x hx
  have h2 : y = .A ∨ y = .B ∨ y = .A' ∨ y = .B' :=
    (by decide : ∀ g : Gen8, g.isCapital = true →
      g = .A ∨ g = .B ∨ g = .A' ∨ g = .B') y hy
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  · exact commute_a_A
  · exact commute_a_B
  · exact commute_a_A'
  · exact commute_a_B'
  · exact commute_b_A
  · exact commute_b_B
  · exact commute_b_A'
  · exact commute_b_B'
  · exact commute_a'_A
  · exact commute_a'_B
  · exact commute_a'_A'
  · exact commute_a'_B'
  · exact commute_b'_A
  · exact commute_b'_B
  · exact commute_b'_A'
  · exact commute_b'_B'

/-- Any small generator commutes with any capital generator in `GroupD`. -/
theorem commute_of_isCapital_ne {x y : Gen8} (h : x.isCapital ≠ y.isCapital) :
    Commute (gen x) (gen y) := by
  cases hx : x.isCapital <;> cases hy : y.isCapital
  · exact absurd (hx.trans hy.symm) h
  · exact commute_small_cap hx hy
  · exact (commute_small_cap hy hx).symm
  · exact absurd (hx.trans hy.symm) h

private lemma eq_of_eqWordRel_mem {x₁ x₂ y₁ y₂ : Gen8}
    (hmem : FreeGroup.of x₁ * FreeGroup.of x₂ *
      (FreeGroup.of y₁ * FreeGroup.of y₂)⁻¹ ∈ groupDRels) :
    gen x₁ * gen x₂ = gen y₁ * gen y₂ := by
  apply eq_of_mul_inv_eq_one
  simpa only [← mk_of, ← map_mul, ← map_inv] using mk_one_of_mem hmem

/-- `a * b = b' * a` in `GroupD`. -/
theorem a_mul_b_eq_b'_mul_a : gen .a * gen .b = gen .b' * gen .a :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.a, .b, .b', .a), by simp, rfl⟩)

/-- `a * b = b * a'` in `GroupD`. -/
theorem a_mul_b_eq_b_mul_a' : gen .a * gen .b = gen .b * gen .a' :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.a, .b, .b, .a'), by simp, rfl⟩)

/-- `a * b = a' * b'` in `GroupD`. -/
theorem a_mul_b_eq_a'_mul_b' : gen .a * gen .b = gen .a' * gen .b' :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.a, .b, .a', .b'), by simp, rfl⟩)

/-- `b * a = a * b'` in `GroupD`. -/
theorem b_mul_a_eq_a_mul_b' : gen .b * gen .a = gen .a * gen .b' :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.b, .a, .a, .b'), by simp, rfl⟩)

/-- `b * a = a' * b` in `GroupD`. -/
theorem b_mul_a_eq_a'_mul_b : gen .b * gen .a = gen .a' * gen .b :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.b, .a, .a', .b), by simp, rfl⟩)

/-- `b * a = b' * a'` in `GroupD`. -/
theorem b_mul_a_eq_b'_mul_a' : gen .b * gen .a = gen .b' * gen .a' :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.b, .a, .b', .a'), by simp, rfl⟩)

/-- `A * B = B' * A` in `GroupD`. -/
theorem A_mul_B_eq_B'_mul_A : gen .A * gen .B = gen .B' * gen .A :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.A, .B, .B', .A), by simp, rfl⟩)

/-- `A * B = B * A'` in `GroupD`. -/
theorem A_mul_B_eq_B_mul_A' : gen .A * gen .B = gen .B * gen .A' :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.A, .B, .B, .A'), by simp, rfl⟩)

/-- `A * B = A' * B'` in `GroupD`. -/
theorem A_mul_B_eq_A'_mul_B' : gen .A * gen .B = gen .A' * gen .B' :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.A, .B, .A', .B'), by simp, rfl⟩)

/-- `B * A = A * B'` in `GroupD`. -/
theorem B_mul_A_eq_A_mul_B' : gen .B * gen .A = gen .A * gen .B' :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.B, .A, .A, .B'), by simp, rfl⟩)

/-- `B * A = A' * B` in `GroupD`. -/
theorem B_mul_A_eq_A'_mul_B : gen .B * gen .A = gen .A' * gen .B :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.B, .A, .A', .B), by simp, rfl⟩)

/-- `B * A = B' * A'` in `GroupD`. -/
theorem B_mul_A_eq_B'_mul_A' : gen .B * gen .A = gen .B' * gen .A' :=
  eq_of_eqWordRel_mem (Or.inr ⟨(.B, .A, .B', .A'), by simp, rfl⟩)

/-- `a' = b * a * b` in `GroupD`. -/
theorem a'_eq_b_mul_a_mul_b : gen .a' = gen .b * gen .a * gen .b := by
  calc gen .a' = gen .b * (gen .b * gen .a') := (gen_mul_cancel_left .b (gen .a')).symm
    _ = gen .b * (gen .a * gen .b) := by rw [← a_mul_b_eq_b_mul_a']
    _ = gen .b * gen .a * gen .b := (mul_assoc _ _ _).symm

/-- `b' = a * b * a` in `GroupD`. -/
theorem b'_eq_a_mul_b_mul_a : gen .b' = gen .a * gen .b * gen .a := by
  calc gen .b' = gen .a * (gen .a * gen .b') := (gen_mul_cancel_left .a (gen .b')).symm
    _ = gen .a * (gen .b * gen .a) := by rw [← b_mul_a_eq_a_mul_b']
    _ = gen .a * gen .b * gen .a := (mul_assoc _ _ _).symm

/-- `A' = B * A * B` in `GroupD`. -/
theorem A'_eq_B_mul_A_mul_B : gen .A' = gen .B * gen .A * gen .B := by
  calc gen .A' = gen .B * (gen .B * gen .A') := (gen_mul_cancel_left .B (gen .A')).symm
    _ = gen .B * (gen .A * gen .B) := by rw [← A_mul_B_eq_B_mul_A']
    _ = gen .B * gen .A * gen .B := (mul_assoc _ _ _).symm

/-- `B' = A * B * A` in `GroupD`. -/
theorem B'_eq_A_mul_B_mul_A : gen .B' = gen .A * gen .B * gen .A := by
  calc gen .B' = gen .A * (gen .A * gen .B') := (gen_mul_cancel_left .A (gen .B')).symm
    _ = gen .A * (gen .B * gen .A) := by rw [← B_mul_A_eq_A_mul_B']
    _ = gen .A * gen .B * gen .A := (mul_assoc _ _ _).symm

/-- `(a * b) ^ 4 = 1` in `GroupD`. -/
theorem a_mul_b_pow_four : (gen .a * gen .b) ^ 4 = 1 := by
  have h2 : (gen .a * gen .b) ^ 2 = (gen .b * gen .a) ^ 2 := by
    have h := commute_a_a'.eq
    rw [a'_eq_b_mul_a_mul_b] at h
    simpa only [pow_two, mul_assoc] using h
  calc (gen .a * gen .b) ^ 4 = (gen .a * gen .b) ^ 2 * (gen .a * gen .b) ^ 2 := by
        rw [← pow_add]
    _ = (gen .b * gen .a) ^ 2 * (gen .a * gen .b) ^ 2 := by rw [h2]
    _ = 1 := by
        simp only [pow_two, mul_assoc, gen_mul_cancel_left, gen_mul_gen]

/-- `(b * a) ^ 4 = 1` in `GroupD`. -/
theorem b_mul_a_pow_four : (gen .b * gen .a) ^ 4 = 1 := by
  have hinv : (gen .a * gen .b)⁻¹ = gen .b * gen .a := by
    rw [mul_inv_rev, inv_gen, inv_gen]
  rw [← hinv, inv_pow, a_mul_b_pow_four, inv_one]

/-- `(A * B) ^ 4 = 1` in `GroupD`. -/
theorem A_mul_B_pow_four : (gen .A * gen .B) ^ 4 = 1 := by
  have h2 : (gen .A * gen .B) ^ 2 = (gen .B * gen .A) ^ 2 := by
    have h := commute_A_A'.eq
    rw [A'_eq_B_mul_A_mul_B] at h
    simpa only [pow_two, mul_assoc] using h
  calc (gen .A * gen .B) ^ 4 = (gen .A * gen .B) ^ 2 * (gen .A * gen .B) ^ 2 := by
        rw [← pow_add]
    _ = (gen .B * gen .A) ^ 2 * (gen .A * gen .B) ^ 2 := by rw [h2]
    _ = 1 := by
        simp only [pow_two, mul_assoc, gen_mul_cancel_left, gen_mul_gen]

/-- `(B * A) ^ 4 = 1` in `GroupD`. -/
theorem B_mul_A_pow_four : (gen .B * gen .A) ^ 4 = 1 := by
  have hinv : (gen .A * gen .B)⁻¹ = gen .B * gen .A := by
    rw [mul_inv_rev, inv_gen, inv_gen]
  rw [← hinv, inv_pow, A_mul_B_pow_four, inv_one]

/-! ### Isomorphisms with Coxeter and dihedral products -/

private abbrev s0 : (CoxeterMatrix.I 2).Group := (CoxeterMatrix.I 2).simple 0
private abbrev s1 : (CoxeterMatrix.I 2).Group := (CoxeterMatrix.I 2).simple 1

private lemma s0_mul_s0 : s0 * s0 = 1 := by
  simpa [s0] using (CoxeterMatrix.I 2).toCoxeterSystem.simple_mul_simple_self 0

private lemma s1_mul_s1 : s1 * s1 = 1 := by
  simpa [s1] using (CoxeterMatrix.I 2).toCoxeterSystem.simple_mul_simple_self 1

private lemma s0_mul_s1_pow_four : (s0 * s1) ^ 4 = 1 := by
  have h := (CoxeterMatrix.I 2).toCoxeterSystem.simple_mul_simple_pow 0 1
  rw [CoxeterMatrix.toCoxeterSystem_simple] at h
  simpa [s0, s1, CoxeterMatrix.I] using h

private lemma s1_mul_s0_pow_four : (s1 * s0) ^ 4 = 1 := by
  have h := (CoxeterMatrix.I 2).toCoxeterSystem.simple_mul_simple_pow 1 0
  rw [CoxeterMatrix.toCoxeterSystem_simple] at h
  simpa [s0, s1, CoxeterMatrix.I] using h

private lemma coxeterI2ToDihedral4_isLiftable :
    (CoxeterMatrix.I 2).IsLiftable
      (fun i : Fin 2 =>
        if i = 0 then (DihedralGroup.sr 0 : DihedralGroup 4) else DihedralGroup.sr 1) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private def coxeterI2ToDihedral4 : (CoxeterMatrix.I 2).Group →* DihedralGroup 4 :=
  (CoxeterMatrix.I 2).toCoxeterSystem.lift
    ⟨fun i => if i = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 1,
      coxeterI2ToDihedral4_isLiftable⟩

private lemma coxeterI2ToDihedral4_simple_zero :
    coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 0) = DihedralGroup.sr 0 := by
  change coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).toCoxeterSystem.simple 0) = _
  rw [coxeterI2ToDihedral4, CoxeterSystem.lift_apply_simple]
  rfl

private lemma coxeterI2ToDihedral4_simple_one :
    coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 1) = DihedralGroup.sr 1 := by
  change coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).toCoxeterSystem.simple 1) = _
  rw [coxeterI2ToDihedral4, CoxeterSystem.lift_apply_simple]
  rfl

private def dihedral4ToCoxeterI2 : DihedralGroup 4 →* (CoxeterMatrix.I 2).Group :=
  TauCeti.dihedralHom s0_mul_s0 s1_mul_s1 s0_mul_s1_pow_four

private lemma dihedral4ToCoxeterI2_sr_zero :
    dihedral4ToCoxeterI2 (DihedralGroup.sr 0) = (CoxeterMatrix.I 2).simple 0 := by
  rw [dihedral4ToCoxeterI2, TauCeti.dihedralHom_sr]
  simp [s0]

private lemma dihedral4ToCoxeterI2_sr_one :
    dihedral4ToCoxeterI2 (DihedralGroup.sr 1) = (CoxeterMatrix.I 2).simple 1 := by
  rw [dihedral4ToCoxeterI2, TauCeti.dihedralHom_sr]
  have hcast : (ZMod.cast (1 : ZMod 4) : ℤ) = 1 := by decide
  rw [hcast, zpow_one, ← mul_assoc, s0_mul_s0, one_mul]

/-- Explicit group isomorphism `(CoxeterMatrix.I 2).Group ≃* DihedralGroup 4` identifying the
simple reflections `simple 0` and `simple 1` with `DihedralGroup.sr 0` and
`DihedralGroup.sr 1`. -/
def coxeterI2MulEquivDihedral4 : (CoxeterMatrix.I 2).Group ≃* DihedralGroup 4 :=
  MonoidHom.toMulEquiv coxeterI2ToDihedral4 dihedral4ToCoxeterI2
    (by
      apply (CoxeterMatrix.I 2).toCoxeterSystem.ext_simple
      intro i
      fin_cases i
      · change dihedral4ToCoxeterI2 (coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 0)) =
          (CoxeterMatrix.I 2).simple 0
        rw [coxeterI2ToDihedral4_simple_zero, dihedral4ToCoxeterI2_sr_zero]
      · change dihedral4ToCoxeterI2 (coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 1)) =
          (CoxeterMatrix.I 2).simple 1
        rw [coxeterI2ToDihedral4_simple_one, dihedral4ToCoxeterI2_sr_one])
    (by
      ext x
      rcases x with i | i
      · have hr : DihedralGroup.r i =
            (DihedralGroup.sr 0 * DihedralGroup.sr 1) ^ (ZMod.cast i : ℤ) := by
          rw [DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.r_zpow, one_mul,
            ZMod.intCast_zmod_cast]
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, dihedral4ToCoxeterI2,
          TauCeti.dihedralHom_r, map_zpow, map_mul]
        change (coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 0) *
            coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 1)) ^ (ZMod.cast i : ℤ) =
          DihedralGroup.r i
        rw [coxeterI2ToDihedral4_simple_zero, coxeterI2ToDihedral4_simple_one, ← hr]
      · have hsr : DihedralGroup.sr i =
            DihedralGroup.sr 0 * (DihedralGroup.sr 0 * DihedralGroup.sr 1) ^
              (ZMod.cast i : ℤ) := by
          rw [DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.r_zpow, one_mul,
            ZMod.intCast_zmod_cast, DihedralGroup.sr_mul_r, zero_add]
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, dihedral4ToCoxeterI2,
          TauCeti.dihedralHom_sr, map_mul, map_zpow, map_mul]
        change coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 0) *
            (coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 0) *
              coxeterI2ToDihedral4 ((CoxeterMatrix.I 2).simple 1)) ^ (ZMod.cast i : ℤ) =
          DihedralGroup.sr i
        rw [coxeterI2ToDihedral4_simple_zero, coxeterI2ToDihedral4_simple_one, ← hsr])

/-- `coxeterI2MulEquivDihedral4` sends `simple 0` to `DihedralGroup.sr 0`. -/
@[simp]
theorem coxeterI2MulEquivDihedral4_simple_zero :
    coxeterI2MulEquivDihedral4 ((CoxeterMatrix.I 2).simple 0) = DihedralGroup.sr 0 :=
  coxeterI2ToDihedral4_simple_zero

/-- `coxeterI2MulEquivDihedral4` sends `simple 1` to `DihedralGroup.sr 1`. -/
@[simp]
theorem coxeterI2MulEquivDihedral4_simple_one :
    coxeterI2MulEquivDihedral4 ((CoxeterMatrix.I 2).simple 1) = DihedralGroup.sr 1 :=
  coxeterI2ToDihedral4_simple_one

/-- The inverse of `coxeterI2MulEquivDihedral4` sends `DihedralGroup.sr 0` to `simple 0`. -/
@[simp]
theorem coxeterI2MulEquivDihedral4_symm_sr_zero :
    coxeterI2MulEquivDihedral4.symm (DihedralGroup.sr 0) = (CoxeterMatrix.I 2).simple 0 :=
  dihedral4ToCoxeterI2_sr_zero

/-- The inverse of `coxeterI2MulEquivDihedral4` sends `DihedralGroup.sr 1` to `simple 1`. -/
@[simp]
theorem coxeterI2MulEquivDihedral4_symm_sr_one :
    coxeterI2MulEquivDihedral4.symm (DihedralGroup.sr 1) = (CoxeterMatrix.I 2).simple 1 :=
  dihedral4ToCoxeterI2_sr_one

private def toCoxeterProd :
    GroupD →* (CoxeterMatrix.I 2).Group × (CoxeterMatrix.I 2).Group :=
  liftHomOfReduced
    (fa := (s0, 1)) (fb := (s1, 1)) (fA := (1, s0)) (fB := (1, s1))
    (by ext <;> simp [s0_mul_s0])
    (by ext <;> simp [s1_mul_s1])
    (by ext <;> simp [s0_mul_s1_pow_four])
    (by ext <;> simp [s0_mul_s0])
    (by ext <;> simp [s1_mul_s1])
    (by ext <;> simp [s0_mul_s1_pow_four])
    (by simp [commute_iff_eq])
    (by simp [commute_iff_eq])
    (by simp [commute_iff_eq])
    (by simp [commute_iff_eq])

private lemma pairToGroupD_isLiftable {fa fb : GroupD} (ha : fa * fa = 1)
    (hb : fb * fb = 1) (hab : (fa * fb) ^ 4 = 1) (hba : (fb * fa) ^ 4 = 1) :
    (CoxeterMatrix.I 2).IsLiftable (fun i : Fin 2 => if i = 0 then fa else fb) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.I, ha, hb, hab, hba]

private def pairToGroupD {fa fb : GroupD} (ha : fa * fa = 1) (hb : fb * fb = 1)
    (hab : (fa * fb) ^ 4 = 1) (hba : (fb * fa) ^ 4 = 1) :
    (CoxeterMatrix.I 2).Group →* GroupD :=
  (CoxeterMatrix.I 2).toCoxeterSystem.lift
    ⟨fun i => if i = 0 then fa else fb, pairToGroupD_isLiftable ha hb hab hba⟩

private def smallToGroupD : (CoxeterMatrix.I 2).Group →* GroupD :=
  pairToGroupD (gen_mul_gen .a) (gen_mul_gen .b) a_mul_b_pow_four b_mul_a_pow_four

private def capToGroupD : (CoxeterMatrix.I 2).Group →* GroupD :=
  pairToGroupD (gen_mul_gen .A) (gen_mul_gen .B) A_mul_B_pow_four B_mul_A_pow_four

private lemma smallToGroupD_simple_zero : smallToGroupD s0 = gen .a := by
  change smallToGroupD ((CoxeterMatrix.I 2).toCoxeterSystem.simple 0) = _
  rw [smallToGroupD, pairToGroupD, CoxeterSystem.lift_apply_simple]; rfl

private lemma smallToGroupD_simple_one : smallToGroupD s1 = gen .b := by
  change smallToGroupD ((CoxeterMatrix.I 2).toCoxeterSystem.simple 1) = _
  rw [smallToGroupD, pairToGroupD, CoxeterSystem.lift_apply_simple]; rfl

private lemma capToGroupD_simple_zero : capToGroupD s0 = gen .A := by
  change capToGroupD ((CoxeterMatrix.I 2).toCoxeterSystem.simple 0) = _
  rw [capToGroupD, pairToGroupD, CoxeterSystem.lift_apply_simple]; rfl

private lemma capToGroupD_simple_one : capToGroupD s1 = gen .B := by
  change capToGroupD ((CoxeterMatrix.I 2).toCoxeterSystem.simple 1) = _
  rw [capToGroupD, pairToGroupD, CoxeterSystem.lift_apply_simple]; rfl

private lemma commute_smallToGroupD_capToGroupD (u v : (CoxeterMatrix.I 2).Group) :
    Commute (smallToGroupD u) (capToGroupD v) := by
  induction u using (CoxeterMatrix.I 2).toCoxeterSystem.simple_induction with
  | simple i =>
      induction v using (CoxeterMatrix.I 2).toCoxeterSystem.simple_induction with
      | simple j =>
          change Commute (smallToGroupD ((CoxeterMatrix.I 2).simple i))
            (capToGroupD ((CoxeterMatrix.I 2).simple j))
          fin_cases i <;> fin_cases j <;> dsimp only
          · change Commute (smallToGroupD s0) (capToGroupD s0)
            rw [smallToGroupD_simple_zero, capToGroupD_simple_zero]; exact commute_a_A
          · change Commute (smallToGroupD s0) (capToGroupD s1)
            rw [smallToGroupD_simple_zero, capToGroupD_simple_one]; exact commute_a_B
          · change Commute (smallToGroupD s1) (capToGroupD s0)
            rw [smallToGroupD_simple_one, capToGroupD_simple_zero]; exact commute_b_A
          · change Commute (smallToGroupD s1) (capToGroupD s1)
            rw [smallToGroupD_simple_one, capToGroupD_simple_one]; exact commute_b_B
      | one => simp
      | mul v₁ v₂ hv₁ hv₂ =>
          rw [map_mul]
          exact hv₁.mul_right hv₂
  | one => simp
  | mul u₁ u₂ hu₁ hu₂ =>
      rw [map_mul]
      exact hu₁.mul_left hu₂

private def ofCoxeterProd :
    (CoxeterMatrix.I 2).Group × (CoxeterMatrix.I 2).Group →* GroupD where
  toFun p := smallToGroupD p.1 * capToGroupD p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc (smallToGroupD p.1 * smallToGroupD q.1) * (capToGroupD p.2 * capToGroupD q.2)
        = smallToGroupD p.1 * (smallToGroupD q.1 * capToGroupD p.2) * capToGroupD q.2 := by
          simp only [mul_assoc]
      _ = smallToGroupD p.1 * (capToGroupD p.2 * smallToGroupD q.1) * capToGroupD q.2 := by
          rw [(commute_smallToGroupD_capToGroupD q.1 p.2).eq]
      _ = (smallToGroupD p.1 * capToGroupD p.2) * (smallToGroupD q.1 * capToGroupD q.2) := by
          simp only [mul_assoc]

/-- Explicit isomorphism `GroupD ≃* (CoxeterMatrix.I 2).Group × (CoxeterMatrix.I 2).Group`
between the eight-generator group `D` and the direct product of two copies of the Coxeter group
of type `I₂(2)` (dihedral of order 8). -/
def mulEquivCoxeterProd :
    GroupD ≃* (CoxeterMatrix.I 2).Group × (CoxeterMatrix.I 2).Group :=
  MonoidHom.toMulEquiv toCoxeterProd ofCoxeterProd
    (by
      ext x
      cases x <;>
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toCoxeterProd,
          liftHomOfReduced_gen, reducedGenMap, ofCoxeterProd, MonoidHom.coe_mk,
          OneHom.coe_mk, map_mul, map_one, mul_one, one_mul,
          smallToGroupD_simple_zero, smallToGroupD_simple_one,
          capToGroupD_simple_zero, capToGroupD_simple_one,
          a'_eq_b_mul_a_mul_b, b'_eq_a_mul_b_mul_a,
          A'_eq_B_mul_A_mul_B, B'_eq_A_mul_B_mul_A])
    (by
      have hleft : toCoxeterProd.comp smallToGroupD = MonoidHom.inl _ _ := by
        apply (CoxeterMatrix.I 2).toCoxeterSystem.ext_simple
        intro i
        fin_cases i
        · change toCoxeterProd (smallToGroupD s0) = (s0, 1)
          rw [smallToGroupD_simple_zero, toCoxeterProd, liftHomOfReduced_gen, reducedGenMap_a]
        · change toCoxeterProd (smallToGroupD s1) = (s1, 1)
          rw [smallToGroupD_simple_one, toCoxeterProd, liftHomOfReduced_gen, reducedGenMap_b]
      have hright : toCoxeterProd.comp capToGroupD = MonoidHom.inr _ _ := by
        apply (CoxeterMatrix.I 2).toCoxeterSystem.ext_simple
        intro i
        fin_cases i
        · change toCoxeterProd (capToGroupD s0) = (1, s0)
          rw [capToGroupD_simple_zero, toCoxeterProd, liftHomOfReduced_gen, reducedGenMap_A]
        · change toCoxeterProd (capToGroupD s1) = (1, s1)
          rw [capToGroupD_simple_one, toCoxeterProd, liftHomOfReduced_gen, reducedGenMap_B]
      ext p
      · have h1 := congrArg (fun f : (CoxeterMatrix.I 2).Group →* _ => (f p.1).1) hleft
        have h2 := congrArg (fun f : (CoxeterMatrix.I 2).Group →* _ => (f p.2).1) hright
        simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at h1 h2
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ofCoxeterProd, MonoidHom.coe_mk,
          OneHom.coe_mk, map_mul, Prod.fst_mul, h1, h2, mul_one]
      · have h1 := congrArg (fun f : (CoxeterMatrix.I 2).Group →* _ => (f p.1).2) hleft
        have h2 := congrArg (fun f : (CoxeterMatrix.I 2).Group →* _ => (f p.2).2) hright
        simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at h1 h2
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ofCoxeterProd, MonoidHom.coe_mk,
          OneHom.coe_mk, map_mul, Prod.snd_mul, h1, h2, one_mul])

/-- Image of `gen .a` under `mulEquivCoxeterProd`. -/
@[simp]
theorem mulEquivCoxeterProd_gen_a :
    mulEquivCoxeterProd (gen .a) = ((CoxeterMatrix.I 2).simple 0, 1) := by
  simp [mulEquivCoxeterProd, toCoxeterProd]

/-- Image of `gen .b` under `mulEquivCoxeterProd`. -/
@[simp]
theorem mulEquivCoxeterProd_gen_b :
    mulEquivCoxeterProd (gen .b) = ((CoxeterMatrix.I 2).simple 1, 1) := by
  simp [mulEquivCoxeterProd, toCoxeterProd]

/-- Image of `gen .a'` under `mulEquivCoxeterProd`. -/
@[simp]
theorem mulEquivCoxeterProd_gen_a' :
    mulEquivCoxeterProd (gen .a') =
      ((CoxeterMatrix.I 2).simple 1 * (CoxeterMatrix.I 2).simple 0 * (CoxeterMatrix.I 2).simple 1,
        1) := by
  simp [mulEquivCoxeterProd, toCoxeterProd]

/-- Image of `gen .b'` under `mulEquivCoxeterProd`. -/
@[simp]
theorem mulEquivCoxeterProd_gen_b' :
    mulEquivCoxeterProd (gen .b') =
      ((CoxeterMatrix.I 2).simple 0 * (CoxeterMatrix.I 2).simple 1 * (CoxeterMatrix.I 2).simple 0,
        1) := by
  simp [mulEquivCoxeterProd, toCoxeterProd]

/-- Image of `gen .A` under `mulEquivCoxeterProd`. -/
@[simp]
theorem mulEquivCoxeterProd_gen_A :
    mulEquivCoxeterProd (gen .A) = (1, (CoxeterMatrix.I 2).simple 0) := by
  simp [mulEquivCoxeterProd, toCoxeterProd]

/-- Image of `gen .B` under `mulEquivCoxeterProd`. -/
@[simp]
theorem mulEquivCoxeterProd_gen_B :
    mulEquivCoxeterProd (gen .B) = (1, (CoxeterMatrix.I 2).simple 1) := by
  simp [mulEquivCoxeterProd, toCoxeterProd]

/-- Image of `gen .A'` under `mulEquivCoxeterProd`. -/
@[simp]
theorem mulEquivCoxeterProd_gen_A' :
    mulEquivCoxeterProd (gen .A') =
      (1, (CoxeterMatrix.I 2).simple 1 * (CoxeterMatrix.I 2).simple 0 *
        (CoxeterMatrix.I 2).simple 1) := by
  simp [mulEquivCoxeterProd, toCoxeterProd]

/-- Image of `gen .B'` under `mulEquivCoxeterProd`. -/
@[simp]
theorem mulEquivCoxeterProd_gen_B' :
    mulEquivCoxeterProd (gen .B') =
      (1, (CoxeterMatrix.I 2).simple 0 * (CoxeterMatrix.I 2).simple 1 *
        (CoxeterMatrix.I 2).simple 0) := by
  simp [mulEquivCoxeterProd, toCoxeterProd]

private lemma prodCongr_mk {M N M' N' : Type*} [MulOneClass M] [MulOneClass N]
    [MulOneClass M'] [MulOneClass N'] (f : M ≃* M') (g : N ≃* N') (x : M) (y : N) :
    (f.prodCongr g) (x, y) = (f x, g y) := rfl

/-- Explicit group isomorphism `GroupD ≃* DihedralGroup 4 × DihedralGroup 4`. -/
def mulEquivDihedralProd : GroupD ≃* DihedralGroup 4 × DihedralGroup 4 :=
  mulEquivCoxeterProd.trans (coxeterI2MulEquivDihedral4.prodCongr coxeterI2MulEquivDihedral4)

/-- The canonical group homomorphism `GroupD →* DihedralGroup 4 × DihedralGroup 4` underlying
`mulEquivDihedralProd`. -/
def toDihedralProd : GroupD →* DihedralGroup 4 × DihedralGroup 4 :=
  mulEquivDihedralProd.toMonoidHom

/-- `toDihedralProd` agrees pointwise with `mulEquivDihedralProd`. -/
@[simp]
theorem toDihedralProd_apply (g : GroupD) :
    toDihedralProd g = mulEquivDihedralProd g := by rfl

/-- Image of `gen .a` under `mulEquivDihedralProd`. -/
@[simp]
theorem mulEquivDihedralProd_gen_a :
    mulEquivDihedralProd (gen .a) = (DihedralGroup.sr 0, 1) := by
  rw [mulEquivDihedralProd, MulEquiv.trans_apply, mulEquivCoxeterProd_gen_a, prodCongr_mk,
    coxeterI2MulEquivDihedral4_simple_zero, map_one]

/-- Image of `gen .b` under `mulEquivDihedralProd`. -/
@[simp]
theorem mulEquivDihedralProd_gen_b :
    mulEquivDihedralProd (gen .b) = (DihedralGroup.sr 1, 1) := by
  rw [mulEquivDihedralProd, MulEquiv.trans_apply, mulEquivCoxeterProd_gen_b, prodCongr_mk,
    coxeterI2MulEquivDihedral4_simple_one, map_one]

/-- Image of `gen .a'` under `mulEquivDihedralProd`. -/
@[simp]
theorem mulEquivDihedralProd_gen_a' :
    mulEquivDihedralProd (gen .a') = (DihedralGroup.sr 2, 1) := by
  rw [mulEquivDihedralProd, MulEquiv.trans_apply, mulEquivCoxeterProd_gen_a', prodCongr_mk,
    map_mul, map_mul, coxeterI2MulEquivDihedral4_simple_zero,
    coxeterI2MulEquivDihedral4_simple_one, map_one]
  decide

/-- Image of `gen .b'` under `mulEquivDihedralProd`. -/
@[simp]
theorem mulEquivDihedralProd_gen_b' :
    mulEquivDihedralProd (gen .b') = (DihedralGroup.sr 3, 1) := by
  rw [mulEquivDihedralProd, MulEquiv.trans_apply, mulEquivCoxeterProd_gen_b', prodCongr_mk,
    map_mul, map_mul, coxeterI2MulEquivDihedral4_simple_zero,
    coxeterI2MulEquivDihedral4_simple_one, map_one]
  decide

/-- Image of `gen .A` under `mulEquivDihedralProd`. -/
@[simp]
theorem mulEquivDihedralProd_gen_A :
    mulEquivDihedralProd (gen .A) = (1, DihedralGroup.sr 0) := by
  rw [mulEquivDihedralProd, MulEquiv.trans_apply, mulEquivCoxeterProd_gen_A, prodCongr_mk,
    map_one, coxeterI2MulEquivDihedral4_simple_zero]

/-- Image of `gen .B` under `mulEquivDihedralProd`. -/
@[simp]
theorem mulEquivDihedralProd_gen_B :
    mulEquivDihedralProd (gen .B) = (1, DihedralGroup.sr 1) := by
  rw [mulEquivDihedralProd, MulEquiv.trans_apply, mulEquivCoxeterProd_gen_B, prodCongr_mk,
    map_one, coxeterI2MulEquivDihedral4_simple_one]

/-- Image of `gen .A'` under `mulEquivDihedralProd`. -/
@[simp]
theorem mulEquivDihedralProd_gen_A' :
    mulEquivDihedralProd (gen .A') = (1, DihedralGroup.sr 2) := by
  rw [mulEquivDihedralProd, MulEquiv.trans_apply, mulEquivCoxeterProd_gen_A', prodCongr_mk,
    map_one, map_mul, map_mul, coxeterI2MulEquivDihedral4_simple_zero,
    coxeterI2MulEquivDihedral4_simple_one]
  decide

/-- Image of `gen .B'` under `mulEquivDihedralProd`. -/
@[simp]
theorem mulEquivDihedralProd_gen_B' :
    mulEquivDihedralProd (gen .B') = (1, DihedralGroup.sr 3) := by
  rw [mulEquivDihedralProd, MulEquiv.trans_apply, mulEquivCoxeterProd_gen_B', prodCongr_mk,
    map_one, map_mul, map_mul, coxeterI2MulEquivDihedral4_simple_zero,
    coxeterI2MulEquivDihedral4_simple_one]
  decide

/-- Inverse of `mulEquivDihedralProd` on `(DihedralGroup.sr 0, 1)`. -/
@[simp]
theorem mulEquivDihedralProd_symm_sr_zero_one :
    mulEquivDihedralProd.symm (DihedralGroup.sr 0, 1) = gen .a :=
  mulEquivDihedralProd.symm_apply_eq.mpr mulEquivDihedralProd_gen_a.symm

/-- Inverse of `mulEquivDihedralProd` on `(DihedralGroup.sr 1, 1)`. -/
@[simp]
theorem mulEquivDihedralProd_symm_sr_one_one :
    mulEquivDihedralProd.symm (DihedralGroup.sr 1, 1) = gen .b :=
  mulEquivDihedralProd.symm_apply_eq.mpr mulEquivDihedralProd_gen_b.symm

/-- Inverse of `mulEquivDihedralProd` on `(DihedralGroup.sr 2, 1)`. -/
@[simp]
theorem mulEquivDihedralProd_symm_sr_two_one :
    mulEquivDihedralProd.symm (DihedralGroup.sr 2, 1) = gen .a' :=
  mulEquivDihedralProd.symm_apply_eq.mpr mulEquivDihedralProd_gen_a'.symm

/-- Inverse of `mulEquivDihedralProd` on `(DihedralGroup.sr 3, 1)`. -/
@[simp]
theorem mulEquivDihedralProd_symm_sr_three_one :
    mulEquivDihedralProd.symm (DihedralGroup.sr 3, 1) = gen .b' :=
  mulEquivDihedralProd.symm_apply_eq.mpr mulEquivDihedralProd_gen_b'.symm

/-- Inverse of `mulEquivDihedralProd` on `(1, DihedralGroup.sr 0)`. -/
@[simp]
theorem mulEquivDihedralProd_symm_one_sr_zero :
    mulEquivDihedralProd.symm (1, DihedralGroup.sr 0) = gen .A :=
  mulEquivDihedralProd.symm_apply_eq.mpr mulEquivDihedralProd_gen_A.symm

/-- Inverse of `mulEquivDihedralProd` on `(1, DihedralGroup.sr 1)`. -/
@[simp]
theorem mulEquivDihedralProd_symm_one_sr_one :
    mulEquivDihedralProd.symm (1, DihedralGroup.sr 1) = gen .B :=
  mulEquivDihedralProd.symm_apply_eq.mpr mulEquivDihedralProd_gen_B.symm

/-- Inverse of `mulEquivDihedralProd` on `(1, DihedralGroup.sr 2)`. -/
@[simp]
theorem mulEquivDihedralProd_symm_one_sr_two :
    mulEquivDihedralProd.symm (1, DihedralGroup.sr 2) = gen .A' :=
  mulEquivDihedralProd.symm_apply_eq.mpr mulEquivDihedralProd_gen_A'.symm

/-- Inverse of `mulEquivDihedralProd` on `(1, DihedralGroup.sr 3)`. -/
@[simp]
theorem mulEquivDihedralProd_symm_one_sr_three :
    mulEquivDihedralProd.symm (1, DihedralGroup.sr 3) = gen .B' :=
  mulEquivDihedralProd.symm_apply_eq.mpr mulEquivDihedralProd_gen_B'.symm

/-! ### Cardinality and non-degeneracy of `GroupD` -/

/-- `GroupD` is finite via its isomorphism with `DihedralGroup 4 × DihedralGroup 4`. -/
noncomputable instance : Fintype GroupD :=
  Fintype.ofEquiv (DihedralGroup 4 × DihedralGroup 4) mulEquivDihedralProd.symm.toEquiv

/-- The cardinality of `GroupD` is `64`. -/
theorem natCard_groupD : Nat.card GroupD = 64 := by
  rw [Nat.card_congr mulEquivDihedralProd.toEquiv, Nat.card_prod, DihedralGroup.nat_card]

/-- The `Fintype` cardinality of `GroupD` is `64`. -/
@[simp]
theorem card_groupD : Fintype.card GroupD = 64 := by
  rw [← Nat.card_eq_fintype_card, natCard_groupD]

/-- No generator of `GroupD` is equal to `1`. -/
theorem gen_ne_one (x : Gen8) : gen x ≠ 1 := by
  intro h
  have h' := congrArg mulEquivDihedralProd h
  rw [map_one] at h'
  cases x <;> simp only [mulEquivDihedralProd_gen_a, mulEquivDihedralProd_gen_b,
    mulEquivDihedralProd_gen_a', mulEquivDihedralProd_gen_b', mulEquivDihedralProd_gen_A,
    mulEquivDihedralProd_gen_B, mulEquivDihedralProd_gen_A', mulEquivDihedralProd_gen_B'] at h' <;>
    exact absurd h' (by decide)

/-- The eight generators of `GroupD` are pairwise distinct. -/
theorem gen_injective : Function.Injective gen := by
  intro x y h
  have h' := congrArg mulEquivDihedralProd h
  cases x <;> cases y <;> simp only [mulEquivDihedralProd_gen_a, mulEquivDihedralProd_gen_b,
    mulEquivDihedralProd_gen_a', mulEquivDihedralProd_gen_b', mulEquivDihedralProd_gen_A,
    mulEquivDihedralProd_gen_B, mulEquivDihedralProd_gen_A', mulEquivDihedralProd_gen_B'] at h' <;>
    first | rfl | exact absurd h' (by decide)

/-- Every generator of `GroupD` has exact order `2`. -/
@[simp]
theorem orderOf_gen (x : Gen8) : orderOf (gen x) = 2 :=
  orderOf_eq_prime (gen_sq x) (gen_ne_one x)

/-- `(a * b) ^ 2 ≠ 1` in `GroupD`. -/
theorem a_mul_b_sq_ne_one : (gen .a * gen .b) ^ 2 ≠ 1 := by
  intro h
  have h' := congrArg mulEquivDihedralProd h
  simp only [map_pow, map_mul, mulEquivDihedralProd_gen_a, mulEquivDihedralProd_gen_b,
    map_one] at h'
  exact absurd h' (by decide)

/-- `(A * B) ^ 2 ≠ 1` in `GroupD`. -/
theorem A_mul_B_sq_ne_one : (gen .A * gen .B) ^ 2 ≠ 1 := by
  intro h
  have h' := congrArg mulEquivDihedralProd h
  simp only [map_pow, map_mul, mulEquivDihedralProd_gen_A, mulEquivDihedralProd_gen_B,
    map_one] at h'
  exact absurd h' (by decide)

/-- `a * b` has exact order `4` in `GroupD`. -/
@[simp]
theorem orderOf_a_mul_b : orderOf (gen .a * gen .b) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨a_mul_b_pow_four, fun m hm hm0 => ?_⟩
  intro h
  have h' := congrArg mulEquivDihedralProd h
  simp only [map_pow, map_mul, mulEquivDihedralProd_gen_a, mulEquivDihedralProd_gen_b,
    map_one] at h'
  have hm3 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm3 with rfl | rfl | rfl <;> exact absurd h' (by decide)

/-- `A * B` has exact order `4` in `GroupD`. -/
@[simp]
theorem orderOf_A_mul_B : orderOf (gen .A * gen .B) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨A_mul_B_pow_four, fun m hm hm0 => ?_⟩
  intro h
  have h' := congrArg mulEquivDihedralProd h
  simp only [map_pow, map_mul, mulEquivDihedralProd_gen_A, mulEquivDihedralProd_gen_B,
    map_one] at h'
  have hm3 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm3 with rfl | rfl | rfl <;> exact absurd h' (by decide)

/-- `GroupD` is non-abelian. -/
theorem not_isMulCommutative_groupD : ¬ IsMulCommutative GroupD := by
  intro h
  have hcomm := h.is_comm.comm (gen .a) (gen .b)
  have h' := congrArg mulEquivDihedralProd hcomm
  simp only [map_mul, mulEquivDihedralProd_gen_a, mulEquivDihedralProd_gen_b] at h'
  exact absurd h' (by decide)

/-! ### Basepoint-shift automorphisms `φ`, `ψ`, `χ` -/

/-- The automorphism `φ` of `GroupD` corresponding to moving the basepoint past a chord end of
index `c`: it swaps primes on `a, b, a', b'` (`a ↦ b*a*b`, `b ↦ a*b*a`) and fixes `A, B, A', B'`.
It coincides with conjugation by `a * b`. -/
def phi : MulAut GroupD :=
  MulAut.conj (gen .a * gen .b)

/-- The automorphism `ψ` of `GroupD` corresponding to moving the basepoint past a chord end of
index `C`: it fixes `a, b, a', b'` and swaps primes on `A, B, A', B'` (`A ↦ B*A*B`, `B ↦ A*B*A`).
It coincides with conjugation by `A * B`. -/
def psi : MulAut GroupD :=
  MulAut.conj (gen .A * gen .B)

/-- The composite automorphism `χ = φ ∘ ψ = ψ ∘ φ` swapping primes on all eight generators. -/
def chi : MulAut GroupD :=
  phi * psi

/-- `phi` equals conjugation by `gen .a * gen .b`. -/
theorem phi_eq_conj : phi = MulAut.conj (gen .a * gen .b) := by rfl

/-- `psi` equals conjugation by `gen .A * gen .B`. -/
theorem psi_eq_conj : psi = MulAut.conj (gen .A * gen .B) := by rfl

/-- `chi` equals `phi * psi`. -/
theorem chi_eq_phi_mul_psi : chi = phi * psi := by rfl

/-- Action of `phi` on any generator `gen x`: it flips primes on small letters and fixes
capital letters. -/
@[simp]
theorem phi_gen (x : Gen8) :
    phi (gen x) = gen (if x.isCapital then x else x.flipPrime) := by
  apply mulEquivDihedralProd.injective
  rw [phi, MulAut.conj_apply, map_mul, map_mul, map_inv, map_mul,
    mulEquivDihedralProd_gen_a, mulEquivDihedralProd_gen_b]
  cases x <;> dsimp only [Gen8.isCapital, Gen8.flipPrime] <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mulEquivDihedralProd_gen_a,
      mulEquivDihedralProd_gen_b, mulEquivDihedralProd_gen_a', mulEquivDihedralProd_gen_b',
      mulEquivDihedralProd_gen_A, mulEquivDihedralProd_gen_B, mulEquivDihedralProd_gen_A',
      mulEquivDihedralProd_gen_B'] <;>
    decide

/-- Action of `psi` on any generator `gen x`: it fixes small letters and flips primes on
capital letters. -/
@[simp]
theorem psi_gen (x : Gen8) :
    psi (gen x) = gen (if x.isCapital then x.flipPrime else x) := by
  apply mulEquivDihedralProd.injective
  rw [psi, MulAut.conj_apply, map_mul, map_mul, map_inv, map_mul,
    mulEquivDihedralProd_gen_A, mulEquivDihedralProd_gen_B]
  cases x <;> dsimp only [Gen8.isCapital, Gen8.flipPrime] <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mulEquivDihedralProd_gen_a,
      mulEquivDihedralProd_gen_b, mulEquivDihedralProd_gen_a', mulEquivDihedralProd_gen_b',
      mulEquivDihedralProd_gen_A, mulEquivDihedralProd_gen_B, mulEquivDihedralProd_gen_A',
      mulEquivDihedralProd_gen_B'] <;>
    decide

/-- Action of `chi` on any generator `gen x`: it flips primes on all eight generators. -/
@[simp]
theorem chi_gen (x : Gen8) : chi (gen x) = gen x.flipPrime := by
  rw [chi, MulAut.mul_apply, psi_gen, phi_gen]
  cases x <;> simp

/-- `phi` maps `a` to `a'`. -/
theorem phi_a : phi (gen .a) = gen .a' := by simp
/-- `phi` maps `b` to `b'`. -/
theorem phi_b : phi (gen .b) = gen .b' := by simp
/-- `phi` maps `a'` to `a`. -/
theorem phi_a' : phi (gen .a') = gen .a := by simp
/-- `phi` maps `b'` to `b`. -/
theorem phi_b' : phi (gen .b') = gen .b := by simp
/-- `phi` fixes `A`. -/
theorem phi_A : phi (gen .A) = gen .A := by simp
/-- `phi` fixes `B`. -/
theorem phi_B : phi (gen .B) = gen .B := by simp
/-- `phi` fixes `A'`. -/
theorem phi_A' : phi (gen .A') = gen .A' := by simp
/-- `phi` fixes `B'`. -/
theorem phi_B' : phi (gen .B') = gen .B' := by simp

/-- `phi` maps `a` to `b * a * b`. -/
theorem phi_a_eq_bab : phi (gen .a) = gen .b * gen .a * gen .b := by
  rw [phi_a, a'_eq_b_mul_a_mul_b]

/-- `phi` maps `b` to `a * b * a`. -/
theorem phi_b_eq_aba : phi (gen .b) = gen .a * gen .b * gen .a := by
  rw [phi_b, b'_eq_a_mul_b_mul_a]

/-- `psi` fixes `a`. -/
theorem psi_a : psi (gen .a) = gen .a := by simp
/-- `psi` fixes `b`. -/
theorem psi_b : psi (gen .b) = gen .b := by simp
/-- `psi` fixes `a'`. -/
theorem psi_a' : psi (gen .a') = gen .a' := by simp
/-- `psi` fixes `b'`. -/
theorem psi_b' : psi (gen .b') = gen .b' := by simp
/-- `psi` maps `A` to `A'`. -/
theorem psi_A : psi (gen .A) = gen .A' := by simp
/-- `psi` maps `B` to `B'`. -/
theorem psi_B : psi (gen .B) = gen .B' := by simp
/-- `psi` maps `A'` to `A`. -/
theorem psi_A' : psi (gen .A') = gen .A := by simp
/-- `psi` maps `B'` to `B`. -/
theorem psi_B' : psi (gen .B') = gen .B := by simp

/-- `psi` maps `A` to `B * A * B`. -/
theorem psi_A_eq_BAB : psi (gen .A) = gen .B * gen .A * gen .B := by
  rw [psi_A, A'_eq_B_mul_A_mul_B]

/-- `psi` maps `B` to `A * B * A`. -/
theorem psi_B_eq_ABA : psi (gen .B) = gen .A * gen .B * gen .A := by
  rw [psi_B, B'_eq_A_mul_B_mul_A]

/-- `chi` maps `a` to `a'`. -/
theorem chi_a : chi (gen .a) = gen .a' := by simp
/-- `chi` maps `b` to `b'`. -/
theorem chi_b : chi (gen .b) = gen .b' := by simp
/-- `chi` maps `a'` to `a`. -/
theorem chi_a' : chi (gen .a') = gen .a := by simp
/-- `chi` maps `b'` to `b`. -/
theorem chi_b' : chi (gen .b') = gen .b := by simp
/-- `chi` maps `A` to `A'`. -/
theorem chi_A : chi (gen .A) = gen .A' := by simp
/-- `chi` maps `B` to `B'`. -/
theorem chi_B : chi (gen .B) = gen .B' := by simp
/-- `chi` maps `A'` to `A`. -/
theorem chi_A' : chi (gen .A') = gen .A := by simp
/-- `chi` maps `B'` to `B`. -/
theorem chi_B' : chi (gen .B') = gen .B := by simp

/-- `phi` has order dividing `2` (`phi ^ 2 = 1`). -/
@[simp]
theorem phi_sq : phi ^ 2 = 1 := by
  apply GroupD.mulAut_ext
  intro x
  rw [pow_two, MulAut.mul_apply, MulAut.one_apply, phi_gen, phi_gen]
  cases x <;> simp

/-- `phi * phi = 1`. -/
@[simp]
theorem phi_mul_self : phi * phi = 1 := by
  rw [← pow_two, phi_sq]

/-- `phi` is its own inverse. -/
@[simp]
theorem phi_inv : phi⁻¹ = phi :=
  (eq_inv_of_mul_eq_one_right phi_mul_self).symm

/-- `psi` has order dividing `2` (`psi ^ 2 = 1`). -/
@[simp]
theorem psi_sq : psi ^ 2 = 1 := by
  apply GroupD.mulAut_ext
  intro x
  rw [pow_two, MulAut.mul_apply, MulAut.one_apply, psi_gen, psi_gen]
  cases x <;> simp

/-- `psi * psi = 1`. -/
@[simp]
theorem psi_mul_self : psi * psi = 1 := by
  rw [← pow_two, psi_sq]

/-- `psi` is its own inverse. -/
@[simp]
theorem psi_inv : psi⁻¹ = psi :=
  (eq_inv_of_mul_eq_one_right psi_mul_self).symm

/-- `phi` and `psi` commute (`phi * psi = psi * phi`). -/
theorem phi_comm_psi : phi * psi = psi * phi := by
  apply GroupD.mulAut_ext
  intro x
  simp only [MulAut.mul_apply, phi_gen, psi_gen]
  cases x <;> simp

/-- `chi` also equals `psi * phi`. -/
theorem chi_eq_psi_mul_phi : chi = psi * phi :=
  phi_comm_psi

/-- `chi` equals conjugation by `gen .a * gen .b * gen .A * gen .B`. -/
theorem chi_eq_conj : chi = MulAut.conj (gen .a * gen .b * gen .A * gen .B) := by
  rw [chi_eq_phi_mul_psi, phi_eq_conj, psi_eq_conj, ← map_mul]
  simp only [mul_assoc]

/-- `chi` has order dividing `2` (`chi ^ 2 = 1`). -/
@[simp]
theorem chi_sq : chi ^ 2 = 1 := by
  apply GroupD.mulAut_ext
  intro x
  simp [pow_two, MulAut.mul_apply]

/-- `chi * chi = 1`. -/
@[simp]
theorem chi_mul_self : chi * chi = 1 := by
  rw [← pow_two, chi_sq]

/-- `chi` is its own inverse. -/
@[simp]
theorem chi_inv : chi⁻¹ = chi :=
  (eq_inv_of_mul_eq_one_right chi_mul_self).symm

end Papers.arxiv_2201_00209

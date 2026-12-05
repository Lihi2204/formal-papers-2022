module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernanda D. de Melo Hernández, Cesar A.
   Hernández Melo, Horacio Tapia-Recillas, "About quadratic residues in a class of rings",
   arXiv:2207.04002 (v1), https://arxiv.org/abs/2207.04002v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Nilpotent.QuadraticResidues
public import PaperLib.RingTheory.Nilpotent.NilIdeal

import Mathlib.Algebra.Ring.Invertible
import Mathlib.Data.ZMod.Basic

/-!
# Basic Facts on Quadratic Residues Modulo Nil Ideals

This module formalizes Section `\label{BF}` ("Notations and basic facts") of Fernanda D. de Melo
Hernández, César A. Hernández Melo, and Horacio Tapia-Recillas, *About quadratic residues in a
class of rings* (`arXiv:2207.04002v1`), working over the canonical carriers `Ring.quadResUnits`,
`Ring.sqSolutions`, `Ideal.sqCosetPreimage`, and `Ideal.IsNil` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04002.unit_coset_iff_quotient`,
  `Papers.arxiv_2207_04002.card_units_eq_mul_card_quotient`:
  unit lifting and unit cardinality modulo a two-sided nil ideal.
* `Papers.arxiv_2207_04002.cosetSqMap`, `Papers.arxiv_2207_04002.quadN2_bijective`,
  `Papers.arxiv_2207_04002.quadN2_existsUnique`,
  `Papers.arxiv_2207_04002.quadN2_one_step_counterexample`,
  `Papers.arxiv_2207_04002.quadN2_one_step_of_sq_eq_bot`:
  bijectivity of squaring on cosets modulo a nil ideal, a concrete
  counterexample on `ZMod 27` showing that the one-step surjectivity formula in the proof of
  `\label{quadN2}` requires `N ^ 2 = ⊥`, and the sharp sufficiency theorem under `N ^ 2 = ⊥`.
* `Papers.arxiv_2207_04002.coroe_part1`, `Papers.arxiv_2207_04002.coroe_part1_iff`,
  `Papers.arxiv_2207_04002.coroe_part2`, `Papers.arxiv_2207_04002.coroe_part3_equiv`,
  `Papers.arxiv_2207_04002.coroe_part3`, `Papers.arxiv_2207_04002.sqCosetPreimageEquiv`,
  `Papers.arxiv_2207_04002.card_sqCosetPreimage`,
  `Papers.arxiv_2207_04002.units_eq_iUnion_sqCosetPreimage`,
  `Papers.arxiv_2207_04002.coroe_part4`,
  `Papers.arxiv_2207_04002.coroe_part5_pos`, `Papers.arxiv_2207_04002.coroe_part5_a_mul`,
  `Papers.arxiv_2207_04002.coroe_part5_a_dvd`, `Papers.arxiv_2207_04002.coroe_part5_a`,
  `Papers.arxiv_2207_04002.coroe_part5_b_mul`, `Papers.arxiv_2207_04002.coroe_part5_b`,
  `Papers.arxiv_2207_04002.coroe_part5_b_div`, `Papers.arxiv_2207_04002.coroe_part5_c_mul`,
  `Papers.arxiv_2207_04002.coroe_part5_c`, `Papers.arxiv_2207_04002.coroe_part5`:
  lifting of invertible quadratic residues, solution-fiber bijections, coset-preimage
  decompositions, and cardinality formulas.
* `Papers.arxiv_2207_04002.productring_part1`,
  `Papers.arxiv_2207_04002.productring_part2`,
  `Papers.arxiv_2207_04002.productring_part3`,
  `Papers.arxiv_2207_04002.productring_part4_pos`,
  `Papers.arxiv_2207_04002.productring_part4_mul_quotient`,
  `Papers.arxiv_2207_04002.productring_part4_dvd_quotient`,
  `Papers.arxiv_2207_04002.productring_part4_mul_units`,
  `Papers.arxiv_2207_04002.productring_part4_dvd_units`,
  `Papers.arxiv_2207_04002.productring_part4_prod_div`,
  `Papers.arxiv_2207_04002.productring_part4_div_quotient`,
  `Papers.arxiv_2207_04002.productring_part4_div_units`,
  `Papers.arxiv_2207_04002.productring_part4`, and their `Fin m` specializations
  `productring_part1_fin` through `productring_part4_fin`:
  direct-product extensions.
* `Papers.arxiv_2207_04002.jacobson_nondegenerate_witness`,
  `Papers.arxiv_2207_04002.coroe_nondegenerate_witness`,
  `Papers.arxiv_2207_04002.productring_nondegenerate_witness`:
  unconditional non-degenerate joint-hypothesis witnesses for `\label{jacobson}` and
  `\label{fcunits}` on `ZMod 27`, for `\label{coroe}` on `ZMod 27`, and for `\label{productring}`
  on the product of `ZMod 9` and `ZMod 25`.

## Source correspondence

* `main.tex` (`arXiv:2207.04002v1`), Section 2 ("Notations and
  basic facts", lines 100–304):
  * Proposition `\label{jacobson}` and `\label{fcunits}` (lines 104–115).
  * Proposition `\label{quadN2}` (lines 119–140).
  * Proposition `\label{coroe}` (`\label{ide1}`, lines 159–248).
  * Proposition `\label{productring}` (`\label{idea1}`–`\label{idea4}`, lines 268–303).

## Formalization notes

In `arXiv:2207.04002v1`, the surjectivity step in the proof of `\label{quadN2}` (`main.tex`,
lines 135–138) writes that for `g ^ 2 = a + n₀` with `n₀ ∈ N` and arbitrary `n ∈ N`, the
single-step Newton update `g + (2 * g)⁻¹ * (n - n₀)` squares to `a + n`. Expanding the square
yields `a + n + ((2 * g)⁻¹ * (n - n₀)) ^ 2`, which equals `a + n` whenever `N ^ 2 = ⊥` (proved
in `Papers.arxiv_2207_04002.quadN2_one_step_of_sq_eq_bot`) but can differ from `a + n` when
`N ^ 2 ≠ ⊥`, as shown by `Papers.arxiv_2207_04002.quadN2_one_step_counterexample` on `ZMod 27`
with `N = Ideal.span {3}`. The statement of `\label{quadN2}` itself holds unconditionally for
every nil ideal via iterated Newton--Hensel updates and is formalized in
`Papers.arxiv_2207_04002.cosetSqEquiv`, `Papers.arxiv_2207_04002.quadN2_bijective`, and
`Papers.arxiv_2207_04002.quadN2_existsUnique`.
-/

public section

namespace Papers.arxiv_2207_04002

/-! ### Units Modulo a Nil Ideal -/

section NilUnits

/-- Over an associative ring `R` with a two-sided nil ideal `N`, a residue class
`Ideal.Quotient.mk N f` is a unit in `R ⧸ N` if and only if every element `g` in the coset of `f`
modulo `N` is a unit in `R`. -/
theorem unit_coset_iff_quotient {R : Type*} [Ring R] {N : Ideal R} [N.IsTwoSided]
    (hN : N.IsNil) {f : R} :
    IsUnit (Ideal.Quotient.mk N f) ↔
      ∀ g : R, Ideal.Quotient.mk N g = Ideal.Quotient.mk N f → IsUnit g :=
  hN.isUnit_coset_iff

/-- Over an associative ring `R` with a two-sided nil ideal `N`, the unit group cardinalities
satisfy `Nat.card Rˣ = Nat.card N * Nat.card (R ⧸ N)ˣ` (in particular, for every finite ring
`R`). -/
theorem card_units_eq_mul_card_quotient {R : Type*} [Ring R] {N : Ideal R} [N.IsTwoSided]
    (hN : N.IsNil) :
    Nat.card Rˣ = Nat.card N * Nat.card (R ⧸ N)ˣ :=
  hN.card_units_eq_mul_card_quotient

end NilUnits

/-! ### Squaring on Cosets Modulo a Nil Ideal -/

section CosetSquaring

private noncomputable def newtonStep {R : Type*} [CommRing R] (b x : R) : R :=
  x - (x ^ 2 - b) * Ring.inverse (2 * x)

private lemma newtonStep_sq_sub {R : Type*} [CommRing R] {b x : R} (hx : IsUnit (2 * x)) :
    (newtonStep b x) ^ 2 - b = (x ^ 2 - b) ^ 2 * (Ring.inverse (2 * x)) ^ 2 := by
  dsimp only [newtonStep]
  set v := Ring.inverse (2 * x)
  calc
    (x - (x ^ 2 - b) * v) ^ 2 - b
      = x ^ 2 - (2 * x * v) * (x ^ 2 - b) + (x ^ 2 - b) ^ 2 * v ^ 2 - b := by ring
    _ = x ^ 2 - 1 * (x ^ 2 - b) + (x ^ 2 - b) ^ 2 * v ^ 2 - b := by
      rw [Ring.mul_inverse_cancel _ hx]
    _ = (x ^ 2 - b) ^ 2 * v ^ 2 := by ring

private lemma existsUnique_sq_in_coset {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    {a g : R} (hga : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a)
    (h2g : IsUnit (Ideal.Quotient.mk N (2 * g))) {b : R}
    (hb : Ideal.Quotient.mk N b = Ideal.Quotient.mk N a) :
    ∃! y : R, Ideal.Quotient.mk N y = Ideal.Quotient.mk N g ∧ y ^ 2 = b := by
  have huniq : ∀ x y : R,
      Ideal.Quotient.mk N x = Ideal.Quotient.mk N g → x ^ 2 = b →
      Ideal.Quotient.mk N y = Ideal.Quotient.mk N g → y ^ 2 = b → x = y := by
    intro x y hx hx2 hy hy2
    have hsum_mk : Ideal.Quotient.mk N (x + y) = Ideal.Quotient.mk N (2 * g) := by
      rw [map_add, hx, hy, ← two_mul, map_mul, map_ofNat]
    have hsum_unit : IsUnit (x + y) := hN.isUnit_coset_iff.mp h2g (x + y) hsum_mk
    have hdiff : (x - y) * (x + y) = 0 := by
      calc
        (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
        _ = b - b := by rw [hx2, hy2]
        _ = 0 := sub_self b
    exact sub_eq_zero.mp (hsum_unit.mul_left_eq_zero.mp hdiff)
  have hiter : ∀ k : ℕ,
      Ideal.Quotient.mk N ((newtonStep b)^[k] g) = Ideal.Quotient.mk N g ∧
        ∃ c : R, ((newtonStep b)^[k] g) ^ 2 - b = (g ^ 2 - b) ^ (2 ^ k) * c := by
    intro k
    induction k with
    | zero =>
      exact ⟨rfl, 1, by simp⟩
    | succ k ih =>
      obtain ⟨hxk, c, hc⟩ := ih
      let xk := (newtonStep b)^[k] g
      have h2xk_mk : Ideal.Quotient.mk N (2 * xk) = Ideal.Quotient.mk N (2 * g) := by
        rw [map_mul, hxk, ← map_mul]
      have h2xk : IsUnit (2 * xk) := hN.isUnit_coset_iff.mp h2g (2 * xk) h2xk_mk
      have hxk_sq_sub : Ideal.Quotient.mk N (xk ^ 2 - b) = 0 := by
        rw [map_sub, map_pow, hxk, hga, hb, sub_self]
      rw [Function.iterate_succ_apply']
      refine ⟨?_, c ^ 2 * (Ring.inverse (2 * xk)) ^ 2, ?_⟩
      · change Ideal.Quotient.mk N (xk - (xk ^ 2 - b) * Ring.inverse (2 * xk)) =
          Ideal.Quotient.mk N g
        rw [map_sub, map_mul, hxk_sq_sub, zero_mul, sub_zero, hxk]
      · rw [newtonStep_sq_sub h2xk, hc, mul_pow, ← pow_mul, ← pow_succ, mul_assoc]
  have hnil : IsNilpotent (g ^ 2 - b) := by
    apply Ideal.isNil_iff.mp hN
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hga, hb, sub_self]
  obtain ⟨m, hm⟩ := hnil
  obtain ⟨hxm_coset, c, hc⟩ := hiter m
  have hpow_le : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hpow_zero : (g ^ 2 - b) ^ (2 ^ m) = 0 := by
    rw [← Nat.add_sub_of_le hpow_le, pow_add, hm, zero_mul]
  have hxm_sq : ((newtonStep b)^[m] g) ^ 2 = b := by
    rw [← sub_eq_zero, hc, hpow_zero, zero_mul]
  exact ⟨(newtonStep b)^[m] g, ⟨hxm_coset, hxm_sq⟩,
    fun y hy ↦ huniq y ((newtonStep b)^[m] g) hy.1 hy.2 hxm_coset hxm_sq⟩

/-- The squaring map `x ↦ x ^ 2` from the coset of `g` modulo `N` to the coset of `a` modulo `N`
under the hypothesis `(Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a`. -/
def cosetSqMap {R : Type*} [CommRing R] {N : Ideal R} {a g : R}
    (hga : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a) :
    {x : R // Ideal.Quotient.mk N x = Ideal.Quotient.mk N g} →
      {b : R // Ideal.Quotient.mk N b = Ideal.Quotient.mk N a} :=
  fun x ↦ ⟨(x : R) ^ 2, by rw [map_pow, x.2, hga]⟩

/-- Definitional expansion of `cosetSqMap`. -/
theorem cosetSqMap_def {R : Type*} [CommRing R] {N : Ideal R} {a g : R}
    (hga : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a) :
    cosetSqMap hga = fun x ↦ ⟨(x : R) ^ 2, by rw [map_pow, x.2, hga]⟩ := by
  rfl

/-- Evaluation of `cosetSqMap` on a coset representative `x`. -/
@[simp]
theorem cosetSqMap_apply {R : Type*} [CommRing R] {N : Ideal R} {a g : R}
    (hga : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a)
    (x : {x : R // Ideal.Quotient.mk N x = Ideal.Quotient.mk N g}) :
    cosetSqMap hga x = ⟨(x : R) ^ 2, by rw [map_pow, x.2, hga]⟩ := by
  rfl

/-- Equivalence induced by `cosetSqMap` between `g + N` and `a + N` modulo a nil ideal `N`. -/
noncomputable def cosetSqEquiv {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil) {a g : R}
    (hga : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a)
    (h2g : IsUnit (Ideal.Quotient.mk N (2 * g))) :
    {x : R // Ideal.Quotient.mk N x = Ideal.Quotient.mk N g} ≃
      {b : R // Ideal.Quotient.mk N b = Ideal.Quotient.mk N a} where
  toFun := cosetSqMap hga
  invFun b :=
    let hex := (existsUnique_sq_in_coset hN hga h2g b.2).exists
    ⟨hex.choose, hex.choose_spec.1⟩
  left_inv x := by
    have hx : Ideal.Quotient.mk N ((x : R) ^ 2) = Ideal.Quotient.mk N a := by
      rw [map_pow, x.2, hga]
    exact Subtype.ext ((existsUnique_sq_in_coset hN hga h2g hx).unique
      (existsUnique_sq_in_coset hN hga h2g hx).exists.choose_spec ⟨x.2, rfl⟩)
  right_inv b := Subtype.ext (existsUnique_sq_in_coset hN hga h2g b.2).exists.choose_spec.2

/-- If `N` is a nil ideal of a commutative ring `R`,
`(Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a`, and `Ideal.Quotient.mk N (2 * g)` is a
unit in `R ⧸ N`, then `cosetSqMap hga` is bijective. -/
theorem quadN2_bijective {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil) {a g : R}
    (hga : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a)
    (h2g : IsUnit (Ideal.Quotient.mk N (2 * g))) :
    Function.Bijective (cosetSqMap hga) :=
  (cosetSqEquiv hN hga h2g).bijective

/-- Under the hypotheses of `quadN2_bijective`, every element `b` in the coset of `a` modulo `N`
is a square in `R` and admits a unique square root in the coset of `g` modulo `N`. -/
theorem quadN2_existsUnique {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil) {a g : R}
    (hga : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N a)
    (h2g : IsUnit (Ideal.Quotient.mk N (2 * g))) :
    ∀ b : R, Ideal.Quotient.mk N b = Ideal.Quotient.mk N a →
      (∃ y : R, y ^ 2 = b) ∧
        ∃! y : R, Ideal.Quotient.mk N y = Ideal.Quotient.mk N g ∧ y ^ 2 = b := by
  intro b hb
  have huniq := existsUnique_sq_in_coset hN hga h2g hb
  exact ⟨⟨huniq.exists.choose, huniq.exists.choose_spec.2⟩, huniq⟩

/-- Concrete counterexample on `ZMod 27` with `N = Ideal.span {3}` showing that when `N ^ 2 ≠ ⊥`,
the single-step candidate `g + (2 * g)⁻¹ * (n - n₀)` with `a = 1`, `g = 1`, `n₀ = 0 ∈ N`,
`n = 6 ∈ N`, and `(2 * 1)⁻¹ = 14` fails to square to `a + n = 7` (its square is `16 ≠ 7`), even
though all hypotheses of coset-squaring bijectivity hold and `13` is the unique true square root
of `7` in `1 + N`. -/
theorem quadN2_one_step_counterexample :
    let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
    N.IsNil ∧
    N ^ 2 ≠ ⊥ ∧
    (Ideal.Quotient.mk N (1 : ZMod 27)) ^ 2 = Ideal.Quotient.mk N (1 : ZMod 27) ∧
    IsUnit (Ideal.Quotient.mk N (2 * (1 : ZMod 27))) ∧
    (0 : ZMod 27) ∈ N ∧
    (1 : ZMod 27) ^ 2 = 1 + 0 ∧
    (6 : ZMod 27) ∈ N ∧
    IsUnit (2 * (1 : ZMod 27)) ∧
    (2 * (1 : ZMod 27)) * 14 = 1 ∧
    (1 + 14 * (6 - 0) : ZMod 27) ^ 2 ≠ 1 + 6 ∧
    (Ideal.Quotient.mk N (13 : ZMod 27) = Ideal.Quotient.mk N (1 : ZMod 27) ∧
      (13 : ZMod 27) ^ 2 = 1 + 6) := by
  dsimp only
  have h2_unit : IsUnit (2 * (1 : ZMod 27)) :=
    isUnit_iff_exists_inv.mpr ⟨14, by decide⟩
  have h6_mem : (6 : ZMod 27) ∈ Ideal.span {(3 : ZMod 27)} := by
    rw [Ideal.mem_span_singleton']
    exact ⟨2, by decide⟩
  have h13_coset :
      Ideal.Quotient.mk (Ideal.span {(3 : ZMod 27)}) (13 : ZMod 27) =
        Ideal.Quotient.mk (Ideal.span {(3 : ZMod 27)}) (1 : ZMod 27) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨4, by decide⟩
  refine ⟨Ideal.isNil_span_three_zmod_27, Ideal.span_three_zmod_27_sq_ne_bot,
    by rw [map_one, one_pow], ?_, Ideal.zero_mem _, by decide, h6_mem, h2_unit, by decide,
    by decide, h13_coset, by decide⟩
  exact h2_unit.map (Ideal.Quotient.mk (Ideal.span {(3 : ZMod 27)}))

/-- Sharp sufficiency condition `N ^ 2 = ⊥` for the single-step Newton formula in
`\label{quadN2}`: if `N ^ 2 = ⊥`, `n₀ ∈ N`, `n ∈ N`, `g ^ 2 = a + n₀`, and
`IsUnit (Ideal.Quotient.mk N (2 * g))`, then `IsUnit (2 * g)` and
`(g + Ring.inverse (2 * g) * (n - n₀)) ^ 2 = a + n`. -/
theorem quadN2_one_step_of_sq_eq_bot {R : Type*} [CommRing R] {N : Ideal R}
    (hN2 : N ^ 2 = ⊥) {a g n₀ n : R} (hn₀ : n₀ ∈ N) (hn : n ∈ N)
    (hg2 : g ^ 2 = a + n₀) (h2g : IsUnit (Ideal.Quotient.mk N (2 * g))) :
    IsUnit (2 * g) ∧ (g + Ring.inverse (2 * g) * (n - n₀)) ^ 2 = a + n := by
  have hN : N.IsNil := Ideal.IsNil.of_isNilpotent ⟨2, by rw [Ideal.zero_eq_bot]; exact hN2⟩
  have hunit : IsUnit (2 * g) := hN.isUnit_quotient_mk_iff.mp h2g
  refine ⟨hunit, ?_⟩
  set v := Ring.inverse (2 * g)
  have hd_mem : v * (n - n₀) ∈ N := N.mul_mem_left v (N.sub_mem hn hn₀)
  have hd_sq : (v * (n - n₀)) ^ 2 = 0 := by
    rw [sq]
    rw [← Ideal.mem_bot, ← hN2, sq]
    exact Ideal.mul_mem_mul hd_mem hd_mem
  calc
    (g + v * (n - n₀)) ^ 2
      = g ^ 2 + (2 * g * v) * (n - n₀) + (v * (n - n₀)) ^ 2 := by ring
    _ = (a + n₀) + 1 * (n - n₀) + 0 := by
      rw [hg2, Ring.mul_inverse_cancel _ hunit, hd_sq]
    _ = a + n := by ring

end CosetSquaring

/-! ### Lifting Invertible Quadratic Residues and Cardinality Formulas -/

section LiftingAndCardinalities

private lemma quotient_mk_mem_quadResUnits {R : Type*} [CommRing R] {N : Ideal R} {a : R}
    (ha : a ∈ Ring.quadResUnits R) :
    Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N) := by
  obtain ⟨u, hu, rfl⟩ := Ring.mem_quadResUnits_iff_exists_isUnit.mp ha
  exact Ring.mem_quadResUnits_iff_exists_isUnit.mpr
    ⟨Ideal.Quotient.mk N u, hu.map (Ideal.Quotient.mk N), (map_pow _ u 2).symm⟩

/-- If `N` is a nil ideal of a commutative ring `R` such that `Ideal.Quotient.mk N 2` is a unit,
then `Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N)` if and only if every element `b` in the
coset of `a` modulo `N` lies in `Ring.quadResUnits R`. -/
theorem coroe_part1 {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {a : R} :
    Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N) ↔
      ∀ b : R, Ideal.Quotient.mk N b = Ideal.Quotient.mk N a → b ∈ Ring.quadResUnits R := by
  refine ⟨fun ha b hb ↦ ?_, fun h ↦ quotient_mk_mem_quadResUnits (h a rfl)⟩
  obtain ⟨q, hq_unit, hq_sq⟩ := Ring.mem_quadResUnits_iff_exists_isUnit.mp ha
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h2g : IsUnit (Ideal.Quotient.mk N (2 * g)) := by
    rw [map_mul, map_ofNat]
    exact h2.mul hq_unit
  obtain ⟨x, ⟨-, hx2⟩, -⟩ := existsUnique_sq_in_coset hN hq_sq h2g hb
  refine Ring.mem_quadResUnits_iff.mpr ⟨⟨x, by rw [← hx2, sq]⟩, ?_⟩
  exact hN.isUnit_quotient_mk_iff.mp (hb ▸ (Ring.mem_quadResUnits_iff.mp ha).2)

/-- Pointwise lifting equivalence for invertible quadratic residues modulo a nil ideal `N` when
`Ideal.Quotient.mk N 2` is a unit. -/
theorem coroe_part1_iff {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {a : R} :
    a ∈ Ring.quadResUnits R ↔ Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N) :=
  ⟨quotient_mk_mem_quadResUnits, fun ha ↦ (coroe_part1 hN h2).mp ha a rfl⟩

private noncomputable def quadResUnitsEquivProd {R : Type*} [CommRing R] {N : Ideal R}
    (hN : N.IsNil) (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) :
    Ring.quadResUnits R ≃ Ring.quadResUnits (R ⧸ N) × N where
  toFun x :=
    (⟨Ideal.Quotient.mk N (x : R), (coroe_part1_iff hN h2).mp x.2⟩,
      ⟨(x : R) - (Ideal.Quotient.mk N (x : R)).out,
        Ideal.Quotient.eq.mp (Quotient.out_eq' _).symm⟩)
  invFun p :=
    have hp : (p.1 : R ⧸ N).out + (p.2 : R) ∈ Ring.quadResUnits R := by
      have hq : Ideal.Quotient.mk N (p.1 : R ⧸ N).out = (p.1 : R ⧸ N) := Quotient.out_eq' _
      rw [coroe_part1_iff hN h2, map_add, hq, Ideal.Quotient.eq_zero_iff_mem.mpr p.2.2, add_zero]
      exact p.1.2
    ⟨(p.1 : R ⧸ N).out + (p.2 : R), hp⟩
  left_inv x := Subtype.ext (add_sub_cancel _ _)
  right_inv p := by
    have hp : Ideal.Quotient.mk N (p.1 : R ⧸ N).out = (p.1 : R ⧸ N) := Quotient.out_eq' _
    ext
    · simp [hp, Ideal.Quotient.eq_zero_iff_mem.mpr p.2.2]
    · simp [hp, Ideal.Quotient.eq_zero_iff_mem.mpr p.2.2]

/-- If `N` is a nil ideal of a commutative ring `R` with `IsUnit (Ideal.Quotient.mk N 2)`, then
`Nat.card (Ring.quadResUnits R) = Nat.card N * Nat.card (Ring.quadResUnits (R ⧸ N))`. -/
theorem coroe_part2 {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) :
    Nat.card (Ring.quadResUnits R) =
      Nat.card N * Nat.card (Ring.quadResUnits (R ⧸ N)) := by
  rw [Nat.card_congr (quadResUnitsEquivProd hN h2), Nat.card_prod, mul_comm]

/-- Bijection `Ring.sqSolutions R b ≃ Ring.sqSolutions (R ⧸ N) (Ideal.Quotient.mk N a)` induced
by the quotient map `Ideal.Quotient.mk N` whenever `N` is nil, `Ideal.Quotient.mk N 2` is a unit,
`Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N)`, and
`Ideal.Quotient.mk N b = Ideal.Quotient.mk N a`. -/
noncomputable def coroe_part3_equiv {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {a b : R}
    (ha : Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N))
    (hb : Ideal.Quotient.mk N b = Ideal.Quotient.mk N a) :
    Ring.sqSolutions R b ≃ Ring.sqSolutions (R ⧸ N) (Ideal.Quotient.mk N a) where
  toFun x :=
    ⟨Ideal.Quotient.mk N (x : R), by
      rw [Ring.mem_sqSolutions_iff, ← map_pow, Ring.mem_sqSolutions_iff.mp x.2, hb]⟩
  invFun y :=
    have hout : Ideal.Quotient.mk N (y : R ⧸ N).out = (y : R ⧸ N) := Quotient.out_eq' _
    have hg : (Ideal.Quotient.mk N (y : R ⧸ N).out) ^ 2 = Ideal.Quotient.mk N a := by
      rw [hout]
      exact Ring.mem_sqSolutions_iff.mp y.2
    have h2g : IsUnit (Ideal.Quotient.mk N (2 * (y : R ⧸ N).out)) := by
      have hy_unit : IsUnit (y : R ⧸ N) := by
        apply isUnit_of_mul_isUnit_left (y := (y : R ⧸ N))
        rw [← sq, Ring.mem_sqSolutions_iff.mp y.2]
        exact (Ring.mem_quadResUnits_iff.mp ha).2
      rw [map_mul, map_ofNat, hout]
      exact h2.mul hy_unit
    let hex := (existsUnique_sq_in_coset hN hg h2g hb).exists
    ⟨hex.choose, Ring.mem_sqSolutions_iff.mpr hex.choose_spec.2⟩
  left_inv x := by
    apply Subtype.ext
    have hmk : Ideal.Quotient.mk N ((Ideal.Quotient.mk N (x : R)).out) =
        Ideal.Quotient.mk N (x : R) :=
      Quotient.out_eq' _
    have hg : (Ideal.Quotient.mk N ((Ideal.Quotient.mk N (x : R)).out)) ^ 2 =
        Ideal.Quotient.mk N a := by
      rw [hmk, ← map_pow, Ring.mem_sqSolutions_iff.mp x.2, hb]
    have h2g : IsUnit (Ideal.Quotient.mk N (2 * (Ideal.Quotient.mk N (x : R)).out)) := by
      have hx_unit : IsUnit (Ideal.Quotient.mk N (x : R)) := by
        apply isUnit_of_mul_isUnit_left (y := Ideal.Quotient.mk N (x : R))
        rw [← sq, ← map_pow, Ring.mem_sqSolutions_iff.mp x.2, hb]
        exact (Ring.mem_quadResUnits_iff.mp ha).2
      rw [map_mul, map_ofNat, hmk]
      exact h2.mul hx_unit
    exact (existsUnique_sq_in_coset hN hg h2g hb).unique
      (existsUnique_sq_in_coset hN hg h2g hb).exists.choose_spec
      ⟨hmk.symm, Ring.mem_sqSolutions_iff.mp x.2⟩
  right_inv y := by
    apply Subtype.ext
    have hout : Ideal.Quotient.mk N (y : R ⧸ N).out = (y : R ⧸ N) := Quotient.out_eq' _
    have hg : (Ideal.Quotient.mk N (y : R ⧸ N).out) ^ 2 = Ideal.Quotient.mk N a := by
      rw [hout]
      exact Ring.mem_sqSolutions_iff.mp y.2
    have h2g : IsUnit (Ideal.Quotient.mk N (2 * (y : R ⧸ N).out)) := by
      have hy_unit : IsUnit (y : R ⧸ N) := by
        apply isUnit_of_mul_isUnit_left (y := (y : R ⧸ N))
        rw [← sq, Ring.mem_sqSolutions_iff.mp y.2]
        exact (Ring.mem_quadResUnits_iff.mp ha).2
      rw [map_mul, map_ofNat, hout]
      exact h2.mul hy_unit
    exact ((existsUnique_sq_in_coset hN hg h2g hb).exists.choose_spec.1).trans hout

/-- Evaluation of `coroe_part3_equiv` on a square root `x : Ring.sqSolutions R b`. -/
@[simp]
theorem coroe_part3_equiv_apply {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {a b : R}
    (ha : Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N))
    (hb : Ideal.Quotient.mk N b = Ideal.Quotient.mk N a) (x : Ring.sqSolutions R b) :
    ((coroe_part3_equiv hN h2 ha hb x : R ⧸ N)) = Ideal.Quotient.mk N (x : R) := by
  rfl

/-- Under the hypotheses of `coroe_part1`, if `Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N)`
then every `b` in the coset of `a` modulo `N` has the same square-root count in `R` as
`Ideal.Quotient.mk N a` has in `R ⧸ N`. -/
theorem coroe_part3 {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {a : R}
    (ha : Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N)) :
    ∀ b : R, Ideal.Quotient.mk N b = Ideal.Quotient.mk N a →
      Nat.card (Ring.sqSolutions R b) =
        Nat.card (Ring.sqSolutions (R ⧸ N) (Ideal.Quotient.mk N a)) :=
  fun _ hb ↦ Nat.card_congr (coroe_part3_equiv hN h2 ha hb)

/-- Product decomposition
`Ideal.sqCosetPreimage N a ≃ Ring.sqSolutions (R ⧸ N) (Ideal.Quotient.mk N a) × N` of the
square-coset preimage `Ideal.sqCosetPreimage N a` modulo a nil ideal `N` when
`IsUnit (Ideal.Quotient.mk N 2)` and `Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N)`. -/
noncomputable def sqCosetPreimageEquiv {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {a : R}
    (ha : Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N)) :
    Ideal.sqCosetPreimage N a ≃
      Ring.sqSolutions (R ⧸ N) (Ideal.Quotient.mk N a) × N where
  toFun y :=
    (⟨Ideal.Quotient.mk N (y : R), by
        rw [Ring.mem_sqSolutions_iff, ← map_pow]
        exact Ideal.mem_sqCosetPreimage_iff.mp y.2⟩,
      ⟨(y : R) ^ 2 - a, Ideal.mem_sqCosetPreimage_iff_sub_mem.mp y.2⟩)
  invFun p :=
    have hb : Ideal.Quotient.mk N (a + (p.2 : R)) = Ideal.Quotient.mk N a := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr p.2.2, add_zero]
    let x := (coroe_part3_equiv hN h2 ha hb).symm p.1
    ⟨(x : R), Ideal.mem_sqCosetPreimage_iff.mpr (by
      rw [Ring.mem_sqSolutions_iff.mp x.2, hb])⟩
  left_inv y := by
    apply Subtype.ext
    have hb : Ideal.Quotient.mk N (a + ((y : R) ^ 2 - a)) = Ideal.Quotient.mk N a := by
      rw [add_sub_cancel]
      exact Ideal.mem_sqCosetPreimage_iff.mp y.2
    let y' : Ring.sqSolutions R (a + ((y : R) ^ 2 - a)) :=
      ⟨(y : R), Ring.mem_sqSolutions_iff.mpr (add_sub_cancel a ((y : R) ^ 2)).symm⟩
    have hy' : coroe_part3_equiv hN h2 ha hb y' =
        ⟨Ideal.Quotient.mk N (y : R), by
          rw [Ring.mem_sqSolutions_iff, ← map_pow]
          exact Ideal.mem_sqCosetPreimage_iff.mp y.2⟩ :=
      Subtype.ext (coroe_part3_equiv_apply hN h2 ha hb y')
    have hsymm :
        (coroe_part3_equiv hN h2 ha hb).symm
          ⟨Ideal.Quotient.mk N (y : R), by
            rw [Ring.mem_sqSolutions_iff, ← map_pow]
            exact Ideal.mem_sqCosetPreimage_iff.mp y.2⟩ = y' := by
      rw [← hy', Equiv.symm_apply_apply]
    change (((coroe_part3_equiv hN h2 ha hb).symm
      ⟨Ideal.Quotient.mk N (y : R), by
        rw [Ring.mem_sqSolutions_iff, ← map_pow]
        exact Ideal.mem_sqCosetPreimage_iff.mp y.2⟩ : R)) = (y : R)
    rw [hsymm]
  right_inv p := by
    rcases p with ⟨q, n⟩
    have hb : Ideal.Quotient.mk N (a + (n : R)) = Ideal.Quotient.mk N a := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr n.2, add_zero]
    let x := (coroe_part3_equiv hN h2 ha hb).symm q
    ext
    · change Ideal.Quotient.mk N (x : R) = (q : R ⧸ N)
      rw [← coroe_part3_equiv_apply hN h2 ha hb x]
      exact congrArg Subtype.val ((coroe_part3_equiv hN h2 ha hb).apply_symm_apply q)
    · change (x : R) ^ 2 - a = (n : R)
      rw [Ring.mem_sqSolutions_iff.mp x.2, add_sub_cancel_left]

/-- Evaluation of `sqCosetPreimageEquiv` on `y : Ideal.sqCosetPreimage N a`. -/
@[simp]
theorem sqCosetPreimageEquiv_apply {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {a : R}
    (ha : Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N))
    (y : Ideal.sqCosetPreimage N a) :
    sqCosetPreimageEquiv hN h2 ha y =
      (⟨Ideal.Quotient.mk N (y : R), by
          rw [Ring.mem_sqSolutions_iff, ← map_pow]
          exact Ideal.mem_sqCosetPreimage_iff.mp y.2⟩,
        ⟨(y : R) ^ 2 - a, Ideal.mem_sqCosetPreimage_iff_sub_mem.mp y.2⟩) := by
  rfl

/-- Cardinality of the square-coset preimage `Ideal.sqCosetPreimage N a` modulo a nil ideal `N`
when `IsUnit (Ideal.Quotient.mk N 2)` and `Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N)`. -/
theorem card_sqCosetPreimage {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {a : R}
    (ha : Ideal.Quotient.mk N a ∈ Ring.quadResUnits (R ⧸ N)) :
    Nat.card (Ideal.sqCosetPreimage N a) =
      Nat.card (Ring.sqSolutions (R ⧸ N) (Ideal.Quotient.mk N a)) * Nat.card N := by
  rw [Nat.card_congr (sqCosetPreimageEquiv hN h2 ha), Nat.card_prod]

/-- Decomposition of the unit set of `R` as the union of the square-coset preimages
`Ideal.sqCosetPreimage N c.1.out` indexed by `c : Ring.quadResUnits (R ⧸ N)`. -/
theorem units_eq_iUnion_sqCosetPreimage {R : Type*} [CommRing R] {N : Ideal R} (hN : N.IsNil) :
    {x : R | IsUnit x} =
      ⋃ c : Ring.quadResUnits (R ⧸ N), Ideal.sqCosetPreimage N c.1.out := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Ideal.mem_sqCosetPreimage_iff]
  constructor
  · intro hx
    refine ⟨⟨Ideal.Quotient.mk N (x ^ 2), ?_⟩, ?_⟩
    · rw [map_pow]
      exact Ring.IsUnit.sq_mem_quadResUnits (hN.isUnit_quotient_mk_iff.mpr hx)
    · exact (Quotient.out_eq' _).symm
  · rintro ⟨c, hc⟩
    have hq : Ideal.Quotient.mk N c.1.out = c.1 := Quotient.out_eq' _
    have hsq_unit : IsUnit ((Ideal.Quotient.mk N x) ^ 2) := by
      rw [← map_pow, hc, hq]
      exact (Ring.mem_quadResUnits_iff.mp c.2).2
    rw [sq] at hsq_unit
    exact hN.isUnit_quotient_mk_iff.mp (isUnit_of_mul_isUnit_left hsq_unit)

private noncomputable def unitsEquivSigmaSqCosetPreimage {R : Type*} [CommRing R] {N : Ideal R}
    (hN : N.IsNil) :
    Rˣ ≃ Σ c : Ring.quadResUnits (R ⧸ N), Ideal.sqCosetPreimage N c.1.out where
  toFun u :=
    ⟨⟨Ideal.Quotient.mk N ((u : R) ^ 2), by
        rw [map_pow]
        exact Ring.IsUnit.sq_mem_quadResUnits (u.isUnit.map (Ideal.Quotient.mk N))⟩,
      ⟨(u : R), Ideal.mem_sqCosetPreimage_iff.mpr (Quotient.out_eq' _).symm⟩⟩
  invFun p :=
    have hu : IsUnit (p.2 : R) := by
      have hq : Ideal.Quotient.mk N p.1.1.out = p.1.1 := Quotient.out_eq' _
      have hsq_unit : IsUnit ((Ideal.Quotient.mk N (p.2 : R)) ^ 2) := by
        rw [← map_pow, Ideal.mem_sqCosetPreimage_iff.mp p.2.2, hq]
        exact (Ring.mem_quadResUnits_iff.mp p.1.2).2
      rw [sq] at hsq_unit
      exact hN.isUnit_quotient_mk_iff.mp (isUnit_of_mul_isUnit_left hsq_unit)
    hu.unit
  left_inv u := Units.ext rfl
  right_inv p := by
    rcases p with ⟨c, ⟨y, hy⟩⟩
    have hq : Ideal.Quotient.mk N c.1.out = c.1 := Quotient.out_eq' _
    have hc : (⟨Ideal.Quotient.mk N (y ^ 2), by
        rw [map_pow]
        have hsq_unit : IsUnit ((Ideal.Quotient.mk N y) ^ 2) := by
          rw [← map_pow, Ideal.mem_sqCosetPreimage_iff.mp hy, hq]
          exact (Ring.mem_quadResUnits_iff.mp c.2).2
        rw [sq] at hsq_unit
        exact Ring.IsUnit.sq_mem_quadResUnits (isUnit_of_mul_isUnit_left hsq_unit)⟩ :
        Ring.quadResUnits (R ⧸ N)) = c := by
      apply Subtype.ext
      dsimp only
      rw [Ideal.mem_sqCosetPreimage_iff.mp hy, hq]
    refine Sigma.ext hc ?_
    have hval : ∀ {d₁ d₂ : Ring.quadResUnits (R ⧸ N)} (_ : d₁ = d₂)
        {a : Ideal.sqCosetPreimage N d₁.1.out} {b : Ideal.sqCosetPreimage N d₂.1.out},
        (a : R) = (b : R) → HEq a b := by
      rintro d _ rfl a b h
      exact heq_of_eq (Subtype.ext h)
    exact hval hc rfl

private noncomputable def sqCosetPreimageEquivQuotientNoTwo {R : Type*} [CommRing R]
    {N : Ideal R} :
    (Σ c : Ring.quadResUnits (R ⧸ N), Ideal.sqCosetPreimage N c.1.out) ≃
      (Σ c : Ring.quadResUnits (R ⧸ N), Ring.sqSolutions (R ⧸ N) c.1) × N where
  toFun p :=
    (⟨p.1, ⟨Ideal.Quotient.mk N (p.2 : R), by
      have hq : Ideal.Quotient.mk N p.1.1.out = p.1.1 := Quotient.out_eq' _
      rw [Ring.mem_sqSolutions_iff, ← map_pow, Ideal.mem_sqCosetPreimage_iff.mp p.2.2, hq]⟩⟩,
      ⟨(p.2 : R) - (Ideal.Quotient.mk N (p.2 : R)).out,
        Ideal.Quotient.eq.mp (Quotient.out_eq' _).symm⟩)
  invFun q :=
    have hx : (q.1.2 : R ⧸ N).out + (q.2 : R) ∈ Ideal.sqCosetPreimage N q.1.1.1.out := by
      have hs : Ideal.Quotient.mk N (q.1.2 : R ⧸ N).out = (q.1.2 : R ⧸ N) := Quotient.out_eq' _
      have hc : Ideal.Quotient.mk N q.1.1.1.out = q.1.1.1 := Quotient.out_eq' _
      rw [Ideal.mem_sqCosetPreimage_iff, map_pow, map_add, hs,
        Ideal.Quotient.eq_zero_iff_mem.mpr q.2.2, add_zero,
        Ring.mem_sqSolutions_iff.mp q.1.2.2, hc]
    ⟨q.1.1, ⟨(q.1.2 : R ⧸ N).out + (q.2 : R), hx⟩⟩
  left_inv p := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      exact Subtype.ext (add_sub_cancel _ _)
  right_inv q := by
    rcases q with ⟨⟨c, s⟩, n⟩
    have hs : Ideal.Quotient.mk N (s : R ⧸ N).out = (s : R ⧸ N) := Quotient.out_eq' _
    have hmk : Ideal.Quotient.mk N ((s : R ⧸ N).out + (n : R)) = (s : R ⧸ N) := by
      rw [map_add, hs, Ideal.Quotient.eq_zero_iff_mem.mpr n.2, add_zero]
    ext
    · rfl
    · simp only [hmk]
    · simp only [hmk, add_sub_cancel_left]

/-- For a finite commutative ring `R` and any nil ideal `N`,
`Nat.card Rˣ = Nat.card N * ∑ᶠ c : Ring.quadResUnits (R ⧸ N),`
`Nat.card (Ring.sqSolutions (R ⧸ N) c.1)` (valid even without assuming `2` is a unit modulo
`N`). -/
theorem coroe_part4 {R : Type*} [CommRing R] [Finite R] {N : Ideal R} (hN : N.IsNil) :
    Nat.card Rˣ =
      Nat.card N *
        ∑ᶠ c : Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c.1) := by
  have : Finite (R ⧸ N) := Quotient.finite _
  rw [Nat.card_congr ((unitsEquivSigmaSqCosetPreimage hN).trans sqCosetPreimageEquivQuotientNoTwo),
    Nat.card_prod, ← Ring.card_units_eq_sum_card_sqSolutions (R ⧸ N),
    Nat.card_congr (Ring.unitsEquivSigmaSqSolutions (R ⧸ N)), mul_comm]

/-- If `R` is a finite commutative ring with ideal `N` and every quadratic residue unit in `R ⧸ N`
has `α` square roots in `R ⧸ N`, then `0 < α`. -/
theorem coroe_part5_pos {R : Type*} [CommRing R] [Finite R] {N : Ideal R} {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    0 < α := by
  have : Finite (R ⧸ N) := Quotient.finite _
  rw [← hα 1 Ring.one_mem_quadResUnits]
  have : Nonempty (Ring.sqSolutions (R ⧸ N) 1) :=
    ⟨⟨1, Ring.mem_sqSolutions_iff.mpr (one_pow 2)⟩⟩
  exact Nat.card_pos

/-- Exact multiplication form of the quotient-ring cardinality identity under constant square-root
fiber size `α`: `α * Nat.card (Ring.quadResUnits (R ⧸ N)) = Nat.card (R ⧸ N)ˣ`. -/
theorem coroe_part5_a_mul {R : Type*} [CommRing R] [Finite R] {N : Ideal R} {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    α * Nat.card (Ring.quadResUnits (R ⧸ N)) = Nat.card (R ⧸ N)ˣ := by
  classical
  have : Finite (R ⧸ N) := Quotient.finite _
  let _ := Fintype.ofFinite (Ring.quadResUnits (R ⧸ N))
  rw [Ring.card_units_eq_sum_card_sqSolutions (R ⧸ N), finsum_eq_sum_of_fintype]
  have hsum :
      (∑ c : Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c.1)) =
        ∑ _c : Ring.quadResUnits (R ⧸ N), α :=
    Finset.sum_congr rfl fun c _ ↦ hα c.1 c.2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card,
    Finset.card_univ]

/-- Exact divisibility `α ∣ Nat.card (R ⧸ N)ˣ` under constant square-root fiber size `α`. -/
theorem coroe_part5_a_dvd {R : Type*} [CommRing R] [Finite R] {N : Ideal R} {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    α ∣ Nat.card (R ⧸ N)ˣ :=
  ⟨Nat.card (Ring.quadResUnits (R ⧸ N)), (coroe_part5_a_mul hα).symm⟩

/-- Quotient-ring quadratic-residue count under constant square-root fiber size `α`:
`Nat.card (Ring.quadResUnits (R ⧸ N)) = Nat.card (R ⧸ N)ˣ / α`. -/
theorem coroe_part5_a {R : Type*} [CommRing R] [Finite R] {N : Ideal R} {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    Nat.card (Ring.quadResUnits (R ⧸ N)) = Nat.card (R ⧸ N)ˣ / α := by
  rw [← coroe_part5_a_mul hα, Nat.mul_div_cancel_left _ (coroe_part5_pos hα)]

/-- Exact multiplication identity relating `Nat.card (Ring.quadResUnits R)` to
`Nat.card N * Nat.card (R ⧸ N)ˣ` under constant square-root fiber size `α`. -/
theorem coroe_part5_b_mul {R : Type*} [CommRing R] [Finite R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    α * Nat.card (Ring.quadResUnits R) = Nat.card N * Nat.card (R ⧸ N)ˣ := by
  rw [coroe_part2 hN h2, ← mul_assoc, mul_comm α (Nat.card N), mul_assoc,
    coroe_part5_a_mul hα]

/-- Lifted quadratic-residue count expressed via `Nat.card N * (Nat.card (R ⧸ N)ˣ / α)`. -/
theorem coroe_part5_b {R : Type*} [CommRing R] [Finite R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    Nat.card (Ring.quadResUnits R) = Nat.card N * (Nat.card (R ⧸ N)ˣ / α) := by
  rw [coroe_part2 hN h2, coroe_part5_a hα]

/-- Lifted quadratic-residue count expressed as `(Nat.card N * Nat.card (R ⧸ N)ˣ) / α`. -/
theorem coroe_part5_b_div {R : Type*} [CommRing R] [Finite R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    Nat.card (Ring.quadResUnits R) = (Nat.card N * Nat.card (R ⧸ N)ˣ) / α := by
  rw [coroe_part5_b hN h2 hα, Nat.mul_div_assoc _ (coroe_part5_a_dvd hα)]

/-- Exact multiplication identity `α * Nat.card (Ring.quadResUnits R) = Nat.card Rˣ` under
constant square-root fiber size `α`. -/
theorem coroe_part5_c_mul {R : Type*} [CommRing R] [Finite R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    α * Nat.card (Ring.quadResUnits R) = Nat.card Rˣ := by
  rw [coroe_part5_b_mul hN h2 hα, ← card_units_eq_mul_card_quotient hN]

/-- Exact divisibility `α ∣ Nat.card Rˣ` under constant square-root fiber size `α`. -/
theorem coroe_part5_c_dvd {R : Type*} [CommRing R] [Finite R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    α ∣ Nat.card Rˣ :=
  ⟨Nat.card (Ring.quadResUnits R), (coroe_part5_c_mul hN h2 hα).symm⟩

/-- Lifted quadratic-residue count expressed as `Nat.card Rˣ / α`. -/
theorem coroe_part5_c {R : Type*} [CommRing R] [Finite R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    Nat.card (Ring.quadResUnits R) = Nat.card Rˣ / α := by
  rw [← coroe_part5_c_mul hN h2 hα, Nat.mul_div_cancel_left _ (coroe_part5_pos hα)]

/-- Bundled constant-fiber cardinality formulas (both exact multiplication and `Nat.div` forms,
together with positivity `0 < α` and divisibility). -/
theorem coroe_part5 {R : Type*} [CommRing R] [Finite R] {N : Ideal R} (hN : N.IsNil)
    (h2 : IsUnit (Ideal.Quotient.mk N (2 : R))) {α : ℕ}
    (hα : ∀ c ∈ Ring.quadResUnits (R ⧸ N), Nat.card (Ring.sqSolutions (R ⧸ N) c) = α) :
    0 < α ∧
    α ∣ Nat.card (R ⧸ N)ˣ ∧
    α ∣ Nat.card Rˣ ∧
    α * Nat.card (Ring.quadResUnits (R ⧸ N)) = Nat.card (R ⧸ N)ˣ ∧
    Nat.card (Ring.quadResUnits (R ⧸ N)) = Nat.card (R ⧸ N)ˣ / α ∧
    Nat.card (Ring.quadResUnits R) = Nat.card N * (Nat.card (R ⧸ N)ˣ / α) ∧
    Nat.card (Ring.quadResUnits R) = (Nat.card N * Nat.card (R ⧸ N)ˣ) / α ∧
    α * Nat.card (Ring.quadResUnits R) = Nat.card Rˣ ∧
    Nat.card (Ring.quadResUnits R) = Nat.card Rˣ / α :=
  ⟨coroe_part5_pos hα, coroe_part5_a_dvd hα, coroe_part5_c_dvd hN h2 hα, coroe_part5_a_mul hα,
    coroe_part5_a hα, coroe_part5_b hN h2 hα, coroe_part5_b_div hN h2 hα,
    coroe_part5_c_mul hN h2 hα, coroe_part5_c hN h2 hα⟩

end LiftingAndCardinalities

/-! ### Direct Products of Commutative Rings Modulo Nil Ideals -/

section ProductRing

/-- Coordinatewise characterization of invertible quadratic residues in a direct product of
commutative rings `∀ i, R i` modulo nil ideals `N i` with `IsUnit (Ideal.Quotient.mk (N i) 2)`. -/
theorem productring_part1 {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {a : ∀ i, R i} :
    a ∈ Ring.quadResUnits (∀ i, R i) ↔
      ∀ i, Ideal.Quotient.mk (N i) (a i) ∈ Ring.quadResUnits (R i ⧸ N i) := by
  rw [Pi.mem_quadResUnits_iff]
  exact forall_congr' fun i ↦ coroe_part1_iff (hN i) (h2 i)

/-- Multiplicativity of square-root solution counts over a finite direct product of commutative
rings modulo nil ideals `N i` with `IsUnit (Ideal.Quotient.mk (N i) 2)`. -/
theorem productring_part2 {ι : Type*} [Fintype ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {a : ∀ i, R i}
    (ha : a ∈ Ring.quadResUnits (∀ i, R i)) :
    Nat.card (Ring.sqSolutions (∀ i, R i) a) =
      ∏ i, Nat.card (Ring.sqSolutions (R i ⧸ N i) (Ideal.Quotient.mk (N i) (a i))) := by
  rw [Pi.card_sqSolutions]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact coroe_part3 (hN i) (h2 i) ((productring_part1 hN h2).mp ha i) (a i) rfl

/-- Multiplicativity of invertible quadratic-residue cardinalities over a finite direct product of
commutative rings modulo nil ideals `N i` with `IsUnit (Ideal.Quotient.mk (N i) 2)`. -/
theorem productring_part3 {ι : Type*} [Fintype ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) :
    Nat.card (Ring.quadResUnits (∀ i, R i)) =
      ∏ i, Nat.card (N i) * Nat.card (Ring.quadResUnits (R i ⧸ N i)) := by
  rw [Pi.card_quadResUnits]
  exact Finset.prod_congr rfl fun i _ ↦ coroe_part2 (hN i) (h2 i)

/-- Positivity of the product `∏ i, α i` of constant quotient square-root fiber cardinalities over
a finite family of finite commutative rings. -/
theorem productring_part4_pos {ι : Type*} [Fintype ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    0 < ∏ i, α i := by
  have hpos : ∀ s : Finset ι, 0 < ∏ i ∈ s, α i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons]
      exact Nat.mul_pos (coroe_part5_pos (hα a)) ih
  exact hpos Finset.univ

/-- Exact product multiplication identity relating `Nat.card (Ring.quadResUnits (∀ i, R i))` to
`∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ`. -/
theorem productring_part4_mul_quotient {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    (∏ i, α i) * Nat.card (Ring.quadResUnits (∀ i, R i)) =
      ∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ := by
  rw [productring_part3 hN h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_comm (α i) (Nat.card (N i)), mul_assoc, coroe_part5_a_mul (hα i)]

/-- Exact divisibility `(∏ i, α i) ∣ ∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ`. -/
theorem productring_part4_dvd_quotient {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    (∏ i, α i) ∣ ∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ :=
  ⟨Nat.card (Ring.quadResUnits (∀ i, R i)), (productring_part4_mul_quotient hN h2 hα).symm⟩

/-- Exact product multiplication identity
`(∏ i, α i) * Nat.card (Ring.quadResUnits (∀ i, R i)) = Nat.card (∀ i, R i)ˣ`. -/
theorem productring_part4_mul_units {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    (∏ i, α i) * Nat.card (Ring.quadResUnits (∀ i, R i)) = Nat.card (∀ i, R i)ˣ := by
  rw [productring_part4_mul_quotient hN h2 hα, ← Pi.card_units_of_isNil hN]

/-- Exact divisibility `(∏ i, α i) ∣ Nat.card (∀ i, R i)ˣ`. -/
theorem productring_part4_dvd_units {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    (∏ i, α i) ∣ Nat.card (∀ i, R i)ˣ :=
  ⟨Nat.card (Ring.quadResUnits (∀ i, R i)), (productring_part4_mul_units hN h2 hα).symm⟩

/-- Product-ring quadratic-residue count expressed factor-wise as
`∏ i, Nat.card (N i) * (Nat.card (R i ⧸ N i)ˣ / α i)`. -/
theorem productring_part4_prod_div {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    Nat.card (Ring.quadResUnits (∀ i, R i)) =
      ∏ i, Nat.card (N i) * (Nat.card (R i ⧸ N i)ˣ / α i) := by
  rw [productring_part3 hN h2]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coroe_part5_a (hα i)]

/-- Product-ring quadratic-residue count expressed as
`(∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ) / ∏ i, α i`. -/
theorem productring_part4_div_quotient {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    Nat.card (Ring.quadResUnits (∀ i, R i)) =
      (∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ) / ∏ i, α i := by
  rw [← productring_part4_mul_quotient hN h2 hα,
    Nat.mul_div_cancel_left _ (productring_part4_pos hα)]

/-- Product-ring quadratic-residue count expressed as
`Nat.card (∀ i, R i)ˣ / ∏ i, α i`. -/
theorem productring_part4_div_units {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    Nat.card (Ring.quadResUnits (∀ i, R i)) = Nat.card (∀ i, R i)ˣ / ∏ i, α i := by
  rw [← productring_part4_mul_units hN h2 hα,
    Nat.mul_div_cancel_left _ (productring_part4_pos hα)]

/-- Bundled constant-fiber cardinality formulas for a finite direct product of finite commutative
rings modulo nil ideals (both exact multiplication/divisibility and `Nat.div` forms). -/
theorem productring_part4 {ι : Type*} [Fintype ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : ι → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    0 < ∏ i, α i ∧
    (∏ i, α i) ∣ ∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ ∧
    (∏ i, α i) ∣ Nat.card (∀ i, R i)ˣ ∧
    Nat.card (Ring.quadResUnits (∀ i, R i)) =
      ∏ i, Nat.card (N i) * (Nat.card (R i ⧸ N i)ˣ / α i) ∧
    Nat.card (Ring.quadResUnits (∀ i, R i)) =
      (∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ) / ∏ i, α i ∧
    Nat.card (Ring.quadResUnits (∀ i, R i)) = Nat.card (∀ i, R i)ˣ / ∏ i, α i ∧
    (∏ i, α i) * Nat.card (Ring.quadResUnits (∀ i, R i)) =
      ∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ ∧
    (∏ i, α i) * Nat.card (Ring.quadResUnits (∀ i, R i)) = Nat.card (∀ i, R i)ˣ :=
  ⟨productring_part4_pos hα, productring_part4_dvd_quotient hN h2 hα,
    productring_part4_dvd_units hN h2 hα, productring_part4_prod_div hN h2 hα,
    productring_part4_div_quotient hN h2 hα, productring_part4_div_units hN h2 hα,
    productring_part4_mul_quotient hN h2 hα, productring_part4_mul_units hN h2 hα⟩

/-- `Fin m` specialization of `productring_part1` for an `m`-tuple of commutative rings. -/
theorem productring_part1_fin {m : ℕ} {R : Fin m → Type*} [∀ i, CommRing (R i)]
    {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {a : ∀ i, R i} :
    a ∈ Ring.quadResUnits (∀ i, R i) ↔
      ∀ i, Ideal.Quotient.mk (N i) (a i) ∈ Ring.quadResUnits (R i ⧸ N i) :=
  productring_part1 hN h2

/-- `Fin m` specialization of `productring_part2` for an `m`-tuple of commutative rings. -/
theorem productring_part2_fin {m : ℕ} {R : Fin m → Type*} [∀ i, CommRing (R i)]
    {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {a : ∀ i, R i}
    (ha : a ∈ Ring.quadResUnits (∀ i, R i)) :
    Nat.card (Ring.sqSolutions (∀ i, R i) a) =
      ∏ i : Fin m, Nat.card (Ring.sqSolutions (R i ⧸ N i) (Ideal.Quotient.mk (N i) (a i))) :=
  productring_part2 hN h2 ha

/-- `Fin m` specialization of `productring_part3` for an `m`-tuple of commutative rings. -/
theorem productring_part3_fin {m : ℕ} {R : Fin m → Type*} [∀ i, CommRing (R i)]
    {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) :
    Nat.card (Ring.quadResUnits (∀ i, R i)) =
      ∏ i : Fin m, Nat.card (N i) * Nat.card (Ring.quadResUnits (R i ⧸ N i)) :=
  productring_part3 hN h2

/-- `Fin m` specialization of `productring_part4` for an `m`-tuple of finite commutative rings. -/
theorem productring_part4_fin {m : ℕ} {R : Fin m → Type*} [∀ i, CommRing (R i)]
    [∀ i, Finite (R i)] {N : ∀ i, Ideal (R i)} (hN : ∀ i, (N i).IsNil)
    (h2 : ∀ i, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) {α : Fin m → ℕ}
    (hα : ∀ i, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) :
    0 < ∏ i : Fin m, α i ∧
    (∏ i : Fin m, α i) ∣ ∏ i : Fin m, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ ∧
    (∏ i : Fin m, α i) ∣ Nat.card (∀ i, R i)ˣ ∧
    Nat.card (Ring.quadResUnits (∀ i, R i)) =
      ∏ i : Fin m, Nat.card (N i) * (Nat.card (R i ⧸ N i)ˣ / α i) ∧
    Nat.card (Ring.quadResUnits (∀ i, R i)) =
      (∏ i : Fin m, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ) / ∏ i : Fin m, α i ∧
    Nat.card (Ring.quadResUnits (∀ i, R i)) = Nat.card (∀ i, R i)ˣ / ∏ i : Fin m, α i ∧
    (∏ i : Fin m, α i) * Nat.card (Ring.quadResUnits (∀ i, R i)) =
      ∏ i : Fin m, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ ∧
    (∏ i : Fin m, α i) * Nat.card (Ring.quadResUnits (∀ i, R i)) = Nat.card (∀ i, R i)ˣ :=
  productring_part4 hN h2 hα

end ProductRing

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NondegenerateWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `ZMod 27` with
`N = Ideal.span {(3 : ZMod 27)}` and `α = 2`, witnessing `Nontrivial (ZMod 27)`, `N ≠ ⊥`,
`N ^ 2 ≠ ⊥`, `N.IsNil`, `IsUnit (Ideal.Quotient.mk N (2 : ZMod 27))`, constant square-root fiber
size `2` over `ZMod 27 ⧸ N`, `Nat.card (Ring.quadResUnits (ZMod 27)) = 9`, and
`Nat.card (ZMod 27)ˣ = 18`. -/
theorem coroe_nondegenerate_witness :
    let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
    Nontrivial (ZMod 27) ∧
    N ≠ ⊥ ∧
    N ^ 2 ≠ ⊥ ∧
    N.IsNil ∧
    IsUnit (Ideal.Quotient.mk N (2 : ZMod 27)) ∧
    (∀ c ∈ Ring.quadResUnits (ZMod 27 ⧸ N),
      Nat.card (Ring.sqSolutions (ZMod 27 ⧸ N) c) = 2) ∧
    Nat.card (Ring.quadResUnits (ZMod 27)) = 9 ∧
    Nat.card (ZMod 27)ˣ = 18 := by
  dsimp only
  let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
  obtain ⟨hnt, hN, hN2, -, -, hU, -⟩ := Ideal.zmod_27_nil_units_witness
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have h3 : (3 : ZMod 27) ∈ N := Ideal.mem_span_singleton_self _
    rw [hbot, Ideal.mem_bot] at h3
    exact (by decide : (3 : ZMod 27) ≠ 0) h3
  have h2 : IsUnit (Ideal.Quotient.mk N (2 : ZMod 27)) :=
    (isUnit_iff_exists_inv.mpr ⟨14, by decide⟩).map (Ideal.Quotient.mk N)
  have hsq1 : Nat.card (Ring.sqSolutions (ZMod 27) 1) = 2 := by
    rw [Nat.subtype_card ((Finset.univ : Finset (ZMod 27)).filter (fun x ↦ x ^ 2 = 1)) (by simp)]
    decide
  have hα : ∀ c ∈ Ring.quadResUnits (ZMod 27 ⧸ N),
      Nat.card (Ring.sqSolutions (ZMod 27 ⧸ N) c) = 2 := by
    intro c hc
    rw [Ring.card_sqSolutions_eq_one_of_mem_quadResUnits hc]
    have h1 : Ideal.Quotient.mk N (1 : ZMod 27) ∈ Ring.quadResUnits (ZMod 27 ⧸ N) := by
      rw [map_one]
      exact Ring.one_mem_quadResUnits
    have hlift := coroe_part3 hN h2 h1 (1 : ZMod 27) rfl
    rw [map_one] at hlift
    rw [← hlift, hsq1]
  have hQR : Nat.card (Ring.quadResUnits (ZMod 27)) = 9 := by
    have hmul := coroe_part5_c_mul hN h2 hα
    rw [hU] at hmul
    omega
  exact ⟨hnt, hN_ne_bot, hN2, hN, h2, hα, hQR, hU⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the finite direct-product theorem on
`ι = Fin 2` with factors `R 0 = ZMod 9`, `R 1 = ZMod 25`, nil ideals
`N 0 = Ideal.span {(3 : ZMod 9)}` and `N 1 = Ideal.span {(5 : ZMod 25)}`, and constant quotient
square-root fiber sizes `α 0 = 2`, `α 1 = 2`, yielding
`Nat.card (Ring.quadResUnits (∀ i : Fin 2, R i)) = 30` and
`Nat.card (∀ i : Fin 2, R i)ˣ = 120`. -/
theorem productring_nondegenerate_witness :
    let R : Fin 2 → Type := fun i ↦
      ZMod (match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 25)
    let N : ∀ i : Fin 2, Ideal (R i) := fun i ↦
      match i with
      | ⟨0, _⟩ => Ideal.span {(3 : ZMod 9)}
      | ⟨1, _⟩ => Ideal.span {(5 : ZMod 25)}
    let α : Fin 2 → ℕ := fun i ↦
      match i with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => 2
    (∀ i : Fin 2, Nontrivial (R i)) ∧
    (∀ i : Fin 2, N i ≠ ⊥) ∧
    (∀ i : Fin 2, (N i).IsNil) ∧
    (∀ i : Fin 2, IsUnit (Ideal.Quotient.mk (N i) (2 : R i))) ∧
    (∀ i : Fin 2, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i) ∧
    Nat.card (Ring.quadResUnits (∀ i : Fin 2, R i)) = 30 ∧
    Nat.card (∀ i : Fin 2, R i)ˣ = 120 := by
  dsimp only
  let n : Fin 2 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 25
  let R : Fin 2 → Type := fun i ↦ ZMod (n i)
  let N : ∀ i : Fin 2, Ideal (R i) := fun i ↦
    match i with
    | ⟨0, _⟩ => Ideal.span {(3 : ZMod 9)}
    | ⟨1, _⟩ => Ideal.span {(5 : ZMod 25)}
  let α : Fin 2 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2
  have : ∀ i : Fin 2, NeZero (n i) := fun i ↦
    match i with
    | ⟨0, _⟩ => ⟨Nat.succ_ne_zero 8⟩
    | ⟨1, _⟩ => ⟨Nat.succ_ne_zero 24⟩
  have hnt0 : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  have hnt1 : Nontrivial (ZMod 25) := ⟨⟨0, 1, by decide⟩⟩
  have hnt : ∀ i : Fin 2, Nontrivial (R i) := fun i ↦
    match i with
    | ⟨0, _⟩ => hnt0
    | ⟨1, _⟩ => hnt1
  have hN_ne_bot : ∀ i : Fin 2, N i ≠ ⊥ := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      intro hbot
      change Ideal.span {(3 : ZMod 9)} = ⊥ at hbot
      have h3 : (3 : ZMod 9) ∈ Ideal.span {(3 : ZMod 9)} := Ideal.mem_span_singleton_self _
      rw [hbot, Ideal.mem_bot] at h3
      exact (by decide : (3 : ZMod 9) ≠ 0) h3
    | 1, _ =>
      intro hbot
      change Ideal.span {(5 : ZMod 25)} = ⊥ at hbot
      have h5 : (5 : ZMod 25) ∈ Ideal.span {(5 : ZMod 25)} := Ideal.mem_span_singleton_self _
      rw [hbot, Ideal.mem_bot] at h5
      exact (by decide : (5 : ZMod 25) ≠ 0) h5
  have hN0 : (Ideal.span {(3 : ZMod 9)}).IsNil :=
    Ideal.IsNil.of_isNilpotent ⟨2, by
      rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow, (by decide : (3 : ZMod 9) ^ 2 = 0),
        Ideal.span_singleton_eq_bot.mpr rfl]⟩
  have hN1 : (Ideal.span {(5 : ZMod 25)}).IsNil :=
    Ideal.IsNil.of_isNilpotent ⟨2, by
      rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow, (by decide : (5 : ZMod 25) ^ 2 = 0),
        Ideal.span_singleton_eq_bot.mpr rfl]⟩
  have hN : ∀ i : Fin 2, (N i).IsNil := fun i ↦
    match i with
    | ⟨0, _⟩ => hN0
    | ⟨1, _⟩ => hN1
  have h2_0 : IsUnit (Ideal.Quotient.mk (Ideal.span {(3 : ZMod 9)}) (2 : ZMod 9)) :=
    (isUnit_iff_exists_inv.mpr ⟨5, by decide⟩).map _
  have h2_1 : IsUnit (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (2 : ZMod 25)) :=
    (isUnit_iff_exists_inv.mpr ⟨13, by decide⟩).map _
  have h2 : ∀ i : Fin 2, IsUnit (Ideal.Quotient.mk (N i) (2 : R i)) := fun i ↦
    match i with
    | ⟨0, _⟩ => h2_0
    | ⟨1, _⟩ => h2_1
  have hsq1_9 : Nat.card (Ring.sqSolutions (ZMod 9) 1) = 2 := by
    rw [Nat.subtype_card ((Finset.univ : Finset (ZMod 9)).filter (fun x ↦ x ^ 2 = 1)) (by simp)]
    decide
  have hsq1_25 : Nat.card (Ring.sqSolutions (ZMod 25) 1) = 2 := by
    rw [Nat.subtype_card ((Finset.univ : Finset (ZMod 25)).filter (fun x ↦ x ^ 2 = 1)) (by simp)]
    decide
  have hα0 : ∀ c ∈ Ring.quadResUnits (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}),
      Nat.card (Ring.sqSolutions (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) c) = 2 := by
    intro c hc
    rw [Ring.card_sqSolutions_eq_one_of_mem_quadResUnits hc]
    have h1 : Ideal.Quotient.mk (Ideal.span {(3 : ZMod 9)}) (1 : ZMod 9) ∈
        Ring.quadResUnits (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) := by
      rw [map_one]
      exact Ring.one_mem_quadResUnits
    have hlift := coroe_part3 hN0 h2_0 h1 (1 : ZMod 9) rfl
    rw [map_one] at hlift
    rw [← hlift, hsq1_9]
  have hα1 : ∀ c ∈ Ring.quadResUnits (ZMod 25 ⧸ Ideal.span {(5 : ZMod 25)}),
      Nat.card (Ring.sqSolutions (ZMod 25 ⧸ Ideal.span {(5 : ZMod 25)}) c) = 2 := by
    intro c hc
    rw [Ring.card_sqSolutions_eq_one_of_mem_quadResUnits hc]
    have h1 : Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)}) (1 : ZMod 25) ∈
        Ring.quadResUnits (ZMod 25 ⧸ Ideal.span {(5 : ZMod 25)}) := by
      rw [map_one]
      exact Ring.one_mem_quadResUnits
    have hlift := coroe_part3 hN1 h2_1 h1 (1 : ZMod 25) rfl
    rw [map_one] at hlift
    rw [← hlift, hsq1_25]
  have hα : ∀ i : Fin 2, ∀ c ∈ Ring.quadResUnits (R i ⧸ N i),
      Nat.card (Ring.sqSolutions (R i ⧸ N i) c) = α i := fun i ↦
    match i with
    | ⟨0, _⟩ => hα0
    | ⟨1, _⟩ => hα1
  have hU_zmod : ∀ (k : ℕ) [NeZero k],
      Nat.card (ZMod k)ˣ = (Finset.univ.filter (fun x : ZMod k ↦ IsUnit x)).card := by
    intro k _
    let e : (ZMod k)ˣ ≃ {x : ZMod k // IsUnit x} :=
      { toFun := fun u ↦ ⟨u, u.isUnit⟩
        invFun := fun x ↦ x.2.unit
        left_inv := fun u ↦ Units.ext rfl
        right_inv := fun x ↦ Subtype.ext rfl }
    rw [Nat.card_congr e,
      Nat.subtype_card (Finset.univ.filter (fun x : ZMod k ↦ IsUnit x)) (by simp)]
  have hU9 : Nat.card (ZMod 9)ˣ = 6 := by
    rw [hU_zmod 9]
    decide
  have hU25 : Nat.card (ZMod 25)ˣ = 20 := by
    rw [hU_zmod 25]
    decide
  have hQR9 : Nat.card (Ring.quadResUnits (ZMod 9)) = 3 := by
    have hmul := coroe_part5_c_mul hN0 h2_0 hα0
    rw [hU9] at hmul
    omega
  have hQR25 : Nat.card (Ring.quadResUnits (ZMod 25)) = 10 := by
    have hmul := coroe_part5_c_mul hN1 h2_1 hα1
    rw [hU25] at hmul
    omega
  have hQR : Nat.card (Ring.quadResUnits (∀ i : Fin 2, R i)) = 30 := by
    rw [Pi.card_quadResUnits, Fin.prod_univ_two]
    change Nat.card (Ring.quadResUnits (ZMod 9)) * Nat.card (Ring.quadResUnits (ZMod 25)) = 30
    rw [hQR9, hQR25]
  have hU : Nat.card (∀ i : Fin 2, R i)ˣ = 120 := by
    have hmul := productring_part4_mul_units (R := R) (N := N) hN h2 (α := α) hα
    rw [Fin.prod_univ_two, hQR] at hmul
    change 2 * 2 * 30 = Nat.card (∀ i : Fin 2, R i)ˣ at hmul
    omega
  exact ⟨hnt, hN_ne_bot, hN, h2, hα, hQR, hU⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `\label{jacobson}` and
`\label{fcunits}` on `ZMod 27` with two-sided nil ideal `N = Ideal.span {(3 : ZMod 27)}`. -/
theorem jacobson_nondegenerate_witness :
    let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
    Nontrivial (ZMod 27) ∧
    N ≠ ⊥ ∧
    N ^ 2 ≠ ⊥ ∧
    N.IsNil ∧
    IsUnit (Ideal.Quotient.mk N (2 : ZMod 27)) ∧
    IsUnit (2 : ZMod 27) ∧
    Nat.card N = 9 ∧
    Nat.card (ZMod 27 ⧸ N)ˣ = 2 ∧
    Nat.card (ZMod 27)ˣ = 18 := by
  dsimp only
  let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
  obtain ⟨hnt, hN, hN2, -, hN_card, -, hQ_card⟩ := Ideal.zmod_27_nil_units_witness
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have h3 : (3 : ZMod 27) ∈ N := Ideal.mem_span_singleton_self _
    rw [hbot, Ideal.mem_bot] at h3
    exact (by decide : (3 : ZMod 27) ≠ 0) h3
  have h2_unit : IsUnit (2 : ZMod 27) := isUnit_iff_exists_inv.mpr ⟨14, by decide⟩
  have h2_mk : IsUnit (Ideal.Quotient.mk N (2 : ZMod 27)) :=
    (unit_coset_iff_quotient hN (f := (2 : ZMod 27))).mpr fun g hg ↦
      hN.isUnit_quotient_mk_iff.mp (hg ▸ h2_unit.map (Ideal.Quotient.mk N))
  have hU_card : Nat.card (ZMod 27)ˣ = 18 := by
    rw [card_units_eq_mul_card_quotient hN, hN_card, hQ_card]
  exact ⟨hnt, hN_ne_bot, hN2, hN, h2_mk, h2_unit, hN_card, hQ_card, hU_card⟩

end NondegenerateWitnesses

end Papers.arxiv_2207_04002

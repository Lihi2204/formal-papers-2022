module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, Peter J. Cameron, T.
   Kavaskar, T. Tamizh Chelvam, "Induced subgraphs of zero-divisor graphs", arXiv:2207.11741,
   https://arxiv.org/abs/2207.11741v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import Papers.arxiv_2207_11741.LocalUniversal

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.NonLocalRing

/-!
# Annihilator Threshold Necessities and Characterization of Non-Local Threshold Rings

This module formalizes the annihilator structure of commutative rings with threshold zero-divisor
graph, the classification of non-local rings whose zero-divisor graph is threshold, the orthogonal
non-square-zero obstruction in local rings, and the 4-point errata disproofs and sharp repairs for
Section 3 of Arunkumar, Cameron, Kavaskar, and Tamizh Chelvam (*Induced subgraphs of zero-divisor
graphs*, arXiv:2207.11741):

1. **Nonzero annihilator ideals of zero-divisors**: for every `x ∈ Ring.nonZeroZeroDivisors R`,
   the canonical ideal annihilator `(Ideal.span ({x} : Set R)).annihilator` is nonzero (`≠ ⊥`).
2. **Annihilator necessities, errata disproofs, and sharp repairs**:
   - Unconditional truth of parts `(c)` and `(d)` over *arbitrary* commutative rings `R` whose
     zero-divisor graph is threshold: whenever `Ann(x) < Ann(y)` (or `x ≠ y` and `Ann(x) ≤ Ann(y)`)
     and `x * y ≠ 0`, `{z ∈ Z*(R) | z ∈ Ann(x)}` is a clique in `SimpleGraph.zeroDivisorGraph R`
     and `a * b = 0` for all `a ∈ Ann(x)` and `b ∈ Ann(y) \ Ann(x)`.
   - Compiling counterexamples on `ZMod 2 × ZMod 3` refuting literal parts `(a)` and `(b)` for
     adjacent orthogonal idempotents `(1, 0)` and `(0, 1)`.
   - Sharp repairs for `(a)` and `(b)`:
     (i) for non-adjacent zero-divisors (`x * y ≠ 0`) in *any* commutative ring,
     `Ann(x) ≤ Ann(y) ∨ Ann(y) ≤ Ann(x)` and `Ann(x) ⊓ Ann(y) ≠ ⊥`;
     (ii) general dichotomy over *any* commutative ring between comparable annihilators and an
     adjacent idempotent pair with `{0, e}` annihilator;
     (iii) unconditional comparability `Ann(x) ≤ Ann(y) ∨ Ann(y) ≤ Ann(x)` and
     `Ann(x) ⊓ Ann(y) ≠ ⊥` for all nonzero zero-divisors whenever `R` has only trivial idempotents
     (`∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1`), and in particular for every local ring.
3. **Characterization of non-local rings with threshold zero-divisor graph & `q = 2` erratum**:
   - Compiling counterexample on `ZMod 2 × ZMod 2` (`¬ IsLocalRing`, threshold zero-divisor graph
     `K₂`, yet non-isomorphic to `ZMod 2 × F` for every finite field `F` with `3 ≤ Nat.card F`).
   - Sharp repaired characterization: a nontrivial non-local Artinian (respectively finite)
     commutative ring `R` has threshold zero-divisor graph if and only if `R ≃+* ZMod 2 × F` for
     some field (respectively finite field of cardinality `≥ 2`) `F`.
4. **Orthogonal non-square-zero obstruction in local rings**: in any commutative local ring `R`,
   the existence of `x₁, x₂ : R` with `x₁ * x₂ = 0`, `x₁ ^ 2 ≠ 0`, and `x₂ ^ 2 ≠ 0` prevents
   `SimpleGraph.zeroDivisorGraph R` from being threshold, witnessed jointly on the finite local
   ring `Papers.arxiv_2207_11741.localGraphQuotient (SimpleGraph.completeGraph (Fin 2))`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2207_11741`:

* `annihilator_span_singleton_ne_bot_of_mem_nonZeroZeroDivisors`,
  `annihilator_span_singleton_coe_ne_bot`
* `isClique_annihilator_of_ne_of_le_of_mul_ne_zero`,
  `isClique_annihilator_of_lt_of_mul_ne_zero`,
  `mul_eq_zero_of_annihilator_le_of_mul_ne_zero`,
  `mul_eq_zero_of_annihilator_lt_of_mul_ne_zero`
* `annihilator_le_total_of_mul_ne_zero`,
  `annihilator_inf_ne_bot_of_mul_ne_zero`,
  `annihilator_le_total_or_idempotent_pair`,
  `annihilator_le_total_of_forall_isIdempotentElem`,
  `annihilator_inf_ne_bot_of_forall_isIdempotentElem`,
  `annihilator_le_total_of_isLocalRing`,
  `annihilator_inf_ne_bot_of_isLocalRing`
* `not_isLocalRing_zmod_two_prod_field`, `not_isLocalRing_zmod_two_prod_zmod_two`,
  `isEmpty_zmod_two_prod_zmod_two_ringEquiv_of_three_le_card`,
  `isThresholdGraph_zeroDivisorGraph_zmod_two_prod_field`,
  `isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_three`,
  `isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_two`,
  `exists_distinct_annihilator_inf_eq_bot_zmod_two_prod_three`,
  `not_forall_annihilator_inf_ne_bot_of_isThresholdGraph`,
  `not_forall_annihilator_le_total_of_isThresholdGraph`,
  `not_forall_nonlocal_isThresholdGraph_exists_three_le_card_field`
* `isThresholdGraph_zeroDivisorGraph_iff_exists_field_of_isArtinianRing`,
  `isThresholdGraph_zeroDivisorGraph_iff_exists_field_prod`,
  `isThresholdGraph_zeroDivisorGraph_iff_exists_fintype_field_prod`,
  `not_isLocalRing_and_isThresholdGraph_zeroDivisorGraph_iff`
* `not_isThresholdGraph_zeroDivisorGraph_of_mul_eq_zero_of_sq_ne_zero`,
  `maximalIdeal_localGraphQuotient_eq_span_range`,
  `not_isThresholdGraph_zeroDivisorGraph_localGraphQuotient_completeGraph_two`

## Source correspondence

`main.tex` (Section 3), all in
`namespace Papers.arxiv_2207_11741`:
* Zero-divisor annihilators (lines 339–340):
  `annihilator_span_singleton_ne_bot_of_mem_nonZeroZeroDivisors`,
  `annihilator_span_singleton_coe_ne_bot`
* Theorem 3.3 (`\label{t:threshold}`, lines 342–375):
  `isClique_annihilator_of_lt_of_mul_ne_zero`,
  `mul_eq_zero_of_annihilator_lt_of_mul_ne_zero`,
  `exists_distinct_annihilator_inf_eq_bot_zmod_two_prod_three`,
  `not_forall_annihilator_inf_ne_bot_of_isThresholdGraph`,
  `not_forall_annihilator_le_total_of_isThresholdGraph`,
  `annihilator_le_total_of_mul_ne_zero`,
  `annihilator_inf_ne_bot_of_mul_ne_zero`,
  `annihilator_le_total_or_idempotent_pair`,
  `annihilator_le_total_of_forall_isIdempotentElem`,
  `annihilator_inf_ne_bot_of_forall_isIdempotentElem`,
  `annihilator_le_total_of_isLocalRing`,
  `annihilator_inf_ne_bot_of_isLocalRing`
* Theorem 3.4 (lines 379–397):
  `not_isLocalRing_zmod_two_prod_field`,
  `isThresholdGraph_zeroDivisorGraph_zmod_two_prod_field`,
  `isEmpty_zmod_two_prod_zmod_two_ringEquiv_of_three_le_card`,
  `not_forall_nonlocal_isThresholdGraph_exists_three_le_card_field`,
  `isThresholdGraph_zeroDivisorGraph_iff_exists_field_of_isArtinianRing`,
  `isThresholdGraph_zeroDivisorGraph_iff_exists_field_prod`,
  `isThresholdGraph_zeroDivisorGraph_iff_exists_fintype_field_prod`,
  `not_isLocalRing_and_isThresholdGraph_zeroDivisorGraph_iff`
* Proposition 3.7 (lines 459–465):
  `not_isThresholdGraph_zeroDivisorGraph_of_mul_eq_zero_of_sq_ne_zero`,
  `maximalIdeal_localGraphQuotient_eq_span_range`,
  `not_isThresholdGraph_zeroDivisorGraph_localGraphQuotient_completeGraph_two`

## Formalization Notes

1. **Theorem 3.3(a,b) (`\label{t:threshold}`, `main.tex` lines 342–365)**:
   The paper claims that for *any* ring `R` whose zero-divisor graph `Γ(R)` is threshold and any
   two distinct zero-divisors `x, y ∈ R`, `(a)` `Ann(x) ∩ Ann(y) ≠ {0}` and `(b)` either
   `Ann(x) ⊆ Ann(y)` or `Ann(y) ⊆ Ann(x)`. Both proofs on lines 354–365 assume `{x, a, y, b}` has
   `4` distinct vertices, overlooking the collision `a = y` and `b = x` when `x * y = 0`. In the
   finite commutative ring `R = ZMod 2 × ZMod 3` (`Γ(R) ≅ K_{1,2}`, which is threshold), the
   distinct zero-divisors `x = (1, 0)` and `y = (0, 1)` have `Ann(x) = {0} × ZMod 3` and
   `Ann(y) = ZMod 2 × {0}`, so `Ann(x) ∩ Ann(y) = {(0, 0)}` and neither annihilator contains the
   other (`Papers.arxiv_2207_11741.exists_distinct_annihilator_inf_eq_bot_zmod_two_prod_three`,
   `Papers.arxiv_2207_11741.not_forall_annihilator_inf_ne_bot_of_isThresholdGraph`,
   `Papers.arxiv_2207_11741.not_forall_annihilator_le_total_of_isThresholdGraph`). Both `(a)`
   and `(b)` hold sharply whenever `x * y ≠ 0`, whenever `R` has no nontrivial idempotents (in
   particular for all local rings), and up to an explicit orthogonal-idempotent `{0, e}`-annihilator
   dichotomy in general (`Papers.arxiv_2207_11741.annihilator_le_total_or_idempotent_pair`).
2. **Theorem 3.4 (`main.tex` lines 379–381)**:
   The paper states that for a non-local finite commutative ring `R`, `Γ(R)` is threshold if and
   only if `R ≅ F₂ × F_q` with `q ≥ 3`. The bound `q ≥ 3` omits `q = 2`: `R = ZMod 2 × ZMod 2` is
   a finite nontrivial non-local commutative ring of order `4` whose zero-divisor graph on
   `{(1, 0), (0, 1)}` is `K₂` (hence threshold), yet `|ZMod 2 × F| ≥ 6` rules out any isomorphism
   with `ZMod 2 × F` for `|F| ≥ 3`
   (`Papers.arxiv_2207_11741.isEmpty_zmod_two_prod_zmod_two_ringEquiv_of_three_le_card`,
   `Papers.arxiv_2207_11741.not_forall_nonlocal_isThresholdGraph_exists_three_le_card_field`).
   Relaxing `q ≥ 3` to `q ≥ 2` (i.e. an arbitrary finite field `F`) yields the exact
   characterization
   (`Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_iff_exists_field_prod`,
   `Papers.arxiv_2207_11741.isThresholdGraph_zeroDivisorGraph_iff_exists_fintype_field_prod`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2207_11741

open SimpleGraph

/-! ### 1. Annihilator Ideals of Zero-Divisors and Four-Vertex Weight Obstruction -/

section AnnihilatorPreliminaries

private lemma mem_annihilator_span_singleton_iff {R : Type u} [CommRing R] {x a : R} :
    a ∈ (Ideal.span ({x} : Set R)).annihilator ↔ x * a = 0 := by
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]

/-- For every nonzero zero-divisor `x ∈ Ring.nonZeroZeroDivisors R` in a commutative ring `R`,
the ideal annihilator `(Ideal.span ({x} : Set R)).annihilator` is nonzero (`≠ ⊥`). -/
theorem annihilator_span_singleton_ne_bot_of_mem_nonZeroZeroDivisors {R : Type u}
    [CommRing R] {x : R} (hx : x ∈ Ring.nonZeroZeroDivisors R) :
    (Ideal.span ({x} : Set R)).annihilator ≠ ⊥ := by
  obtain ⟨_, b, hb0, hxb⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp hx
  exact (Submodule.ne_bot_iff _).mpr ⟨b, mem_annihilator_span_singleton_iff.mpr hxb, hb0⟩

/-- For every `x : Ring.nonZeroZeroDivisors R` in a commutative ring `R`, the ideal annihilator
`(Ideal.span ({x.1} : Set R)).annihilator` is nonzero (`≠ ⊥`). -/
theorem annihilator_span_singleton_coe_ne_bot {R : Type u} [CommRing R]
    (x : Ring.nonZeroZeroDivisors R) :
    (Ideal.span ({x.1} : Set R)).annihilator ≠ ⊥ :=
  annihilator_span_singleton_ne_bot_of_mem_nonZeroZeroDivisors x.2

end AnnihilatorPreliminaries

/-! ### 2. Annihilator Threshold Necessities, Sharp Repairs, and General Dichotomy -/

section AnnihilatorThresholdNecessities

variable {R : Type u} [CommRing R]

/-- Four-vertex alternating weight obstruction in `SimpleGraph.zeroDivisorGraph R`: two edges
`(u, a)` and `(v, b)` together with two cross non-edges `(u, b)` and `(v, a)` on distinct nonzero
zero-divisors contradict `SimpleGraph.IsThresholdGraph`. -/
private lemma not_isThresholdGraph_of_four_zeroDivisors (hG : (zeroDivisorGraph R).IsThresholdGraph)
    {u a v b : Ring.nonZeroZeroDivisors R} (hua : u ≠ a) (hmul_ua : u.1 * a.1 = 0)
    (hvb : v ≠ b) (hmul_vb : v.1 * b.1 = 0) (hub : u ≠ b) (hmul_ub : u.1 * b.1 ≠ 0)
    (hva : v ≠ a) (hmul_va : v.1 * a.1 ≠ 0) : False := by
  obtain ⟨w, t, hwt⟩ := isThresholdGraph_iff.mp hG
  have hadj_ua : (weightedThresholdGraph w t).Adj u a :=
    hwt ▸ zeroDivisorGraph_adj.mpr ⟨hua, hmul_ua⟩
  have hadj_vb : (weightedThresholdGraph w t).Adj v b :=
    hwt ▸ zeroDivisorGraph_adj.mpr ⟨hvb, hmul_vb⟩
  have hnadj_ub : ¬ (weightedThresholdGraph w t).Adj u b :=
    hwt ▸ fun h ↦ hmul_ub (zeroDivisorGraph_adj.mp h).2
  have hnadj_va : ¬ (weightedThresholdGraph w t).Adj v a :=
    hwt ▸ fun h ↦ hmul_va (zeroDivisorGraph_adj.mp h).2
  rw [weightedThresholdGraph_adj] at hadj_ua hadj_vb hnadj_ub hnadj_va
  have hub_le : w u + w b ≤ t := not_lt.mp fun hlt ↦ hnadj_ub ⟨hub, hlt⟩
  have hva_le : w v + w a ≤ t := not_lt.mp fun hlt ↦ hnadj_va ⟨hva, hlt⟩
  linarith [hadj_ua.2, hadj_vb.2]

private lemma mul_self_ne_zero_of_annihilator_le_of_mul_ne_zero
    {x y : Ring.nonZeroZeroDivisors R}
    (hle : (Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator)
    (hmul : x.1 * y.1 ≠ 0) : x.1 * x.1 ≠ 0 := by
  intro hxx
  have hx_mem : x.1 ∈ (Ideal.span ({y.1} : Set R)).annihilator :=
    hle (mem_annihilator_span_singleton_iff.mpr hxx)
  exact hmul (mul_comm y.1 x.1 ▸ mem_annihilator_span_singleton_iff.mp hx_mem)

private lemma mk_nonZeroZeroDivisor_of_annihilator {x : Ring.nonZeroZeroDivisors R} {a : R}
    (ha0 : a ≠ 0) (ha : a ∈ (Ideal.span ({x.1} : Set R)).annihilator) :
    a ∈ Ring.nonZeroZeroDivisors R :=
  Ring.mem_nonZeroZeroDivisors_iff.mpr
    ⟨ha0, x.1, x.2.1, mul_comm x.1 a ▸ mem_annihilator_span_singleton_iff.mp ha⟩

/-- In any commutative ring `R` whose zero-divisor graph is threshold, if distinct nonzero
zero-divisors `x ≠ y` satisfy `Ann(x) ≤ Ann(y)` and `x * y ≠ 0`, then the nonzero zero-divisors
lying in `Ann(x)` form a clique in `SimpleGraph.zeroDivisorGraph R`. -/
theorem isClique_annihilator_of_ne_of_le_of_mul_ne_zero
    (hG : (zeroDivisorGraph R).IsThresholdGraph) {x y : Ring.nonZeroZeroDivisors R} (hxy : x ≠ y)
    (hle : (Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator)
    (hmul : x.1 * y.1 ≠ 0) :
    (zeroDivisorGraph R).IsClique
      {z : Ring.nonZeroZeroDivisors R | z.1 ∈ (Ideal.span ({x.1} : Set R)).annihilator} := by
  intro a ha b hb hab; rw [Set.mem_ofPred_eq] at ha hb
  have hxx : x.1 * x.1 ≠ 0 := mul_self_ne_zero_of_annihilator_le_of_mul_ne_zero hle hmul
  have hxa : x.1 * a.1 = 0 := mem_annihilator_span_singleton_iff.mp ha
  have hxb : x.1 * b.1 = 0 := mem_annihilator_span_singleton_iff.mp hb
  have hyb : y.1 * b.1 = 0 := mem_annihilator_span_singleton_iff.mp (hle hb)
  refine zeroDivisorGraph_adj.mpr ⟨hab, by_contra fun hab_mul ↦ ?_⟩
  exact not_isThresholdGraph_of_four_zeroDivisors hG
    (fun h : x = a ↦ hxx (h ▸ hxa)) hxa (fun h : b = y ↦ hmul (h ▸ hxb)) (mul_comm y.1 b.1 ▸ hyb)
    hxy hmul hab.symm (mul_comm a.1 b.1 ▸ hab_mul)

/-- In any commutative ring `R` whose zero-divisor graph is threshold, if nonzero zero-divisors
`x, y` satisfy `Ann(x) < Ann(y)` and `x * y ≠ 0`, then the nonzero zero-divisors in `Ann(x)` form
a clique in `SimpleGraph.zeroDivisorGraph R`. -/
theorem isClique_annihilator_of_lt_of_mul_ne_zero
    (hG : (zeroDivisorGraph R).IsThresholdGraph) {x y : Ring.nonZeroZeroDivisors R}
    (hsub : (Ideal.span ({x.1} : Set R)).annihilator < (Ideal.span ({y.1} : Set R)).annihilator)
    (hmul : x.1 * y.1 ≠ 0) :
    (zeroDivisorGraph R).IsClique
      {z : Ring.nonZeroZeroDivisors R | z.1 ∈ (Ideal.span ({x.1} : Set R)).annihilator} :=
  isClique_annihilator_of_ne_of_le_of_mul_ne_zero hG (fun h ↦ hsub.ne (by rw [h])) hsub.le hmul

/-- In any commutative ring `R` whose zero-divisor graph is threshold, if nonzero zero-divisors
`x, y` satisfy `Ann(x) ≤ Ann(y)` and `x * y ≠ 0`, then `a * b = 0` for every `a ∈ Ann(x)` and
every `b ∈ Ann(y) \ Ann(x)`. -/
theorem mul_eq_zero_of_annihilator_le_of_mul_ne_zero
    (hG : (zeroDivisorGraph R).IsThresholdGraph) {x y : Ring.nonZeroZeroDivisors R}
    (hle : (Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator)
    (hmul : x.1 * y.1 ≠ 0) {a b : R} (ha : a ∈ (Ideal.span ({x.1} : Set R)).annihilator)
    (hby : b ∈ (Ideal.span ({y.1} : Set R)).annihilator)
    (hbx : b ∉ (Ideal.span ({x.1} : Set R)).annihilator) : a * b = 0 := by
  by_contra hab_mul
  let a' : Ring.nonZeroZeroDivisors R :=
    ⟨a, mk_nonZeroZeroDivisor_of_annihilator (left_ne_zero_of_mul hab_mul) ha⟩
  let b' : Ring.nonZeroZeroDivisors R :=
    ⟨b, mk_nonZeroZeroDivisor_of_annihilator (right_ne_zero_of_mul hab_mul) hby⟩
  have hxx : x.1 * x.1 ≠ 0 := mul_self_ne_zero_of_annihilator_le_of_mul_ne_zero hle hmul
  have hxa : x.1 * a = 0 := mem_annihilator_span_singleton_iff.mp ha
  have hya : y.1 * a = 0 := mem_annihilator_span_singleton_iff.mp (hle ha)
  have hyb : y.1 * b = 0 := mem_annihilator_span_singleton_iff.mp hby
  have hxb : x.1 * b ≠ 0 := mt mem_annihilator_span_singleton_iff.mpr hbx
  have hxa_ne : x ≠ a' := fun h ↦
    hxx (by rw [← show x.1 = a from congrArg Subtype.val h] at hxa; exact hxa)
  have hyb_ne : b' ≠ y := fun h ↦
    hab_mul (by rw [show b = y.1 from congrArg Subtype.val h, mul_comm]; exact hya)
  have hab_ne : b' ≠ a' := fun h ↦
    hxb (by rw [show b = a from congrArg Subtype.val h]; exact hxa)
  exact not_isThresholdGraph_of_four_zeroDivisors hG hxa_ne hxa hyb_ne (mul_comm y.1 b ▸ hyb)
    (fun h ↦ hbx (by rw [h]; exact hby)) hmul hab_ne (mul_comm a b ▸ hab_mul)

/-- In any commutative ring `R` whose zero-divisor graph is threshold, if nonzero zero-divisors
`x, y` satisfy `Ann(x) < Ann(y)` and `x * y ≠ 0`, then `a * b = 0` for every `a ∈ Ann(x)` and
every `b ∈ Ann(y) \ Ann(x)`. -/
theorem mul_eq_zero_of_annihilator_lt_of_mul_ne_zero
    (hG : (zeroDivisorGraph R).IsThresholdGraph) {x y : Ring.nonZeroZeroDivisors R}
    (hsub : (Ideal.span ({x.1} : Set R)).annihilator < (Ideal.span ({y.1} : Set R)).annihilator)
    (hmul : x.1 * y.1 ≠ 0) {a b : R} (ha : a ∈ (Ideal.span ({x.1} : Set R)).annihilator)
    (hby : b ∈ (Ideal.span ({y.1} : Set R)).annihilator)
    (hbx : b ∉ (Ideal.span ({x.1} : Set R)).annihilator) : a * b = 0 :=
  mul_eq_zero_of_annihilator_le_of_mul_ne_zero hG hsub.le hmul ha hby hbx

/-- Helper replacing `a₀ ∈ Ann(x) \ Ann(y)` by a witness `≠ x.1` when `x * y ≠ 0`. -/
private lemma exists_mem_annihilator_sdiff_ne_self (hG : (zeroDivisorGraph R).IsThresholdGraph)
    {x y : Ring.nonZeroZeroDivisors R} (hmul : x.1 * y.1 ≠ 0) {a₀ b₀ : R}
    (ha₀x : a₀ ∈ (Ideal.span ({x.1} : Set R)).annihilator)
    (ha₀y : a₀ ∉ (Ideal.span ({y.1} : Set R)).annihilator)
    (hb₀y : b₀ ∈ (Ideal.span ({y.1} : Set R)).annihilator)
    (hb₀x : b₀ ∉ (Ideal.span ({x.1} : Set R)).annihilator) :
    ∃ a : R, a ∈ (Ideal.span ({x.1} : Set R)).annihilator ∧
      a ∉ (Ideal.span ({y.1} : Set R)).annihilator ∧ a ≠ x.1 := by
  by_cases ha₀_ne : a₀ ≠ x.1
  · exact ⟨a₀, ha₀x, ha₀y, ha₀_ne⟩
  · push Not at ha₀_ne; subst ha₀_ne
    have hxx : x.1 * x.1 = 0 := mem_annihilator_span_singleton_iff.mp ha₀x
    let z : R := x.1 + x.1 * y.1
    have hxz : x.1 * z = 0 := by
      dsimp only [z]; rw [mul_add, hxx, zero_add, ← mul_assoc, hxx, zero_mul]
    have hz_mem_x : z ∈ (Ideal.span ({x.1} : Set R)).annihilator :=
      mem_annihilator_span_singleton_iff.mpr hxz
    have hz_ne_x : z ≠ x.1 := fun h ↦
      hmul (by have := congrArg (-x.1 + ·) h; simpa [z] using this)
    by_cases hzy : z ∉ (Ideal.span ({y.1} : Set R)).annihilator
    · exact ⟨z, hz_mem_x, hzy, hz_ne_x⟩
    · push Not at hzy
      have hyz : y.1 * z = 0 := mem_annihilator_span_singleton_iff.mp hzy
      have hyb₀ : y.1 * b₀ = 0 := mem_annihilator_span_singleton_iff.mp hb₀y
      have hxb₀ : x.1 * b₀ ≠ 0 := mt mem_annihilator_span_singleton_iff.mpr hb₀x
      have hzb₀ : z * b₀ ≠ 0 := by
        have hzb₀_eq : z * b₀ = x.1 * b₀ := by
          dsimp only [z]; rw [add_mul, mul_assoc, hyb₀, mul_zero, add_zero]
        rwa [hzb₀_eq]
      let z' : Ring.nonZeroZeroDivisors R :=
        ⟨z, mk_nonZeroZeroDivisor_of_annihilator (left_ne_zero_of_mul hzb₀) hz_mem_x⟩
      let b' : Ring.nonZeroZeroDivisors R :=
        ⟨b₀, mk_nonZeroZeroDivisor_of_annihilator (right_ne_zero_of_mul hzb₀) hb₀y⟩
      have hb'_ne_y : b' ≠ y := fun h ↦ by
        have hyy : y.1 * y.1 = 0 := congrArg Subtype.val h ▸ hyb₀
        have hyz_eq : y.1 * z = x.1 * y.1 := by
          dsimp only [z]
          rw [mul_add, mul_comm y.1 (x.1 * y.1), mul_assoc, hyy, mul_zero, add_zero, mul_comm]
        exact hmul (hyz_eq ▸ hyz)
      have hxy_ne : x ≠ y := fun h ↦ hb₀x (by rw [h]; exact hb₀y)
      have hxz'_ne : x ≠ z' := fun h ↦ hz_ne_x (congrArg Subtype.val h).symm
      have hb'z'_ne : b' ≠ z' := fun h ↦
        hxb₀ (by rw [show b₀ = z from congrArg Subtype.val h]; exact hxz)
      exact False.elim (not_isThresholdGraph_of_four_zeroDivisors hG
        hxz'_ne hxz hb'_ne_y (mul_comm y.1 b₀ ▸ hyb₀) hxy_ne hmul hb'z'_ne (mul_comm z b₀ ▸ hzb₀))

/-- **Sharp Repaired Annihilator Comparability (Non-Adjacent Case)**: in any commutative ring `R`
whose zero-divisor graph is threshold, any two nonzero zero-divisors `x, y` with `x * y ≠ 0` have
comparable annihilator ideals: `Ann(x) ≤ Ann(y)` or `Ann(y) ≤ Ann(x)`. -/
theorem annihilator_le_total_of_mul_ne_zero
    (hG : (zeroDivisorGraph R).IsThresholdGraph)
    {x y : Ring.nonZeroZeroDivisors R} (hmul : x.1 * y.1 ≠ 0) :
    (Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator ∨
      (Ideal.span ({y.1} : Set R)).annihilator ≤ (Ideal.span ({x.1} : Set R)).annihilator := by
  by_contra! hnot
  obtain ⟨a₀, ha₀x, ha₀y⟩ := Set.not_subset.mp hnot.1
  obtain ⟨b₀, hb₀y, hb₀x⟩ := Set.not_subset.mp hnot.2
  obtain ⟨a, hax, hay, ha_ne_x⟩ :=
    exists_mem_annihilator_sdiff_ne_self hG hmul ha₀x ha₀y hb₀y hb₀x
  obtain ⟨b, hby, hbx, hb_ne_y⟩ :=
    exists_mem_annihilator_sdiff_ne_self hG (mul_comm x.1 y.1 ▸ hmul) hb₀y hb₀x hax hay
  have hxa : x.1 * a = 0 := mem_annihilator_span_singleton_iff.mp hax
  have hya : y.1 * a ≠ 0 := mt mem_annihilator_span_singleton_iff.mpr hay
  have hyb : y.1 * b = 0 := mem_annihilator_span_singleton_iff.mp hby
  have hxb : x.1 * b ≠ 0 := mt mem_annihilator_span_singleton_iff.mpr hbx
  let a' : Ring.nonZeroZeroDivisors R :=
    ⟨a, mk_nonZeroZeroDivisor_of_annihilator (right_ne_zero_of_mul hya) hax⟩
  let b' : Ring.nonZeroZeroDivisors R :=
    ⟨b, mk_nonZeroZeroDivisor_of_annihilator (right_ne_zero_of_mul hxb) hby⟩
  have hxa_ne : x ≠ a' := fun h ↦ ha_ne_x (congrArg Subtype.val h).symm
  have hyb_ne : y ≠ b' := fun h ↦ hb_ne_y (congrArg Subtype.val h).symm
  have hxb_ne : x ≠ b' := fun h ↦ hmul (mul_comm y.1 x.1 ▸ congrArg Subtype.val h ▸ hyb)
  have hya_ne : y ≠ a' := fun h ↦ hmul (congrArg Subtype.val h ▸ hxa)
  exact not_isThresholdGraph_of_four_zeroDivisors hG
    hxa_ne hxa hyb_ne hyb hxb_ne hxb hya_ne hya

/-- **Sharp Repaired Nonzero Annihilator Intersection (Non-Adjacent Case)**: in any commutative
ring `R` whose zero-divisor graph is threshold, any two nonzero zero-divisors `x, y` with
`x * y ≠ 0` satisfy `Ann(x) ⊓ Ann(y) ≠ ⊥`. -/
theorem annihilator_inf_ne_bot_of_mul_ne_zero
    (hG : (zeroDivisorGraph R).IsThresholdGraph)
    {x y : Ring.nonZeroZeroDivisors R} (hmul : x.1 * y.1 ≠ 0) :
    (Ideal.span ({x.1} : Set R)).annihilator ⊓ (Ideal.span ({y.1} : Set R)).annihilator ≠ ⊥ := by
  rcases annihilator_le_total_of_mul_ne_zero hG hmul with hle | hle
  · rw [inf_of_le_left hle]
    exact annihilator_span_singleton_coe_ne_bot x
  · rw [inf_of_le_right hle]
    exact annihilator_span_singleton_coe_ne_bot y

private lemma idempotent_and_annihilator_eq_pair_of_unique_sdiff
    {x y : Ring.nonZeroZeroDivisors R} (hmul0 : x.1 * y.1 = 0) {a₀ : R}
    (ha₀x : a₀ ∈ (Ideal.span ({x.1} : Set R)).annihilator)
    (ha₀y : a₀ ∉ (Ideal.span ({y.1} : Set R)).annihilator)
    (huniq : ∀ a ∈ (Ideal.span ({x.1} : Set R)).annihilator,
      a ∉ (Ideal.span ({y.1} : Set R)).annihilator → a = y.1) :
    IsIdempotentElem y.1 ∧ ((Ideal.span ({x.1} : Set R)).annihilator : Set R) = {0, y.1} := by
  have hy_not_ann_y : y.1 ∉ (Ideal.span ({y.1} : Set R)).annihilator := huniq a₀ ha₀x ha₀y ▸ ha₀y
  have hy_ann_x : y.1 ∈ (Ideal.span ({x.1} : Set R)).annihilator :=
    mem_annihilator_span_singleton_iff.mpr hmul0
  have hset : ((Ideal.span ({x.1} : Set R)).annihilator : Set R) = {0, y.1} := by
    ext z; simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hzx ↦ ?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ Ideal.zero_mem _) (· ▸ hy_ann_x)⟩
    by_cases hzy : z ∈ (Ideal.span ({y.1} : Set R)).annihilator
    · left
      have hsum_ny : y.1 + z ∉ (Ideal.span ({y.1} : Set R)).annihilator := fun hsum_y ↦
        hy_not_ann_y (by simpa using Ideal.sub_mem _ hsum_y hzy)
      have hz0 := congrArg (-y.1 + ·) (huniq (y.1 + z) (Ideal.add_mem _ hy_ann_x hzx) hsum_ny)
      simpa using hz0
    · exact Or.inr (huniq z hzx hzy)
  rcases (hset ▸ Ideal.mul_mem_left _ y.1 hy_ann_x : y.1 * y.1 ∈ ({0, y.1} : Set R)) with h0 | heq
  · exact absurd (mem_annihilator_span_singleton_iff.mpr h0) hy_not_ann_y
  · exact ⟨heq, hset⟩

/-- **General Annihilator Dichotomy for Threshold Zero-Divisor Graphs**: in *any* commutative ring
`R` whose zero-divisor graph is threshold, every pair `x, y : Ring.nonZeroZeroDivisors R` either
has comparable annihilator ideals (`Ann(x) ≤ Ann(y)` or `Ann(y) ≤ Ann(x)`), or satisfies
`x * y = 0` with one of `x, y` an idempotent whose singleton complement `{0, e}` is the entire
annihilator of the other. -/
theorem annihilator_le_total_or_idempotent_pair
    (hG : (zeroDivisorGraph R).IsThresholdGraph)
    (x y : Ring.nonZeroZeroDivisors R) :
    ((Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator ∨
      (Ideal.span ({y.1} : Set R)).annihilator ≤ (Ideal.span ({x.1} : Set R)).annihilator) ∨
      (x.1 * y.1 = 0 ∧
        ((IsIdempotentElem y.1 ∧
            ((Ideal.span ({x.1} : Set R)).annihilator : Set R) = {0, y.1}) ∨
          (IsIdempotentElem x.1 ∧
            ((Ideal.span ({y.1} : Set R)).annihilator : Set R) = {0, x.1}))) := by
  by_cases hcomp :
      (Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator ∨
        (Ideal.span ({y.1} : Set R)).annihilator ≤ (Ideal.span ({x.1} : Set R)).annihilator
  · exact Or.inl hcomp
  · right
    have hmul0 : x.1 * y.1 = 0 := by
      by_contra hmul
      exact hcomp (annihilator_le_total_of_mul_ne_zero hG hmul)
    push Not at hcomp
    obtain ⟨a₀, ha₀x, ha₀y⟩ := Set.not_subset.mp hcomp.1
    obtain ⟨b₀, hb₀y, hb₀x⟩ := Set.not_subset.mp hcomp.2
    refine ⟨hmul0, ?_⟩
    have huniq_or :
        (∀ a ∈ (Ideal.span ({x.1} : Set R)).annihilator,
          a ∉ (Ideal.span ({y.1} : Set R)).annihilator → a = y.1) ∨
        (∀ b ∈ (Ideal.span ({y.1} : Set R)).annihilator,
          b ∉ (Ideal.span ({x.1} : Set R)).annihilator → b = x.1) := by
      by_contra! hboth
      obtain ⟨⟨a, hax, hay, ha_ne_y⟩, ⟨b, hby, hbx, hb_ne_x⟩⟩ := hboth
      have hxa : x.1 * a = 0 := mem_annihilator_span_singleton_iff.mp hax
      have hya : y.1 * a ≠ 0 := mt mem_annihilator_span_singleton_iff.mpr hay
      have hyb : y.1 * b = 0 := mem_annihilator_span_singleton_iff.mp hby
      have hxb : x.1 * b ≠ 0 := mt mem_annihilator_span_singleton_iff.mpr hbx
      let a' : Ring.nonZeroZeroDivisors R :=
        ⟨a, mk_nonZeroZeroDivisor_of_annihilator (right_ne_zero_of_mul hya) hax⟩
      let b' : Ring.nonZeroZeroDivisors R :=
        ⟨b, mk_nonZeroZeroDivisor_of_annihilator (right_ne_zero_of_mul hxb) hby⟩
      have hxa_ne : x ≠ a' := fun h ↦
        hya (by rw [← show x.1 = a from congrArg Subtype.val h, mul_comm]; exact hmul0)
      have hyb_ne : y ≠ b' := fun h ↦
        hxb (by rw [← show y.1 = b from congrArg Subtype.val h]; exact hmul0)
      have hxb_ne : x ≠ b' := fun h ↦ hb_ne_x (congrArg Subtype.val h).symm
      have hya_ne : y ≠ a' := fun h ↦ ha_ne_y (congrArg Subtype.val h).symm
      exact not_isThresholdGraph_of_four_zeroDivisors hG
        hxa_ne hxa hyb_ne hyb hxb_ne hxb hya_ne hya
    rcases huniq_or with huniq_x | huniq_y
    · exact Or.inl (idempotent_and_annihilator_eq_pair_of_unique_sdiff hmul0 ha₀x ha₀y huniq_x)
    · exact Or.inr (idempotent_and_annihilator_eq_pair_of_unique_sdiff
        (mul_comm x.1 y.1 ▸ hmul0) hb₀y hb₀x huniq_y)

private lemma not_isIdempotentElem_coe_of_forall_trivial
    (hIdem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (z : Ring.nonZeroZeroDivisors R) : ¬ IsIdempotentElem z.1 := fun hz ↦ by
  rcases hIdem z.1 hz with hz0 | hz1
  · exact z.2.1 hz0
  · obtain ⟨_, b, hb0, hzb⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp z.2
    exact hb0 (by rw [hz1, one_mul] at hzb; exact hzb)

/-- **Sharp Repaired Annihilator Comparability (Connected / Idempotent-Free Case)**: if `R` has
only trivial idempotents (`0` and `1`) and `(SimpleGraph.zeroDivisorGraph R).IsThresholdGraph`,
then for *all* nonzero zero-divisors `x, y`, either `Ann(x) ≤ Ann(y)` or `Ann(y) ≤ Ann(x)`. -/
theorem annihilator_le_total_of_forall_isIdempotentElem
    (hG : (zeroDivisorGraph R).IsThresholdGraph)
    (hIdem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) (x y : Ring.nonZeroZeroDivisors R) :
    (Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator ∨
      (Ideal.span ({y.1} : Set R)).annihilator ≤ (Ideal.span ({x.1} : Set R)).annihilator := by
  rcases annihilator_le_total_or_idempotent_pair hG x y with hcomp | ⟨_, ⟨hy, _⟩ | ⟨hx, _⟩⟩
  · exact hcomp
  · exact False.elim (not_isIdempotentElem_coe_of_forall_trivial hIdem y hy)
  · exact False.elim (not_isIdempotentElem_coe_of_forall_trivial hIdem x hx)

/-- **Sharp Repaired Nonzero Annihilator Intersection (Connected / Idempotent-Free Case)**: if `R`
has only trivial idempotents (`0` and `1`) and `(SimpleGraph.zeroDivisorGraph R).IsThresholdGraph`,
then `Ann(x) ⊓ Ann(y) ≠ ⊥` for *all* nonzero zero-divisors `x, y`. -/
theorem annihilator_inf_ne_bot_of_forall_isIdempotentElem
    (hG : (zeroDivisorGraph R).IsThresholdGraph)
    (hIdem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) (x y : Ring.nonZeroZeroDivisors R) :
    (Ideal.span ({x.1} : Set R)).annihilator ⊓ (Ideal.span ({y.1} : Set R)).annihilator ≠ ⊥ := by
  rcases annihilator_le_total_of_forall_isIdempotentElem hG hIdem x y with hle | hle
  · rw [inf_of_le_left hle]; exact annihilator_span_singleton_coe_ne_bot x
  · rw [inf_of_le_right hle]; exact annihilator_span_singleton_coe_ne_bot y

private lemma eq_zero_or_eq_one_of_isIdempotentElem_of_isLocalRing [IsLocalRing R]
    {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 :=
  (IsLocalRing.isUnit_or_isUnit_one_sub_self e).elim
    (fun hu ↦ Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp he))
    (fun hu1 ↦ Or.inl (sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit hu1).mp he.one_sub)))

/-- **Sharp Repaired Annihilator Comparability (Local Ring Case)**: in any commutative local ring
`R` whose zero-divisor graph is threshold, any two nonzero zero-divisors `x, y` satisfy
`Ann(x) ≤ Ann(y)` or `Ann(y) ≤ Ann(x)`. -/
theorem annihilator_le_total_of_isLocalRing [IsLocalRing R]
    (hG : (zeroDivisorGraph R).IsThresholdGraph) (x y : Ring.nonZeroZeroDivisors R) :
    (Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator ∨
      (Ideal.span ({y.1} : Set R)).annihilator ≤ (Ideal.span ({x.1} : Set R)).annihilator :=
  annihilator_le_total_of_forall_isIdempotentElem hG
    (fun _ he ↦ eq_zero_or_eq_one_of_isIdempotentElem_of_isLocalRing he) x y

/-- **Sharp Repaired Nonzero Annihilator Intersection (Local Ring Case)**: in any commutative local
ring `R` whose zero-divisor graph is threshold, any two nonzero zero-divisors `x, y` satisfy
`Ann(x) ⊓ Ann(y) ≠ ⊥`. -/
theorem annihilator_inf_ne_bot_of_isLocalRing [IsLocalRing R]
    (hG : (zeroDivisorGraph R).IsThresholdGraph) (x y : Ring.nonZeroZeroDivisors R) :
    (Ideal.span ({x.1} : Set R)).annihilator ⊓ (Ideal.span ({y.1} : Set R)).annihilator ≠ ⊥ :=
  annihilator_inf_ne_bot_of_forall_isIdempotentElem hG
    (fun _ he ↦ eq_zero_or_eq_one_of_isIdempotentElem_of_isLocalRing he) x y

end AnnihilatorThresholdNecessities

/-! ### 3. Threshold Zero-Divisor Graph of `ZMod 2 × F` and Errata Disproofs on `ZMod 2 × ZMod 3` -/

/-- For every field `F`, the product ring `ZMod 2 × F` is not a local ring. -/
theorem not_isLocalRing_zmod_two_prod_field (F : Type u) [Field F] :
    ¬ IsLocalRing (ZMod 2 × F) :=
  IsLocalRing.not_isLocalRing_of_prod_of_nontrivial (ZMod 2) F

/-- The finite commutative ring `ZMod 2 × ZMod 2` is not a local ring. -/
theorem not_isLocalRing_zmod_two_prod_zmod_two : ¬ IsLocalRing (ZMod 2 × ZMod 2) :=
  IsLocalRing.not_isLocalRing_of_prod_of_nontrivial (ZMod 2) (ZMod 2)

/-- For every field `F` with `3 ≤ Nat.card F`, there is no ring isomorphism between
`ZMod 2 × ZMod 2` and `ZMod 2 × F`. -/
theorem isEmpty_zmod_two_prod_zmod_two_ringEquiv_of_three_le_card
    (F : Type u) [Field F] (hF : 3 ≤ Nat.card F) :
    IsEmpty ((ZMod 2 × ZMod 2) ≃+* (ZMod 2 × F)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at hcard
  omega

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma fst_eq_zero_or_snd_eq_zero_of_mem_nonZeroZeroDivisors_zmod_two_prod_field
    {F : Type u} [Field F] (x : Ring.nonZeroZeroDivisors (ZMod 2 × F)) :
    (x.1.1 = 0 ∧ x.1.2 ≠ 0) ∨ (x.1 = (1, 0)) := by
  rcases zmod_two_eq_zero_or_one x.1.1 with hx0 | hx1
  · exact Or.inl ⟨hx0, fun hy0 ↦ x.2.1 (Prod.ext hx0 hy0)⟩
  · refine Or.inr (Prod.ext hx1 (by_contra fun hy0 ↦ ?_))
    obtain ⟨_, c, hc0, hxc⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp x.2
    have hc1 : c.1 = 0 := by simpa [hx1] using congrArg Prod.fst hxc
    have hc2 : c.2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hxc)).resolve_left hy0
    exact hc0 (Prod.ext hc1 hc2)

/-- For every field `F` (finite or infinite), `SimpleGraph.zeroDivisorGraph (ZMod 2 × F)` is a
threshold graph (a star graph centered at `(1, 0)`). -/
theorem isThresholdGraph_zeroDivisorGraph_zmod_two_prod_field (F : Type u) [Field F] :
    (zeroDivisorGraph (ZMod 2 × F)).IsThresholdGraph := by
  refine isThresholdGraph_iff.mpr
    ⟨fun x : Ring.nonZeroZeroDivisors (ZMod 2 × F) ↦ if x.1.1 = 0 then 0 else 2, 1, ?_⟩
  ext x y; rw [zeroDivisorGraph_adj, weightedThresholdGraph_adj]
  by_cases hxy : x = y
  · simp [hxy]
  · rw [and_iff_right hxy, and_iff_right hxy]
    rcases fst_eq_zero_or_snd_eq_zero_of_mem_nonZeroZeroDivisors_zmod_two_prod_field x with
        ⟨hx1, hx2⟩ | hx10 <;>
      rcases fst_eq_zero_or_snd_eq_zero_of_mem_nonZeroZeroDivisors_zmod_two_prod_field y with
        ⟨hy1, hy2⟩ | hy10
    · simp only [hx1, hy1, ↓reduceIte]
      exact iff_of_false (fun h0 ↦ mul_ne_zero hx2 hy2 (congrArg Prod.snd h0)) (by norm_num)
    · have hy1' : y.1.1 ≠ 0 := by rw [hy10]; exact one_ne_zero
      simp only [hx1, hy1', ↓reduceIte]
      exact iff_of_true (Prod.ext (by simp [hx1]) (by simp [hy10])) (by norm_num)
    · have hx1' : x.1.1 ≠ 0 := by rw [hx10]; exact one_ne_zero
      simp only [hx1', hy1, ↓reduceIte]
      exact iff_of_true (Prod.ext (by simp [hy1]) (by simp [hx10])) (by norm_num)
    · exact absurd (Subtype.ext (hx10.trans hy10.symm)) hxy

/-- The zero-divisor graph of `ZMod 2 × ZMod 3` is a threshold graph. -/
theorem isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_three :
    (zeroDivisorGraph (ZMod 2 × ZMod 3)).IsThresholdGraph := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isThresholdGraph_zeroDivisorGraph_zmod_two_prod_field (ZMod 3)

/-- The zero-divisor graph of `ZMod 2 × ZMod 2` is a threshold graph. -/
theorem isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_two :
    (zeroDivisorGraph (ZMod 2 × ZMod 2)).IsThresholdGraph := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isThresholdGraph_zeroDivisorGraph_zmod_two_prod_field (ZMod 2)

/-- **Erratum Witness (`ZMod 2 × ZMod 3`)**: although the zero-divisor graph of `ZMod 2 × ZMod 3`
is threshold, the distinct nonzero zero-divisors `x = (1, 0)` and `y = (0, 1)` satisfy BOTH
`Ann(x) ⊓ Ann(y) = ⊥` and `¬ (Ann(x) ≤ Ann(y) ∨ Ann(y) ≤ Ann(x))`. -/
theorem exists_distinct_annihilator_inf_eq_bot_zmod_two_prod_three :
    ∃ x y : Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 3),
      x ≠ y ∧
      (Ideal.span ({x.1} : Set (ZMod 2 × ZMod 3))).annihilator ⊓
        (Ideal.span ({y.1} : Set (ZMod 2 × ZMod 3))).annihilator = ⊥ ∧
      ¬ ((Ideal.span ({x.1} : Set (ZMod 2 × ZMod 3))).annihilator ≤
          (Ideal.span ({y.1} : Set (ZMod 2 × ZMod 3))).annihilator ∨
        (Ideal.span ({y.1} : Set (ZMod 2 × ZMod 3))).annihilator ≤
          (Ideal.span ({x.1} : Set (ZMod 2 × ZMod 3))).annihilator) := by
  have h10_ne : ((1, 0) : ZMod 2 × ZMod 3) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have h01_ne : ((0, 1) : ZMod 2 × ZMod 3) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  have hmul10 : ((1, 0) : ZMod 2 × ZMod 3) * (0, 1) = 0 := by ext <;> simp
  have hmul01 : ((0, 1) : ZMod 2 × ZMod 3) * (1, 0) = 0 := by ext <;> simp
  have hx : ((1, 0) : ZMod 2 × ZMod 3) ∈ Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 3) :=
    Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨h10_ne, (0, 1), h01_ne, hmul10⟩
  have hy : ((0, 1) : ZMod 2 × ZMod 3) ∈ Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 3) :=
    Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨h01_ne, (1, 0), h10_ne, hmul01⟩
  refine ⟨⟨(1, 0), hx⟩, ⟨(0, 1), hy⟩,
    fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Subtype.val) h), ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]; intro z hz
    have hz1 := mem_annihilator_span_singleton_iff.mp hz.1
    have hz2 := mem_annihilator_span_singleton_iff.mp hz.2
    exact Prod.ext (by simpa using congrArg Prod.fst hz1) (by simpa using congrArg Prod.snd hz2)
  · rintro (hxy | hyx)
    · have hmul := mem_annihilator_span_singleton_iff.mp
        (hxy (mem_annihilator_span_singleton_iff.mpr hmul10))
      exact one_ne_zero (by simpa using congrArg Prod.snd hmul : (1 : ZMod 3) = 0)
    · have hmul := mem_annihilator_span_singleton_iff.mp
        (hyx (mem_annihilator_span_singleton_iff.mpr hmul01))
      exact one_ne_zero (by simpa using congrArg Prod.fst hmul : (1 : ZMod 2) = 0)

/-- **Disproof of Unconditional Annihilator Nonzero-Intersection**: it is false that every finite
nontrivial commutative ring `R` with threshold zero-divisor graph satisfies `Ann(x) ⊓ Ann(y) ≠ ⊥`
for all distinct `x, y : Ring.nonZeroZeroDivisors R`. -/
theorem not_forall_annihilator_inf_ne_bot_of_isThresholdGraph :
    ¬ ∀ (R : Type) [CommRing R] [Finite R] [Nontrivial R],
      (zeroDivisorGraph R).IsThresholdGraph → ∀ x y : Ring.nonZeroZeroDivisors R, x ≠ y →
        (Ideal.span ({x.1} : Set R)).annihilator ⊓
          (Ideal.span ({y.1} : Set R)).annihilator ≠ ⊥ := fun hall ↦ by
  obtain ⟨x, y, hne, hbot, _⟩ := exists_distinct_annihilator_inf_eq_bot_zmod_two_prod_three
  exact hall (ZMod 2 × ZMod 3) isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_three x y hne
    hbot

/-- **Disproof of Unconditional Annihilator Comparability**: it is false that every finite
nontrivial commutative ring `R` with threshold zero-divisor graph satisfies
`Ann(x) ≤ Ann(y) ∨ Ann(y) ≤ Ann(x)` for all distinct `x, y : Ring.nonZeroZeroDivisors R`. -/
theorem not_forall_annihilator_le_total_of_isThresholdGraph :
    ¬ ∀ (R : Type) [CommRing R] [Finite R] [Nontrivial R],
      (zeroDivisorGraph R).IsThresholdGraph → ∀ x y : Ring.nonZeroZeroDivisors R, x ≠ y →
        (Ideal.span ({x.1} : Set R)).annihilator ≤ (Ideal.span ({y.1} : Set R)).annihilator ∨
          (Ideal.span ({y.1} : Set R)).annihilator ≤ (Ideal.span ({x.1} : Set R)).annihilator :=
  fun hall ↦ by
    obtain ⟨x, y, hne, _, hnot⟩ := exists_distinct_annihilator_inf_eq_bot_zmod_two_prod_three
    exact hnot (hall (ZMod 2 × ZMod 3) isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_three
      x y hne)

/-- **Disproof of the `3 ≤ |F|` Bound for Non-Local Threshold Rings**: it is false that every
finite nontrivial non-local commutative ring `R` whose zero-divisor graph is threshold is
isomorphic to `ZMod 2 × F` for a finite field `F` of cardinality at least `3`. -/
theorem not_forall_nonlocal_isThresholdGraph_exists_three_le_card_field :
    ¬ ∀ (R : Type) [CommRing R] [Finite R] [Nontrivial R],
      ¬ IsLocalRing R → (zeroDivisorGraph R).IsThresholdGraph →
      ∃ (F : Type) (_ : Field F) (_ : Finite F),
        3 ≤ Nat.card F ∧ Nonempty (R ≃+* ZMod 2 × F) := fun hall ↦ by
  obtain ⟨F, _, _, hcard, ⟨e⟩⟩ := hall (ZMod 2 × ZMod 2)
    not_isLocalRing_zmod_two_prod_zmod_two
    isThresholdGraph_zeroDivisorGraph_zmod_two_prod_zmod_two
  exact (isEmpty_zmod_two_prod_zmod_two_ringEquiv_of_three_le_card F hcard).false e

/-! ### 4. Sharp Repaired Characterization of Non-Local Rings with Threshold Zero-Divisor Graph -/

section NonLocalThresholdCharacterization

private lemma exists_nontrivial_idempotent_of_not_isLocalRing {R : Type u} [CommRing R]
    [IsArtinianRing R] [Nontrivial R] (hR : ¬ IsLocalRing R) :
    ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  have : Nontrivial (MaximalSpectrum R) := (IsLocalRing.not_isLocalRing_tfae.out 1 2).mp hR
  obtain ⟨I₁, I₂, hI₁₂⟩ := exists_pair_ne (MaximalSpectrum R)
  classical
  let s : ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal := Pi.single I₁ 1
  have hs_idem : IsIdempotentElem s := by
    ext I; rcases eq_or_ne I I₁ with rfl | hne
    · simp [s]
    · simp [s, hne]
  let φ := (IsArtinianRing.quotNilradicalEquivPi R).toRingEquiv
  let b : R ⧸ nilradical R := φ.symm s
  have hnil : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (nilradical R)), IsNilpotent x := fun x hx ↦ by
    rw [Ideal.mk_ker] at hx; exact mem_nilradical.mp hx
  obtain ⟨e, he_idem, he_mk⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (nilradical R)) hnil b (Ideal.Quotient.mk_surjective b) (hs_idem.map φ.symm)
  refine ⟨e, he_idem, ?_, ?_⟩
  · rintro rfl
    have hs0 : s = 0 := by
      rw [← φ.apply_symm_apply s]; change φ b = 0; rw [← he_mk, map_zero, map_zero]
    have : Nontrivial (R ⧸ I₁.asIdeal) := (Ideal.Quotient.field I₁.asIdeal).toNontrivial
    exact one_ne_zero (by simpa [s] using congrFun hs0 I₁ : (1 : R ⧸ I₁.asIdeal) = 0)
  · rintro rfl
    have hs1 : s = 1 := by
      rw [← φ.apply_symm_apply s]; change φ b = 1; rw [← he_mk, map_one, map_one]
    have : Nontrivial (R ⧸ I₂.asIdeal) := (Ideal.Quotient.field I₂.asIdeal).toNontrivial
    exact zero_ne_one (by simpa [s, hI₁₂.symm] using congrFun hs1 I₂ : (0 : R ⧸ I₂.asIdeal) = 1)

private noncomputable def ringEquivZModTwoOfEqZeroOrOne {S : Type u} [CommRing S] [Nontrivial S]
    (h01 : ∀ s : S, s = 0 ∨ s = 1) : S ≃+* ZMod 2 := by
  classical
  have h11 : (1 : S) + 1 = 0 := (h01 (1 + 1)).resolve_right fun h1 ↦ by
    have := congrArg (-(1 : S) + ·) h1; simp at this
  have hz11 : ((1 : ZMod 2) + 1) = 0 := rfl
  exact RingEquiv.symm
    { toFun := fun n : ZMod 2 ↦ if n = 0 then 0 else 1
      invFun := fun s : S ↦ if s = 0 then 0 else 1
      left_inv := fun n ↦ by rcases zmod_two_eq_zero_or_one n with rfl | rfl <;> simp [one_ne_zero]
      right_inv := fun s ↦ by rcases h01 s with rfl | rfl <;> simp [one_ne_zero]
      map_mul' := fun a b ↦ by
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp [one_ne_zero]
      map_add' := fun a b ↦ by
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp [one_ne_zero, h11, hz11] }

private lemma quotient_span_idempotent_nontrivial {R : Type u} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (he1 : e ≠ 1) : Nontrivial (R ⧸ Ideal.span ({e} : Set R)) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ he1 ?_
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop)
  have hmul : (1 - e) * 1 = (1 - e) * (e * c) := congrArg ((1 - e) * ·) hc
  rw [mul_one, ← mul_assoc, he.one_sub_mul_self, zero_mul, sub_eq_zero] at hmul
  exact hmul.symm

private lemma exists_zmod_two_prod_domain_of_idempotent_annihilator {R : Type u} [CommRing R]
    (hG : (zeroDivisorGraph R).IsThresholdGraph)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (he0 : e ≠ 0) (hf0 : f ≠ 0) (hef_add : e + f = 1) (hef_mul : e * f = 0)
    (hann_f : ((Ideal.span ({f} : Set R)).annihilator : Set R) = {0, e}) :
    Nonempty (R ≃+* ZMod 2 × (R ⧸ Ideal.span ({e} : Set R))) ∧
      IsDomain (R ⧸ Ideal.span ({e} : Set R)) := by
  have hf1 : f ≠ 1 := fun h1 ↦
    he0 (by have := congrArg (· - 1) (h1 ▸ hef_add); simpa using this)
  have he1 : e ≠ 1 := fun h1 ↦
    hf0 (by have := congrArg (-1 + ·) (h1 ▸ hef_add); simpa using this)
  have hR₁_nt : Nontrivial (R ⧸ Ideal.span ({f} : Set R)) :=
    quotient_span_idempotent_nontrivial hf hf1
  have hR₂_nt : Nontrivial (R ⧸ Ideal.span ({e} : Set R)) :=
    quotient_span_idempotent_nontrivial he he1
  have hR₁_01 : ∀ s : R ⧸ Ideal.span ({f} : Set R), s = 0 ∨ s = 1 := by
    intro s
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    have her_ann : e * r ∈ ({0, e} : Set R) := by
      rw [← hann_f, SetLike.mem_coe, mem_annihilator_span_singleton_iff, ← mul_assoc,
        mul_comm f e, hef_mul, zero_mul]
    have hmk_eq : Ideal.Quotient.mk (Ideal.span ({f} : Set R)) r =
        Ideal.Quotient.mk (Ideal.span ({f} : Set R)) (e * r) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨r, by calc r - e * r = (e + f) * r - e * r := by rw [hef_add, one_mul]
        _ = f * r := by ring⟩
    have hmk_e : Ideal.Quotient.mk (Ideal.span ({f} : Set R)) e = 1 := by
      symm; rw [← map_one (Ideal.Quotient.mk (Ideal.span ({f} : Set R))), Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      exact ⟨1, by rw [mul_one, ← hef_add]; ring⟩
    rcases her_ann with her0 | here
    · exact Or.inl (by rw [hmk_eq, her0, map_zero])
    · exact Or.inr (by rw [hmk_eq, here, hmk_e])
  let eZ2 : (R ⧸ Ideal.span ({f} : Set R)) ≃+* ZMod 2 := ringEquivZModTwoOfEqZeroOrOne hR₁_01
  let eProd : R ≃+* (R ⧸ Ideal.span ({f} : Set R)) × (R ⧸ Ideal.span ({e} : Set R)) :=
    (AlgEquiv.prodQuotientOfIsIdempotentElem ℤ hf he
      (add_comm e f ▸ hef_add) (mul_comm e f ▸ hef_mul)).toRingEquiv
  have hNoZD : NoZeroDivisors (R ⧸ Ideal.span ({e} : Set R)) := by
    refine NoZeroDivisors.mk fun {x y} hxy ↦ ?_
    by_contra! hne; obtain ⟨hx0, hy0⟩ := hne
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    let a' : R := f * a; let b' : R := f * b
    have hmk_f : ∀ r : R, Ideal.Quotient.mk (Ideal.span ({e} : Set R)) (f * r) =
        Ideal.Quotient.mk (Ideal.span ({e} : Set R)) r := fun r ↦ by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-r, by calc f * r - r = f * r - (e + f) * r := by rw [hef_add, one_mul]
        _ = e * (-r) := by ring⟩
    have ha'0 : a' ≠ 0 := fun h0 ↦ hx0 (by rw [← hmk_f a, show f * a = 0 from h0, map_zero])
    have hb'0 : b' ≠ 0 := fun h0 ↦ hy0 (by rw [← hmk_f b, show f * b = 0 from h0, map_zero])
    have ha'b' : a' * b' = 0 := by
      have hmem : a' * b' ∈ Ideal.span ({e} : Set R) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
        change Ideal.Quotient.mk _ (f * a) * Ideal.Quotient.mk _ (f * b) = 0
        rwa [hmk_f a, hmk_f b]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      have hfa' : f * a' = a' := by dsimp only [a']; rw [← mul_assoc, hf.eq]
      calc a' * b' = (f * a') * b' := by rw [hfa']
        _ = f * (e * c) := by rw [mul_assoc f a' b', hc]
        _ = 0 := by rw [← mul_assoc, mul_comm f e, hef_mul, zero_mul]
    let u : Ring.nonZeroZeroDivisors R :=
      ⟨a', Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨ha'0, b', hb'0, ha'b'⟩⟩
    let v : Ring.nonZeroZeroDivisors R :=
      ⟨e, Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨he0, f, hf0, hef_mul⟩⟩
    have he_in_u : e ∈ (Ideal.span ({u.1} : Set R)).annihilator := by
      rw [mem_annihilator_span_singleton_iff]; dsimp only [u, a']
      calc (f * a) * e = a * (e * f) := by ring
        _ = 0 := by rw [hef_mul, mul_zero]
    have he_not_v : e ∉ (Ideal.span ({v.1} : Set R)).annihilator := by
      rw [mem_annihilator_span_singleton_iff]; dsimp only [v]; rw [he.eq]; exact he0
    have hf_in_v : f ∈ (Ideal.span ({v.1} : Set R)).annihilator :=
      mem_annihilator_span_singleton_iff.mpr hef_mul
    have hf_not_u : f ∉ (Ideal.span ({u.1} : Set R)).annihilator := by
      rw [mem_annihilator_span_singleton_iff]; dsimp only [u, a']
      rwa [show (f * a) * f = a' by dsimp only [a']; rw [mul_right_comm, hf.eq]]
    rcases annihilator_le_total_or_idempotent_pair hG u v with
      (hle | hle) | ⟨_, ⟨_, hann_u⟩ | ⟨_, hann_v⟩⟩
    · exact he_not_v (hle he_in_u)
    · exact hf_not_u (hle hf_in_v)
    · rcases (hann_u ▸ mem_annihilator_span_singleton_iff.mpr ha'b' : b' ∈ ({0, e} : Set R)) with
        hb'0' | hb'e
      · exact hb'0 hb'0'
      · exact hb'0 <| by
          calc b' = f * b' := by dsimp only [b']; rw [← mul_assoc, hf.eq]
            _ = f * e := by rw [hb'e]
            _ = 0 := mul_comm e f ▸ hef_mul
    · rcases (hann_v ▸ hf_in_v : f ∈ ({0, a'} : Set R)) with hf0' | hfa'
      · exact hf0 hf0'
      · have hfa_eq : f = a' := Set.mem_singleton_iff.mp hfa'
        exact hb'0 ((show a' * b' = b' by rw [← hfa_eq]; dsimp only [b']; rw [← mul_assoc, hf.eq]) ▸
          ha'b')
  exact ⟨⟨eProd.trans (eZ2.prodCongr (RingEquiv.refl _))⟩, NoZeroDivisors.to_isDomain _⟩

/-- **Characterization of Non-Local Artinian Rings with Threshold Zero-Divisor Graph**: a
nontrivial non-local commutative Artinian ring `R` has threshold zero-divisor graph if and only if
`R ≃+* ZMod 2 × F` for some field `F`. -/
theorem isThresholdGraph_zeroDivisorGraph_iff_exists_field_of_isArtinianRing {R : Type u}
    [CommRing R] [IsArtinianRing R] [Nontrivial R] (hR : ¬ IsLocalRing R) :
    (zeroDivisorGraph R).IsThresholdGraph ↔
      ∃ (F : Type u) (_ : Field F), Nonempty (R ≃+* ZMod 2 × F) := by
  refine ⟨fun hG ↦ ?_, fun ⟨F, _, ⟨e⟩⟩ ↦
    e.zeroDivisorGraphIso.isThresholdGraph_iff.mpr
      (isThresholdGraph_zeroDivisorGraph_zmod_two_prod_field F)⟩
  obtain ⟨e₀, he₀, he₀0, he₀1⟩ := exists_nontrivial_idempotent_of_not_isLocalRing hR
  let f₀ : R := 1 - e₀
  have hf₀ : IsIdempotentElem f₀ := he₀.one_sub
  have hf₀0 : f₀ ≠ 0 := sub_ne_zero.mpr he₀1.symm
  have hef_add : e₀ + f₀ = 1 := add_sub_cancel e₀ 1
  have hef_mul : e₀ * f₀ = 0 := he₀.mul_one_sub_self
  let x : Ring.nonZeroZeroDivisors R :=
    ⟨e₀, Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨he₀0, f₀, hf₀0, hef_mul⟩⟩
  let y : Ring.nonZeroZeroDivisors R :=
    ⟨f₀, Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨hf₀0, e₀, he₀0, mul_comm e₀ f₀ ▸ hef_mul⟩⟩
  have hnle_xy : ¬ ((Ideal.span ({x.1} : Set R)).annihilator ≤
      (Ideal.span ({y.1} : Set R)).annihilator) := fun hle ↦
    hf₀0 (hf₀.eq ▸ mem_annihilator_span_singleton_iff.mp
      (hle (mem_annihilator_span_singleton_iff.mpr hef_mul)))
  have hnle_yx : ¬ ((Ideal.span ({y.1} : Set R)).annihilator ≤
      (Ideal.span ({x.1} : Set R)).annihilator) := fun hle ↦
    he₀0 (he₀.eq ▸ mem_annihilator_span_singleton_iff.mp
      (hle (mem_annihilator_span_singleton_iff.mpr (mul_comm e₀ f₀ ▸ hef_mul))))
  have hquot_field : ∀ {d g : R}, IsIdempotentElem d → IsIdempotentElem g →
      d ≠ 0 → g ≠ 0 → d + g = 1 → d * g = 0 →
      ((Ideal.span ({g} : Set R)).annihilator : Set R) = {0, d} →
      ∃ (F : Type u) (_ : Field F), Nonempty (R ≃+* ZMod 2 × F) :=
    fun {d g} hd hg hd0 hg0 hdg_add hdg_mul hann_g ↦ by
      obtain ⟨⟨eIso⟩, hDom⟩ := exists_zmod_two_prod_domain_of_idempotent_annihilator hG
        hd hg hd0 hg0 hdg_add hdg_mul hann_g
      have : (Ideal.span ({d} : Set R)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hDom
      have : (Ideal.span ({d} : Set R)).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
      exact ⟨R ⧸ Ideal.span ({d} : Set R), Ideal.Quotient.field _, ⟨eIso⟩⟩
  rcases annihilator_le_total_or_idempotent_pair hG x y with
    (hle | hle) | ⟨_, ⟨_, hann_x⟩ | ⟨_, hann_y⟩⟩
  · exact False.elim (hnle_xy hle)
  · exact False.elim (hnle_yx hle)
  · exact hquot_field hf₀ he₀ hf₀0 he₀0 (add_comm e₀ f₀ ▸ hef_add)
      (mul_comm e₀ f₀ ▸ hef_mul) hann_x
  · exact hquot_field he₀ hf₀ he₀0 hf₀0 hef_add hef_mul hann_y

/-- **Sharp Repaired Characterization of Finite Non-Local Rings with Threshold Zero-Divisor Graph**:
for any finite nontrivial non-local commutative ring `R`, `(SimpleGraph.zeroDivisorGraph R)` is a
threshold graph if and only if `R ≃+* ZMod 2 × F` for some finite field `F`. -/
theorem isThresholdGraph_zeroDivisorGraph_iff_exists_field_prod {R : Type u} [CommRing R]
    [Finite R] [Nontrivial R] (hR : ¬ IsLocalRing R) :
    (zeroDivisorGraph R).IsThresholdGraph ↔
      ∃ (F : Type u) (_ : Field F) (_ : Finite F), Nonempty (R ≃+* ZMod 2 × F) := by
  have : IsArtinianRing R := isArtinian_of_finite
  rw [isThresholdGraph_zeroDivisorGraph_iff_exists_field_of_isArtinianRing hR]
  refine ⟨fun ⟨F, hField, ⟨e⟩⟩ ↦ ?_, fun ⟨F, hField, _, hex⟩ ↦ ⟨F, hField, hex⟩⟩
  have hFinProd : Finite (ZMod 2 × F) := Finite.of_equiv R e.toEquiv
  have hFinF : Finite F :=
    @Finite.of_surjective (ZMod 2 × F) F hFinProd Prod.snd Prod.snd_surjective
  exact ⟨F, hField, hFinF, ⟨e⟩⟩

/-- **Sharp Repaired Cardinality Formulation (`2 ≤ Fintype.card F`)**: a finite nontrivial
non-local commutative ring `R : Type` has threshold zero-divisor graph if and only if
`R ≃+* ZMod 2 × F` for a finite field `F` of cardinality `2 ≤ Fintype.card F`. -/
theorem isThresholdGraph_zeroDivisorGraph_iff_exists_fintype_field_prod {R : Type} [CommRing R]
    [Finite R] [Nontrivial R] (hR : ¬ IsLocalRing R) :
    (zeroDivisorGraph R).IsThresholdGraph ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F),
        2 ≤ Fintype.card F ∧ Nonempty (R ≃+* ZMod 2 × F) := by
  rw [isThresholdGraph_zeroDivisorGraph_iff_exists_field_prod hR]
  refine ⟨fun ⟨F, hField, hFin, hex⟩ ↦ ?_, fun ⟨F, hField, hFintype, _, hex⟩ ↦
    ⟨F, hField, @Fintype.finite F hFintype, hex⟩⟩
  let ft : Fintype F := @Fintype.ofFinite F hFin
  have hcard : 2 ≤ @Fintype.card F ft :=
    @Fintype.one_lt_card F ft (@Field.toNontrivial F hField)
  exact ⟨F, hField, ft, hcard, hex⟩

/-- Joint biconditional characterization of finite nontrivial commutative rings `R` that are both
non-local and have threshold zero-divisor graph: `¬ IsLocalRing R ∧ Γ(R).IsThresholdGraph` holds
if and only if `R ≃+* ZMod 2 × F` for some finite field `F`. -/
theorem not_isLocalRing_and_isThresholdGraph_zeroDivisorGraph_iff {R : Type u} [CommRing R]
    [Finite R] [Nontrivial R] :
    ¬ IsLocalRing R ∧ (zeroDivisorGraph R).IsThresholdGraph ↔
      ∃ (F : Type u) (_ : Field F) (_ : Finite F), Nonempty (R ≃+* ZMod 2 × F) := by
  refine ⟨fun ⟨hR, hG⟩ ↦ (isThresholdGraph_zeroDivisorGraph_iff_exists_field_prod hR).mp hG,
    fun ⟨F, _, _, ⟨e⟩⟩ ↦ ⟨fun hLoc ↦ ?_,
      e.zeroDivisorGraphIso.isThresholdGraph_iff.mpr
        (isThresholdGraph_zeroDivisorGraph_zmod_two_prod_field F)⟩⟩
  have hLocProd : IsLocalRing (ZMod 2 × F) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  exact not_isLocalRing_zmod_two_prod_field F hLocProd

end NonLocalThresholdCharacterization

/-! ### 5. Orthogonal Non-Square-Zero Obstruction in Local Rings and Concrete Witness -/

/-- For any simple graph `G` on vertex type `V`, the maximal ideal of
`Papers.arxiv_2207_11741.localGraphQuotient G` is generated by the indeterminate residue classes
`Set.range (Papers.arxiv_2207_11741.localGraphQuotientVar G)`. -/
theorem maximalIdeal_localGraphQuotient_eq_span_range {V : Type u} (G : SimpleGraph V) :
    IsLocalRing.maximalIdeal (localGraphQuotient G) =
      Ideal.span (Set.range (localGraphQuotientVar G)) := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change localGraphQuotientMk G f ∈ Ideal.span (Set.range (localGraphQuotientVar G))
    have hc0 : f.constantCoeff = 0 := by
      have hx' := (mem_maximalIdeal_localGraphQuotient_iff G).mp hx
      rwa [← localGraphQuotientMk_def, localGraphConstantCoeff_mk] at hx'
    rw [MvPolynomial.as_sum f, map_sum]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [MvPolynomial.constantCoeff_eq] at hc0
      exact (MvPolynomial.mem_support_iff.mp hd) hc0
    obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp hd0
    rw [Finsupp.coe_zero, Pi.zero_apply] at hv
    classical
    let d' : V →₀ ℕ := d - Finsupp.single v 1
    have hdd' : Finsupp.single v 1 + d' = d := by
      ext w
      rcases eq_or_ne w v with rfl | hne
      · simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          hne.symm, ↓reduceIte, zero_add, Nat.sub_zero]
    have hmon : MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.X v * MvPolynomial.monomial d' (f.coeff d) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hdd']
    rw [hmon, map_mul, ← localGraphQuotientVar_def]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)
  · rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal_localGraphQuotient_iff, localGraphConstantCoeff_var]

/-- In any commutative local ring `R`, if `x₁, x₂ : R` satisfy `x₁ * x₂ = 0`, `x₁ ^ 2 ≠ 0`, and
`x₂ ^ 2 ≠ 0`, then `SimpleGraph.zeroDivisorGraph R` is not a threshold graph. -/
theorem not_isThresholdGraph_zeroDivisorGraph_of_mul_eq_zero_of_sq_ne_zero {R : Type u}
    [CommRing R] [IsLocalRing R] {x₁ x₂ : R}
    (h12 : x₁ * x₂ = 0) (h1 : x₁ ^ 2 ≠ 0) (h2 : x₂ ^ 2 ≠ 0) :
    ¬ (zeroDivisorGraph R).IsThresholdGraph := fun hG ↦ by
  have hx₁0 : x₁ ≠ 0 := fun h ↦ h1 (by rw [h, sq, zero_mul])
  have hx₂0 : x₂ ≠ 0 := fun h ↦ h2 (by rw [h, sq, zero_mul])
  let u₁ : Ring.nonZeroZeroDivisors R :=
    ⟨x₁, Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨hx₁0, x₂, hx₂0, h12⟩⟩
  let u₂ : Ring.nonZeroZeroDivisors R :=
    ⟨x₂, Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨hx₂0, x₁, hx₁0, mul_comm x₁ x₂ ▸ h12⟩⟩
  rcases annihilator_le_total_of_isLocalRing hG u₁ u₂ with hle | hle
  · exact h2 (sq x₂ ▸ mem_annihilator_span_singleton_iff.mp
      (hle (mem_annihilator_span_singleton_iff.mpr h12)))
  · exact h1 (sq x₁ ▸ mem_annihilator_span_singleton_iff.mp
      (hle (mem_annihilator_span_singleton_iff.mpr (mul_comm x₁ x₂ ▸ h12))))

/-- Concrete joint non-vacuity witness on the finite nontrivial local ring
`R = Papers.arxiv_2207_11741.localGraphQuotient (SimpleGraph.completeGraph (Fin 2))`: the two
residue variables `x₁, x₂` generate the maximal ideal of `R` and satisfy `x₁ * x₂ = 0`,
`x₁ ^ 2 ≠ 0`, `x₂ ^ 2 ≠ 0`, witnessing that `SimpleGraph.zeroDivisorGraph R` is not a threshold
graph. -/
theorem not_isThresholdGraph_zeroDivisorGraph_localGraphQuotient_completeGraph_two :
    let G := completeGraph (Fin 2)
    let x₁ := localGraphQuotientVar G 0
    let x₂ := localGraphQuotientVar G 1
    IsLocalRing.maximalIdeal (localGraphQuotient G) = Ideal.span {x₁, x₂} ∧
      x₁ * x₂ = 0 ∧ x₁ ^ 2 ≠ 0 ∧ x₂ ^ 2 ≠ 0 ∧
      ¬ (zeroDivisorGraph (localGraphQuotient G)).IsThresholdGraph := by
  let G := completeGraph (Fin 2)
  let x₁ := localGraphQuotientVar G 0; let x₂ := localGraphQuotientVar G 1
  have hrange : Set.range (localGraphQuotientVar G) = {x₁, x₂} := by
    ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
      x₁, x₂, eq_comm]
  have h12 : x₁ * x₂ = 0 :=
    (localGraphQuotientVar_mul_eq_zero_iff G).mpr (by decide : G.Adj 0 1)
  have h1 : x₁ ^ 2 ≠ 0 := localGraphQuotientVar_sq_ne_zero G 0
  have h2 : x₂ ^ 2 ≠ 0 := localGraphQuotientVar_sq_ne_zero G 1
  exact ⟨hrange ▸ maximalIdeal_localGraphQuotient_eq_span_range G, h12, h1, h2,
    not_isThresholdGraph_zeroDivisorGraph_of_mul_eq_zero_of_sq_ne_zero h12 h1 h2⟩

end Papers.arxiv_2207_11741

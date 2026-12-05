module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "One-sorted Program Algebras", arXiv:2205.03311, https://arxiv.org/abs/2205.03311. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03311.DomainAndKAt
public import Papers.arxiv_2205_03311.KATCompleteness

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Section 6: Embedding KAT into One-Sorted Program Algebras

This file formalizes Section 6 (`sec:embedding`, lines 290–395) of Sedlár and Wannenburg,
*One-sorted Program Algebras* (`arXiv:2205.03311`), including:
- the one-sorted language `KAtTerm`, valuations, equational theories of classes of `KAt`s, and the
  translation `tr : KATTerm → KAtTerm` (lines 311–321);
- Property (P4) (`EmbedsKAT`), `KATLike`, `RKATLike`, and the embedding theorems
  (`KATLike.embedsKAT`, `RKATLike.embedsKAT` / `thm:embedding`);
- the expansion theorem `katLike_katClass` (`KAt` is `KAT`-like) and its corollary
  `embedsKAT_katClass`, together with verification of the left-preserver half and refutation of
  the least-left-preserver half of the remark at line 364;
- counterexamples `not_rkatLike_kadClass` and `not_rkatLike_skatClass` showing that under the
  paper's literal definition of relational KAT (`RelKAT`, lines 98–100) and expansion
  (`ExpandsTo`, lines 294–297), neither `KAD` nor `sKAt` is `RKATLike` (lines 382–384), together
  with the sharp repair `FullRKATLike` (full relational KATs) recovering `FullRKATLike.embedsKAT`,
  `fullRKATLike_skatClass`, `fullRKATLike_kadClass`, and Property (P4) (`embedsKAT_skatClass`,
  `embedsKAT_kadClass`);
- non-degenerate joint non-vacuity witnesses on intended-domain carriers.

## Main definitions

- `KAtTerm`, `KAtValuation`, `KAtTerm.eval`, `KAtHolds`, `KAtClassTheory`: one-sorted KAt syntax
  and equational theories.
- `trTest`, `tr`: translation from two-sorted `KAT` terms to one-sorted `KAt` terms.
- `EmbedsKAT`, `KATLike`, `RKATLike`, `FullRKATLike`: embedding and expansion properties.
- `KAtClass`, `SKAtClass`, `KADClass`: classes of `KAt`s, strong `KAt`s, and `KAD`s.
- `katExpansion`: the `KAt` expansion of an arbitrary `KAT` (lines 349–360).

## Main results

- `KATLike.embedsKAT`: every `KAT`-like class of `KAt`s satisfies (P4) (lines 307–343).
- `katLike_katClass`, `embedsKAT_katClass`: `KAt` is `KAT`-like and satisfies (P4) (lines 345–362).
- `katExpansion_left_preserver`, `katExpansion_not_least_left_preserver`: analysis of line 364.
- `RKATLike.embedsKAT`: `thm:embedding` — every `rKAT`-like class satisfies (P4) (lines 375–380).
- `not_rkatLike_kadClass`, `not_rkatLike_skatClass`: refutation of the literal theorem at
  lines 382–384.
- `FullRKATLike.embedsKAT`, `fullRKATLike_skatClass`, `fullRKATLike_kadClass`,
  `embedsKAT_skatClass`, `embedsKAT_kadClass`: sharp repair recovering (P4) for `sKAt` and `KAD`.
-/

public section

namespace Papers.arxiv_2205_03311

open scoped Computability

universe u

/-! ### One-sorted KAt syntax, valuations, and equational theories -/

/-- One-sorted terms in the language of `KAt` (Section 6, `sec:embedding`). -/
inductive KAtTerm : Type
  /-- Variable `x_n`. -/
  | var (n : ℕ)
  /-- Constant `0`. -/
  | zero
  /-- Constant `1`. -/
  | one
  /-- Choice `p + q`. -/
  | add (p q : KAtTerm)
  /-- Sequential composition `p · q`. -/
  | mul (p q : KAtTerm)
  /-- Iteration `p∗`. -/
  | star (p : KAtTerm)
  /-- Test extraction `t(p)`. -/
  | t (p : KAtTerm)
  /-- Test complement `t'(p)`. -/
  | t' (p : KAtTerm)
  deriving DecidableEq, Repr

/-- A valuation of one-sorted `KAt` variables into a Kleene algebra `K`. -/
abbrev KAtValuation (K : Type u) := ℕ → K

/-- Evaluation of a one-sorted `KAtTerm` in a `KAt` under a valuation `v`. -/
def KAtTerm.eval {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K) : KAtTerm → K
  | .var n => v n
  | .zero => 0
  | .one => 1
  | .add p q => p.eval 𝒜 v + q.eval 𝒜 v
  | .mul p q => p.eval 𝒜 v * q.eval 𝒜 v
  | .star p => (p.eval 𝒜 v)∗
  | .t p => 𝒜.t (p.eval 𝒜 v)
  | .t' p => 𝒜.t' (p.eval 𝒜 v)

@[simp] theorem KAtTerm.eval_var {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K)
    (n : ℕ) : (KAtTerm.var n).eval 𝒜 v = v n := by rfl

@[simp] theorem KAtTerm.eval_zero {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K) :
    KAtTerm.zero.eval 𝒜 v = 0 := by rfl

@[simp] theorem KAtTerm.eval_one {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K) :
    KAtTerm.one.eval 𝒜 v = 1 := by rfl

@[simp] theorem KAtTerm.eval_add {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K)
    (p q : KAtTerm) : (p.add q).eval 𝒜 v = p.eval 𝒜 v + q.eval 𝒜 v := by rfl

@[simp] theorem KAtTerm.eval_mul {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K)
    (p q : KAtTerm) : (p.mul q).eval 𝒜 v = p.eval 𝒜 v * q.eval 𝒜 v := by rfl

@[simp] theorem KAtTerm.eval_star {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K)
    (p : KAtTerm) : (p.star).eval 𝒜 v = (p.eval 𝒜 v)∗ := by rfl

@[simp] theorem KAtTerm.eval_t {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K)
    (p : KAtTerm) : (p.t).eval 𝒜 v = 𝒜.t (p.eval 𝒜 v) := by rfl

@[simp] theorem KAtTerm.eval_t' {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (v : KAtValuation K)
    (p : KAtTerm) : (p.t').eval 𝒜 v = 𝒜.t' (p.eval 𝒜 v) := by rfl

/-- Validity of a one-sorted equation `p ≈ q` in a single `KAt` `𝒜`. -/
def KAtHolds {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (p q : KAtTerm) : Prop :=
  ∀ v : KAtValuation K, p.eval 𝒜 v = q.eval 𝒜 v

/-- Characterization of `KAtHolds`. -/
theorem kAtHolds_iff {K : Type u} [KleeneAlgebra K] {𝒜 : KAt K} {p q : KAtTerm} :
    KAtHolds 𝒜 p q ↔ ∀ v : KAtValuation K, p.eval 𝒜 v = q.eval 𝒜 v := by rfl

/-- The equational theory of a class `C` of `KAt`s at universe `u`. -/
def KAtClassTheory (C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop) (p q : KAtTerm) : Prop :=
  ∀ (K : Type u) [KleeneAlgebra K] (𝒜 : KAt K), C K 𝒜 → KAtHolds 𝒜 p q

/-- Characterization of `KAtClassTheory`. -/
theorem kAtClassTheory_iff {C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop} {p q : KAtTerm} :
    KAtClassTheory.{u} C p q ↔
      ∀ (K : Type u) [KleeneAlgebra K] (𝒜 : KAt K), C K 𝒜 → KAtHolds 𝒜 p q := by rfl

/-! ### Translation `Tr` and Property (P4) -/

/-- Translation of two-sorted `KAT` test terms into one-sorted `KAt` terms (Section 6,
lines 313–320). -/
def trTest : TestTerm → KAtTerm
  | .var n => .t (.var (2 * n + 1))
  | .zero => .t .zero
  | .one => .t .one
  | .neg b => .t' (trTest b)
  | .mul b c => .mul (trTest b) (trTest c)
  | .add b c => .add (trTest b) (trTest c)

/-- Translation `Tr` of two-sorted `KAT` program terms into one-sorted `KAt` terms (Section 6,
lines 313–320). -/
def tr : KATTerm → KAtTerm
  | .progVar n => .var (2 * n)
  | .test b => trTest b
  | .add p q => .add (tr p) (tr q)
  | .mul p q => .mul (tr p) (tr q)
  | .star p => .star (tr p)

/-- Property (P4) (Section 3, line 186; Section 6, lines 307–324): the equational theory of `KAT`
embeds into the equational theory of a class `C` of `KAt`s via `tr`. -/
def EmbedsKAT (C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop) : Prop :=
  ∀ p q : KATTerm, KATTheory.{u} p q ↔ KAtClassTheory.{u} C (tr p) (tr q)

/-- Characterization of `EmbedsKAT`. -/
theorem embedsKAT_iff {C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop} :
    EmbedsKAT.{u} C ↔ ∀ p q : KATTerm, KATTheory.{u} p q ↔ KAtClassTheory.{u} C (tr p) (tr q) := by
  rfl

/-! ### Expansion complement uniqueness and valuation translation -/

/-- Note after the definition of expansion (Section 6, line 298): if a `KAT` `ℬ` expands to a
`KAt` `𝒜`, then `ℬ.neg b = 𝒜.t' b` for every test `b ∈ ℬ.tests`. -/
theorem expandsTo_neg_eq_t' {K : Type u} [KleeneAlgebra K] {ℬ : KAT K} {𝒜 : KAt K}
    (hexp : ExpandsTo ℬ 𝒜) {b : K} (hb : b ∈ ℬ.tests) : ℬ.neg b = 𝒜.t' b := by
  rw [expandsTo_iff] at hexp
  have hbr : b ∈ Set.range 𝒜.t := hexp ▸ hb
  rcases hbr with ⟨y, rfl⟩
  have ht'mem : 𝒜.t' (𝒜.t y) ∈ ℬ.tests := by
    rw [hexp]
    exact 𝒜.range_t_closed.2.2.2.2 _ ⟨y, rfl⟩
  have hadd : 𝒜.t' (𝒜.t y) + 𝒜.t y = 1 := by
    have h := 𝒜.toKAT.neg_add (show 𝒜.t y ∈ 𝒜.toKAT.tests by rw [KAt.toKAT_tests]; exact ⟨y, rfl⟩)
    rwa [KAt.toKAT_neg] at h
  have hmul : 𝒜.t' (𝒜.t y) * 𝒜.t y = 0 := by
    have h := 𝒜.toKAT.neg_mul (show 𝒜.t y ∈ 𝒜.toKAT.tests by rw [KAt.toKAT_tests]; exact ⟨y, rfl⟩)
    rwa [KAt.toKAT_neg] at h
  exact (ℬ.neg_eq_of_isCompl hb ht'mem hadd hmul).symm

/-- Encode a two-sorted `KATValuation` into a one-sorted `KAtValuation` by placing program
variables at even indices and test variables at odd indices (Section 6, lines 326–330). -/
def toKAtValuation {K : Type u} [KleeneAlgebra K] {ℬ : KAT K} (v : KATValuation ℬ) :
    KAtValuation K :=
  fun n ↦ if n % 2 = 0 then v.progVal (n / 2) else v.testVal (n / 2)

/-- Equation (13) (`val-equivalence`, Section 6, lines 331–335) for test terms under expansion. -/
theorem eval_test_eq_trTest_of_expandsTo {K : Type u} [KleeneAlgebra K] {ℬ : KAT K} {𝒜 : KAt K}
    (hexp : ExpandsTo ℬ 𝒜) (v : KATValuation ℬ) (b : TestTerm) :
    b.eval ℬ v = (trTest b).eval 𝒜 (toKAtValuation v) := by
  induction b with
  | var n =>
    simp only [TestTerm.eval_var, trTest, KAtTerm.eval_t, KAtTerm.eval_var, toKAtValuation]
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    have hmem : v.testVal n ∈ Set.range 𝒜.t := (expandsTo_iff.1 hexp) ▸ v.testVal_mem n
    exact (𝒜.t_eq_self_of_mem_range hmem).symm
  | zero =>
    simp only [TestTerm.eval_zero, trTest, KAtTerm.eval_t, KAtTerm.eval_zero, 𝒜.t_zero]
  | one =>
    simp only [TestTerm.eval_one, trTest, KAtTerm.eval_t, KAtTerm.eval_one, 𝒜.t_one]
  | neg b ih =>
    simp only [TestTerm.eval_neg, trTest, KAtTerm.eval_t']
    rw [← ih]
    exact expandsTo_neg_eq_t' hexp (b.eval_mem ℬ v)
  | mul b c ihb ihc =>
    simp only [TestTerm.eval_mul, trTest, KAtTerm.eval_mul, ihb, ihc]
  | add b c ihb ihc =>
    simp only [TestTerm.eval_add, trTest, KAtTerm.eval_add, ihb, ihc]

/-- Equation (13) (`val-equivalence`, Section 6, lines 331–335) for all `KAT` terms under
expansion. -/
theorem eval_eq_tr_of_expandsTo {K : Type u} [KleeneAlgebra K] {ℬ : KAT K} {𝒜 : KAt K}
    (hexp : ExpandsTo ℬ 𝒜) (v : KATValuation ℬ) (r : KATTerm) :
    r.eval ℬ v = (tr r).eval 𝒜 (toKAtValuation v) := by
  induction r with
  | progVar n =>
    simp only [KATTerm.eval_progVar, tr, KAtTerm.eval_var, toKAtValuation]
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp only [hmod, ↓reduceIte, hdiv]
  | test b =>
    rw [KATTerm.eval_test, tr]
    exact eval_test_eq_trTest_of_expandsTo hexp v b
  | add p q ihp ihq => simp only [KATTerm.eval_add, tr, KAtTerm.eval_add, ihp, ihq]
  | mul p q ihp ihq => simp only [KATTerm.eval_mul, tr, KAtTerm.eval_mul, ihp, ihq]
  | star p ihp => simp only [KATTerm.eval_star, tr, KAtTerm.eval_star, ihp]

/-- Extract a two-sorted `KATValuation` on `𝒜.toKAT` from a one-sorted `KAtValuation` on `𝒜`
(Section 6, lines 337–341). -/
def ofKAtValuation {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (w : KAtValuation K) :
    KATValuation 𝒜.toKAT where
  progVal n := w (2 * n)
  testVal n := 𝒜.t (w (2 * n + 1))
  testVal_mem n := by rw [KAt.toKAT_tests]; exact ⟨w (2 * n + 1), rfl⟩

/-- Equation (13) (`val-equivalence`, Section 6, lines 342) for test terms in the converse
direction. -/
theorem eval_test_ofKAtValuation {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (w : KAtValuation K)
    (b : TestTerm) :
    b.eval 𝒜.toKAT (ofKAtValuation 𝒜 w) = (trTest b).eval 𝒜 w := by
  induction b with
  | var n =>
    simp only [TestTerm.eval_var, ofKAtValuation, trTest, KAtTerm.eval_t, KAtTerm.eval_var]
  | zero => simp only [TestTerm.eval_zero, trTest, KAtTerm.eval_t, KAtTerm.eval_zero, 𝒜.t_zero]
  | one => simp only [TestTerm.eval_one, trTest, KAtTerm.eval_t, KAtTerm.eval_one, 𝒜.t_one]
  | neg b ih =>
    simp only [TestTerm.eval_neg, trTest, KAtTerm.eval_t', KAt.toKAT_neg, ih]
  | mul b c ihb ihc => simp only [TestTerm.eval_mul, trTest, KAtTerm.eval_mul, ihb, ihc]
  | add b c ihb ihc => simp only [TestTerm.eval_add, trTest, KAtTerm.eval_add, ihb, ihc]

/-- Equation (13) (`val-equivalence`, Section 6, line 342) for all `KAT` terms in the converse
direction. -/
theorem eval_ofKAtValuation {K : Type u} [KleeneAlgebra K] (𝒜 : KAt K) (w : KAtValuation K)
    (r : KATTerm) :
    r.eval 𝒜.toKAT (ofKAtValuation 𝒜 w) = (tr r).eval 𝒜 w := by
  induction r with
  | progVar n =>
    simp only [KATTerm.eval_progVar, ofKAtValuation, tr, KAtTerm.eval_var]
  | test b =>
    rw [KATTerm.eval_test, tr]
    exact eval_test_ofKAtValuation 𝒜 w b
  | add p q ihp ihq => simp only [KATTerm.eval_add, tr, KAtTerm.eval_add, ihp, ihq]
  | mul p q ihp ihq => simp only [KATTerm.eval_mul, tr, KAtTerm.eval_mul, ihp, ihq]
  | star p ihp => simp only [KATTerm.eval_star, tr, KAtTerm.eval_star, ihp]

/-- Forward direction of (P4) (Section 6, lines 337–342): every valid `KAT` equation translates
to a valid equation in every class `C` of `KAt`s. -/
theorem katTheory_imp_kAtClassTheory {C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop}
    {p q : KATTerm} (h : KATTheory.{u} p q) : KAtClassTheory.{u} C (tr p) (tr q) := by
  intro K _ 𝒜 _ w
  rw [← eval_ofKAtValuation 𝒜 w p, ← eval_ofKAtValuation 𝒜 w q]
  exact katHolds_iff.1 (katTheory_iff.1 h K 𝒜.toKAT) (ofKAtValuation 𝒜 w)

/-! ### Classes of KAt, KAT-like classes, and Theorem (lines 300–365) -/

/-- The class `KAt` of all one-sorted Kleene algebras with tests. -/
def KAtClass (K : Type u) [KleeneAlgebra K] (𝒜 : KAt K) : Prop :=
  ∃ ℬ : KAt K, ℬ = 𝒜

/-- The class `sKAt` of strong one-sorted Kleene algebras with tests (viewed inside `KAt`). -/
def SKAtClass (K : Type u) [KleeneAlgebra K] (𝒜 : KAt K) : Prop :=
  ∃ 𝒮 : SKAt K, 𝒮.toKAt = 𝒜

/-- The class `KAD` of Kleene algebras with domain (viewed inside `KAt` via `KAD.toKAt`). -/
def KADClass (K : Type u) [KleeneAlgebra K] (𝒜 : KAt K) : Prop :=
  ∃ D : KAD K, D.toKAt = 𝒜

/-- Definition (Section 6, lines 300–305): a class `C` of `KAt`s is *KAT-like* iff every `KAT`
expands to some algebra in `C` (Property P2a; P0 and P1 hold automatically for `KAt`). -/
def KATLike (C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop) : Prop :=
  ∀ (K : Type u) [KleeneAlgebra K] (ℬ : KAT K), ∃ 𝒜 : KAt K, C K 𝒜 ∧ ExpandsTo ℬ 𝒜

/-- Theorem (Section 6, lines 307–343): every `KAT`-like class of `KAt`s satisfies (P4). -/
theorem KATLike.embedsKAT {C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop}
    (hC : KATLike.{u} C) : EmbedsKAT.{u} C := by
  intro p q
  constructor
  · exact katTheory_imp_kAtClassTheory
  · intro htr
    rw [katTheory_iff]
    intro K _ ℬ
    rw [katHolds_iff]
    intro v
    rcases hC K ℬ with ⟨𝒜, h𝒜C, hexp⟩
    rw [eval_eq_tr_of_expandsTo hexp v p, eval_eq_tr_of_expandsTo hexp v q]
    exact htr K 𝒜 h𝒜C (toKAtValuation v)

/-- The canonical `KAt` expansion of an arbitrary `KAT` `ℬ` (Section 6, lines 349–360):
`t(x) = x` if `x ∈ B` else `1`, and `t'(x) = neg(x)` if `x ∈ B` else `x`. -/
noncomputable def katExpansion {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) : KAt K := by
  classical
  exact
    { t := fun x ↦ if x ∈ ℬ.tests then x else 1
      t' := fun x ↦ if x ∈ ℬ.tests then ℬ.neg x else x
      t_zero := by simp [ℬ.zero_mem]
      t_one := by simp [ℬ.one_mem]
      t_add_t := fun x y ↦ by
        by_cases hx : x ∈ ℬ.tests <;> by_cases hy : y ∈ ℬ.tests
        · simp only [hx, hy, ↓reduceIte, ℬ.add_mem hx hy]
        · simp only [hx, hy, ↓reduceIte, ℬ.add_mem hx ℬ.one_mem]
        · simp only [hx, hy, ↓reduceIte, ℬ.add_mem ℬ.one_mem hy]
        · simp only [hx, hy, ↓reduceIte, add_idem, ℬ.one_mem]
      t_mul_t := fun x y ↦ by
        by_cases hx : x ∈ ℬ.tests <;> by_cases hy : y ∈ ℬ.tests
        · simp only [hx, hy, ↓reduceIte, ℬ.mul_mem hx hy]
        · simp only [hy, ↓reduceIte, mul_one, hx]
        · simp only [hx, ↓reduceIte, one_mul, hy]
        · simp only [hx, hy, ↓reduceIte, mul_one, ℬ.one_mem]
      t_mul_self := fun x ↦ by
        by_cases hx : x ∈ ℬ.tests
        · simp [hx, ℬ.mul_self hx]
        · simp [hx]
      t_le_one := fun x ↦ by
        by_cases hx : x ∈ ℬ.tests
        · simp [hx, ℬ.le_one hx]
        · simp [hx]
      one_le_t'_add_t := fun x ↦ by
        by_cases hx : x ∈ ℬ.tests
        · simp only [hx, ↓reduceIte, ℬ.neg_add hx, le_rfl]
        · simp only [hx, ℬ.one_mem, ↓reduceIte, ℬ.neg_add ℬ.one_mem, le_rfl]
      t'_mul_t_le_zero := fun x ↦ by
        by_cases hx : x ∈ ℬ.tests
        · simp [hx, ℬ.neg_mul hx]
        · simp [hx, ℬ.one_mem, ℬ.neg_mul ℬ.one_mem]
      t'_eq_t_t' := fun x ↦ by
        by_cases hx : x ∈ ℬ.tests
        · simp [hx, ℬ.neg_mem hx]
        · simp [hx, ℬ.one_mem, ℬ.neg_mem ℬ.one_mem] }

/-- Characterization of `(katExpansion ℬ).t`. -/
theorem katExpansion_t {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (x : K) :
    (katExpansion ℬ).t x = @ite K (x ∈ ℬ.tests) (Classical.propDecidable _) x 1 := by
  rfl

/-- `ℬ` expands to `katExpansion ℬ`. -/
theorem katExpansion_expandsTo {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) :
    ExpandsTo ℬ (katExpansion ℬ) := by
  rw [expandsTo_iff]
  ext x
  simp only [Set.mem_range, katExpansion_t]
  constructor
  · intro hx
    exact ⟨x, by simp [hx]⟩
  · rintro ⟨y, rfl⟩
    by_cases hy : y ∈ ℬ.tests
    · simp [hy]
    · simpa [hy] using ℬ.one_mem

/-- Theorem (Section 6, lines 345–362): `KAt` is `KAT`-like. -/
theorem katLike_katClass : KATLike.{u} KAtClass :=
  fun _ _ ℬ ↦ ⟨katExpansion ℬ, ⟨_, rfl⟩, katExpansion_expandsTo ℬ⟩

/-- Corollary (Section 6): `KAt` satisfies Property (P4). -/
theorem embedsKAT_katClass : EmbedsKAT.{u} KAtClass :=
  katLike_katClass.embedsKAT

/-- First half of the remark at Section 6, line 364: `katExpansion ℬ` satisfies the left-preserver
law `x ≤ t(x) * x` (`t:left_preserver`). -/
theorem katExpansion_left_preserver {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (x : K) :
    x ≤ (katExpansion ℬ).t x * x := by
  rw [katExpansion_t]
  by_cases hx : x ∈ ℬ.tests
  · simp only [hx, ↓reduceIte, ℬ.mul_self hx, le_rfl]
  · simp only [hx, ↓reduceIte, one_mul, le_rfl]

/-- Refutation of the second half of the remark at Section 6, line 364: `katExpansion ℬ` does NOT
in general satisfy the least-left-preserver axiom `t(t(x) * y) ≤ t(x)` (`t:least_left_preserver`).
Concretely, on `RelKA.fullKAT Bool`, taking `x = {(false, false)} ∈ B` and
`y = {(false, true)} ∉ B` yields `t(x) * y = y ∉ B`, hence `t(t(x) * y) = 1 ≰ x = t(x)`. -/
theorem katExpansion_not_least_left_preserver :
    ∃ (ℬ : KAT (RelKA Bool)) (x y : RelKA Bool),
      ¬ (katExpansion ℬ).t ((katExpansion ℬ).t x * y) ≤ (katExpansion ℬ).t x := by
  let ℬ := RelKA.fullKAT Bool
  let x : RelKA Bool := ⟨{(false, false)}⟩
  let y : RelKA Bool := ⟨{(false, true)}⟩
  have hx : x ∈ ℬ.tests := by
    rw [RelKA.mem_fullKAT_tests]
    rintro ⟨a, b⟩ h
    rw [Set.mem_singleton_iff] at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl
  have htx : (katExpansion ℬ).t x = x := by
    rw [katExpansion_t]; simp [hx]
  have hxy : x * y = y := by
    ext ⟨a, b⟩
    simp only [RelKA.mul_rel, SetRel.mem_comp, Set.mem_singleton_iff, x, y]
    constructor
    · rintro ⟨c, h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact h2
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨false, rfl, rfl⟩
  have hynot : y ∉ ℬ.tests := by
    rw [RelKA.mem_fullKAT_tests]
    intro hy1
    have hmem : (false, true) ∈ (1 : RelKA Bool).rel := hy1 rfl
    exact Bool.false_ne_true hmem
  have htxy : (katExpansion ℬ).t ((katExpansion ℬ).t x * y) = 1 := by
    rw [htx, hxy, katExpansion_t]; simp [hynot]
  refine ⟨ℬ, x, y, ?_⟩
  rw [htxy, htx]
  intro hle
  have hmem : (true, true) ∈ x.rel := hle rfl
  exact Bool.noConfusion (Prod.mk.inj hmem).1

/-! ### rKAT-like classes, `thm:embedding`, disproofs, and sharp `FullRKATLike` repair -/

/-- Definition (Section 6, lines 368–373): a class `C` of `KAt`s is *rKAT-like* iff every
relational KAT (`RelKAT S`, lines 98–100) expands to some algebra in `C` (Property P2b). -/
def RKATLike (C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop) : Prop :=
  ∀ (S : Type u) (R : RelKAT S), ∃ 𝒜 : KAt R.ka.Elem, C R.ka.Elem 𝒜 ∧ ExpandsTo R.kat 𝒜

/-- Theorem (`thm:embedding`, Section 6, lines 375–380): every `rKAT`-like class of `KAt`s
satisfies Property (P4). -/
theorem RKATLike.embedsKAT {C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop}
    (hC : RKATLike.{u} C) : EmbedsKAT.{u} C := by
  intro p q
  constructor
  · exact katTheory_imp_kAtClassTheory
  · intro htr
    rw [kat_eq_iff_rkat_eq, rkatTheory_iff]
    intro S R
    rw [katHolds_iff]
    intro v
    rcases hC S R with ⟨𝒜, h𝒜C, hexp⟩
    rw [eval_eq_tr_of_expandsTo hexp v p, eval_eq_tr_of_expandsTo hexp v q]
    exact htr R.ka.Elem 𝒜 h𝒜C (toKAtValuation v)

/-- Every `KAT`-like class is `rKAT`-like; in particular, `KAtClass` is `rKAT`-like. -/
theorem rkatLike_katClass : RKATLike.{u} KAtClass :=
  fun _ R ↦ ⟨katExpansion R.kat, ⟨_, rfl⟩, katExpansion_expandsTo R.kat⟩

/-- Disproof of the literal statement for `KAD` in Section 6, lines 382–384 ("`sKAt` and `KAD` are
rKAT-like"): taking the full relational KA on `ULift Bool` with the two-element test algebra
`B = {0, 1}` gives a relational KAT that cannot expand to any `KAD`, since by Desharnais–Struth
Theorem 8.5 (`KAD.mem_range_d_of_isCompl_negCone`) every `KAD` must include every complemented
element of the negative cone in `d(K)`. -/
theorem not_rkatLike_kadClass : ¬ RKATLike.{u} KADClass := by
  classical
  intro hrkat
  let S := ULift.{u} Bool
  let K := (SubRelKA.top S).Elem
  let R : RelKAT S :=
    { ka := SubRelKA.top S
      kat :=
        { tests := ({0, 1} : Set K)
          neg := fun x ↦ if x = 0 then 1 else if x = 1 then 0 else x
          zero_mem := Or.inl rfl
          one_mem := Or.inr rfl
          add_mem := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp
          mul_mem := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp
          neg_mem := by
            rintro x (rfl | rfl)
            · simp
            · by_cases h : (1 : K) = 0 <;> simp [h]
          le_one := by
            rintro x (rfl | rfl)
            · exact zero_le_idem 1
            · exact le_rfl
          mul_self := by rintro x (rfl | rfl) <;> simp
          neg_add := by
            rintro x (rfl | rfl)
            · simp
            · by_cases h : (1 : K) = 0 <;> simp [h]
          neg_mul := by
            rintro x (rfl | rfl)
            · simp
            · by_cases h : (1 : K) = 0 <;> simp [h] } }
  rcases hrkat S R with ⟨𝒜, ⟨D, rfl⟩, hexp⟩
  let b : (SubRelKA.top S).Elem := ⟨⟨{(ULift.up false, ULift.up false)}⟩, SubRelKA.mem_top S _⟩
  let c : (SubRelKA.top S).Elem := ⟨⟨{(ULift.up true, ULift.up true)}⟩, SubRelKA.mem_top S _⟩
  have hb1 : b ≤ 1 := by
    rintro ⟨x, y⟩ h
    rw [Set.mem_singleton_iff] at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl
  have hbc_add : b + c = 1 := by
    apply SubRelKA.Elem.ext
    ext ⟨⟨x⟩, ⟨y⟩⟩
    rw [SubRelKA.val_add, RelKA.add_rel, SubRelKA.val_one, RelKA.one_rel]
    simp only [Set.mem_union, Set.mem_singleton_iff, SetRel.mem_id, b, c]
    cases x <;> cases y <;> simp only [Prod.mk.injEq] <;> decide
  have hcb_mul : c * b = 0 := by
    apply SubRelKA.Elem.ext
    ext ⟨x, y⟩
    rw [SubRelKA.val_mul, RelKA.mul_rel, SubRelKA.val_zero, RelKA.zero_rel]
    simp only [SetRel.mem_comp, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, b, c]
    rintro ⟨z, h1, h2⟩
    have hz1 := (Prod.mk.inj h1).2
    have hz2 := (Prod.mk.inj h2).1
    exact Bool.noConfusion (congrArg ULift.down (hz1.symm.trans hz2))
  have hb_mem : b ∈ Set.range D.d := D.mem_range_d_of_isCompl_negCone hb1 hbc_add hcb_mul
  have hb_in_B : b ∈ R.kat.tests := by
    rw [expandsTo_iff.1 hexp]
    rcases hb_mem with ⟨x, hx⟩
    exact ⟨x, by rw [KAD.toKAt_t]; exact hx⟩
  rcases hb_in_B with hb0 | hb1eq
  · have hmem : (ULift.up false, ULift.up false) ∈ (0 : K).val.rel := by
      rw [← hb0]; exact rfl
    exact hmem
  · have hmem : (ULift.up true, ULift.up true) ∈ b.val.rel := by
      rw [hb1eq]; exact rfl
    exact Bool.noConfusion (congrArg ULift.down (Prod.mk.inj hmem).1)

/-- Disproof of the literal statement for `sKAt` in Section 6, lines 382–384 ("`sKAt` and `KAD` are
rKAT-like"): taking the full relational KA on `ULift ℕ` with the Boolean subalgebra `B` of
finite-or-cofinite subsets of `1` gives a relational KAT that cannot expand to any `SKAt`. Indeed,
for the even diagonal relation `e = {(2n, 2n) | n ∈ ℕ}`, any `SKAt` expansion forces `e ≤ t(e)`
(by `le_t_mul`) and `t(e) ≤ 1 \ {(k, k)}` for every odd `k` (by `t_le_of_le_t_mul`), hence
`t(e) = e ∉ B`. -/
theorem not_rkatLike_skatClass : ¬ RKATLike.{u} SKAtClass := by
  intro hrkat
  let S := ULift.{u} ℕ
  let isFinOrCofin (R : RelKA S) : Prop :=
    {n : ℕ | (ULift.up n, ULift.up n) ∈ R.rel}.Finite ∨
      {n : ℕ | (ULift.up n, ULift.up n) ∉ R.rel}.Finite
  let B : Set (SubRelKA.top S).Elem := {x | x.val ≤ 1 ∧ isFinOrCofin x.val}
  have hB_zero : (0 : (SubRelKA.top S).Elem) ∈ B := by
    refine ⟨zero_le_idem (1 : RelKA S), Or.inl ?_⟩
    exact Set.finite_empty
  have hB_one : (1 : (SubRelKA.top S).Elem) ∈ B := by
    refine ⟨le_rfl, Or.inr ?_⟩
    have hempty : {n : ℕ | (ULift.up n, ULift.up n) ∉ (1 : RelKA S).rel} = ∅ := by
      ext n; simp [RelKA.one_rel]
    rw [SubRelKA.val_one, hempty]
    exact Set.finite_empty
  have hB_add : ∀ {x y : (SubRelKA.top S).Elem}, x ∈ B → y ∈ B → x + y ∈ B := by
    rintro x y ⟨hx1, hxfin⟩ ⟨hy1, hyfin⟩
    refine ⟨add_le (α := RelKA S) hx1 hy1, ?_⟩
    rcases hxfin with hxf | hxc
    · rcases hyfin with hyf | hyc
      · left
        have heq : {n : ℕ | (ULift.up n, ULift.up n) ∈ (x + y).val.rel} =
            {n : ℕ | (ULift.up n, ULift.up n) ∈ x.val.rel} ∪
            {n : ℕ | (ULift.up n, ULift.up n) ∈ y.val.rel} := by
          ext n
          simp only [Set.mem_ofPred_eq, SubRelKA.val_add, RelKA.add_rel, Set.mem_union]
        rw [heq]; exact hxf.union hyf
      · right
        refine hyc.subset fun n hn ↦ ?_
        simp only [Set.mem_ofPred_eq, SubRelKA.val_add, RelKA.add_rel, Set.mem_union, not_or] at hn
        exact hn.2
    · right
      refine hxc.subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, SubRelKA.val_add, RelKA.add_rel, Set.mem_union, not_or] at hn
      exact hn.1
  have hB_mul : ∀ {x y : (SubRelKA.top S).Elem}, x ∈ B → y ∈ B → x * y ∈ B := by
    rintro x y ⟨hx1, hxfin⟩ ⟨hy1, hyfin⟩
    have hdiag : ∀ n : ℕ,
        (ULift.up n, ULift.up n) ∈ (x * y).val.rel ↔
          (ULift.up n, ULift.up n) ∈ x.val.rel ∧ (ULift.up n, ULift.up n) ∈ y.val.rel := by
      intro n
      simp only [SubRelKA.val_mul, RelKA.mul_rel, SetRel.mem_comp]
      constructor
      · rintro ⟨z, hxz, hzy⟩
        have hEq : ULift.up n = z := hx1 hxz
        subst hEq
        exact ⟨hxz, hzy⟩
      · rintro ⟨hx, hy⟩
        exact ⟨ULift.up n, hx, hy⟩
    refine ⟨(mul_le_mul' (α := RelKA S) hx1 hy1).trans (by rw [mul_one]), ?_⟩
    rcases hxfin with hxf | hxc
    · left
      refine hxf.subset fun n hn ↦ ((hdiag n).1 hn).1
    · rcases hyfin with hyf | hyc
      · left
        refine hyf.subset fun n hn ↦ ((hdiag n).1 hn).2
      · right
        have hsub : {n : ℕ | (ULift.up n, ULift.up n) ∉ (x * y).val.rel} ⊆
            {n : ℕ | (ULift.up n, ULift.up n) ∉ x.val.rel} ∪
            {n : ℕ | (ULift.up n, ULift.up n) ∉ y.val.rel} := by
          intro n hn
          simp only [Set.mem_ofPred_eq, hdiag n, not_and_or] at hn
          exact hn
        exact (hxc.union hyc).subset hsub
  have hB_neg : ∀ {x : (SubRelKA.top S).Elem}, x ∈ B →
      (⟨RelKA.negRel x.val, SubRelKA.mem_top S _⟩ : (SubRelKA.top S).Elem) ∈ B := by
    rintro x ⟨hx1, hxfin⟩
    refine ⟨?_, ?_⟩
    · change RelKA.negRel x.val ≤ 1
      rw [← RelKA.fullKAT_neg S x.val]
      exact RelKA.mem_fullKAT_tests.1 ((RelKA.fullKAT S).neg_mem (RelKA.mem_fullKAT_tests.2 hx1))
    · have hpos : {n : ℕ | (ULift.up n, ULift.up n) ∈ (RelKA.negRel x.val).rel} =
          {n : ℕ | (ULift.up n, ULift.up n) ∉ x.val.rel} := by
        ext n; simp [RelKA.mem_negRel]
      have hneg : {n : ℕ | (ULift.up n, ULift.up n) ∉ (RelKA.negRel x.val).rel} =
          {n : ℕ | (ULift.up n, ULift.up n) ∈ x.val.rel} := by
        ext n; simp [RelKA.mem_negRel]
      change {n : ℕ | (ULift.up n, ULift.up n) ∈ (RelKA.negRel x.val).rel}.Finite ∨
        {n : ℕ | (ULift.up n, ULift.up n) ∉ (RelKA.negRel x.val).rel}.Finite
      rw [hpos, hneg]
      exact hxfin.symm
  let R : RelKAT S :=
    { ka := SubRelKA.top S
      kat :=
        { tests := B
          neg := fun x ↦ ⟨RelKA.negRel x.val, SubRelKA.mem_top S _⟩
          zero_mem := hB_zero
          one_mem := hB_one
          add_mem := hB_add
          mul_mem := hB_mul
          neg_mem := hB_neg
          le_one := fun hx ↦ hx.1
          mul_self := fun hx ↦ SubRelKA.Elem.ext
            ((RelKA.fullKAT S).mul_self (RelKA.mem_fullKAT_tests.2 hx.1))
          neg_add := fun {x} hx ↦ SubRelKA.Elem.ext <| by
            change RelKA.negRel x.val + x.val = 1
            rw [← RelKA.fullKAT_neg S x.val]
            exact (RelKA.fullKAT S).neg_add (RelKA.mem_fullKAT_tests.2 hx.1)
          neg_mul := fun {x} hx ↦ SubRelKA.Elem.ext <| by
            change RelKA.negRel x.val * x.val = 0
            rw [← RelKA.fullKAT_neg S x.val]
            exact (RelKA.fullKAT S).neg_mul (RelKA.mem_fullKAT_tests.2 hx.1) } }
  rcases hrkat S R with ⟨𝒜, ⟨𝒮, rfl⟩, hexp⟩
  let e : (SubRelKA.top S).Elem :=
    ⟨⟨{(a, b) | a = b ∧ a.down % 2 = 0}⟩, SubRelKA.mem_top S _⟩
  have he_le_one : e ≤ 1 := by
    rintro ⟨a, b⟩ ⟨hab, _⟩
    exact hab
  have he_le_te : e ≤ 𝒮.t e :=
    (𝒮.le_t_mul e).trans ((mul_right_mono (a := 𝒮.t e) he_le_one).trans (mul_one (𝒮.t e)).le)
  have hodd_not_mem : ∀ k : ℕ, k % 2 = 1 → (ULift.up k, ULift.up k) ∉ (𝒮.t e).val.rel := by
    intro k hk
    let bk : (SubRelKA.top S).Elem :=
      ⟨⟨{(a, b) | a = b ∧ a.down ≠ k}⟩, SubRelKA.mem_top S _⟩
    have hbk_mem : bk ∈ B := by
      refine ⟨fun ⟨_, _⟩ h ↦ h.1, Or.inr ?_⟩
      have hsub : {n : ℕ | (ULift.up n, ULift.up n) ∉ bk.val.rel} ⊆ {k} := by
        intro n hn
        change n = k
        by_contra hne
        exact hn ⟨rfl, hne⟩
      exact (Set.finite_singleton k).subset hsub
    have hbk_range : bk ∈ Set.range 𝒮.t := (expandsTo_iff.1 hexp) ▸ hbk_mem
    have htbk : 𝒮.t bk = bk := 𝒮.toKAt.t_eq_self_of_mem_range hbk_range
    have he_le_bke : e ≤ 𝒮.t bk * e := by
      rw [htbk]
      rintro ⟨a, b⟩ ⟨rfl, ha⟩
      refine ⟨a, ⟨rfl, ?_⟩, ⟨rfl, ha⟩⟩
      omega
    have hte_le_bk : 𝒮.t e ≤ bk := by
      have h := 𝒮.t_le_of_le_t_mul he_le_bke
      rwa [htbk] at h
    intro hmem
    exact (hte_le_bk hmem).2 rfl
  have hte_mem : 𝒮.t e ∈ B := by
    change 𝒮.t e ∈ R.kat.tests
    rw [expandsTo_iff.1 hexp]
    exact ⟨e, rfl⟩
  have hdiag_eq : {n : ℕ | (ULift.up n, ULift.up n) ∈ (𝒮.t e).val.rel} = {n : ℕ | n % 2 = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hmem
      by_contra hne
      have hodd : n % 2 = 1 := by omega
      exact hodd_not_mem n hodd hmem
    · intro heven
      exact he_le_te ⟨rfl, heven⟩
  have hcomp_eq : {n : ℕ | (ULift.up n, ULift.up n) ∉ (𝒮.t e).val.rel} = {n : ℕ | n % 2 = 1} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hnot
      by_contra hne
      have heven : n % 2 = 0 := by omega
      exact hnot (he_le_te ⟨rfl, heven⟩)
    · exact hodd_not_mem n
  rcases hte_mem.2 with hfin | hcofin
  · rw [hdiag_eq] at hfin
    have hinf : Set.Infinite {n : ℕ | n % 2 = 0} :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n)
        (fun a b h ↦ by dsimp only at h; omega) (fun n ↦ by simp)
    exact hinf hfin
  · rw [hcomp_eq] at hcofin
    have hinf : Set.Infinite {n : ℕ | n % 2 = 1} :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
        (fun a b h ↦ by dsimp only at h; omega) (fun n ↦ by simp)
    exact hinf hcofin

/-- Sharp repair of `RKATLike` for Section 6, lines 368–392: a class `C` of `KAt`s is
*full-rKAT-like* iff every full relational KAT `RelKA.fullKAT S` expands to some algebra in `C`. -/
def FullRKATLike (C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop) : Prop :=
  ∀ S : Type u, ∃ 𝒜 : KAt (RelKA S), C (RelKA S) 𝒜 ∧ ExpandsTo (RelKA.fullKAT S) 𝒜

/-- Sharpened `thm:embedding` (Section 6, lines 375–380): every full-rKAT-like class of `KAt`s
satisfies Property (P4), via Kozen–Smith completeness for full relational KATs
(`kat_eq_iff_fullRelKAT_eq`). -/
theorem FullRKATLike.embedsKAT {C : ∀ (K : Type u) [KleeneAlgebra K], KAt K → Prop}
    (hC : FullRKATLike.{u} C) : EmbedsKAT.{u} C := by
  intro p q
  constructor
  · exact katTheory_imp_kAtClassTheory
  · intro htr
    rw [kat_eq_iff_fullRelKAT_eq, fullRKATTheory_iff]
    intro S
    rw [katHolds_iff]
    intro v
    rcases hC S with ⟨𝒜, h𝒜C, hexp⟩
    rw [eval_eq_tr_of_expandsTo hexp v p, eval_eq_tr_of_expandsTo hexp v q]
    exact htr (RelKA S) 𝒜 h𝒜C (toKAtValuation v)

/-- Repaired Theorem (Section 6, lines 382–392): `sKAt` is full-rKAT-like, via relational domain
and antidomain (`RelKA.toSKAt`). -/
theorem fullRKATLike_skatClass : FullRKATLike.{u} SKAtClass :=
  fun S ↦ ⟨RelKA.toKAt S, ⟨RelKA.toSKAt S, RelKA.toSKAt_toKAt_eq S⟩,
    RelKA.fullKAT_expandsTo_toKAt S⟩

/-- Repaired Theorem (Section 6, lines 382–392): `KAD` is full-rKAT-like, via relational
antidomain (`RelKA.toKAD`). -/
theorem fullRKATLike_kadClass : FullRKATLike.{u} KADClass :=
  fun S ↦ ⟨RelKA.toKAt S, ⟨RelKA.toKAD S, RelKA.toKAD_toKAt_eq S⟩,
    RelKA.fullKAT_expandsTo_toKAt S⟩

/-- Property (P4) for `sKAt` (Section 6): the equational theory of `KAT` embeds into `sKAt`. -/
theorem embedsKAT_skatClass : EmbedsKAT.{u} SKAtClass :=
  fullRKATLike_skatClass.embedsKAT

/-- Property (P4) for `KAD` (Section 6): the equational theory of `KAT` embeds into `KAD`. -/
theorem embedsKAT_kadClass : EmbedsKAT.{u} KADClass :=
  fullRKATLike_kadClass.embedsKAT

/-! ### Joint non-vacuity witnesses on intended-domain carriers -/

/-- Joint non-vacuity witness confirming that all main algebraic structures and embedding
predicates (`KAT`, `RelKAT`, `KAD`, `KAt`, `SKAt`, `ResKAt`, `JoinCompleteKA`, `KATLike`,
`RKATLike`, `FullRKATLike`, `EmbedsKAT`) are simultaneously inhabited by non-degenerate (`0 ≠ 1`)
intended-domain models (`RelKA Bool` and the classes `KAtClass`, `SKAtClass`, `KADClass`). -/
theorem nonvacuity_witnesses :
    (0 : RelKA Bool) ≠ 1 ∧
      Nonempty (KAT (RelKA Bool)) ∧
      Nonempty (RelKAT Bool) ∧
      Nonempty (KAD (RelKA Bool)) ∧
      Nonempty (KAt (RelKA Bool)) ∧
      Nonempty (SKAt (RelKA Bool)) ∧
      Nonempty (ResKAt (RelKA Bool)) ∧
      KATLike.{0} KAtClass ∧
      RKATLike.{0} KAtClass ∧
      FullRKATLike.{0} SKAtClass ∧
      FullRKATLike.{0} KADClass ∧
      EmbedsKAT.{0} KAtClass ∧
      EmbedsKAT.{0} SKAtClass ∧
      EmbedsKAT.{0} KADClass := by
  refine ⟨?_, ⟨RelKA.fullKAT Bool⟩, ⟨RelKAT.ofFull Bool⟩, ⟨RelKA.toKAD Bool⟩,
    ⟨RelKA.toKAt Bool⟩, ⟨RelKA.toSKAt Bool⟩, ⟨JoinCompleteKA.toResKAt (RelKA Bool)⟩,
    katLike_katClass, rkatLike_katClass, fullRKATLike_skatClass, fullRKATLike_kadClass,
    embedsKAT_katClass, embedsKAT_skatClass, embedsKAT_kadClass⟩
  intro h01
  have hmem : (false, false) ∈ (0 : RelKA Bool).rel := by rw [h01]; exact rfl
  exact hmem

end Papers.arxiv_2205_03311

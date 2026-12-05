module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Krasner (m,n)-hyperring of
   fractions", arXiv:2205.15070, https://arxiv.org/abs/2205.15070. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import PaperLib.Algebra.Hyperstructure.NAry.FromBinary
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2205_15070.Hyperideals
public import Papers.arxiv_2205_15070.UniversalProperty

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Examples, Errata Counterexamples, and Intended-Domain Non-Vacuity

This module formalizes the concrete example, errata counterexamples, and genuine multivalued
intended-domain witnesses for M. Anbarloei, *"Krasner $(m,n)$-hyperring of fractions"*
(`arXiv:2205.15070`, dated 2022-05-30 in `SOURCE_LICENSE.txt`), under standard Lean axioms:

1. **Erratum 1 (printed table of the $3$-element example)**: `printedHyperF` and `printedOpG`
   encode the printed tables verbatim (with `g(1, 2, 2) = 2`), and
   `example_printed_table_not_distributive` proves that `printedOpG` fails distributivity over
   `printedHyperF`.
2. **Repaired $3$-element example (ternary sign hyperfield `TernarySign`)**: correcting
   `g(1, 2, 2) = 1` yields a genuinely multivalued commutative Krasner `(3, 3)`-hyperring
   structure on `TernarySign` (`{0, 1, -1}`) matching the printed `f` table and repaired `g`
   table, with `S = {pos, neg}`, `P = {0}` prime and disjoint from `S`, and `S⁻¹P = {0 / 1}`
   prime in `S⁻¹R`.
3. **Erratum 2 (omitted properness hypothesis `M ≠ ⊤`)**: `erratum_lemma_823_counterexample`
   exhibits `M = ⊤` in `TernarySign` satisfying the complement-invertibility condition vacuously
   while failing maximality.
4. **Erratum 3 (omitted minus sign in the Section 3 relation)**: `printedFracRelWithoutNeg`
   formalizes the printed relation without the negation sign, and
   `erratum_fracRel_without_neg_not_refl` disproves reflexivity (and hence equivalence) on
   `DiscreteHyper ℤ`.
5. **Intended-domain non-vacuity**: `ternarySign_isHyperIntegralDomain`, `ternarySign_nontrivial`,
   `ternarySign_multivalued`, and `ternarySign_intended_domain_nonvacuity` witness joint
   satisfiability of the main localization theorems on a genuine multivalued (non-ring)
   Krasner `(3, 3)`-hyperring.
-/

public section

namespace Papers.arxiv_2205_15070

open NAryHyperstructure

/-! ### Erratum 1: Disproof of the Printed Three-Element Table -/

section PrintedExample

/-- The printed $3$-ary hyperoperation `f` on `Fin 3 = {0, 1, 2}`: returns `{0}` if all entries
are `0`, `{1}` if the nonzero entries are all `1`, `{2}` if the nonzero entries are all `2`, and
`Set.univ` if both `1` and `2` occur. -/
def printedHyperF (x : Fin 3 → Fin 3) : Set (Fin 3) :=
  if ∃ i : Fin 3, x i = 1 then
    if ∃ j : Fin 3, x j = 2 then Set.univ else {1}
  else if ∃ j : Fin 3, x j = 2 then {2} else {0}

/-- Definitional unfolding of `printedHyperF`. -/
theorem printedHyperF_def :
    printedHyperF = fun x : Fin 3 → Fin 3 ↦
      if ∃ i : Fin 3, x i = 1 then
        if ∃ j : Fin 3, x j = 2 then Set.univ else {1}
      else if ∃ j : Fin 3, x j = 2 then {2} else {0} := by rfl

/-- Evaluation formula for `printedHyperF`. -/
@[simp] theorem printedHyperF_apply (x : Fin 3 → Fin 3) :
    printedHyperF x =
      if ∃ i : Fin 3, x i = 1 then
        if ∃ j : Fin 3, x j = 2 then Set.univ else {1}
      else if ∃ j : Fin 3, x j = 2 then {2} else {0} := by rfl

/-- The printed $3$-ary multiplication `g` on `Fin 3 = {0, 1, 2}`: returns `0` if any entry is
`0`, `1` if all entries are `1`, and `2` otherwise (so `g(1, 1, 2) = g(1, 2, 2) = g(2, 2, 2) = 2`).
-/
def printedOpG (x : Fin 3 → Fin 3) : Fin 3 :=
  if ∃ i : Fin 3, x i = 0 then 0 else if ∀ i : Fin 3, x i = 1 then 1 else 2

/-- Definitional unfolding of `printedOpG`. -/
theorem printedOpG_def :
    printedOpG = fun x : Fin 3 → Fin 3 ↦
      if ∃ i : Fin 3, x i = 0 then 0 else if ∀ i : Fin 3, x i = 1 then 1 else 2 := by rfl

/-- Evaluation formula for `printedOpG`. -/
@[simp] theorem printedOpG_apply (x : Fin 3 → Fin 3) :
    printedOpG x =
      if ∃ i : Fin 3, x i = 0 then 0 else if ∀ i : Fin 3, x i = 1 then 1 else 2 := by rfl

/-- The printed multiplication `printedOpG` fails distributivity over `printedHyperF`: at slot `1`
with `a = ![2, 0, 1]` and `x = ![1, 2, 0]`, the left-hand side contains `0` (via `y = 0 ∈ f(1,2,0)`)
whereas the right-hand side equals `f(2, 2, 0) = {2}`. -/
theorem example_printed_table_not_distributive :
    ¬ NAryHyperop.IsDistributive printedHyperF printedOpG := by
  intro hdist
  let a : Fin 3 → Fin 3 := ![2, 0, 1]
  let x : Fin 3 → Fin 3 := ![1, 2, 0]
  have heq := NAryHyperop.isDistributive_iff.mp hdist 1 a x
  have h0_mem_fx : (0 : Fin 3) ∈ printedHyperF x := by
    have h1 : ∃ i : Fin 3, x i = 1 := ⟨0, rfl⟩
    have h2 : ∃ j : Fin 3, x j = 2 := ⟨1, rfl⟩
    rw [printedHyperF_apply, ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
    trivial
  have h0_lhs : (0 : Fin 3) ∈ (fun y ↦ printedOpG (Function.update a 1 y)) '' printedHyperF x := by
    refine ⟨0, h0_mem_fx, ?_⟩
    dsimp only
    have h0_ex : ∃ i : Fin 3, Function.update a 1 0 i = 0 := ⟨1, by simp⟩
    rw [printedOpG_apply, ite_eq_left_iff.mpr (fun h ↦ (h h0_ex).elim)]
  have h0_rhs : (0 : Fin 3) ∈ printedHyperF (fun j ↦ printedOpG (Function.update a 1 (x j))) :=
    heq ▸ h0_lhs
  have hvec : (fun j : Fin 3 ↦ printedOpG (Function.update a 1 (x j))) = ![2, 2, 0] := by
    funext j
    fin_cases j
    · change printedOpG (Function.update a 1 1) = 2
      have h0' : ¬ ∃ i : Fin 3, Function.update a 1 1 i = 0 := by decide
      have h1' : ¬ ∀ i : Fin 3, Function.update a 1 1 i = 1 := by decide
      rw [printedOpG_apply, ite_eq_right_iff.mpr (fun h ↦ (h0' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1' h).elim)]
    · change printedOpG (Function.update a 1 2) = 2
      have h0' : ¬ ∃ i : Fin 3, Function.update a 1 2 i = 0 := by decide
      have h1' : ¬ ∀ i : Fin 3, Function.update a 1 2 i = 1 := by decide
      rw [printedOpG_apply, ite_eq_right_iff.mpr (fun h ↦ (h0' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1' h).elim)]
    · change printedOpG (Function.update a 1 0) = 0
      have h0' : ∃ i : Fin 3, Function.update a 1 0 i = 0 := ⟨1, by simp⟩
      rw [printedOpG_apply, ite_eq_left_iff.mpr (fun h ↦ (h h0').elim)]
  rw [hvec, printedHyperF_apply] at h0_rhs
  have hno1 : ¬ ∃ i : Fin 3, (![2, 2, 0] : Fin 3 → Fin 3) i = 1 := by decide
  have has2 : ∃ j : Fin 3, (![2, 2, 0] : Fin 3 → Fin 3) j = 2 := ⟨0, rfl⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ (hno1 h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h has2).elim)] at h0_rhs
  exact absurd (Set.mem_singleton_iff.mp h0_rhs) (by decide)

end PrintedExample

/-! ### Repaired Example: The Ternary Sign Hyperfield (`TernarySign`) -/

/-- Three-element carrier `{0, 1, -1}` of the ternary sign hyperfield, representing `{0, 1, 2}`
with `pos = 1` and `neg = 2 = -1`. -/
inductive TernarySign : Type
  | zero
  | pos
  | neg
  deriving DecidableEq

namespace TernarySign

/-- Nontriviality instance on `TernarySign` (`zero ≠ pos`). -/
instance instNontrivial : Nontrivial TernarySign :=
  ⟨TernarySign.zero, TernarySign.pos, by decide⟩

/-- Scalar zero element `0 = zero` of `TernarySign`. -/
instance instZero : Zero TernarySign where
  zero := TernarySign.zero

/-- Scalar multiplicative identity `1 = pos` of `TernarySign`. -/
instance instOne : One TernarySign where
  one := TernarySign.pos

/-- Additive negation on `TernarySign`, swapping `pos` and `neg` while fixing `zero`. -/
def negOp : TernarySign → TernarySign
  | zero => zero
  | pos => neg
  | neg => pos

/-- Unary negation instance on `TernarySign`. -/
instance instNeg : Neg TernarySign where
  neg := negOp

/-- `0 = TernarySign.zero`. -/
@[simp] theorem zero_eq : (0 : TernarySign) = TernarySign.zero := by rfl

/-- `1 = TernarySign.pos`. -/
@[simp] theorem one_eq : (1 : TernarySign) = TernarySign.pos := by rfl

/-- `-zero = zero`. -/
@[simp] theorem neg_zero_val : -TernarySign.zero = TernarySign.zero := by rfl

/-- `-pos = neg`. -/
@[simp] theorem neg_pos_val : -TernarySign.pos = TernarySign.neg := by rfl

/-- `-neg = pos`. -/
@[simp] theorem neg_neg_val : -TernarySign.neg = TernarySign.pos := by rfl

private lemma exists_iff {P : TernarySign → Prop} :
    (∃ x : TernarySign, P x) ↔ P zero ∨ P pos ∨ P neg := by
  constructor
  · rintro ⟨x, hx⟩
    cases x with
    | zero => exact .inl hx
    | pos => exact .inr (.inl hx)
    | neg => exact .inr (.inr hx)
  · rintro (h | h | h)
    · exact ⟨zero, h⟩
    · exact ⟨pos, h⟩
    · exact ⟨neg, h⟩

private def binHAddB : TernarySign → TernarySign → TernarySign → Bool
  | zero, y, z => decide (z = y)
  | x, zero, z => decide (z = x)
  | pos, pos, z => decide (z = pos)
  | neg, neg, z => decide (z = neg)
  | pos, neg, _ => true
  | neg, pos, _ => true

private def binHAdd (x y : TernarySign) : Set TernarySign :=
  {z : TernarySign | binHAddB x y z = true}

private def binMul : TernarySign → TernarySign → TernarySign
  | zero, _ => zero
  | _, zero => zero
  | pos, y => y
  | neg, pos => neg
  | neg, neg => pos

private lemma mem_binHAdd_iff (x y z : TernarySign) :
    z ∈ binHAdd x y ↔ binHAddB x y z = true := by exact Iff.rfl

private lemma binHAdd_comm (x y : TernarySign) : binHAdd x y = binHAdd y x := by
  ext z; simp only [mem_binHAdd_iff]; cases x <;> cases y <;> cases z <;> decide

private lemma binMul_comm (x y : TernarySign) : binMul x y = binMul y x := by
  cases x <;> cases y <;> rfl

private lemma binMul_assoc (x y z : TernarySign) :
    binMul (binMul x y) z = binMul x (binMul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

private lemma binHAdd_nonempty (x y : TernarySign) : (binHAdd x y).Nonempty := by
  change ∃ z, binHAddB x y z = true
  rw [exists_iff]
  cases x <;> cases y <;> decide

private lemma binHAdd_assoc (a b c : TernarySign) :
    Hyperop.hopRight binHAdd (binHAdd a b) c = Hyperop.hopLeft binHAdd a (binHAdd b c) := by
  ext z
  simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_binHAdd_iff, exists_iff]
  cases a <;> cases b <;> cases c <;> cases z <;> decide

private lemma binHAdd_rev {x y z : TernarySign} (hz : z ∈ binHAdd x y) :
    x ∈ binHAdd z (-y) ∧ y ∈ binHAdd (-x) z := by
  simp only [mem_binHAdd_iff] at hz ⊢
  cases x <;> cases y <;> cases z <;> revert hz <;> decide

private lemma binMul_hadd (x y z : TernarySign) :
    (binMul x ·) '' binHAdd y z = binHAdd (binMul x y) (binMul x z) := by
  ext w
  simp only [Set.mem_image, mem_binHAdd_iff, exists_iff]
  cases x <;> cases y <;> cases z <;> cases w <;> decide

@[instance_reducible]
private def binCommKrasnerHyperring : CommKrasnerHyperring TernarySign :=
  let _ : HyperAdd TernarySign := ⟨binHAdd⟩
  let _ : Mul TernarySign := ⟨binMul⟩
  { hadd_nonempty := binHAdd_nonempty
    hadd_assoc := binHAdd_assoc
    zero_hadd := fun x ↦ by
      change binHAdd zero x = {x}
      ext z; simp only [mem_binHAdd_iff, Set.mem_singleton_iff]; cases x <;> cases z <;> decide
    hadd_zero := fun x ↦ by
      change binHAdd x zero = {x}
      ext z; simp only [mem_binHAdd_iff, Set.mem_singleton_iff]; cases x <;> cases z <;> decide
    mem_hadd_rev := fun hz ↦ binHAdd_rev hz
    hadd_comm := binHAdd_comm
    mul_assoc := binMul_assoc
    zero_mul := fun x ↦ by cases x <;> rfl
    mul_zero := fun x ↦ by cases x <;> rfl
    one_mul := fun x ↦ by cases x <;> rfl
    mul_one := fun x ↦ by cases x <;> rfl
    mul_comm := binMul_comm
    mul_hadd := binMul_hadd
    hadd_mul := fun x y z ↦ by
      change (binMul · z) '' binHAdd x y = binHAdd (binMul x z) (binMul y z)
      simpa only [binMul_comm _ z] using binMul_hadd z x y }

/-- Ternary hyperaddition on `TernarySign` obtained from the binary sign hyperfield. -/
def hadd3 (v : Fin 3 → TernarySign) : Set TernarySign :=
  let _ := binCommKrasnerHyperring
  haddList (List.ofFn v)

/-- Ternary multiplication on `TernarySign` obtained from the binary sign hyperfield, with
`mul3 ![pos, neg, neg] = pos`. -/
def mul3 (v : Fin 3 → TernarySign) : TernarySign :=
  let _ := binCommKrasnerHyperring
  ∏ i : Fin 3, v i

/-- Ternary hyperaddition instance on `TernarySign`. -/
instance instHasNAryHyperAdd : HasNAryHyperAdd TernarySign 3 where
  haddN := hadd3

/-- Ternary multiplication instance on `TernarySign`. -/
instance instHasNAryMul : HasNAryMul TernarySign 3 where
  mulN := mul3

@[instance_reducible]
private def naryAux : CommKrasnerNAryHyperring TernarySign 3 3 :=
  @ofCommKrasnerHyperring TernarySign binCommKrasnerHyperring 3 3 (by decide) (by decide)

private lemma haddN_eq_naryAux :
    @HasNAryHyperAdd.haddN TernarySign 3 instHasNAryHyperAdd =
      @HasNAryHyperAdd.haddN TernarySign 3 naryAux.toHasNAryHyperAdd := by
  let _ := binCommKrasnerHyperring
  funext v
  exact (ofCommKrasnerHyperring_haddN (R := TernarySign) (m := 3) (n := 3)
    (by decide) (by decide) v).symm

private lemma mulN_eq_naryAux :
    @HasNAryMul.mulN TernarySign 3 instHasNAryMul =
      @HasNAryMul.mulN TernarySign 3 naryAux.toHasNAryMul := by
  let _ := binCommKrasnerHyperring
  funext v
  exact (ofCommKrasnerHyperring_mulN (R := TernarySign) (m := 3) (n := 3)
    (by decide) (by decide) v).symm

private lemma hadd3_eq (v : Fin 3 → TernarySign) :
    hadd3 v = Hyperop.hopLeft binHAdd (v ⟨0, by decide⟩)
      (binHAdd (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)) := by
  let _ := binCommKrasnerHyperring
  change haddList (List.ofFn v) = _
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, haddList_cons_cons, haddList_singleton, haddLeft_singleton]
  rfl

private lemma mul3_eq (v : Fin 3 → TernarySign) :
    mul3 v = binMul (binMul (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)) (v ⟨2, by decide⟩) := by
  let _ := binCommKrasnerHyperring
  change (∏ i : Fin 3, v i) = _
  rw [Fin.prod_univ_three]
  rfl

/-- Canonical commutative unital Krasner `(3, 3)`-hyperring structure on the ternary sign
hyperfield `TernarySign`. -/
instance instCommKrasnerNAryHyperring : CommKrasnerNAryHyperring TernarySign 3 3 where
  two_le := by decide
  haddN_nonempty := by rw [haddN_eq_naryAux]; exact naryAux.haddN_nonempty
  haddN_assoc := by rw [haddN_eq_naryAux]; exact naryAux.haddN_assoc
  haddN_comm := by rw [haddN_eq_naryAux]; exact naryAux.haddN_comm
  haddN_reproductive := by rw [haddN_eq_naryAux]; exact naryAux.haddN_reproductive
  haddN_zero x := by
    change hadd3 (NAryTuple.single (by decide : 2 ≤ 3) x zero) = {x}
    rw [hadd3_eq, NAryTuple.single_zero (by decide) x zero,
      NAryTuple.single_of_ne_zero (by decide) x zero (by decide),
      NAryTuple.single_of_ne_zero (by decide) x zero (by decide)]
    ext z
    simp only [Hyperop.mem_hopLeft_iff, mem_binHAdd_iff, Set.mem_singleton_iff, exists_iff]
    cases x <;> cases z <;> decide
  zero_mem_haddN_neg x := by
    change zero ∈ hadd3 (NAryTuple.pair (by decide : 2 ≤ 3) x (-x) zero)
    rw [hadd3_eq, NAryTuple.pair_zero (by decide) x (-x) zero,
      NAryTuple.pair_one (by decide) x (-x) zero,
      NAryTuple.pair_of_two_le (by decide) x (-x) zero (by decide)]
    simp only [Hyperop.mem_hopLeft_iff, mem_binHAdd_iff, exists_iff]
    cases x <;> decide
  eq_neg_of_zero_mem_haddN {x y} h := by
    change zero ∈ hadd3 (NAryTuple.pair (by decide : 2 ≤ 3) x y zero) at h
    rw [hadd3_eq, NAryTuple.pair_zero (by decide) x y zero,
      NAryTuple.pair_one (by decide) x y zero,
      NAryTuple.pair_of_two_le (by decide) x y zero (by decide)] at h
    simp only [Hyperop.mem_hopLeft_iff, mem_binHAdd_iff, exists_iff] at h
    cases x <;> cases y <;> revert h <;> decide
  reversible {x v} i hx := by
    change x ∈ hadd3 v at hx
    change v i ∈ hadd3 (Function.update (fun j ↦ -v j) i x)
    rw [hadd3_eq] at hx ⊢
    simp only [Hyperop.mem_hopLeft_iff, mem_binHAdd_iff, exists_iff] at hx ⊢
    have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [h0, h1, h2] at hx ⊢
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Function.update_apply, Fin.reduceEq, ↓reduceIte] <;>
      generalize v 0 = a at hx ⊢ <;>
      generalize v 1 = b at hx ⊢ <;>
      generalize v 2 = c at hx ⊢ <;>
      cases a <;> cases b <;> cases c <;> cases x <;> revert hx <;> decide
  two_le_mul := by decide
  mulN_assoc := by rw [mulN_eq_naryAux]; exact naryAux.mulN_assoc
  mulN_haddN := by rw [haddN_eq_naryAux, mulN_eq_naryAux]; exact naryAux.mulN_haddN
  mulN_zero := by
    rw [NAryOp.isZero_iff]
    intro i a
    change mul3 (Function.update a i zero) = zero
    rw [mul3_eq]
    have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [h0, h1, h2]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Function.update_apply, Fin.reduceEq, ↓reduceIte]
    · rfl
    · cases a 0 <;> rfl
    · cases a 0 <;> cases a 1 <;> rfl
  mulN_one := by
    rw [NAryOp.isScalarId_iff]
    intro i x
    change mul3 (Function.update (fun _ ↦ pos) i x) = x
    rw [mul3_eq]
    have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [h0, h1, h2]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Function.update_apply, Fin.reduceEq, ↓reduceIte] <;>
      cases x <;> rfl
  mulN_comm := by rw [mulN_eq_naryAux]; exact naryAux.mulN_comm

private lemma add2_eq_binHAdd (x y : TernarySign) :
    add2 (m := 3) x y = binHAdd x y := by
  rw [add2_def]
  change hadd3 (NAryTuple.pair (by decide : 2 ≤ 3) x y zero) = binHAdd x y
  rw [hadd3_eq, NAryTuple.pair_zero (by decide) x y zero,
    NAryTuple.pair_one (by decide) x y zero,
    NAryTuple.pair_of_two_le (by decide) x y zero (by decide)]
  ext z
  simp only [Hyperop.mem_hopLeft_iff, mem_binHAdd_iff, exists_iff]
  cases x <;> cases y <;> cases z <;> decide

private lemma mul2_eq_binMul (x y : TernarySign) :
    mul2 (m := 3) (n := 3) x y = binMul x y := by
  rw [mul2_def]
  change mul3 (NAryTuple.pair (by decide : 2 ≤ 3) x y pos) = binMul x y
  rw [mul3_eq, NAryTuple.pair_zero (by decide) x y pos,
    NAryTuple.pair_one (by decide) x y pos,
    NAryTuple.pair_of_two_le (by decide) x y pos (by decide)]
  cases x <;> cases y <;> rfl

/-- Explicit evaluation of `haddN` on triples `![a, b, c]` in `TernarySign`: it agrees with the
printed additive table `f`. -/
theorem haddN_triple (a b c : TernarySign) :
    HasNAryHyperAdd.haddN ![a, b, c] =
      if a = pos ∨ b = pos ∨ c = pos then
        if a = neg ∨ b = neg ∨ c = neg then Set.univ else {pos}
      else if a = neg ∨ b = neg ∨ c = neg then {neg} else {zero} := by
  change hadd3 ![a, b, c] = _
  rw [hadd3_eq]
  ext z
  simp only [Hyperop.mem_hopLeft_iff, mem_binHAdd_iff, exists_iff]
  cases a <;> cases b <;> cases c <;> cases z <;>
    simp only [Set.mem_singleton_iff, Set.mem_univ, reduceCtorEq, or_self, or_true,
      or_false, ↓reduceIte] <;>
    decide

/-- Explicit evaluation of `mulN` on triples `![a, b, c]` in `TernarySign`. -/
theorem mulN_triple (a b c : TernarySign) :
    HasNAryMul.mulN ![a, b, c] =
      match a, b, c with
      | zero, _, _ | _, zero, _ | _, _, zero => zero
      | pos, pos, pos => pos
      | pos, pos, neg | pos, neg, pos | neg, pos, pos => neg
      | pos, neg, neg | neg, pos, neg | neg, neg, pos => pos
      | neg, neg, neg => neg := by
  change mul3 ![a, b, c] = _
  rw [mul3_eq]
  cases a <;> cases b <;> cases c <;> rfl

/-- The repaired multiplicative entry `g(1, 2, 2) = 1` (`mulN ![pos, neg, neg] = pos`). -/
theorem mulN_pos_neg_neg : HasNAryMul.mulN ![pos, neg, neg] = pos := by
  rw [mulN_triple]

/-- Evaluation of `mulN` on all four nonzero unordered triples of `TernarySign`. -/
theorem mulN_table_nonzero :
    HasNAryMul.mulN ![pos, pos, pos] = pos ∧
      HasNAryMul.mulN ![pos, pos, neg] = neg ∧
      HasNAryMul.mulN ![pos, neg, neg] = pos ∧
      HasNAryMul.mulN ![neg, neg, neg] = neg := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mulN_triple]

end TernarySign

/-- `TernarySign` is genuinely multivalued (not an ordinary ring): `pos + neg = Set.univ` has at
least two distinct elements. -/
theorem ternarySign_multivalued : (add2 (m := 3) TernarySign.pos TernarySign.neg).Nontrivial := by
  rw [TernarySign.add2_eq_binHAdd]
  exact ⟨TernarySign.zero, rfl, TernarySign.pos, rfl, by decide⟩

/-- `TernarySign` is a nontrivial carrier (`0 ≠ 1`). -/
theorem ternarySign_nontrivial : Nontrivial TernarySign := inferInstance

/-- `TernarySign` is a $3$-ary hyperintegral domain. -/
theorem ternarySign_isHyperIntegralDomain : IsHyperIntegralDomain TernarySign 3 3 := by
  rw [isHyperIntegralDomain_iff_mul2]
  intro a b hab
  rw [TernarySign.mul2_eq_binMul] at hab
  cases a <;> cases b <;>
    simp only [TernarySign.binMul, TernarySign.zero_eq, reduceCtorEq, or_self, or_true,
      true_or] at hab ⊢

/-- The $3$-ary multiplicative subset `S = {1, 2} = {pos, neg} = {x | x ≠ 0}` of `TernarySign`. -/
def ternarySignS : NAryMultSubset TernarySign 3 3 :=
  ternarySign_isHyperIntegralDomain.nonZeroMultSubset

/-- Membership in `ternarySignS` holds iff `x ≠ 0`. -/
@[simp] theorem mem_ternarySignS_iff {x : TernarySign} : x ∈ ternarySignS ↔ x ≠ 0 := by
  exact ternarySign_isHyperIntegralDomain.mem_nonZeroMultSubset_iff

/-- The zero hyperideal `P = {0}` of `TernarySign`. -/
def ternarySignP : Hyperideal TernarySign 3 3 := ⊥

/-- Membership in `ternarySignP` holds iff `x = 0`. -/
@[simp] theorem mem_ternarySignP_iff {x : TernarySign} : x ∈ ternarySignP ↔ x = 0 := by
  exact Hyperideal.mem_bot

/-- `P = {0}` is a $3$-ary prime hyperideal of `TernarySign`. -/
theorem ternarySignP_isPrime : ternarySignP.IsPrime := by
  rw [Hyperideal.isPrime_iff_mul2]
  refine ⟨Hyperideal.ne_top_iff_one_not_mem.mpr fun h1 ↦ ?_, fun a b hab ↦ ?_⟩
  · exact absurd (mem_ternarySignP_iff.mp h1) (by decide)
  · simp only [mem_ternarySignP_iff] at hab ⊢
    exact (isHyperIntegralDomain_iff_mul2.mp ternarySign_isHyperIntegralDomain) a b hab

/-- The prime hyperideal `P = {0}` and multiplicative subset `S = {pos, neg}` are disjoint. -/
theorem ternarySign_disjoint :
    Disjoint (ternarySignP : Set TernarySign) (ternarySignS : Set TernarySign) :=
  Set.disjoint_left.mpr fun _ hxP hxS ↦
    (mem_ternarySignS_iff.mp hxS) (mem_ternarySignP_iff.mp hxP)

/-- Localization of `P = {0}` at `S = {pos, neg}` yields a $3$-ary prime hyperideal `S⁻¹P` of
`S⁻¹R`. -/
theorem ternarySign_localizePrime : (localizeHyperideal ternarySignS ternarySignP).IsPrime :=
  theorem_prime_localization ternarySignS ternarySignP ternarySignP_isPrime ternarySign_disjoint

/-- Explicit carrier equality `S⁻¹P = {0 / 1}` for the repaired three-element example. -/
theorem ternarySign_localizePrime_eq_singleton :
    (localizeHyperideal ternarySignS ternarySignP : Set _) =
      {mkFrac ternarySignS 0 ⟨1, ternarySignS.one_mem⟩} := by
  ext x
  rw [SetLike.mem_coe, Set.mem_singleton_iff, ← zero_eq_mkFrac ternarySignS]
  change x ∈ localizeHyperideal ternarySignS (⊥ : Hyperideal TernarySign 3 3) ↔ x = 0
  rw [localizeHyperideal_bot, Hyperideal.mem_bot]

/-! ### Erratum 2: Counterexample to Maximality Without Properness `M ≠ ⊤` -/

/-- Counterexample showing that the properness hypothesis `M ≠ ⊤` cannot be omitted from the
complement-invertibility maximality lemma: for `M = ⊤` in `TernarySign`, every element outside `⊤`
is vacuously invertible, yet `⊤` is not a maximal hyperideal. -/
theorem erratum_lemma_823_counterexample :
    (∀ x : TernarySign, x ∉ (⊤ : Hyperideal TernarySign 3 3) →
        IsInvertible (m := 3) (n := 3) x) ∧
      ¬ (⊤ : Hyperideal TernarySign 3 3).IsMaximal :=
  ⟨fun _ hx ↦ absurd Hyperideal.mem_top hx, fun hM ↦ (Hyperideal.isMaximal_iff.mp hM).1 rfl⟩

/-! ### Erratum 3: Counterexample to the Printed Relation Without Negation -/

section ErratumWithoutNeg

/-- The printed localization relation with the minus sign omitted from the second term inside the
binary hypersum `add2`. -/
def printedFracRelWithoutNeg {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]
    (S : NAryMultSubset R m n) (p q : R × S) : Prop :=
  ∃ t ∈ S, (0 : R) ∈ NAryOp.liftSlot HasNAryMul.mulN
    ⟨1, by have := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n); omega⟩
    (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) t 0 1)
    (add2 (m := m) (mul2 (m := m) (n := n) p.1 q.2.1) (mul2 (m := m) (n := n) q.1 p.2.1))

/-- Biconditional unfolding of `printedFracRelWithoutNeg`. -/
theorem printedFracRelWithoutNeg_iff {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]
    {S : NAryMultSubset R m n} {p q : R × S} :
    printedFracRelWithoutNeg S p q ↔
      ∃ t ∈ S, (0 : R) ∈ NAryOp.liftSlot HasNAryMul.mulN
        ⟨1, by have := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n); omega⟩
        (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) t 0 1)
        (add2 (m := m) (mul2 (m := m) (n := n) p.1 q.2.1) (mul2 (m := m) (n := n) q.1 p.2.1)) := by
  exact Iff.rfl

/-- Without the minus sign on the second cross-product, the printed relation fails reflexivity
(and is therefore not an equivalence relation) on `DiscreteHyper ℤ` with `m = n = 2` and
`S = {1}`, since `1 + 1 = 2 ≠ 0` in `ℤ`. -/
theorem erratum_fracRel_without_neg_not_refl :
    let _ : CommKrasnerNAryHyperring (DiscreteHyper ℤ) 2 2 :=
      ofCommKrasnerHyperring (R := DiscreteHyper ℤ) (m := 2) (n := 2) (le_refl 2) (le_refl 2)
    ∃ (S : NAryMultSubset (DiscreteHyper ℤ) 2 2) (h1 : (1 : DiscreteHyper ℤ) ∈ S),
      (S : Set (DiscreteHyper ℤ)) = {1} ∧
        ¬ printedFracRelWithoutNeg S (1, ⟨1, h1⟩) (1, ⟨1, h1⟩) ∧
        ¬ Equivalence (printedFracRelWithoutNeg S) := by
  let inst : CommKrasnerNAryHyperring (DiscreteHyper ℤ) 2 2 :=
    ofCommKrasnerHyperring (R := DiscreteHyper ℤ) (m := 2) (n := 2) (le_refl 2) (le_refl 2)
  let e1 : DiscreteHyper ℤ := @OfNat.ofNat (DiscreteHyper ℤ) 1 (@One.toOfNat1 _ inst.toOne)
  let e0 : DiscreteHyper ℤ := @OfNat.ofNat (DiscreteHyper ℤ) 0 (@Zero.toOfNat0 _ inst.toZero)
  have he1 : e1 = (1 : DiscreteHyper ℤ) := by
    have hmul := (ofCommKrasnerHyperring_add2_mul2 (R := DiscreteHyper ℤ)
      (m := 2) (n := 2) (le_refl 2) (le_refl 2) e1 1).2
    have h1 : @mul2 (DiscreteHyper ℤ) 2 2 inst e1 1 = 1 :=
      @one_mul2 (DiscreteHyper ℤ) 2 2 inst 1
    rw [h1, mul_one] at hmul
    exact hmul.symm
  have he0 : e0 = (0 : DiscreteHyper ℤ) := by
    have hmul := (ofCommKrasnerHyperring_add2_mul2 (R := DiscreteHyper ℤ)
      (m := 2) (n := 2) (le_refl 2) (le_refl 2) e0 0).2
    have hz : @mul2 (DiscreteHyper ℤ) 2 2 inst e0 0 = e0 :=
      @zero_mul2 (DiscreteHyper ℤ) 2 2 inst 0
    rw [hz, mul_zero] at hmul
    exact hmul
  let S : @NAryMultSubset (DiscreteHyper ℤ) 2 2 inst :=
    { carrier := {(1 : DiscreteHyper ℤ)}
      one_mem' := Set.mem_singleton_iff.mpr he1
      mulN_mem' := fun x hx ↦ by
        have hx' : ∀ i : Fin 2, x i = e1 := fun i ↦ (Set.mem_singleton_iff.mp (hx i)).trans he1.symm
        have hEq : x = NAryTuple.pair (le_refl 2) e1 e1 e1 := by
          funext i; fin_cases i
          · rw [NAryTuple.pair_zero]; exact hx' 0
          · rw [NAryTuple.pair_one]; exact hx' 1
        rw [hEq, ← @mul2_def (DiscreteHyper ℤ) 2 2 inst, @one_mul2 (DiscreteHyper ℤ) 2 2 inst]
        exact Set.mem_singleton_iff.mpr he1 }
  have h1S : (1 : DiscreteHyper ℤ) ∈ S := Set.mem_singleton (1 : DiscreteHyper ℤ)
  have hnot : ¬ @printedFracRelWithoutNeg (DiscreteHyper ℤ) 2 2 inst S
      (1, ⟨1, h1S⟩) (1, ⟨1, h1S⟩) := by
    intro hrel
    obtain ⟨t, htS, h0⟩ := printedFracRelWithoutNeg_iff.mp hrel
    have ht1 : t = e1 := (Set.mem_singleton_iff.mp htS).trans he1.symm
    subst ht1
    have hfun :
        (fun y : DiscreteHyper ℤ ↦
          @HasNAryMul.mulN (DiscreteHyper ℤ) 2 inst.toHasNAryMul
            (Function.update (NAryTuple.pair (le_refl 2) e1 e0 e1) ⟨1, by decide⟩ y)) =
        (@mul2 (DiscreteHyper ℤ) 2 2 inst e1 ·) := by
      funext y
      rw [NAryTuple.update_pair_one, ← @mul2_def (DiscreteHyper ℤ) 2 2 inst]
    rw [NAryOp.liftSlot_def, hfun, Set.mem_image] at h0
    rcases h0 with ⟨w, hw, h1w⟩
    rw [@one_mul2 (DiscreteHyper ℤ) 2 2 inst] at h1w
    rw [h1w] at hw
    change e0 ∈ @add2 (DiscreteHyper ℤ) 2 inst.toCanonicalNAryHypergroup
      (@mul2 (DiscreteHyper ℤ) 2 2 inst 1 1) (@mul2 (DiscreteHyper ℤ) 2 2 inst 1 1) at hw
    rw [← he1, @one_mul2 (DiscreteHyper ℤ) 2 2 inst] at hw
    have hadd := (ofCommKrasnerHyperring_add2_mul2 (R := DiscreteHyper ℤ)
      (m := 2) (n := 2) (le_refl 2) (le_refl 2) e1 e1).1
    rw [hadd, he1, he0] at hw
    have hval : (0 : ℤ) = (1 : ℤ) + 1 :=
      congrArg DiscreteHyper.val (Set.mem_singleton_iff.mp hw)
    omega
  exact ⟨S, h1S, rfl, hnot, fun heq ↦ hnot (heq.refl _)⟩

end ErratumWithoutNeg

/-! ### Intended-Domain Non-Vacuity on a Genuine Multivalued Krasner `(3, 3)`-Hyperring -/

/-- Joint intended-domain non-vacuity witness: `TernarySign` is a nontrivial, genuinely
multivalued (non-ring) commutative Krasner `(3, 3)`-hyperring that is a $3$-ary hyperintegral
domain, whose localization at `S = R \ {0}` preserves the domain property, makes every nonzero
fraction invertible, has `S⁻¹{0}` as its unique maximal (and prime, primary, $2$-absorbing)
hyperideal, and recovers `S⁻¹{0} = {0 / 1}`. -/
theorem ternarySign_intended_domain_nonvacuity :
    Nontrivial TernarySign ∧
      (add2 (m := 3) TernarySign.pos TernarySign.neg).Nontrivial ∧
      IsHyperIntegralDomain TernarySign 3 3 ∧
      IsHyperIntegralDomain (HyperringFrac TernarySign 3 3 ternarySignS) 3 3 ∧
      (∀ x : HyperringFrac TernarySign 3 3 ternarySignS,
        x ≠ 0 → IsInvertible (m := 3) (n := 3) x) ∧
      (localizeHyperideal ternarySignS ternarySignP).IsPrime ∧
      (localizeHyperideal ternarySignS ternarySignP).IsPrimary ∧
      (localizeHyperideal ternarySignS ternarySignP).IsTwoAbsorbing ∧
      ((localizeHyperideal ternarySignP_isPrime.complMultSubset ternarySignP).IsMaximal ∧
        ∀ M : Hyperideal
            (HyperringFrac TernarySign 3 3 ternarySignP_isPrime.complMultSubset) 3 3,
          M.IsMaximal →
            M = localizeHyperideal ternarySignP_isPrime.complMultSubset ternarySignP) :=
  ⟨ternarySign_nontrivial,
    ternarySign_multivalued,
    ternarySign_isHyperIntegralDomain,
    theorem_1362 ternarySignS ternarySign_isHyperIntegralDomain,
    theorem_15 ternarySign_isHyperIntegralDomain,
    ternarySign_localizePrime,
    theorem_primary_localization ternarySignS ternarySignP
      ternarySignP_isPrime.isPrimary ternarySign_disjoint,
    theorem_twoAbsorbing_localization ternarySignS ternarySignP
      ternarySignP_isPrime.isTwoAbsorbing ternarySign_disjoint,
    theorem_unique_maximal_localization ternarySignP ternarySignP_isPrime⟩

end Papers.arxiv_2205_15070

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "Abductive Reasoning in
   Intuitionistic Propositional Logic via Theorem Synthesis", arXiv:2205.05728,
   https://arxiv.org/abs/2205.05728. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Heyting.Basic
public import Papers.arxiv_2205_05728.Prover

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists

/-!
# Abductive Reasoning Mechanisms and Weakest Protasis Synthesis (Section 3)

This module formalizes the general abductive reasoning framework of Section 3 (`main.tex:685-906`)
and Section 5 (`main.tex:1049`) of Paul Tarau, *"Abductive Reasoning in Intuitionistic
Propositional Logic via Theorem Synthesis"* (`arXiv:2205.05728`):

- Abducible selection (`abduciblesOf`, `main.tex:694-695`), literal marking (`markHypos`,
  `main.tex:731-733`), length-ordered subset enumeration (`tsubsetsOfLen`, `subsetsByLength`,
  `main.tex:737-747`), operator aggregation (`joinWithOp`, `joinWith`, `main.tex:750-770`),
  protasis generation (`anyProtasis`, `main.tex:721-727`), weakest-protasis selection
  (`weakerWith`, `weakestWith`, `weakestProtasis`, `main.tex:786-803`), and integrity-constrained
  abductive explanation (`explainWith`, `main.tex:881-885`).
- The two displayed equivalences of Section 3.2 (`main.tex:771-779`) and antecedent/connective
  permutation invariance (`revImpChain_equiv_and_revImp`, `impChain_equiv_and_imp`,
  `impChain_perm_equiv`, `andChain_perm_equiv`, `orChain_perm_equiv`) in arbitrary deductive
  theories (including both `IPL` and `CPL`).
- The Lindenbaum–Tarski `HeytingAlgebra` on `IPL` equivalence classes (`LindenbaumAlgebra`,
  `main.tex:511`), showing `weakerWith iprover P Q = true` iff `mk Q < mk P` in the Heyting
  algebra order.
- General theorems on deductive provers (`IsDeductiveProver`): strict partial order of
  `weakerWith`, non-emptiness and subsumption of `weakestWith`, stronger-assumption transitivity
  (`main.tex:1049`), impossibility of consistent protases for contradictions (`main.tex:837-850`),
  uniqueness of `true` for tautologies (`main.tex:794, 818, 858`), and soundness/completeness of
  `explainWith`.
-/

public section

universe u

namespace Papers.arxiv_2205_05728

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction
open Cslib.Logic.PL.NaturalDeduction.Derivation

/-! ### Section 3.1–3.2: Abducibles, Subsets, Aggregators, and Protasis Generation -/

/-- Binary aggregator connectives supported by `any_protasis/6` (`main.tex:714, 750-770`). -/
inductive AggregatorOp : Type where
  /-- Conjunction `&`. -/
  | and
  /-- Disjunction `v`. -/
  | or
  /-- Implication `->`. -/
  | imp
  /-- Inverse implication `<-`. -/
  | revImp
  /-- Equivalence `<->`. -/
  | iff
deriving DecidableEq

/-- Apply a binary `AggregatorOp` to two `ExtFormula`s. -/
@[expose] def AggregatorOp.apply {Atom : Type u} :
    AggregatorOp → ExtFormula Atom → ExtFormula Atom → ExtFormula Atom
  | .and, φ, ψ => .and φ ψ
  | .or, φ, ψ => .or φ ψ
  | .imp, φ, ψ => .imp φ ψ
  | .revImp, φ, ψ => .revImp φ ψ
  | .iff, φ, ψ => .iff φ ψ

/-- Applying `.and` forms a conjunction. -/
@[simp] theorem AggregatorOp.apply_and {Atom : Type u} (φ ψ : ExtFormula Atom) :
    AggregatorOp.and.apply φ ψ = .and φ ψ := rfl

/-- Applying `.or` forms a disjunction. -/
@[simp] theorem AggregatorOp.apply_or {Atom : Type u} (φ ψ : ExtFormula Atom) :
    AggregatorOp.or.apply φ ψ = .or φ ψ := rfl

/-- Applying `.imp` forms an implication. -/
@[simp] theorem AggregatorOp.apply_imp {Atom : Type u} (φ ψ : ExtFormula Atom) :
    AggregatorOp.imp.apply φ ψ = .imp φ ψ := rfl

/-- Applying `.revImp` forms an inverse implication. -/
@[simp] theorem AggregatorOp.apply_revImp {Atom : Type u} (φ ψ : ExtFormula Atom) :
    AggregatorOp.revImp.apply φ ψ = .revImp φ ψ := rfl

/-- Applying `.iff` forms an equivalence. -/
@[simp] theorem AggregatorOp.apply_iff {Atom : Type u} (φ ψ : ExtFormula Atom) :
    AggregatorOp.iff.apply φ ψ = .iff φ ψ := rfl

/-- Selection of abducible atoms (`abducibles_of/2`, `main.tex:694-695`): uses the supplied list
when present, and otherwise extracts all distinct atoms occurring in `formula`. -/
@[expose] def abduciblesOf {Atom : Type u} [DecidableEq Atom]
    (formula : ExtFormula Atom) (abducibles : Option (List Atom)) : List Atom :=
  match abducibles with
  | some as => as
  | none => formula.atoms

/-- `abduciblesOf` returns the explicit list when supplied. -/
@[simp] theorem abduciblesOf_some {Atom : Type u} [DecidableEq Atom]
    (formula : ExtFormula Atom) (as : List Atom) :
    abduciblesOf formula (some as) = as := rfl

/-- `abduciblesOf` extracts the formula's distinct atoms when omitted. -/
@[simp] theorem abduciblesOf_none {Atom : Type u} [DecidableEq Atom]
    (formula : ExtFormula Atom) :
    abduciblesOf formula none = formula.atoms := rfl

/-- Literal generator (`mark_hypos/3`, `main.tex:731-733`): turns abducible atoms into positive
literals (when `withNeg = false`) or positive-and-negated literal pairs (when `withNeg = true`). -/
@[expose] def markHypos {Atom : Type u} (withNeg : Bool) : List Atom → List (ExtFormula Atom)
  | [] => []
  | p :: ps =>
    if withNeg then .atom p :: .neg (.atom p) :: markHypos true ps
    else .atom p :: markHypos false ps

/-- `markHypos` on the empty list is empty. -/
@[simp] theorem markHypos_nil {Atom : Type u} (withNeg : Bool) :
    markHypos withNeg ([] : List Atom) = [] := rfl

/-- `markHypos true` emits each atom together with its negation. -/
@[simp] theorem markHypos_cons_true {Atom : Type u} (p : Atom) (ps : List Atom) :
    markHypos true (p :: ps) = .atom p :: .neg (.atom p) :: markHypos true ps := rfl

/-- `markHypos false` emits positive atoms only. -/
@[simp] theorem markHypos_cons_false {Atom : Type u} (p : Atom) (ps : List Atom) :
    markHypos false (p :: ps) = .atom p :: markHypos false ps := rfl

/-- Sublists of exact length `k` preserving list order (`tsubset/2` on a template of length `k`,
`main.tex:744-746`). -/
@[expose] def tsubsetsOfLen {α : Type u} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (tsubsetsOfLen k xs).map (x :: ·) ++ tsubsetsOfLen (k + 1) xs

/-- All sublists of `xs` enumerated in increasing order of length (`subset_of/2` + `template_from/2`
+ `tsubset/2`, `main.tex:737-747`). -/
@[expose] def subsetsByLength {α : Type u} (xs : List α) : List (List α) :=
  (List.range (xs.length + 1)).flatMap (fun k ↦ tsubsetsOfLen k xs)

/-- Exact characterization of `tsubsetsOfLen`: a list belongs to `tsubsetsOfLen k xs` iff it is
a sublist of `xs` of length `k`. -/
theorem mem_tsubsetsOfLen_iff {α : Type u} (k : ℕ) (xs ys : List α) :
    ys ∈ tsubsetsOfLen k xs ↔ ys.length = k ∧ ys.Sublist xs := by
  induction k generalizing xs ys with
  | zero =>
    simp only [tsubsetsOfLen, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ List.nil_sublist _⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ k ihk =>
    induction xs generalizing ys with
    | nil =>
      simp only [tsubsetsOfLen, List.not_mem_nil, false_iff, not_and]
      intro hlen hsub
      have hnil := List.sublist_nil.mp hsub
      subst hnil
      simp at hlen
    | cons x xs ihxs =>
      simp only [tsubsetsOfLen, List.mem_append, List.mem_map, ihk, ihxs]
      constructor
      · rintro (⟨zs, ⟨hzlen, hzsub⟩, rfl⟩ | ⟨hylen, hysub⟩)
        · exact ⟨by simp [hzlen], List.Sublist.cons_cons x hzsub⟩
        · exact ⟨hylen, List.Sublist.cons x hysub⟩
      · rintro ⟨hylen, hysub⟩
        cases hysub with
        | cons _ hsub' => exact Or.inr ⟨hylen, hsub'⟩
        | cons_cons _ hsub' =>
          refine Or.inl ⟨_, ⟨?_, hsub'⟩, rfl⟩
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hylen
          exact hylen

/-- Exact characterization of `subsetsByLength`: it enumerates every sublist of `xs`. -/
theorem mem_subsetsByLength_iff {α : Type u} (xs ys : List α) :
    ys ∈ subsetsByLength xs ↔ ys.Sublist xs := by
  simp only [subsetsByLength, List.mem_flatMap, List.mem_range, mem_tsubsetsOfLen_iff]
  constructor
  · rintro ⟨_, _, _, hsub⟩; exact hsub
  · intro hsub
    exact ⟨ys.length, Nat.lt_succ_of_le hsub.length_le, rfl, hsub⟩

/-- Right-associated aggregation of a list of formulas with `op`, mapping `[] ↦ true` and
`[x] ↦ x` (`join_with_op/3`, `main.tex:750-753`). -/
@[expose] def joinWithOp {Atom : Type u} (op : AggregatorOp) :
    List (ExtFormula Atom) → ExtFormula Atom
  | [] => .verum
  | [x] => x
  | x :: y :: xs => op.apply x (joinWithOp op (y :: xs))

/-- `joinWithOp` of the empty list is `true`. -/
@[simp] theorem joinWithOp_nil {Atom : Type u} (op : AggregatorOp) :
    joinWithOp op ([] : List (ExtFormula Atom)) = .verum := rfl

/-- `joinWithOp` of a singleton list is its sole element. -/
@[simp] theorem joinWithOp_singleton {Atom : Type u} (op : AggregatorOp) (x : ExtFormula Atom) :
    joinWithOp op [x] = x := rfl

/-- `joinWithOp` on a list of length at least two right-associates `op.apply`. -/
@[simp] theorem joinWithOp_cons_cons {Atom : Type u} (op : AggregatorOp)
    (x y : ExtFormula Atom) (xs : List (ExtFormula Atom)) :
    joinWithOp op (x :: y :: xs) = op.apply x (joinWithOp op (y :: xs)) := rfl

/-- Nondeterministic aggregation (`join_with/3`, `main.tex:758-770`):
- for `->` and `<-`: selects every possible head element and forms `ys → head`;
- for `<->`: tries all permutations of the list;
- for `&` and `v`: builds the single right-associated chain `joinWithOp op xs`. -/
@[expose] def joinWith {Atom : Type u} (op : AggregatorOp)
    (xs : List (ExtFormula Atom)) : List (ExtFormula Atom) :=
  match op with
  | .imp | .revImp =>
    (listSelect xs).map fun p ↦ joinWithOp .imp (p.2 ++ [p.1])
  | .iff =>
    xs.permutations.map (joinWithOp .iff)
  | .and | .or =>
    [joinWithOp op xs]

/-- `joinWith` for conjunction. -/
@[simp] theorem joinWith_and {Atom : Type u} (xs : List (ExtFormula Atom)) :
    joinWith .and xs = [joinWithOp .and xs] := rfl

/-- `joinWith` for disjunction. -/
@[simp] theorem joinWith_or {Atom : Type u} (xs : List (ExtFormula Atom)) :
    joinWith .or xs = [joinWithOp .or xs] := rfl

/-- `joinWith` for implication. -/
@[simp] theorem joinWith_imp {Atom : Type u} (xs : List (ExtFormula Atom)) :
    joinWith .imp xs = (listSelect xs).map fun p ↦ joinWithOp .imp (p.2 ++ [p.1]) := rfl

/-- `joinWith` for inverse implication. -/
@[simp] theorem joinWith_revImp {Atom : Type u} (xs : List (ExtFormula Atom)) :
    joinWith .revImp xs = (listSelect xs).map fun p ↦ joinWithOp .imp (p.2 ++ [p.1]) := rfl

/-- `joinWith` for equivalence. -/
@[simp] theorem joinWith_iff {Atom : Type u} (xs : List (ExtFormula Atom)) :
    joinWith .iff xs = xs.permutations.map (joinWithOp .iff) := rfl

/-- All candidate assumptions before filtering by consistency and entailment. -/
@[expose] def protasisCandidates {Atom : Type u} [DecidableEq Atom]
    (op : AggregatorOp) (withNeg : Bool) (abducibles : Option (List Atom))
    (formula : ExtFormula Atom) : List (ExtFormula Atom) :=
  let abs := abduciblesOf formula abducibles
  let lits := markHypos withNeg abs
  ((subsetsByLength lits).flatMap (joinWith op)).eraseDups

/-- Membership characterization for `protasisCandidates`. -/
theorem mem_protasisCandidates_iff {Atom : Type u} [DecidableEq Atom]
    (op : AggregatorOp) (withNeg : Bool) (abducibles : Option (List Atom))
    (formula A : ExtFormula Atom) :
    A ∈ protasisCandidates op withNeg abducibles formula ↔
      ∃ ys, ys.Sublist (markHypos withNeg (abduciblesOf formula abducibles)) ∧
        A ∈ joinWith op ys := by
  simp only [protasisCandidates, List.mem_eraseDups, List.mem_flatMap, mem_subsetsByLength_iff]

/-- `protasisCandidates` is duplicate-free. -/
theorem nodup_protasisCandidates {Atom : Type u} [DecidableEq Atom]
    (op : AggregatorOp) (withNeg : Bool) (abducibles : Option (List Atom))
    (formula : ExtFormula Atom) :
    (protasisCandidates op withNeg abducibles formula).Nodup :=
  List.nodup_eraseDups _

/-- Protasis generator (`any_protasis/6`, `main.tex:721-727`, deduplicated as in `setof/3` on
`main.tex:787`): all consistent formulas `A` built from `abducibles` using `op` and `withNeg`
such that `A → formula` is provable under `prover`. -/
@[expose] def anyProtasis {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (op : AggregatorOp) (withNeg : Bool)
    (abducibles : Option (List Atom)) (formula : ExtFormula Atom) : List (ExtFormula Atom) :=
  (protasisCandidates op withNeg abducibles formula).filter fun A ↦
    !prover (.imp A .falsum) && prover (.imp A formula)

/-- `anyProtasis` is duplicate-free. -/
theorem nodup_anyProtasis {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (op : AggregatorOp) (withNeg : Bool)
    (abducibles : Option (List Atom)) (formula : ExtFormula Atom) :
    (anyProtasis prover op withNeg abducibles formula).Nodup :=
  List.Nodup.filter _ (nodup_protasisCandidates op withNeg abducibles formula)

/-- Exact membership characterization for `anyProtasis`. -/
theorem mem_anyProtasis_iff {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (op : AggregatorOp) (withNeg : Bool)
    (abducibles : Option (List Atom)) (formula A : ExtFormula Atom) :
    A ∈ anyProtasis prover op withNeg abducibles formula ↔
      A ∈ protasisCandidates op withNeg abducibles formula ∧
      prover (.imp A .falsum) = false ∧ prover (.imp A formula) = true := by
  simp [anyProtasis, Bool.and_eq_true]

/-! ### Section 3.2 Displayed Logical Equivalences (`main.tex:771-779`) -/

/-- Left-associative inverse implication chain `φ₀ ← φ₁ ← … ← φₙ` (`main.tex:773`), where
`φ ← ψ ≡ ψ → φ` (`main.tex:585, 602`). -/
@[expose] def revImpChain {Atom : Type u} :
    Proposition Atom → List (Proposition Atom) → Proposition Atom
  | head, [] => head
  | head, φ :: φs => revImpChain (.imp φ head) φs

/-- Right-associative implication chain `φₙ → … → φ₁ → φ₀` (`main.tex:777`). -/
@[expose] def impChain {Atom : Type u} :
    List (Proposition Atom) → Proposition Atom → Proposition Atom
  | [], head => head
  | φ :: φs, head => .imp φ (impChain φs head)

/-- Right-associative conjunction chain `φ₁ ∧ … ∧ φₙ` (with empty conjunction `⊤`). -/
@[expose] def andChain {Atom : Type u} : List (Proposition Atom) → Proposition Atom
  | [] => .verum
  | [φ] => φ
  | φ :: ψ :: φs => .and φ (andChain (ψ :: φs))

/-- Right-associative disjunction chain `φ₁ ∨ … ∨ φₙ` (with empty disjunction `⊥`). -/
@[expose] def orChain {Atom : Type u} : List (Proposition Atom) → Proposition Atom
  | [] => .falsum
  | [φ] => φ
  | φ :: ψ :: φs => .or φ (orChain (ψ :: φs))

private theorem deriv_imp_ctx_iff {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A B : Proposition Atom} :
    DerivableIn (ND T) (Γ ⊢ .imp A B) ↔ DerivableIn (ND T) (insert A Γ ⊢ B) := by
  constructor
  · intro h
    exact deriv_imp_elim (derivableIn_weaken_ctx h (Finset.subset_insert _ _))
      (deriv_ass (Finset.mem_insert_self _ _))
  · exact deriv_imp_intro

private theorem deriv_impChain_iff {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} (Γ : Ctx Atom) (args : List (Proposition Atom))
    (head : Proposition Atom) :
    DerivableIn (ND T) (Γ ⊢ impChain args head) ↔
      DerivableIn (ND T) ((args.toFinset ∪ Γ) ⊢ head) := by
  induction args generalizing Γ with
  | nil => simp [impChain]
  | cons a as ih =>
    simp only [impChain, List.toFinset_cons, Finset.insert_union]
    rw [deriv_imp_ctx_iff, ih (insert a Γ)]
    have heq : as.toFinset ∪ insert a Γ = insert a (as.toFinset ∪ Γ) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [heq]

private theorem deriv_andChain_mem {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {args : List (Proposition Atom)}
    (h : DerivableIn (ND T) (Γ ⊢ andChain args)) :
    ∀ φ ∈ args, DerivableIn (ND T) (Γ ⊢ φ) := by
  induction args with
  | nil => intro _ hmem; simp at hmem
  | cons a as ih =>
    cases as with
    | nil =>
      intro φ hφ
      simp only [List.mem_singleton] at hφ
      subst hφ
      exact h
    | cons b bs =>
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hmem
      · exact deriv_and_elim₁ h
      · exact ih (deriv_and_elim₂ h) φ hmem

private theorem deriv_andChain_intro {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {args : List (Proposition Atom)}
    (h : ∀ φ ∈ args, DerivableIn (ND T) (Γ ⊢ φ)) :
    DerivableIn (ND T) (Γ ⊢ andChain args) := by
  induction args with
  | nil => exact derivableIn_weaken_ctx derivableIn_top (Finset.empty_subset _)
  | cons a as ih =>
    cases as with
    | nil => exact h a List.mem_cons_self
    | cons b bs =>
      exact deriv_and_intro (h a List.mem_cons_self)
        (ih fun φ hφ ↦ h φ (List.mem_cons_of_mem _ hφ))

/-- Displayed equivalence 2 of Section 3.2 (`main.tex:777`):
`φₙ → φₙ₋₁ → … → φ₁ → φ₀ ≡ (φₙ ∧ … ∧ φ₁) → φ₀`, holding in every intuitionistic or classical
theory `T` (including both `IPL` and `CPL`). -/
theorem impChain_equiv_and_imp {Atom : Type u} [DecidableEq Atom]
    (T : Set (Proposition Atom)) (args : List (Proposition Atom)) (head : Proposition Atom) :
    Equiv T (impChain args head) (.imp (andChain args) head) := by
  rw [equiv_iff]
  constructor
  · apply deriv_imp_intro
    have hmem : ∀ φ ∈ args, DerivableIn (ND T)
        (insert (andChain args) {impChain args head} ⊢ φ) :=
      deriv_andChain_mem (deriv_ass (Finset.mem_insert_self _ _))
    have himp : DerivableIn (ND T)
        ((args.toFinset ∪ insert (andChain args) {impChain args head}) ⊢ head) :=
      (deriv_impChain_iff _ args head).mp
        (deriv_ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hcomm : args.toFinset ∪ insert (andChain args) {impChain args head} =
        insert (andChain args) {impChain args head} ∪ args.toFinset := Finset.union_comm _ _
    rw [hcomm] at himp
    exact derivableIn_cut_away (fun A hA ↦ hmem A (List.mem_toFinset.mp hA)) himp
  · rw [deriv_impChain_iff]
    have hand : DerivableIn (ND T)
        ((args.toFinset ∪ {.imp (andChain args) head}) ⊢ andChain args) :=
      deriv_andChain_intro fun φ hφ ↦
        deriv_ass (Finset.mem_union_left _ (List.mem_toFinset.mpr hφ))
    exact deriv_imp_elim (deriv_ass (Finset.mem_union_right _ (Finset.mem_singleton_self _))) hand

private theorem revImpChain_eq_impChain_reverse {Atom : Type u}
    (head : Proposition Atom) (args : List (Proposition Atom)) :
    revImpChain head args = impChain args.reverse head := by
  induction args generalizing head with
  | nil => rfl
  | cons a as ih =>
    simp only [revImpChain, List.reverse_cons, ih]
    clear ih
    induction as.reverse with
    | nil => rfl
    | cons b bs ihb => simp [impChain, ihb]

/-- Antecedent permutation invariance (`main.tex:756, 771`): permuting the antecedents of an
implication chain preserves provable equivalence in every theory `T`. -/
theorem impChain_perm_equiv {Atom : Type u} [DecidableEq Atom]
    (T : Set (Proposition Atom)) {args₁ args₂ : List (Proposition Atom)}
    (hperm : args₁.Perm args₂) (head : Proposition Atom) :
    Equiv T (impChain args₁ head) (impChain args₂ head) := by
  have hfin : args₁.toFinset = args₂.toFinset := by
    ext x; simp [hperm.mem_iff]
  rw [equiv_iff]
  constructor
  · rw [deriv_impChain_iff, ← hfin, ← deriv_impChain_iff]
    exact deriv_ass (Finset.mem_singleton_self _)
  · rw [deriv_impChain_iff, hfin, ← deriv_impChain_iff]
    exact deriv_ass (Finset.mem_singleton_self _)

/-- Permutation invariance of conjunction chains (`main.tex:767`). -/
theorem andChain_perm_equiv {Atom : Type u} [DecidableEq Atom]
    (T : Set (Proposition Atom)) {args₁ args₂ : List (Proposition Atom)}
    (hperm : args₁.Perm args₂) :
    Equiv T (andChain args₁) (andChain args₂) := by
  rw [equiv_iff]
  constructor
  · exact deriv_andChain_intro fun φ hφ ↦
      deriv_andChain_mem (deriv_ass (Finset.mem_singleton_self _)) φ (hperm.mem_iff.mpr hφ)
  · exact deriv_andChain_intro fun φ hφ ↦
      deriv_andChain_mem (deriv_ass (Finset.mem_singleton_self _)) φ (hperm.mem_iff.mp hφ)

/-- Displayed equivalence 1 of Section 3.2 (`main.tex:773`):
`φ₀ ← φ₁ ← … ← φₙ ≡ φ₀ ← (φ₁ ∧ … ∧ φₙ)` (equivalently `(φ₁ ∧ … ∧ φₙ) → φ₀`), holding in every
intuitionistic or classical theory `T` (including both `IPL` and `CPL`). -/
theorem revImpChain_equiv_and_revImp {Atom : Type u} [DecidableEq Atom]
    (T : Set (Proposition Atom)) (head : Proposition Atom) (args : List (Proposition Atom)) :
    Equiv T (revImpChain head args) (.imp (andChain args) head) := by
  rw [revImpChain_eq_impChain_reverse]
  exact (NaturalDeduction.propositionSetoid T).iseqv.trans
    (impChain_perm_equiv T (List.reverse_perm args) head)
    (impChain_equiv_and_imp T args head)

private theorem deriv_orChain_intro_of_mem {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {args : List (Proposition Atom)}
    {φ : Proposition Atom}
    (hφ : φ ∈ args) (h : DerivableIn (ND T) (Γ ⊢ φ)) :
    DerivableIn (ND T) (Γ ⊢ orChain args) := by
  induction args with
  | nil => simp at hφ
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.mem_singleton] at hφ
      subst hφ
      exact h
    | cons b bs =>
      rcases List.mem_cons.mp hφ with rfl | hmem
      · exact deriv_or_intro₁ h
      · exact deriv_or_intro₂ (ih hmem)

private theorem deriv_orChain_elim {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {args : List (Proposition Atom)}
    {C : Proposition Atom} (hor : DerivableIn (ND T) (Γ ⊢ orChain args))
    (hcases : ∀ φ ∈ args, DerivableIn (ND T) (insert φ Γ ⊢ C)) :
    DerivableIn (ND T) (Γ ⊢ C) := by
  induction args generalizing Γ with
  | nil => exact deriv_efq C hor
  | cons a as ih =>
    cases as with
    | nil => exact deriv_cut_single hor (hcases a List.mem_cons_self)
    | cons b bs =>
      exact deriv_or_elim hor
        (hcases a List.mem_cons_self)
        (ih (deriv_ass (Finset.mem_insert_self _ _)) fun φ hφ ↦
          derivableIn_weaken_ctx (hcases φ (List.mem_cons_of_mem _ hφ))
            (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))

/-- Permutation invariance of disjunction chains (`main.tex:767`). -/
theorem orChain_perm_equiv {Atom : Type u} [DecidableEq Atom]
    (T : Set (Proposition Atom)) {args₁ args₂ : List (Proposition Atom)}
    (hperm : args₁.Perm args₂) :
    Equiv T (orChain args₁) (orChain args₂) := by
  rw [equiv_iff]
  constructor
  · exact deriv_orChain_elim (deriv_ass (Finset.mem_singleton_self _)) fun φ hφ ↦
      deriv_orChain_intro_of_mem (hperm.mem_iff.mp hφ) (deriv_ass (Finset.mem_insert_self _ _))
  · exact deriv_orChain_elim (deriv_ass (Finset.mem_singleton_self _)) fun φ hφ ↦
      deriv_orChain_intro_of_mem (hperm.mem_iff.mpr hφ) (deriv_ass (Finset.mem_insert_self _ _))

/-! ### Lindenbaum–Tarski Heyting Algebra of `IPL` (Section 1, `main.tex:511`) -/

/-- The Lindenbaum–Tarski algebra of intuitionistic propositional logic (`IPL`), whose elements
are `Proposition Atom` modulo intuitionistic provable equivalence (`main.tex:511`). -/
@[ext] structure LindenbaumAlgebra (Atom : Type u) [DecidableEq Atom] : Type u where
  /-- Underlying equivalence class in `Quotient (propositionSetoid (IPL Atom))`. -/
  toQuot : Quotient (NaturalDeduction.propositionSetoid (IPL Atom))

/-- Canonical quotient map from `Proposition Atom` into `LindenbaumAlgebra Atom`. -/
def LindenbaumAlgebra.mkProp {Atom : Type u} [DecidableEq Atom] (φ : Proposition Atom) :
    LindenbaumAlgebra Atom :=
  ⟨Quotient.mk (NaturalDeduction.propositionSetoid (IPL Atom)) φ⟩

/-- `LindenbaumAlgebra Atom` forms a canonical Mathlib `HeytingAlgebra` ordered by intuitionistic
implication (`main.tex:511`). -/
instance instHeytingAlgebraLindenbaum {Atom : Type u} [DecidableEq Atom] :
    HeytingAlgebra (LindenbaumAlgebra Atom) where
  le a b :=
    Quotient.liftOn₂ a.toQuot b.toQuot (fun φ ψ ↦ DerivableIn (ND (IPL Atom)) ({φ} ⊢ ψ))
      fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
        have hφ : Equiv (IPL Atom) φ₁ φ₂ := h₁
        have hψ : Equiv (IPL Atom) ψ₁ ψ₂ := h₂
        apply propext
        constructor
        · intro d
          have d1 : DerivableIn (ND (IPL Atom)) ({φ₂} ⊢ ψ₁) :=
            deriv_cut_single hφ.mpr
              (derivableIn_weaken_ctx d
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
          exact deriv_cut_single d1
            (derivableIn_weaken_ctx hψ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
        · intro d
          have d1 : DerivableIn (ND (IPL Atom)) ({φ₁} ⊢ ψ₂) :=
            deriv_cut_single hφ.mp
              (derivableIn_weaken_ctx d
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
          exact deriv_cut_single d1
            (derivableIn_weaken_ctx hψ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  lt a b :=
    Quotient.liftOn₂ a.toQuot b.toQuot (fun φ ψ ↦ DerivableIn (ND (IPL Atom)) ({φ} ⊢ ψ))
      (fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
        have hφ : Equiv (IPL Atom) φ₁ φ₂ := h₁
        have hψ : Equiv (IPL Atom) ψ₁ ψ₂ := h₂
        apply propext
        constructor
        · intro d
          have d1 := deriv_cut_single hφ.mpr
            (derivableIn_weaken_ctx d
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
          exact deriv_cut_single d1
            (derivableIn_weaken_ctx hψ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
        · intro d
          have d1 := deriv_cut_single hφ.mp
            (derivableIn_weaken_ctx d
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
          exact deriv_cut_single d1
            (derivableIn_weaken_ctx hψ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))) ∧
    ¬Quotient.liftOn₂ b.toQuot a.toQuot (fun φ ψ ↦ DerivableIn (ND (IPL Atom)) ({φ} ⊢ ψ))
      (fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
        have hφ : Equiv (IPL Atom) φ₁ φ₂ := h₁
        have hψ : Equiv (IPL Atom) ψ₁ ψ₂ := h₂
        apply propext
        constructor
        · intro d
          have d1 := deriv_cut_single hφ.mpr
            (derivableIn_weaken_ctx d
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
          exact deriv_cut_single d1
            (derivableIn_weaken_ctx hψ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
        · intro d
          have d1 := deriv_cut_single hφ.mp
            (derivableIn_weaken_ctx d
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
          exact deriv_cut_single d1
            (derivableIn_weaken_ctx hψ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
  le_refl := by
    rintro ⟨a⟩; induction a using Quotient.ind
    exact deriv_ass (Finset.mem_singleton_self _)
  le_trans := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ hab hbc
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact deriv_cut_single hab
      (derivableIn_weaken_ctx hbc
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ hab hba
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact congrArg LindenbaumAlgebra.mk (Quotient.sound (equiv_iff.mpr ⟨hab, hba⟩))
  sup a b :=
    ⟨Quotient.liftOn₂ a.toQuot b.toQuot (fun φ ψ ↦ Quotient.mk _ (.or φ ψ))
      fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
        apply Quotient.sound
        change Equiv (IPL Atom) (.or φ₁ ψ₁) (.or φ₂ ψ₂)
        have hφ : Equiv (IPL Atom) φ₁ φ₂ := h₁
        have hψ : Equiv (IPL Atom) ψ₁ ψ₂ := h₂
        rw [equiv_iff]
        refine ⟨deriv_or_elim (deriv_ass (Finset.mem_singleton_self _))
            (deriv_or_intro₁ (derivableIn_weaken_ctx hφ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
            (deriv_or_intro₂ (derivableIn_weaken_ctx hψ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))),
          deriv_or_elim (deriv_ass (Finset.mem_singleton_self _))
            (deriv_or_intro₁ (derivableIn_weaken_ctx hφ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
            (deriv_or_intro₂ (derivableIn_weaken_ctx hψ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))⟩⟩
  le_sup_left := by
    rintro ⟨a⟩ ⟨b⟩; induction a using Quotient.ind; induction b using Quotient.ind
    exact deriv_or_intro₁ (deriv_ass (Finset.mem_singleton_self _))
  le_sup_right := by
    rintro ⟨a⟩ ⟨b⟩; induction a using Quotient.ind; induction b using Quotient.ind
    exact deriv_or_intro₂ (deriv_ass (Finset.mem_singleton_self _))
  sup_le := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ hac hbc
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact deriv_or_elim (deriv_ass (Finset.mem_singleton_self _))
      (derivableIn_weaken_ctx hac (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
      (derivableIn_weaken_ctx hbc (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  inf a b :=
    ⟨Quotient.liftOn₂ a.toQuot b.toQuot (fun φ ψ ↦ Quotient.mk _ (.and φ ψ))
      fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
        apply Quotient.sound
        change Equiv (IPL Atom) (.and φ₁ ψ₁) (.and φ₂ ψ₂)
        have hφ : Equiv (IPL Atom) φ₁ φ₂ := h₁
        have hψ : Equiv (IPL Atom) ψ₁ ψ₂ := h₂
        rw [equiv_iff]
        refine ⟨deriv_and_intro
          (deriv_cut_single (deriv_and_elim₁ (deriv_ass (Finset.mem_singleton_self _)))
            (derivableIn_weaken_ctx hφ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
          (deriv_cut_single (deriv_and_elim₂ (deriv_ass (Finset.mem_singleton_self _)))
            (derivableIn_weaken_ctx hψ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))),
          deriv_and_intro
          (deriv_cut_single (deriv_and_elim₁ (deriv_ass (Finset.mem_singleton_self _)))
            (derivableIn_weaken_ctx hφ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
          (deriv_cut_single (deriv_and_elim₂ (deriv_ass (Finset.mem_singleton_self _)))
            (derivableIn_weaken_ctx hψ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))⟩⟩
  inf_le_left := by
    rintro ⟨a⟩ ⟨b⟩; induction a using Quotient.ind; induction b using Quotient.ind
    exact deriv_and_elim₁ (deriv_ass (Finset.mem_singleton_self _))
  inf_le_right := by
    rintro ⟨a⟩ ⟨b⟩; induction a using Quotient.ind; induction b using Quotient.ind
    exact deriv_and_elim₂ (deriv_ass (Finset.mem_singleton_self _))
  le_inf := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ hab hac
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact deriv_and_intro hab hac
  top := LindenbaumAlgebra.mkProp .verum
  le_top := by
    rintro ⟨a⟩; induction a using Quotient.ind
    exact derivableIn_weaken_ctx derivableIn_top (Finset.empty_subset _)
  bot := LindenbaumAlgebra.mkProp .falsum
  bot_le := by
    rintro ⟨a⟩; induction a using Quotient.ind
    exact deriv_efq _ (deriv_ass (Finset.mem_singleton_self _))
  himp a b :=
    ⟨Quotient.liftOn₂ a.toQuot b.toQuot (fun φ ψ ↦ Quotient.mk _ (.imp φ ψ))
      fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
        apply Quotient.sound
        change Equiv (IPL Atom) (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)
        have hφ : Equiv (IPL Atom) φ₁ φ₂ := h₁
        have hψ : Equiv (IPL Atom) ψ₁ ψ₂ := h₂
        rw [equiv_iff]
        refine ⟨deriv_imp_intro (deriv_cut_single
            (deriv_mp_mem (A := φ₁)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (derivableIn_weaken_ctx hφ.mpr
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
            (derivableIn_weaken_ctx hψ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))),
          deriv_imp_intro (deriv_cut_single
            (deriv_mp_mem (A := φ₂)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (derivableIn_weaken_ctx hφ.mp
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
            (derivableIn_weaken_ctx hψ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))⟩⟩
  le_himp_iff := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    induction c using Quotient.ind with | _ c =>
    constructor
    · intro h
      have h1 : DerivableIn (ND (IPL Atom)) ({.and a b} ⊢ .imp b c) :=
        deriv_cut_single (deriv_and_elim₁ (deriv_ass (Finset.mem_singleton_self _)))
          (derivableIn_weaken_ctx h
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
      exact deriv_imp_elim h1 (deriv_and_elim₂ (deriv_ass (Finset.mem_singleton_self _)))
    · intro h
      apply deriv_imp_intro
      have hand : DerivableIn (ND (IPL Atom)) (insert b {a} ⊢ .and a b) := deriv_and_intro
        (deriv_ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (deriv_ass (Finset.mem_insert_self _ _))
      exact deriv_cut_single hand
        (derivableIn_weaken_ctx h (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  compl a :=
    ⟨Quotient.liftOn₂ a.toQuot (LindenbaumAlgebra.mkProp .falsum).toQuot
      (fun φ ψ ↦ Quotient.mk _ (.imp φ ψ))
      fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
        apply Quotient.sound
        change Equiv (IPL Atom) (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)
        have hφ : Equiv (IPL Atom) φ₁ φ₂ := h₁
        have hψ : Equiv (IPL Atom) ψ₁ ψ₂ := h₂
        rw [equiv_iff]
        refine ⟨deriv_imp_intro (deriv_cut_single
            (deriv_mp_mem (A := φ₁)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (derivableIn_weaken_ctx hφ.mpr
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
            (derivableIn_weaken_ctx hψ.mp
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))),
          deriv_imp_intro (deriv_cut_single
            (deriv_mp_mem (A := φ₂)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (derivableIn_weaken_ctx hφ.mp
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
            (derivableIn_weaken_ctx hψ.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))⟩⟩
  himp_bot _ := rfl

/-- Order characterization in `LindenbaumAlgebra`: `mkProp φ ≤ mkProp ψ` iff `φ → ψ` is an
intuitionistic theorem. -/
theorem lindenbaum_le_iff {Atom : Type u} [DecidableEq Atom] (φ ψ : Proposition Atom) :
    LindenbaumAlgebra.mkProp φ ≤ LindenbaumAlgebra.mkProp ψ ↔
      DerivableIn (ND₁ (IPL Atom)) (Proposition.imp φ ψ) := by
  change DerivableIn (ND (IPL Atom)) ({φ} ⊢ ψ) ↔ _
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty, deriv_imp_ctx_iff]
  rfl

/-! ### Section 3.3–3.4: Weakest Protasis, Order Properties, and Abductive Explanation -/

/-- Strict weakness order (`weaker_with/3`, `main.tex:802`): `P` is strictly weaker than `Q`
under `prover` iff `Q → P` is provable and `P → Q` is not. -/
@[expose] def weakerWith {Atom : Type u} (prover : ExtFormula Atom → Bool)
    (P Q : ExtFormula Atom) : Bool :=
  !prover (.imp P Q) && prover (.imp Q P)

/-- Boolean truth characterization of `weakerWith`. -/
theorem weakerWith_eq_true_iff {Atom : Type u} (prover : ExtFormula Atom → Bool)
    (P Q : ExtFormula Atom) :
    weakerWith prover P Q = true ↔ prover (.imp P Q) = false ∧ prover (.imp Q P) = true := by
  simp [weakerWith, Bool.and_eq_true]

/-- Boolean falsity characterization of `weakerWith`. -/
theorem weakerWith_eq_false_iff {Atom : Type u} (prover : ExtFormula Atom → Bool)
    (P Q : ExtFormula Atom) :
    weakerWith prover P Q = false ↔ prover (.imp P Q) = true ∨ prover (.imp Q P) = false := by
  cases h1 : prover (.imp P Q) <;> cases h2 : prover (.imp Q P) <;> simp [weakerWith, h1, h2]

/-- Minimal-strength (weakest) elements of a list `Gs` (`weakest_with/3`, `main.tex:794-798`):
returns `[true]` if `true ∈ Gs`, and otherwise every `G ∈ Gs` for which no `Other ∈ Gs` is
strictly weaker than `G`. -/
@[expose] def weakestWith {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (Gs : List (ExtFormula Atom)) : List (ExtFormula Atom) :=
  if .verum ∈ Gs then [.verum]
  else Gs.filter fun G ↦ !Gs.any fun other ↦ weakerWith prover other G

/-- When `true ∈ Gs`, `weakestWith prover Gs` returns `[true]`. -/
theorem weakestWith_of_mem_verum {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) {Gs : List (ExtFormula Atom)} (h : .verum ∈ Gs) :
    weakestWith prover Gs = [.verum] := by
  simp [weakestWith, h]

/-- `weakestWith` preserves duplicate-freeness. -/
theorem nodup_weakestWith {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) {Gs : List (ExtFormula Atom)} (hnd : Gs.Nodup) :
    (weakestWith prover Gs).Nodup := by
  by_cases h : .verum ∈ Gs
  · simp [weakestWith, h]
  · simp only [weakestWith, h, ↓reduceIte]
    exact List.Nodup.filter _ hnd

/-- Membership characterization of `weakestWith` when `true ∉ Gs`. -/
theorem mem_weakestWith_iff_of_not_mem_verum {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) {Gs : List (ExtFormula Atom)} (h : .verum ∉ Gs)
    (G : ExtFormula Atom) :
    G ∈ weakestWith prover Gs ↔ G ∈ Gs ∧ ∀ other ∈ Gs, weakerWith prover other G = false := by
  simp only [weakestWith, h, ↓reduceIte, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.any_eq_true, not_exists, not_and]

private theorem filter_eq_singleton_of_nodup_aux {α : Type u} [DecidableEq α]
    {L : List α} {a : α} {p : α → Bool}
    (hnd : L.Nodup) (hmem : a ∈ L) (hp : ∀ x ∈ L, p x = decide (x = a)) :
    L.filter p = [a] := by
  induction L with
  | nil => simp at hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, hp x List.mem_cons_self]
    rcases List.mem_cons.mp hmem with rfl | hxs
    · simp only [decide_true, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro y hy
      rw [hp y (List.mem_cons_of_mem _ hy)]
      simp [show y ≠ a from fun h ↦ hnd.1 (h ▸ hy)]
    · have hne : x ≠ a := fun h ↦ hnd.1 (h ▸ hxs)
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hxs (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy))

/-- Unique-weakest characterization for `weakestWith`: if `Gs` is duplicate-free, excludes `true`,
and `W ∈ Gs` is implied by every `X ∈ Gs` while implying no `X ≠ W` in `Gs`, then
`weakestWith prover Gs = [W]`. -/
theorem weakestWith_eq_singleton {Atom : Type u} [DecidableEq Atom]
    {prover : ExtFormula Atom → Bool} {Gs : List (ExtFormula Atom)} {W : ExtFormula Atom}
    (hnd : Gs.Nodup) (hnoVerum : .verum ∉ Gs) (hW : W ∈ Gs)
    (hdom : ∀ X ∈ Gs, prover (.imp X W) = true)
    (hstrict : ∀ X ∈ Gs, X ≠ W → prover (.imp W X) = false) :
    weakestWith prover Gs = [W] := by
  simp only [weakestWith, hnoVerum, ↓reduceIte]
  refine filter_eq_singleton_of_nodup_aux hnd hW fun X hX ↦ ?_
  by_cases hEq : X = W
  · subst hEq
    simp only [decide_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
      not_exists, not_and]
    intro other hother hweak
    rw [weakerWith_eq_true_iff] at hweak
    rw [hdom other hother] at hweak
    exact Bool.noConfusion hweak.1
  · simp only [hEq, decide_false, Bool.not_eq_false', List.any_eq_true]
    exact ⟨W, hW, (weakerWith_eq_true_iff _ _ _).mpr ⟨hstrict X hX hEq, hdom X hX⟩⟩

/-- Weakest protasis synthesis (`weakest_protasis/6`, `main.tex:786-790`). -/
@[expose] def weakestProtasis {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (op : AggregatorOp) (withNeg : Bool)
    (abducibles : Option (List Atom)) (formula : ExtFormula Atom) : List (ExtFormula Atom) :=
  weakestWith prover (anyProtasis prover op withNeg abducibles formula)

/-- Unique-weakest characterization for `weakestProtasis`. -/
theorem weakestProtasis_eq_singleton {Atom : Type u} [DecidableEq Atom]
    {prover : ExtFormula Atom → Bool} {op : AggregatorOp} {withNeg : Bool}
    {abducibles : Option (List Atom)} {formula W : ExtFormula Atom}
    (hnoVerum : .verum ∉ anyProtasis prover op withNeg abducibles formula)
    (hW : W ∈ anyProtasis prover op withNeg abducibles formula)
    (hdom : ∀ X ∈ anyProtasis prover op withNeg abducibles formula, prover (.imp X W) = true)
    (hstrict : ∀ X ∈ anyProtasis prover op withNeg abducibles formula,
      X ≠ W → prover (.imp W X) = false) :
    weakestProtasis prover op withNeg abducibles formula = [W] :=
  weakestWith_eq_singleton (nodup_anyProtasis prover op withNeg abducibles formula)
    hnoVerum hW hdom hstrict

/-- Abductive explanation generator with knowledge base `prog`, integrity constraints `ic`, and
goal `goal` (`explain_with/6`, `main.tex:881-885`). -/
@[expose] def explainWith {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (abducibles : Option (List Atom))
    (prog ic goal : ExtFormula Atom) : List (ExtFormula Atom) :=
  (anyProtasis prover .and true abducibles (.imp prog goal)).filter fun expl ↦
    prover (.imp (.and expl prog) goal) &&
    prover (.imp (.and expl prog) ic) &&
    !prover (.imp (.and expl prog) .falsum)

/-- A Boolean prover `prover` is sound and complete for a propositional theory `T` if it decides
`DerivableIn (ND₁ T)` on translated extended formulas. -/
def IsDeductiveProver {Atom : Type u} [DecidableEq Atom]
    (T : Set (Proposition Atom)) (prover : ExtFormula Atom → Bool) : Prop :=
  ∀ F : ExtFormula Atom, prover F = true ↔ DerivableIn (ND₁ T) F.toProposition

/-- Semantic characterization of `IsDeductiveProver`. -/
theorem IsDeductiveProver.eq_true_iff {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) (F : ExtFormula Atom) :
    prover F = true ↔ DerivableIn (ND₁ T) F.toProposition :=
  hp F

/-- `iprover` is a deductive prover for `IPL Atom`. -/
theorem isDeductiveProver_iprover {Atom : Type u} [DecidableEq Atom] :
    IsDeductiveProver (IPL Atom) (iprover (Atom := Atom)) :=
  iprover_eq_true_iff

/-- `cprover` is a deductive prover for `CPL Atom`. -/
theorem isDeductiveProver_cprover {Atom : Type u} [DecidableEq Atom] :
    IsDeductiveProver (CPL Atom) (cprover (Atom := Atom)) :=
  cprover_eq_true_iff

/-- Connection between `weakerWith iprover` and strict order `<` in the Lindenbaum–Tarski
`HeytingAlgebra` (`main.tex:511, 802`). -/
theorem weakerWith_iprover_iff_lindenbaum_lt {Atom : Type u} [DecidableEq Atom]
    (P Q : ExtFormula Atom) :
    weakerWith iprover P Q = true ↔
      LindenbaumAlgebra.mkProp Q.toProposition < LindenbaumAlgebra.mkProp P.toProposition := by
  simp only [weakerWith, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    iprover_eq_true_iff, ExtFormula.toProposition_imp, lt_iff_le_not_ge, lindenbaum_le_iff]
  exact and_comm

private theorem deductive_imp_refl {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) (P : ExtFormula Atom) :
    prover (.imp P P) = true := by
  rw [hp, derivableIn_nd₁_iff_derivableIn_nd_empty]
  exact deriv_imp_intro (deriv_ass (Finset.mem_insert_self _ _))

/-- Transitivity of provable implication under any deductive prover (`main.tex:1049`):
if `W → F` and `S → W` are provable, then `S → F` is provable. -/
theorem protasis_trans_of_stronger {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) {S W F : ExtFormula Atom}
    (hSW : prover (.imp S W) = true) (hWF : prover (.imp W F) = true) :
    prover (.imp S F) = true := by
  rw [hp, derivableIn_nd₁_iff_derivableIn_nd_empty] at hSW hWF ⊢
  apply deriv_imp_intro
  have hW : DerivableIn (ND T) (insert S.toProposition ∅ ⊢ W.toProposition) :=
    deriv_imp_elim (derivableIn_weaken_ctx hSW (Finset.empty_subset _))
      (deriv_ass (Finset.mem_insert_self _ _))
  exact deriv_imp_elim (derivableIn_weaken_ctx hWF (Finset.empty_subset _)) hW

/-- `weakerWith prover` is irreflexive for any deductive prover. -/
theorem weakerWith_irrefl {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) (P : ExtFormula Atom) :
    weakerWith prover P P = false := by
  simp [weakerWith, deductive_imp_refl hp P]

/-- `weakerWith prover` is asymmetric for any Boolean prover. -/
theorem weakerWith_asymm {Atom : Type u}
    {prover : ExtFormula Atom → Bool}
    {P Q : ExtFormula Atom} (h : weakerWith prover P Q = true) :
    weakerWith prover Q P = false := by
  simp only [weakerWith, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [weakerWith, h.2]

/-- `weakerWith prover` is transitive for any deductive prover (forming a strict partial order,
`main.tex:783, 800-803`). -/
theorem weakerWith_trans {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) {P Q R : ExtFormula Atom}
    (hPQ : weakerWith prover P Q = true) (hQR : weakerWith prover Q R = true) :
    weakerWith prover P R = true := by
  simp only [weakerWith, Bool.and_eq_true, Bool.not_eq_true'] at hPQ hQR ⊢
  refine ⟨?_, protasis_trans_of_stronger hp hQR.2 hPQ.2⟩
  cases hPR : prover (.imp P R)
  · rfl
  · exfalso
    have hPQ' := protasis_trans_of_stronger hp hPR hQR.2
    rw [hPQ.1] at hPQ'
    exact Bool.noConfusion hPQ'

private theorem length_filter_le_of_imp {α : Type u} {p q : α → Bool} {L : List α}
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have htl := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a <;> simp <;> omega
    · have hq := h a List.mem_cons_self hp
      simp [hq]; omega

private theorem length_filter_lt_of_imp_of_exists {α : Type u} {p q : α → Bool} {L : List α}
    (h : ∀ x ∈ L, p x = true → q x = true)
    (hex : ∃ x ∈ L, q x = true ∧ p x = false) :
    (L.filter p).length < (L.filter q).length := by
  induction L with
  | nil => obtain ⟨_, hmem, _⟩ := hex; simp at hmem
  | cons a as ih =>
    have htl : ∀ x ∈ as, p x = true → q x = true := fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    obtain ⟨z, hz, hqz, hpz⟩ := hex
    rcases List.mem_cons.mp hz with rfl | hzas
    · have hle := length_filter_le_of_imp htl
      simp only [List.filter_cons, hqz, hpz, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hlt := ih htl ⟨z, hzas, hqz, hpz⟩
      simp only [List.filter_cons]
      cases hp : p a
      · cases hq : q a <;> simp <;> omega
      · have hq := h a List.mem_cons_self hp
        simp [hq]; omega

/-- Every element `A ∈ Gs` is dominated (implied) by some weakest element
`W ∈ weakestWith prover Gs` under any deductive prover (in particular `weakestWith prover Gs` is
nonempty whenever `Gs ≠ []`). -/
theorem exists_weakestWith_implied_by {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) {Gs : List (ExtFormula Atom)} {A : ExtFormula Atom}
    (hA : A ∈ Gs) :
    ∃ W ∈ weakestWith prover Gs, prover (.imp A W) = true := by
  by_cases htop : .verum ∈ Gs
  · refine ⟨.verum, by simp [weakestWith, htop], ?_⟩
    rw [hp, derivableIn_nd₁_iff_derivableIn_nd_empty]
    exact deriv_imp_intro (derivableIn_weaken_ctx derivableIn_top (Finset.empty_subset _))
  · let weakerCount (X : ExtFormula Atom) : ℕ :=
      (Gs.filter fun Y ↦ weakerWith prover Y X).length
    suffices ∀ (k : ℕ) (X : ExtFormula Atom), X ∈ Gs → weakerCount X ≤ k →
        ∃ W ∈ weakestWith prover Gs, prover (.imp X W) = true from
      this (weakerCount A) A hA le_rfl
    intro k
    induction k with
    | zero =>
      intro X hX hcnt
      have hnone : Gs.any (fun Y ↦ weakerWith prover Y X) = false := by
        cases h : Gs.any (fun Y ↦ weakerWith prover Y X)
        · rfl
        · exfalso
          obtain ⟨Y, hYGs, hYX⟩ := List.any_eq_true.mp h
          have hmem : Y ∈ Gs.filter (fun Z ↦ weakerWith prover Z X) :=
            List.mem_filter.mpr ⟨hYGs, hYX⟩
          have hpos : 0 < weakerCount X := List.length_pos_of_mem hmem
          omega
      refine ⟨X, ?_, deductive_imp_refl hp X⟩
      simp [weakestWith, htop, hX, hnone]
    | succ k ih =>
      intro X hX hcnt
      by_cases hany : Gs.any (fun Y ↦ weakerWith prover Y X) = true
      · obtain ⟨Y, hYGs, hYX⟩ := List.any_eq_true.mp hany
        have hlt : weakerCount Y < weakerCount X :=
          length_filter_lt_of_imp_of_exists
            (fun Z _ hZY ↦ weakerWith_trans hp hZY hYX)
            ⟨Y, hYGs, hYX, weakerWith_irrefl hp Y⟩
        obtain ⟨W, hW, hYW⟩ := ih Y hYGs (by omega)
        have hXY : prover (.imp X Y) = true := by
          simp only [weakerWith, Bool.and_eq_true] at hYX
          exact hYX.2
        exact ⟨W, hW, protasis_trans_of_stronger hp hXY hYW⟩
      · refine ⟨X, ?_, deductive_imp_refl hp X⟩
        have hfalse : Gs.any (fun Y ↦ weakerWith prover Y X) = false :=
          Bool.eq_false_iff.mpr hany
        simp [weakestWith, htop, hX, hfalse]

/-- Contradiction impossibility theorem (`main.tex:837-850`): if `F` is refutable (`F → ⊥` is a
theorem of `T`), then NO consistent protasis exists for `F` under any deductive prover for `T`,
so both `anyProtasis` and `weakestProtasis` are empty. -/
theorem anyProtasis_eq_nil_of_contradiction {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) (op : AggregatorOp) (withNeg : Bool)
    (abducibles : Option (List Atom)) {F : ExtFormula Atom}
    (hcontra : DerivableIn (ND₁ T) (Proposition.imp F.toProposition .falsum)) :
    anyProtasis prover op withNeg abducibles F = [] ∧
    weakestProtasis prover op withNeg abducibles F = [] := by
  have hany : anyProtasis prover op withNeg abducibles F = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro A hA
    obtain ⟨_, hcons, himp⟩ := (mem_anyProtasis_iff prover op withNeg abducibles F A).mp hA
    have hFbot : prover (.imp F .falsum) = true := (hp _).mpr hcontra
    have hAbot := protasis_trans_of_stronger hp himp hFbot
    rw [hcons] at hAbot
    exact Bool.noConfusion hAbot
  exact ⟨hany, by simp [weakestProtasis, hany, weakestWith]⟩

/-- Tautology theorem (`main.tex:794, 818, 858`): when `op ∈ {&, v, <->}`, `T` is consistent, and
`F` is already a theorem of `T`, `weakestProtasis` returns `[true]`. -/
theorem weakestProtasis_tautology_eq_verum {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) {op : AggregatorOp}
    (hop : op = .and ∨ op = .or ∨ op = .iff) (withNeg : Bool)
    (abducibles : Option (List Atom)) {F : ExtFormula Atom}
    (hcons : ¬DerivableIn (ND₁ T) (Proposition.falsum : Proposition Atom))
    (hF : DerivableIn (ND₁ T) F.toProposition) :
    weakestProtasis prover op withNeg abducibles F = [.verum] := by
  have hmemCand : .verum ∈ protasisCandidates op withNeg abducibles F := by
    simp only [protasisCandidates, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨[], (mem_subsetsByLength_iff _ _).mpr (List.nil_sublist _), ?_⟩
    rcases hop with rfl | rfl | rfl
    · simp
    · simp
    · simp [List.permutations]
  have hnotBot : prover (.imp .verum .falsum) = false := by
    cases hb : prover (.imp .verum .falsum)
    · rfl
    · exfalso
      have hd := (hp _).mp hb
      rw [derivableIn_nd₁_iff_derivableIn_nd_empty] at hd
      exact hcons (deriv_imp_elim hd derivableIn_top)
  have hverF : prover (.imp .verum F) = true := by
    rw [hp, derivableIn_nd₁_iff_derivableIn_nd_empty]
    exact deriv_imp_intro (derivableIn_weaken_ctx hF (Finset.empty_subset _))
  have hmemAny : .verum ∈ anyProtasis prover op withNeg abducibles F :=
    (mem_anyProtasis_iff prover op withNeg abducibles F .verum).mpr ⟨hmemCand, hnotBot, hverF⟩
  simp [weakestProtasis, weakestWith, hmemAny]

/-- Exact characterization of abductive explanations produced by `explainWith`
(`main.tex:881-885`): every output is a conjunction of literals over `abducibles` that entails
both the goal `goal` and integrity constraints `ic` together with `prog`, while remaining
consistent with `prog`. -/
theorem mem_explainWith_iff {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) (abducibles : Option (List Atom))
    (prog ic goal expl : ExtFormula Atom) :
    expl ∈ explainWith prover abducibles prog ic goal ↔
      expl ∈ protasisCandidates .and true abducibles (.imp prog goal) ∧
      DerivableIn (ND₁ T) (Proposition.imp (.and expl.toProposition prog.toProposition)
        goal.toProposition) ∧
      DerivableIn (ND₁ T) (Proposition.imp (.and expl.toProposition prog.toProposition)
        ic.toProposition) ∧
      ¬DerivableIn (ND₁ T) (Proposition.imp (.and expl.toProposition prog.toProposition)
        .falsum) := by
  have hpf : ∀ F : ExtFormula Atom, prover F = true ↔ DerivableIn (ND₁ T) F.toProposition := hp
  simp only [explainWith, List.mem_filter, mem_anyProtasis_iff, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hpf, ExtFormula.toProposition_imp,
    ExtFormula.toProposition_and, ExtFormula.toProposition_falsum]
  constructor
  · rintro ⟨⟨hcand, _, _⟩, ⟨hgoal, hic⟩, hcons⟩
    exact ⟨hcand, hgoal, hic, hcons⟩
  · rintro ⟨hcand, hgoal, hic, hcons⟩
    refine ⟨⟨hcand, ?_, ?_⟩, ⟨hgoal, hic⟩, hcons⟩
    · intro hexBot
      apply hcons
      rw [derivableIn_nd₁_iff_derivableIn_nd_empty] at hexBot ⊢
      exact deriv_imp_intro (deriv_imp_elim
        (derivableIn_weaken_ctx hexBot (Finset.empty_subset _))
        (deriv_and_elim₁ (deriv_ass (Finset.mem_insert_self _ _))))
    · rw [derivableIn_nd₁_iff_derivableIn_nd_empty] at hgoal ⊢
      exact deriv_imp_intro (deriv_imp_intro (deriv_imp_elim
        (derivableIn_weaken_ctx hgoal (Finset.empty_subset _))
        (deriv_and_intro (deriv_ass (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          (deriv_ass (Finset.mem_insert_self _ _)))))

end Papers.arxiv_2205_05728

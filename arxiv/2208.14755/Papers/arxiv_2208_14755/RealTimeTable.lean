module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ori Roth, "Python Type Hints are Turing
   Complete", arXiv:2208.14755, https://arxiv.org/abs/2208.14755. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14755.NominalSubtyping
public import Papers.arxiv_2208_14755.TuringMachine
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card

import Mathlib.Data.List.Nodup

/-!
# Real-Time Subtyping Machine Class Table (Section 3, Table 1 & Equation (2))

This module defines the nominal classes, tape-encoding queries, and 20-rule class table
`Δ_M` (Table 1 and its `L ↔ R` symmetric duals, lines 320–383) of Ori Roth,
*Python Type Hints are Turing Complete* (`arXiv:2208.14755`), together with the
wildcard-free acceptance variant (lines 470–472) and proofs of Python PEP 484 validity.

## Main definitions

* `RTClass Q Γ`: nominal class identifiers `L_a`, `L_#`, `N`, `Z`, `Q_s^d`, `Q_s^{dd}`,
  `Q_s^{d d' d'}`, `Q_s^{d # d}`, `Q_s^{d # d'}`, `Q_s^{d d'}` matching Table 1 and its
  `L ↔ R` duals 1-to-1.
* `encodeHalf`, `rtEncodeQuery`, `rtInitialQuery`: half-tape encoding and initial
  subtyping query (Equation `eq:new:initial:query`, lines 373–377).
* `HaltMode`, `rtClassTableOfMode`, `rtClassTableOf`, `rtPureClassTableOf`,
  `rtClassTable`, `rtPureClassTable`: real-time class table constructions.

## Main results

* `rtClassTableOfMode_isPythonValid`, `rtClassTable_isPythonValid`,
  `rtPureClassTable_isPythonValid`: `Δ_M` and `Δ_M^pure` satisfy PEP 484 validity
  (unique names, class-headed inheritance, zero multiple instantiation inheritance,
  and contravariant variance soundness).
* `rtClassTableOfMode_hasVariance_iff`, `rtClassTableOfMode_hasParent_iff`: complete
  characterization of class variances and direct inheritance rules in `Δ_M`.
-/

public section

namespace Papers.arxiv_2208_14755

universe u v

/-! ## Class Identifiers of Table 1 (`table:new:encoding`) -/

/-- Nominal class names of the real-time subtyping machine encoding (Table 1, lines 349–360,
and its `L ↔ R` symmetric duals). -/
inductive RTClass (Q : Type u) (Γ : Type v) : Type max u v
  /-- Tape cell symbol `L_a` (`a ∈ Γ`). -/
  | sym (a : Γ)
  /-- Blank tape-end sentinel `L_#`. -/
  | blank
  /-- Buffer class `N`. -/
  | buf
  /-- Tape-end marker `Z` (0-ary). -/
  | endMark
  /-- Primary head/state class `Q_q^d` (`Q_q^L` / `Q_q^R`). -/
  | state (q : Q) (d : Turing.Dir)
  /-- Double-move state class `Q_q^{dd}` (`Q_q^{LL}` / `Q_q^{RR}`). -/
  | stateDD (q : Q) (d : Turing.Dir)
  /-- Rotation helper `Q_q^{LRR}` (`d = .left`) or `Q_q^{RLL}` (`d = .right`). -/
  | stateOppDD (q : Q) (d : Turing.Dir)
  /-- Blank same-direction helper `Q_q^{L#L}` (`d = .left`) or `Q_q^{R#R}` (`d = .right`). -/
  | stateBlankSame (q : Q) (d : Turing.Dir)
  /-- Blank reversal helper `Q_q^{L#R}` (`d = .left`) or `Q_q^{R#L}` (`d = .right`). -/
  | stateBlankOpp (q : Q) (d : Turing.Dir)
  /-- Flip helper `Q_q^{LR}` (`d = .left`) or `Q_q^{RL}` (`d = .right`). -/
  | stateFlip (q : Q) (d : Turing.Dir)
  deriving DecidableEq

/-- Equivalence placing `RTClass Q Γ` into standard finite sums/products for `Fintype`. -/
def RTClass.equivSum {Q : Type u} {Γ : Type v} :
    RTClass Q Γ ≃
      Γ ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕
      ((Q × Turing.Dir) ⊕ (Q × Turing.Dir) ⊕ (Q × Turing.Dir)) ⊕
      ((Q × Turing.Dir) ⊕ (Q × Turing.Dir) ⊕ (Q × Turing.Dir)) where
  toFun
    | .sym a => .inl a
    | .blank => .inr (.inl (.inl ()))
    | .buf => .inr (.inl (.inr (.inl ())))
    | .endMark => .inr (.inl (.inr (.inr ())))
    | .state q d => .inr (.inr (.inl (.inl (q, d))))
    | .stateDD q d => .inr (.inr (.inl (.inr (.inl (q, d)))))
    | .stateOppDD q d => .inr (.inr (.inl (.inr (.inr (q, d)))))
    | .stateBlankSame q d => .inr (.inr (.inr (.inl (q, d))))
    | .stateBlankOpp q d => .inr (.inr (.inr (.inr (.inl (q, d)))))
    | .stateFlip q d => .inr (.inr (.inr (.inr (.inr (q, d)))))
  invFun
    | .inl a => .sym a
    | .inr (.inl (.inl ())) => .blank
    | .inr (.inl (.inr (.inl ()))) => .buf
    | .inr (.inl (.inr (.inr ()))) => .endMark
    | .inr (.inr (.inl (.inl (q, d)))) => .state q d
    | .inr (.inr (.inl (.inr (.inl (q, d))))) => .stateDD q d
    | .inr (.inr (.inl (.inr (.inr (q, d))))) => .stateOppDD q d
    | .inr (.inr (.inr (.inl (q, d)))) => .stateBlankSame q d
    | .inr (.inr (.inr (.inr (.inl (q, d))))) => .stateBlankOpp q d
    | .inr (.inr (.inr (.inr (.inr (q, d))))) => .stateFlip q d
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with a | (⟨⟩ | ⟨⟩ | ⟨⟩) | (⟨q, d⟩ | ⟨q, d⟩ | ⟨q, d⟩) |
      (⟨q, d⟩ | ⟨q, d⟩ | ⟨q, d⟩) <;> rfl

/-- Equivalence between `Turing.Dir` and `Bool`. -/
def dirEquivBool : Turing.Dir ≃ Bool where
  toFun | .left => false | .right => true
  invFun | false => .left | true => .right
  left_inv d := by cases d <;> rfl
  right_inv b := by cases b <;> rfl

/-- Local `Fintype` instance for `Turing.Dir` via `dirEquivBool`. -/
local instance instFintypeDir : Fintype Turing.Dir :=
  Fintype.ofEquiv Bool dirEquivBool.symm

instance instFintypeRTClass {Q : Type u} {Γ : Type v} [Fintype Q] [Fintype Γ] :
    Fintype (RTClass Q Γ) :=
  Fintype.ofEquiv _ RTClass.equivSum.symm

/-! ## Encoding of Half-Tapes and Queries (Equation `eq:new:initial:query`) -/

/-- Encode a half-tape `xs` (nearest-to-head symbol first) as
`L_{x₁}[N[L_{x₂}[N[…[L_#[N[Z]]]]]]]`, with `encodeHalf [] = L_#[N[Z]]`. -/
@[expose] def encodeHalf {Q : Type u} {Γ : Type v} : List Γ → Ty (RTClass Q Γ)
  | [] => .app .blank (.app .buf (.base .endMark))
  | a :: rest => .app (.sym a) (.app .buf (encodeHalf rest))

@[simp]
theorem encodeHalf_nil {Q : Type u} {Γ : Type v} :
    (encodeHalf ([] : List Γ) : Ty (RTClass Q Γ)) = .app .blank (.app .buf (.base .endMark)) :=
  rfl

@[simp]
theorem encodeHalf_cons {Q : Type u} {Γ : Type v} (a : Γ) (rest : List Γ) :
    (encodeHalf (a :: rest) : Ty (RTClass Q Γ)) = .app (.sym a) (.app .buf (encodeHalf rest)) :=
  rfl

theorem encodeHalf_isWildcardFree {Q : Type u} {Γ : Type v} (xs : List Γ) :
    (encodeHalf xs : Ty (RTClass Q Γ)).IsWildcardFree := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact ih

theorem encodeHalf_ne_any {Q : Type u} {Γ : Type v} (xs : List Γ) :
    (encodeHalf xs : Ty (RTClass Q Γ)) ≠ .any := by
  cases xs <;> intro h <;> cases h

theorem encodeHalf_ne_state {Q : Type u} {Γ : Type v} (xs : List Γ)
    (q : Q) (d : Turing.Dir) (U : Ty (RTClass Q Γ)) :
    (encodeHalf xs : Ty (RTClass Q Γ)) ≠ .app (.state q d) U := by
  cases xs <;> intro h <;> cases h

/-- Encode an oriented Turing machine configuration `c = (q, d, back, front)` as the
subtyping query `(Q_q^d[encodeHalf back], encodeHalf front)`. -/
@[expose] def rtEncodeQuery {Q : Type u} {Γ : Type v} (c : RothTM.OrientedCfg Q Γ) :
    Ty (RTClass Q Γ) × Ty (RTClass Q Γ) :=
  (.app (.state c.state c.dir) (encodeHalf c.back), encodeHalf c.front)

/-- The initial subtyping query for TM `M` on input `w = a₁…aₘ` (Equation `eq:new:initial:query`,
lines 373–377): `Q_I^R[L_#[N[Z]]] <: L_{a₁}[N[…[L_{aₘ}[N[L_#[N[Z]]]]]]]`. -/
@[expose] def rtInitialQuery {Q : Type u} {Γ : Type v} (M : RothTM Q Γ) (w : List Γ) :
    Ty (RTClass Q Γ) × Ty (RTClass Q Γ) :=
  rtEncodeQuery (RothTM.OrientedCfg.init M w)

theorem rtInitialQuery_eq_encodeQuery {Q : Type u} {Γ : Type v} (M : RothTM Q Γ) (w : List Γ) :
    rtInitialQuery M w = rtEncodeQuery (RothTM.OrientedCfg.init M w) := rfl

theorem rtInitialQuery_lhs {Q : Type u} {Γ : Type v} (M : RothTM Q Γ) (w : List Γ) :
    (rtInitialQuery M w).1 =
      .app (.state M.init .right) (.app .blank (.app .buf (.base .endMark))) := rfl

theorem rtInitialQuery_rhs {Q : Type u} {Γ : Type v} (M : RothTM Q Γ) (w : List Γ) :
    (rtInitialQuery M w).2 = encodeHalf w := rfl

theorem rtInitialQuery_isWildcardFree {Q : Type u} {Γ : Type v} (M : RothTM Q Γ) (w : List Γ) :
    (rtInitialQuery M w).1.IsWildcardFree ∧ (rtInitialQuery M w).2.IsWildcardFree :=
  ⟨trivial, encodeHalf_isWildcardFree w⟩

/-! ## Table 1 Inheritance Rules (Wildcard and Wildcard-Free Modes) -/

/-- Acceptance rule mode for state `q_h`:
* `wildcard`: literal Table 1 rule (x), `Q_h^d x : L_a N ?` (`a ∈ Γ ∪ {#}`).
* `pure`: wildcard-free acceptance (Section 3, lines 470–472), `Q_h^d x : L_a N Q_h^d x`
  (`a ∈ Γ`) and `Q_h^d x : L_# N Z`. -/
inductive HaltMode : Type
  /-- Table 1 rule (x) using Python `Any` (`?`). -/
  | wildcard
  /-- Wildcard-free acceptance scanning to the blank end `L_# N Z`. -/
  | pure
  deriving DecidableEq, Repr

/-- Convenience builder for 3-constructor parent chains `c₁[c₂[c₃[x]]]`. -/
@[expose] def chain3 {C : Type*} (c₁ c₂ c₃ : C) : TypeExpr C :=
  .app c₁ (.app c₂ (.app c₃ .var))

/-- Convenience builder for 5-constructor parent chains `c₁[c₂[c₃[c₄[c₅[x]]]]]`. -/
@[expose] def chain5 {C : Type*} (c₁ c₂ c₃ c₄ c₅ : C) : TypeExpr C :=
  .app c₁ (.app c₂ (.app c₃ (.app c₄ (.app c₅ .var))))

/-- Parent list of `Q_q^d` in Table 1:
* When `q = M.halt`, rule (x) (or its wildcard-free counterpart).
* Otherwise, rules (i)–(iv) (and `L ↔ R` duals) from `M.delta q`. -/
@[expose] def stateParents {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) (syms : List Γ) (q : Q) (d : Turing.Dir) :
    List (TypeExpr (RTClass Q Γ)) :=
  if q = M.halt then
    let symRules : List (TypeExpr (RTClass Q Γ)) :=
      match mode with
      | .wildcard => syms.map fun a => .app (.sym a) (.app .buf .any)
      | .pure => syms.map fun a => chain3 (.sym a) .buf (.state q d)
    let blankRule : TypeExpr (RTClass Q Γ) :=
      match mode with
      | .wildcard => .app .blank (.app .buf .any)
      | .pure => .app .blank (.app .buf (.base .endMark))
    blankRule :: symRules
  else
    let symRules : List (TypeExpr (RTClass Q Γ)) :=
      syms.filterMap fun a =>
        match M.delta q (some a) with
        | none => none
        | some (q', b, d') =>
            if d' = d then
              some (chain5 (.sym a) .buf (.state q' d) (.sym b) .buf)
            else
              some (chain5 (.sym a) (.stateOppDD q' d) .buf (.sym b) .buf)
    let blankRules : List (TypeExpr (RTClass Q Γ)) :=
      match M.delta q none with
      | none => []
      | some (q', b, d') =>
          if d' = d then
            [chain5 .blank (.stateBlankSame q' d) .buf (.sym b) .buf]
          else
            [chain5 .blank (.stateBlankOpp q' d) .buf (.sym b) .buf]
    blankRules ++ symRules

/-- Parent list of `Q_q^{dd}` in Table 1: rule (v) (`Q_q^{dd} x : L_a N Q_q^d L_a N x` for
every `a ∈ Γ`). -/
@[expose] def stateDDParents {Q : Type u} {Γ : Type v} (syms : List Γ) (q : Q) (d : Turing.Dir) :
    List (TypeExpr (RTClass Q Γ)) :=
  syms.map fun a => chain5 (.sym a) .buf (.state q d) (.sym a) .buf

/-- Parent list of buffer class `N` in Table 1: rules (vi)–(ix) and their `L ↔ R` duals
for every `q ∈ Q` and `d ∈ {L, R}`. -/
@[expose] def bufParents {Q : Type u} {Γ : Type v} (qs : List Q) :
    List (TypeExpr (RTClass Q Γ)) :=
  qs.flatMap fun q =>
    [Turing.Dir.left, Turing.Dir.right].flatMap fun d =>
      [ chain3 (.stateOppDD q d) .buf (.stateDD q (dirFlip d))
      , chain5 (.stateBlankSame q d) (.stateFlip q (dirFlip d)) .buf .blank .buf
      , chain5 (.stateBlankOpp q d) .buf (.stateDD q (dirFlip d)) .blank .buf
      , chain3 (.stateFlip q d) .buf (.state q (dirFlip d)) ]

/-- Explicit finite enumeration of all class declarations in `Δ_M` from duplicate-free
listings `qs` of `Q` and `syms` of `Γ`. Every class parameter is contravariant. -/
def rtClassTableOfMode {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) (qs : List Q) (syms : List Γ) :
    ClassTable (RTClass Q Γ) where
  decls :=
    (syms.map fun a => { name := .sym a, variance := .contravariant, parents := [] }) ++
    [ { name := .blank, variance := .contravariant, parents := [] }
    , { name := .buf, variance := .contravariant, parents := bufParents qs }
    , { name := .endMark, variance := .contravariant, parents := [] } ] ++
    (qs.flatMap fun q =>
      [Turing.Dir.left, Turing.Dir.right].flatMap fun d =>
        [ { name := .state q d, variance := .contravariant,
            parents := stateParents mode M syms q d }
        , { name := .stateDD q d, variance := .contravariant,
            parents := stateDDParents syms q d }
        , { name := .stateOppDD q d, variance := .contravariant, parents := [] }
        , { name := .stateBlankSame q d, variance := .contravariant, parents := [] }
        , { name := .stateBlankOpp q d, variance := .contravariant, parents := [] }
        , { name := .stateFlip q d, variance := .contravariant, parents := [] } ])

/-- Explicit real-time class table (Table 1 with wildcard `?`) from lists `qs`, `syms`. -/
@[expose] def rtClassTableOf {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (M : RothTM Q Γ) (qs : List Q) (syms : List Γ) : ClassTable (RTClass Q Γ) :=
  rtClassTableOfMode .wildcard M qs syms

/-- Explicit wildcard-free real-time class table (lines 470–472) from lists `qs`, `syms`. -/
@[expose] def rtPureClassTableOf {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (M : RothTM Q Γ) (qs : List Q) (syms : List Γ) : ClassTable (RTClass Q Γ) :=
  rtClassTableOfMode .pure M qs syms

/-- Canonical real-time class table `Δ_M` (Table 1) for any finite-state, finite-alphabet TM. -/
@[expose] noncomputable def rtClassTable {Q : Type u} {Γ : Type v} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] (M : RothTM Q Γ) : ClassTable (RTClass Q Γ) :=
  rtClassTableOf M (Finset.univ : Finset Q).toList (Finset.univ : Finset Γ).toList

/-- Canonical wildcard-free real-time class table `Δ_M^pure` for any finite TM. -/
@[expose] noncomputable def rtPureClassTable {Q : Type u} {Γ : Type v} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] (M : RothTM Q Γ) : ClassTable (RTClass Q Γ) :=
  rtPureClassTableOf M (Finset.univ : Finset Q).toList (Finset.univ : Finset Γ).toList

/-! ## Structural Lemmas & PEP 484 Legality of `Δ_M` -/

private theorem mem_decls_rtClassTableOfMode {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) (qs : List Q) (syms : List Γ)
    (d : ClassDecl (RTClass Q Γ)) :
    d ∈ (rtClassTableOfMode mode M qs syms).decls ↔
      (∃ a ∈ syms, d = { name := .sym a, variance := .contravariant, parents := [] }) ∨
      d = { name := .blank, variance := .contravariant, parents := [] } ∨
      d = { name := .buf, variance := .contravariant, parents := bufParents qs } ∨
      d = { name := .endMark, variance := .contravariant, parents := [] } ∨
      (∃ q ∈ qs, ∃ dir : Turing.Dir,
        d = { name := .state q dir, variance := .contravariant,
              parents := stateParents mode M syms q dir } ∨
        d = { name := .stateDD q dir, variance := .contravariant,
              parents := stateDDParents syms q dir } ∨
        d = { name := .stateOppDD q dir, variance := .contravariant, parents := [] } ∨
        d = { name := .stateBlankSame q dir, variance := .contravariant, parents := [] } ∨
        d = { name := .stateBlankOpp q dir, variance := .contravariant, parents := [] } ∨
        d = { name := .stateFlip q dir, variance := .contravariant, parents := [] }) := by
  simp only [rtClassTableOfMode, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_flatMap]
  constructor
  · rintro ((⟨a, ha, rfl⟩ | (rfl | rfl | rfl)) | ⟨q, hq, dir, hdir, hmem⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, dir, hmem⟩)))
  · rintro (⟨a, ha, rfl⟩ | rfl | rfl | rfl | ⟨q, hq, dir, hmem⟩)
    · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · refine Or.inr ⟨q, hq, dir, ?_, hmem⟩
      cases dir <;> simp

/-- Every class in `rtClassTableOfMode` is declared with contravariant variance. -/
theorem rtClassTableOfMode_hasVariance_iff {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) {qs : List Q} {syms : List Γ}
    (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (c : RTClass Q Γ) (v : Variance) :
    (rtClassTableOfMode mode M qs syms).HasVariance c v ↔ v = .contravariant := by
  rw [ClassTable.hasVariance_iff]
  constructor
  · rintro ⟨decl, hdecl, _, rfl⟩
    rw [mem_decls_rtClassTableOfMode] at hdecl
    rcases hdecl with ⟨_, _, rfl⟩ | rfl | rfl | rfl |
      ⟨_, _, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> rfl
  · rintro rfl
    cases c with
    | sym a =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr (Or.inl ⟨a, hsyms a, rfl⟩), rfl, rfl⟩
    | blank =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩
    | buf =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl⟩
    | endMark =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl, rfl⟩
    | state q d =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqs q, d, Or.inl rfl⟩)))), rfl, rfl⟩
    | stateDD q d =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqs q, d, Or.inr (Or.inl rfl)⟩)))), rfl, rfl⟩
    | stateOppDD q d =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqs q, d, Or.inr (Or.inr (Or.inl rfl))⟩)))),
        rfl, rfl⟩
    | stateBlankSame q d =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqs q, d,
          Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))), rfl, rfl⟩
    | stateBlankOpp q d =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqs q, d,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)))), rfl, rfl⟩
    | stateFlip q d =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqs q, d,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)))), rfl, rfl⟩

/-- Complete characterization of direct inheritance rules in `rtClassTableOfMode`. -/
theorem rtClassTableOfMode_hasParent_iff {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) {qs : List Q} {syms : List Γ}
    (hqs : ∀ q, q ∈ qs)
    (c : RTClass Q Γ) (P : TypeExpr (RTClass Q Γ)) :
    (rtClassTableOfMode mode M qs syms).HasParent c P ↔
      match c with
      | .state q d => P ∈ stateParents mode M syms q d
      | .stateDD q d => P ∈ stateDDParents syms q d
      | .buf => P ∈ bufParents qs
      | _ => False := by
  rw [ClassTable.hasParent_iff]
  constructor
  · rintro ⟨decl, hdecl, hname, hP⟩
    rw [mem_decls_rtClassTableOfMode] at hdecl
    rcases hdecl with ⟨a, _, rfl⟩ | rfl | rfl | rfl |
      ⟨q, _, d, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      · subst hname
        first | exact hP | cases hP
  · intro h
    cases c with
    | state q d =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqs q, d, Or.inl rfl⟩)))), rfl, h⟩
    | stateDD q d =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqs q, d, Or.inr (Or.inl rfl)⟩)))), rfl, h⟩
    | buf =>
      exact ⟨_, (mem_decls_rtClassTableOfMode ..).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl, h⟩
    | sym _ => exact False.elim h
    | blank => exact False.elim h
    | endMark => exact False.elim h
    | stateOppDD _ _ => exact False.elim h
    | stateBlankSame _ _ => exact False.elim h
    | stateBlankOpp _ _ => exact False.elim h
    | stateFlip _ _ => exact False.elim h

/-- No class in `rtClassTableOfMode` has invariant variance. -/
theorem rtClassTableOfMode_noInvariant {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) (qs : List Q) (syms : List Γ) :
    (rtClassTableOfMode mode M qs syms).NoInvariant := by
  rw [ClassTable.noInvariant_iff]
  intro decl hdecl
  rw [mem_decls_rtClassTableOfMode] at hdecl
  rcases hdecl with ⟨_, _, rfl⟩ | rfl | rfl | rfl |
    ⟨_, _, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> (intro h; cases h)

private theorem respectsPolar_chain3 {Q : Type u} {Γ : Type v} [DecidableEq Q]
    {mode : HaltMode} {M : RothTM Q Γ} {qs : List Q} {syms : List Γ}
    (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (c₁ c₂ c₃ : RTClass Q Γ) :
    (rtClassTableOfMode mode M qs syms).RespectsPolar .neg (chain3 c₁ c₂ c₃) := by
  have hv := fun c =>
    (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .contravariant).mpr rfl
  rw [chain3, ClassTable.respectsPolar_app_iff]
  refine Or.inr (Or.inl ⟨hv c₁, ?_⟩)
  rw [Polar.flip_neg, ClassTable.respectsPolar_app_iff]
  refine Or.inr (Or.inl ⟨hv c₂, ?_⟩)
  rw [Polar.flip_pos, ClassTable.respectsPolar_app_iff]
  refine Or.inr (Or.inl ⟨hv c₃, ?_⟩)
  exact (ClassTable.respectsPolar_var ..).mpr rfl

private theorem respectsPolar_chain5 {Q : Type u} {Γ : Type v} [DecidableEq Q]
    {mode : HaltMode} {M : RothTM Q Γ} {qs : List Q} {syms : List Γ}
    (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (c₁ c₂ c₃ c₄ c₅ : RTClass Q Γ) :
    (rtClassTableOfMode mode M qs syms).RespectsPolar .neg (chain5 c₁ c₂ c₃ c₄ c₅) := by
  have hv := fun c =>
    (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .contravariant).mpr rfl
  rw [chain5, ClassTable.respectsPolar_app_iff]
  refine Or.inr (Or.inl ⟨hv c₁, ?_⟩)
  rw [Polar.flip_neg, ClassTable.respectsPolar_app_iff]
  refine Or.inr (Or.inl ⟨hv c₂, ?_⟩)
  rw [Polar.flip_pos]
  exact respectsPolar_chain3 hqs hsyms c₃ c₄ c₅

private theorem respectsPolar_const2 {Q : Type u} {Γ : Type v} [DecidableEq Q]
    {mode : HaltMode} {M : RothTM Q Γ} {qs : List Q} {syms : List Γ}
    (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (c₁ c₂ : RTClass Q Γ) (t : TypeExpr (RTClass Q Γ))
    (ht : (rtClassTableOfMode mode M qs syms).RespectsPolar .neg t) :
    (rtClassTableOfMode mode M qs syms).RespectsPolar .neg (.app c₁ (.app c₂ t)) := by
  have hv := fun c =>
    (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .contravariant).mpr rfl
  rw [ClassTable.respectsPolar_app_iff]
  refine Or.inr (Or.inl ⟨hv c₁, ?_⟩)
  rw [Polar.flip_neg, ClassTable.respectsPolar_app_iff]
  exact Or.inr (Or.inl ⟨hv c₂, ht⟩)

private theorem nodup_flatMap_of_disjoint {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hl.2 (fun b hb => hf b (by simp [hb]))
      (fun x hx y hy hne => hdisj x (by simp [hx]) y (by simp [hy]) hne), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hxb⟩
    have hne : a ≠ b := fun heq => hl.1 (heq ▸ hb)
    exact hdisj a (by simp) b (by simp [hb]) hne x hx hxb

private theorem stateParents_headClass_nodup {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) {syms : List Γ} (hsyms : syms.Nodup)
    (q : Q) (d : Turing.Dir) :
    ((stateParents mode M syms q d).filterMap TypeExpr.headClass?).Nodup := by
  unfold stateParents
  split_ifs with hq
  · cases mode with
    | wildcard =>
      have hsymHeads : ∀ l : List Γ,
          (l.map fun a => TypeExpr.app (RTClass.sym a : RTClass Q Γ) (.app .buf .any)).filterMap
            TypeExpr.headClass? = l.map RTClass.sym := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.map_cons, List.filterMap_cons]
          exact congrArg (RTClass.sym a :: ·) ih
      simp only [List.filterMap_cons, TypeExpr.headClass?_app, hsymHeads syms, List.nodup_cons,
        List.mem_map]
      refine ⟨?_, hsyms.map (fun _ _ h => RTClass.sym.inj h)⟩
      rintro ⟨a, _, h⟩
      cases h
    | pure =>
      have hsymHeads : ∀ l : List Γ,
          (l.map fun a => chain3 (RTClass.sym a : RTClass Q Γ) .buf (.state q d)).filterMap
            TypeExpr.headClass? = l.map RTClass.sym := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.map_cons, List.filterMap_cons]
          exact congrArg (RTClass.sym a :: ·) ih
      simp only [List.filterMap_cons, TypeExpr.headClass?_app, hsymHeads syms, List.nodup_cons,
        List.mem_map]
      refine ⟨?_, hsyms.map (fun _ _ h => RTClass.sym.inj h)⟩
      rintro ⟨a, _, h⟩
      cases h
  · rw [List.filterMap_append, List.nodup_append]
    let fSym : Γ → Option (TypeExpr (RTClass Q Γ)) := fun a =>
      match M.delta q (some a) with
      | none => none
      | some (q', b, d') =>
          if d' = d then some (chain5 (.sym a) .buf (.state q' d) (.sym b) .buf)
          else some (chain5 (.sym a) (.stateOppDD q' d) .buf (.sym b) .buf)
    have hsymSub : ∀ {l : List Γ}, l.Nodup →
        ((l.filterMap fSym).filterMap TypeExpr.headClass?).Nodup ∧
        ∀ x ∈ (l.filterMap fSym).filterMap TypeExpr.headClass?,
          ∃ a ∈ l, x = (RTClass.sym a : RTClass Q Γ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        obtain ⟨hnd_t, hmem_t⟩ := ih hl.2
        cases hδ : M.delta q (some a) with
        | none =>
          have hfa : fSym a = none := by simp [fSym, hδ]
          simp only [List.filterMap_cons, hfa]
          exact ⟨hnd_t, fun x hx => let ⟨b, hb, hxb⟩ := hmem_t x hx; ⟨b, by simp [hb], hxb⟩⟩
        | some r =>
          rcases r with ⟨q', b, d'⟩
          by_cases hd' : d' = d
          · have hfa : fSym a = some (chain5 (.sym a) .buf (.state q' d) (.sym b) .buf) := by
              simp [fSym, hδ, hd']
            simp only [List.filterMap_cons, hfa, chain5, TypeExpr.headClass?_app, List.nodup_cons]
            refine ⟨⟨?_, hnd_t⟩, ?_⟩
            · intro hmem
              obtain ⟨a', ha', heq⟩ := hmem_t _ hmem
              cases heq
              exact hl.1 ha'
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨a, by simp, rfl⟩
              · obtain ⟨a', ha', heq⟩ := hmem_t x hx'
                exact ⟨a', by simp [ha'], heq⟩
          · have hfa : fSym a = some (chain5 (.sym a) (.stateOppDD q' d) .buf (.sym b) .buf) := by
              simp [fSym, hδ, hd']
            simp only [List.filterMap_cons, hfa, chain5, TypeExpr.headClass?_app, List.nodup_cons]
            refine ⟨⟨?_, hnd_t⟩, ?_⟩
            · intro hmem
              obtain ⟨a', ha', heq⟩ := hmem_t _ hmem
              cases heq
              exact hl.1 ha'
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨a, by simp, rfl⟩
              · obtain ⟨a', ha', heq⟩ := hmem_t x hx'
                exact ⟨a', by simp [ha'], heq⟩
    obtain ⟨hsym_nd, hsym_mem⟩ := hsymSub hsyms
    cases hδ : M.delta q none with
    | none => simpa [fSym] using hsym_nd
    | some r =>
      rcases r with ⟨q', b, d'⟩
      dsimp only
      split_ifs with hd' <;>
      · simp only [List.filterMap_cons, List.filterMap_nil, chain5, TypeExpr.headClass?_app,
          List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true,
          List.mem_singleton]
        refine ⟨trivial, hsym_nd, ?_⟩
        intro x hx y hy
        subst hx
        obtain ⟨a, _, rfl⟩ := hsym_mem y hy
        intro h; cases h

/-- The real-time class table `rtClassTableOfMode` satisfies Python PEP 484 validity
(unique class names, class-headed inheritance, zero multiple instantiation inheritance,
and contravariant variance soundness). -/
theorem rtClassTableOfMode_isPythonValid {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) {qs : List Q} {syms : List Γ}
    (hqs_nd : qs.Nodup) (hqs_all : ∀ q, q ∈ qs)
    (hsyms_nd : syms.Nodup) (hsyms_all : ∀ a, a ∈ syms) :
    (rtClassTableOfMode mode M qs syms).IsPythonValid where
  noDupNames := (ClassTable.noDupNames_iff _).mpr <| by
    unfold rtClassTableOfMode
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hsyms_nd.map (fun _ _ h => RTClass.sym.inj h), ?_, ?_⟩, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        and_true, List.nodup_nil, reduceCtorEq]
    · intro x hx y hy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> intro h <;> cases h
    · rw [List.map_flatMap]
      refine nodup_flatMap_of_disjoint hqs_nd ?_ ?_
      · intro q _
        rw [List.map_flatMap]
        refine nodup_flatMap_of_disjoint (by decide : [Turing.Dir.left, .right].Nodup) ?_ ?_
        · intro d _
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_false_eq_true, and_true,
            List.nodup_nil, reduceCtorEq]
        · intro d₁ _ d₂ _ hne x hx₁ hx₂
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hx₁ hx₂
          rcases hx₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hx₂ with h | h | h | h | h | h <;>
            cases h <;> exact hne rfl
      · intro q₁ _ q₂ _ hne x hx₁ hx₂
        rw [List.map_flatMap, List.mem_flatMap] at hx₁ hx₂
        rcases hx₁ with ⟨d₁, _, hx₁⟩
        rcases hx₂ with ⟨d₂, _, hx₂⟩
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hx₂ with h | h | h | h | h | h <;>
          cases h <;> exact hne rfl
    · intro x hx y hy
      rw [List.map_flatMap, List.mem_flatMap] at hy
      rcases hy with ⟨q, _, hy⟩
      rw [List.map_flatMap, List.mem_flatMap] at hy
      rcases hy with ⟨d, _, hy⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h
  allClassHeaded := (ClassTable.allClassHeaded_iff _).mpr <| by
    intro decl hdecl P hP
    rw [mem_decls_rtClassTableOfMode] at hdecl
    rcases hdecl with ⟨_, _, rfl⟩ | rfl | rfl | rfl |
      ⟨q, _, d, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · simp at hP
    · simp at hP
    · simp only [bufParents, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with ⟨q, _, d, _, rfl | rfl | rfl | rfl⟩ <;>
        exact (TypeExpr.isClassHead_iff _).mpr rfl
    · simp at hP
    · simp only [stateParents] at hP
      split_ifs at hP with hq
      · rcases List.mem_cons.mp hP with rfl | hP
        · cases mode <;> exact (TypeExpr.isClassHead_iff _).mpr rfl
        · cases mode <;>
            (rcases List.mem_map.mp hP with ⟨a, _, rfl⟩; exact (TypeExpr.isClassHead_iff _).mpr rfl)
      · rcases List.mem_append.mp hP with hP | hP
        · cases hδ : M.delta q none with
          | none => simp [hδ] at hP
          | some r =>
            rcases r with ⟨q', b, d'⟩
            simp only [hδ] at hP
            split_ifs at hP <;> (
              simp only [List.mem_singleton] at hP; subst hP
              exact (TypeExpr.isClassHead_iff _).mpr rfl)
        · rcases List.mem_filterMap.mp hP with ⟨a, _, hP⟩
          cases hδ : M.delta q (some a) with
          | none => simp [hδ] at hP
          | some r =>
            rcases r with ⟨q', b, d'⟩
            simp only [hδ] at hP
            split_ifs at hP <;> (
              simp only [Option.some.injEq] at hP; subst hP
              exact (TypeExpr.isClassHead_iff _).mpr rfl)
    · rcases List.mem_map.mp hP with ⟨a, _, rfl⟩
      exact (TypeExpr.isClassHead_iff _).mpr rfl
    · simp at hP
    · simp at hP
    · simp at hP
    · simp at hP
  noMultipleInstantiation := (ClassTable.noMultipleInstantiation_iff _).mpr <| by
    intro decl hdecl
    rw [mem_decls_rtClassTableOfMode] at hdecl
    rcases hdecl with ⟨_, _, rfl⟩ | rfl | rfl | rfl |
      ⟨q, _, d, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · simp
    · simp
    · change ((bufParents qs).filterMap TypeExpr.headClass?).Nodup
      unfold bufParents
      rw [List.filterMap_flatMap]
      refine nodup_flatMap_of_disjoint hqs_nd ?_ ?_
      · intro q _
        rw [List.filterMap_flatMap]
        refine nodup_flatMap_of_disjoint (by decide : [Turing.Dir.left, .right].Nodup) ?_ ?_
        · intro d _
          simp only [List.filterMap_cons, List.filterMap_nil, chain3, chain5,
            TypeExpr.headClass?_app, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, and_true, List.nodup_nil, reduceCtorEq]
        · intro d₁ _ d₂ _ hne x hx₁ hx₂
          simp only [List.filterMap_cons, List.filterMap_nil, chain3, chain5,
            TypeExpr.headClass?_app, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
          rcases hx₁ with rfl | rfl | rfl | rfl <;>
            rcases hx₂ with h | h | h | h <;>
            cases h <;> exact hne rfl
      · intro q₁ _ q₂ _ hne x hx₁ hx₂
        rw [List.filterMap_flatMap, List.mem_flatMap] at hx₁ hx₂
        rcases hx₁ with ⟨d₁, _, hx₁⟩
        rcases hx₂ with ⟨d₂, _, hx₂⟩
        simp only [List.filterMap_cons, List.filterMap_nil, chain3, chain5,
          TypeExpr.headClass?_app, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl | rfl | rfl <;>
          rcases hx₂ with h | h | h | h <;>
          cases h <;> exact hne rfl
    · simp
    · exact stateParents_headClass_nodup mode M hsyms_nd q d
    · change ((stateDDParents syms q d).filterMap TypeExpr.headClass?).Nodup
      have h : ∀ l : List Γ,
          (stateDDParents l q d).filterMap TypeExpr.headClass? = l.map RTClass.sym := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [stateDDParents, List.map_cons, List.filterMap_cons]
          exact congrArg (RTClass.sym a :: ·) ih
      rw [h syms]
      exact hsyms_nd.map (fun _ _ heq => RTClass.sym.inj heq)
    · simp
    · simp
    · simp
    · simp
  varianceValid := (ClassTable.varianceValid_iff _).mpr <| by
    intro decl hdecl P hP
    rw [mem_decls_rtClassTableOfMode] at hdecl
    rcases hdecl with ⟨_, _, rfl⟩ | rfl | rfl | rfl |
      ⟨q, _, d, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · simp at hP
    · simp at hP
    · rw [ClassTable.respectsVariance_contravariant]
      simp only [bufParents, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with ⟨q, _, d, _, rfl | rfl | rfl | rfl⟩
      · exact respectsPolar_chain3 hqs_all hsyms_all ..
      · exact respectsPolar_chain5 hqs_all hsyms_all ..
      · exact respectsPolar_chain5 hqs_all hsyms_all ..
      · exact respectsPolar_chain3 hqs_all hsyms_all ..
    · simp at hP
    · rw [ClassTable.respectsVariance_contravariant]
      simp only [stateParents] at hP
      split_ifs at hP with hq
      · rcases List.mem_cons.mp hP with rfl | hP
        · cases mode with
          | wildcard =>
            exact respectsPolar_const2 hqs_all hsyms_all .blank .buf .any
              (ClassTable.respectsPolar_any ..)
          | pure =>
            exact respectsPolar_const2 hqs_all hsyms_all .blank .buf (.base .endMark)
              (ClassTable.respectsPolar_base ..)
        · cases mode with
          | wildcard =>
            rcases List.mem_map.mp hP with ⟨a, _, rfl⟩
            exact respectsPolar_const2 hqs_all hsyms_all (.sym a) .buf .any
              (ClassTable.respectsPolar_any ..)
          | pure =>
            rcases List.mem_map.mp hP with ⟨a, _, rfl⟩
            exact respectsPolar_chain3 hqs_all hsyms_all ..
      · rcases List.mem_append.mp hP with hP | hP
        · cases hδ : M.delta q none with
          | none => simp [hδ] at hP
          | some r =>
            rcases r with ⟨q', b, d'⟩
            simp only [hδ] at hP
            split_ifs at hP <;> (
              simp only [List.mem_singleton] at hP; subst hP
              exact respectsPolar_chain5 hqs_all hsyms_all ..)
        · rcases List.mem_filterMap.mp hP with ⟨a, _, hP⟩
          cases hδ : M.delta q (some a) with
          | none => simp [hδ] at hP
          | some r =>
            rcases r with ⟨q', b, d'⟩
            simp only [hδ] at hP
            split_ifs at hP <;> (
              simp only [Option.some.injEq] at hP; subst hP
              exact respectsPolar_chain5 hqs_all hsyms_all ..)
    · rw [ClassTable.respectsVariance_contravariant]
      rcases List.mem_map.mp hP with ⟨a, _, rfl⟩
      exact respectsPolar_chain5 hqs_all hsyms_all ..
    · simp at hP
    · simp at hP
    · simp at hP
    · simp at hP

/-- The canonical real-time class table `rtClassTable M` is Python PEP 484 valid. -/
theorem rtClassTable_isPythonValid {Q : Type u} {Γ : Type v} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] (M : RothTM Q Γ) :
    (rtClassTable M).IsPythonValid :=
  rtClassTableOfMode_isPythonValid .wildcard M
    (Finset.nodup_toList _) (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (Finset.nodup_toList _) (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))

/-- The wildcard-free class table `rtPureClassTableOf` contains no `any` in any parent. -/
theorem rtPureClassTableOf_isWildcardFree {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (M : RothTM Q Γ) (qs : List Q) (syms : List Γ) :
    (rtPureClassTableOf M qs syms).IsWildcardFree := by
  rw [ClassTable.isWildcardFree_iff]
  intro decl hdecl P hP
  rw [rtPureClassTableOf, mem_decls_rtClassTableOfMode] at hdecl
  rcases hdecl with ⟨_, _, rfl⟩ | rfl | rfl | rfl |
    ⟨q, _, d, rfl | rfl | rfl | rfl | rfl | rfl⟩
  · simp at hP
  · simp at hP
  · simp only [bufParents, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with ⟨q, _, d, _, rfl | rfl | rfl | rfl⟩ <;> trivial
  · simp at hP
  · simp only [stateParents] at hP
    split_ifs at hP with hq
    · rcases List.mem_cons.mp hP with rfl | hP
      · trivial
      · rcases List.mem_map.mp hP with ⟨a, _, rfl⟩; trivial
    · rcases List.mem_append.mp hP with hP | hP
      · cases hδ : M.delta q none with
        | none => simp [hδ] at hP
        | some r =>
          rcases r with ⟨q', b, d'⟩
          simp only [hδ] at hP
          split_ifs at hP <;> (simp only [List.mem_singleton] at hP; subst hP; trivial)
      · rcases List.mem_filterMap.mp hP with ⟨a, _, hP⟩
        cases hδ : M.delta q (some a) with
        | none => simp [hδ] at hP
        | some r =>
          rcases r with ⟨q', b, d'⟩
          simp only [hδ] at hP
          split_ifs at hP <;> (simp only [Option.some.injEq] at hP; subst hP; trivial)
  · rcases List.mem_map.mp hP with ⟨a, _, rfl⟩; trivial
  · simp at hP
  · simp at hP
  · simp at hP
  · simp at hP

/-- The canonical wildcard-free class table `rtPureClassTable M` is Python PEP 484 valid and
wildcard-free. -/
theorem rtPureClassTable_isPythonValid {Q : Type u} {Γ : Type v} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] (M : RothTM Q Γ) :
    (rtPureClassTable M).IsPythonValid ∧ (rtPureClassTable M).IsWildcardFree :=
  ⟨rtClassTableOfMode_isPythonValid .pure M
      (Finset.nodup_toList _) (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
      (Finset.nodup_toList _) (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)),
   rtPureClassTableOf_isWildcardFree M _ _⟩

/-! ## Public Rule Lookup Lemmas for Rules (i)–(x) -/

section RuleLookups

variable {Q : Type u} {Γ : Type v} [DecidableEq Q]
variable {mode : HaltMode} {M : RothTM Q Γ} {qs : List Q} {syms : List Γ}

/-- Sink classes (`L_a`, `L_#`, `Z`, and the four rotation/blank helpers) have no parents. -/
theorem rt_isSink_class (hqs : ∀ q, q ∈ qs)
    {c : RTClass Q Γ}
    (hc : (∃ a, c = .sym a) ∨ c = .blank ∨ c = .endMark ∨
      (∃ q d, c = .stateOppDD q d) ∨ (∃ q d, c = .stateBlankSame q d) ∨
      (∃ q d, c = .stateBlankOpp q d) ∨ (∃ q d, c = .stateFlip q d))
    (P : TypeExpr (RTClass Q Γ)) :
    ¬ (rtClassTableOfMode mode M qs syms).HasParent c P := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  rcases hc with ⟨a, rfl⟩ | rfl | rfl | ⟨q, d, rfl⟩ | ⟨q, d, rfl⟩ | ⟨q, d, rfl⟩ | ⟨q, d, rfl⟩ <;>
    exact id

/-- Table 1 rule (i) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule1 (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {q q' : Q} {a b : Γ} {d : Turing.Dir} (hne : q ≠ M.halt)
    (hδ : M.delta q (some a) = some (q', b, d)) :
    (rtClassTableOfMode mode M qs syms).HasParent (.state q d)
      (chain5 (.sym a) .buf (.state q' d) (.sym b) .buf) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  simp only [stateParents, hne, ↓reduceIte, List.mem_append, List.mem_filterMap]
  right
  exact ⟨a, hsyms a, by simp [hδ]⟩

/-- Table 1 rule (ii) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule2 (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {q q' : Q} {a b : Γ} {d : Turing.Dir} (hne : q ≠ M.halt)
    (hδ : M.delta q (some a) = some (q', b, dirFlip d)) :
    (rtClassTableOfMode mode M qs syms).HasParent (.state q d)
      (chain5 (.sym a) (.stateOppDD q' d) .buf (.sym b) .buf) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  simp only [stateParents, hne, ↓reduceIte, List.mem_append, List.mem_filterMap]
  right
  exact ⟨a, hsyms a, by simp [hδ, dirFlip_ne d]⟩

/-- Table 1 rule (iii) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule3 (hqs : ∀ q, q ∈ qs)
    {q q' : Q} {b : Γ} {d : Turing.Dir} (hne : q ≠ M.halt)
    (hδ : M.delta q none = some (q', b, d)) :
    (rtClassTableOfMode mode M qs syms).HasParent (.state q d)
      (chain5 .blank (.stateBlankSame q' d) .buf (.sym b) .buf) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  simp only [stateParents, hne, ↓reduceIte, List.mem_append]
  left
  simp [hδ]

/-- Table 1 rule (iv) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule4 (hqs : ∀ q, q ∈ qs)
    {q q' : Q} {b : Γ} {d : Turing.Dir} (hne : q ≠ M.halt)
    (hδ : M.delta q none = some (q', b, dirFlip d)) :
    (rtClassTableOfMode mode M qs syms).HasParent (.state q d)
      (chain5 .blank (.stateBlankOpp q' d) .buf (.sym b) .buf) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  simp only [stateParents, hne, ↓reduceIte, List.mem_append]
  left
  simp [hδ, dirFlip_ne d]

/-- Table 1 rule (v) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule5 (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (q : Q) (d : Turing.Dir) (a : Γ) :
    (rtClassTableOfMode mode M qs syms).HasParent (.stateDD q d)
      (chain5 (.sym a) .buf (.state q d) (.sym a) .buf) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  exact List.mem_map_of_mem (hsyms a)

/-- Table 1 rule (vi) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule6 (hqs : ∀ q, q ∈ qs)
    (q : Q) (d : Turing.Dir) :
    (rtClassTableOfMode mode M qs syms).HasParent .buf
      (chain3 (.stateOppDD q d) .buf (.stateDD q (dirFlip d))) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  simp only [bufParents, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨q, hqs q, d, by cases d <;> simp, Or.inl rfl⟩

/-- Table 1 rule (vii) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule7 (hqs : ∀ q, q ∈ qs)
    (q : Q) (d : Turing.Dir) :
    (rtClassTableOfMode mode M qs syms).HasParent .buf
      (chain5 (.stateBlankSame q d) (.stateFlip q (dirFlip d)) .buf .blank .buf) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  simp only [bufParents, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨q, hqs q, d, by cases d <;> simp, Or.inr (Or.inl rfl)⟩

/-- Table 1 rule (viii) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule8 (hqs : ∀ q, q ∈ qs)
    (q : Q) (d : Turing.Dir) :
    (rtClassTableOfMode mode M qs syms).HasParent .buf
      (chain5 (.stateBlankOpp q d) .buf (.stateDD q (dirFlip d)) .blank .buf) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  simp only [bufParents, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨q, hqs q, d, by cases d <;> simp, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Table 1 rule (ix) and its `L ↔ R` dual. -/
theorem rt_hasParent_rule9 (hqs : ∀ q, q ∈ qs)
    (q : Q) (d : Turing.Dir) :
    (rtClassTableOfMode mode M qs syms).HasParent .buf
      (chain3 (.stateFlip q d) .buf (.state q (dirFlip d))) := by
  rw [rtClassTableOfMode_hasParent_iff mode M hqs]
  simp only [bufParents, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨q, hqs q, d, by cases d <;> simp, Or.inr (Or.inr (Or.inr rfl))⟩

/-- Table 1 rule (x) on non-blank symbol `a`. -/
theorem rt_hasParent_rule10_sym (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (d : Turing.Dir) (a : Γ) :
    (rtClassTableOfMode .wildcard M qs syms).HasParent (.state M.halt d)
      (.app (.sym a) (.app .buf .any)) := by
  rw [rtClassTableOfMode_hasParent_iff .wildcard M hqs]
  simp only [stateParents, ↓reduceIte, List.mem_cons, List.mem_map]
  right
  exact ⟨a, hsyms a, rfl⟩

/-- Table 1 rule (x) on blank sentinel `#`. -/
theorem rt_hasParent_rule10_blank (hqs : ∀ q, q ∈ qs)
    (d : Turing.Dir) :
    (rtClassTableOfMode .wildcard M qs syms).HasParent (.state M.halt d)
      (.app .blank (.app .buf .any)) := by
  rw [rtClassTableOfMode_hasParent_iff .wildcard M hqs]
  simp [stateParents]

/-- Wildcard-free halting rule on non-blank symbol `a` (lines 470–472). -/
theorem rt_hasParent_rule10_pure_sym (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (d : Turing.Dir) (a : Γ) :
    (rtClassTableOfMode .pure M qs syms).HasParent (.state M.halt d)
      (chain3 (.sym a) .buf (.state M.halt d)) := by
  rw [rtClassTableOfMode_hasParent_iff .pure M hqs]
  simp only [stateParents, ↓reduceIte, List.mem_cons, List.mem_map]
  right
  exact ⟨a, hsyms a, rfl⟩

/-- Wildcard-free halting rule on blank sentinel `#` (lines 470–472). -/
theorem rt_hasParent_rule10_pure_blank (hqs : ∀ q, q ∈ qs)
    (d : Turing.Dir) :
    (rtClassTableOfMode .pure M qs syms).HasParent (.state M.halt d)
      (.app .blank (.app .buf (.base .endMark))) := by
  rw [rtClassTableOfMode_hasParent_iff .pure M hqs]
  simp [stateParents]

/-- Semantic characterization of `rtClassTableOf` in terms of `rtClassTableOfMode`. -/
theorem rtClassTableOf_eq_mode (M : RothTM Q Γ) (qs : List Q) (syms : List Γ) :
    rtClassTableOf M qs syms = rtClassTableOfMode .wildcard M qs syms := rfl

/-- Semantic characterization of `rtPureClassTableOf` in terms of `rtClassTableOfMode`. -/
theorem rtPureClassTableOf_eq_mode (M : RothTM Q Γ) (qs : List Q) (syms : List Γ) :
    rtPureClassTableOf M qs syms = rtClassTableOfMode .pure M qs syms := rfl

omit [DecidableEq Q] in
/-- Complete membership characterization of `bufParents` (Table 1 rules (vi)–(ix)). -/
theorem mem_bufParents_iff {P : TypeExpr (RTClass Q Γ)} :
    P ∈ bufParents qs ↔
      ∃ q ∈ qs, ∃ d : Turing.Dir,
        P = chain3 (.stateOppDD q d) .buf (.stateDD q (dirFlip d)) ∨
        P = chain5 (.stateBlankSame q d) (.stateFlip q (dirFlip d)) .buf .blank .buf ∨
        P = chain5 (.stateBlankOpp q d) .buf (.stateDD q (dirFlip d)) .blank .buf ∨
        P = chain3 (.stateFlip q d) .buf (.state q (dirFlip d)) := by
  simp only [bufParents, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨q, hq, d, _, hP⟩
    exact ⟨q, hq, d, hP⟩
  · rintro ⟨q, hq, d, hP⟩
    exact ⟨q, hq, d, by cases d <;> simp, hP⟩

/-- Complete membership characterization of `stateParents` at `M.halt` in wildcard mode. -/
theorem mem_stateParents_halt_wildcard {d : Turing.Dir} {P : TypeExpr (RTClass Q Γ)} :
    P ∈ stateParents .wildcard M syms M.halt d ↔
      P = .app .blank (.app .buf .any) ∨ ∃ a ∈ syms, P = .app (.sym a) (.app .buf .any) := by
  simp only [stateParents, ↓reduceIte, List.mem_cons, List.mem_map]
  constructor
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, rfl⟩

/-- Complete membership characterization of `stateParents` at any non-halting state `q ≠ M.halt`. -/
theorem mem_stateParents_ne_halt {q : Q} (hq : q ≠ M.halt) {d : Turing.Dir}
    {P : TypeExpr (RTClass Q Γ)} :
    P ∈ stateParents mode M syms q d ↔
      (∃ q' b, M.delta q none = some (q', b, d) ∧
        P = chain5 .blank (.stateBlankSame q' d) .buf (.sym b) .buf) ∨
      (∃ q' b, M.delta q none = some (q', b, dirFlip d) ∧
        P = chain5 .blank (.stateBlankOpp q' d) .buf (.sym b) .buf) ∨
      (∃ a ∈ syms, ∃ q' b, M.delta q (some a) = some (q', b, d) ∧
        P = chain5 (.sym a) .buf (.state q' d) (.sym b) .buf) ∨
      (∃ a ∈ syms, ∃ q' b, M.delta q (some a) = some (q', b, dirFlip d) ∧
        P = chain5 (.sym a) (.stateOppDD q' d) .buf (.sym b) .buf) := by
  simp only [stateParents, hq, ↓reduceIte, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (hblank | ⟨a, ha, hsym⟩)
    · cases hδ : M.delta q none with
      | none => simp [hδ] at hblank
      | some r =>
        rcases r with ⟨q', b, d'⟩
        simp only [hδ] at hblank
        by_cases hdir : d' = d
        · subst hdir
          simp only [↓reduceIte, List.mem_singleton] at hblank
          exact Or.inl ⟨q', b, rfl, hblank⟩
        · have hd' : d' = dirFlip d := by cases d <;> cases d' <;> simp_all
          subst hd'
          simp only [hdir, ↓reduceIte, List.mem_singleton] at hblank
          exact Or.inr (Or.inl ⟨q', b, rfl, hblank⟩)
    · cases hδ : M.delta q (some a) with
      | none => simp [hδ] at hsym
      | some r =>
        rcases r with ⟨q', b, d'⟩
        simp only [hδ] at hsym
        by_cases hdir : d' = d
        · subst hdir
          simp only [↓reduceIte, Option.some.injEq] at hsym
          exact Or.inr (Or.inr (Or.inl ⟨a, ha, q', b, hδ, hsym.symm⟩))
        · have hd' : d' = dirFlip d := by cases d <;> cases d' <;> simp_all
          subst hd'
          simp only [hdir, ↓reduceIte, Option.some.injEq] at hsym
          exact Or.inr (Or.inr (Or.inr ⟨a, ha, q', b, hδ, hsym.symm⟩))
  · rintro (⟨q', b, hδ, rfl⟩ | ⟨q', b, hδ, rfl⟩ | ⟨a, ha, q', b, hδ, rfl⟩ |
      ⟨a, ha, q', b, hδ, rfl⟩)
    · left; simp [hδ]
    · left
      have hne : dirFlip d ≠ d := by cases d <;> decide
      simp [hδ, hne]
    · right; exact ⟨a, ha, by simp [hδ]⟩
    · right
      have hne : dirFlip d ≠ d := by cases d <;> decide
      exact ⟨a, ha, by simp [hδ, hne]⟩

end RuleLookups

end Papers.arxiv_2208_14755

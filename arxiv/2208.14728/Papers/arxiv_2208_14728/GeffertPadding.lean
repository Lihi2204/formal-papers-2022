module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Klobučníková, Zbyněk Křivka,
   Alexander Meduna, "Conclusive Tree-Controlled Grammars", arXiv:2208.14728,
   https://arxiv.org/abs/2208.14728, DOI: https://doi.org/10.4204/EPTCS.367.8. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import CslibFrontier.Computability.PostCorrespondence.Rewrite
public import Papers.arxiv_2208_14728.Defs
import CslibFrontier.Foundations.Data.List.Append

/-!
# Padded Rewriting and Binary Domino Encoding for Type-0 Grammars

This module implements the unary-delimited binary encoding and non-length-increasing padded
semi-Thue domino simulation of an arbitrary type-0 grammar `G`, used by `GeffertNormalForm.lean`
to prove Lemma 2.4 (`lemma:geffert`).

## Main definitions

* `encodeSym`, `encodeWord`: unary-delimited injective binary encoding of finite alphabets.
* `PadSym`, `PadRule`, `allPadDominoes`, `padElems`, `IsCoreDom`: padded semi-Thue alphabet
  and dominoes simulating a type-0 grammar `G`.

## Main results

* `encodeWord_injective`: injectivity of `encodeWord` on words over `elems`.
* `padRule_complete`, `padRule_sound`: equivalence between `G.Derives` and `PadRule G`.
* `padRule_of_core_dominoes`: soundness of core domino matches with left end-marker `markE`.
-/

public section

namespace Papers.arxiv_2208_14728

open Cslib.PostCorrespondence

/-! ### Unary-Delimited Binary Encoding of Finite Alphabets -/

/-- Unary-delimited binary code of an element `a` in a finite alphabet list `elems`. -/
def encodeSym {α : Type*} [DecidableEq α] (elems : List α) (a : α) : List Bool :=
  List.replicate (elems.idxOf a) true ++ [false]

/-- Homomorphic extension of `encodeSym` to words. -/
def encodeWord {α : Type*} [DecidableEq α] (elems : List α) (w : List α) : List Bool :=
  w.flatMap (encodeSym elems)

/-- `encodeWord` distributes over list append. -/
theorem encodeWord_append {α : Type*} [DecidableEq α] (elems : List α) (u v : List α) :
    encodeWord elems (u ++ v) = encodeWord elems u ++ encodeWord elems v :=
  List.flatMap_append

/-- `encodeWord` on `[]`. -/
@[simp]
theorem encodeWord_nil {α : Type*} [DecidableEq α] (elems : List α) :
    encodeWord elems [] = [] := by rfl

/-- `encodeWord` on `a :: w`. -/
@[simp]
theorem encodeWord_cons {α : Type*} [DecidableEq α] (elems : List α) (a : α) (w : List α) :
    encodeWord elems (a :: w) = encodeSym elems a ++ encodeWord elems w := by rfl

/-- `encodeWord elems` is injective on words whose letters belong to `elems`. -/
theorem encodeWord_injective {α : Type*} [DecidableEq α] (elems : List α)
    {u v : List α} (hu : ∀ x ∈ u, x ∈ elems) (hv : ∀ x ∈ v, x ∈ elems)
    (heq : encodeWord elems u = encodeWord elems v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [encodeWord_nil, encodeWord_cons, encodeSym] at heq
      have hlen := congrArg List.length heq
      simp at hlen
  | cons a u ih =>
    cases v with
    | nil =>
      simp only [encodeWord_nil, encodeWord_cons, encodeSym] at heq
      have hlen := congrArg List.length heq
      simp at hlen
    | cons b v =>
      simp only [encodeWord_cons, encodeSym, List.append_assoc, List.singleton_append] at heq
      obtain ⟨hidx, htl⟩ := List.replicate_true_append_false_inj heq
      have ha : a ∈ elems := hu a List.mem_cons_self
      have hb : b ∈ elems := hv b List.mem_cons_self
      have hab : a = b := by
        have h1 := List.getElem_idxOf (x := a) (xs := elems) (List.idxOf_lt_length_of_mem ha)
        have h2 := List.getElem_idxOf (x := b) (xs := elems) (List.idxOf_lt_length_of_mem hb)
        rw [← h1, ← h2]
        congr 1
      subst hab
      congr 1
      exact ih (fun x hx ↦ hu x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hv x (List.mem_cons_of_mem a hx)) htl

/-! ### Extended Alphabet and Padded Rewriting for Type-0 Grammars -/

/-- Extended alphabet for simulating a type-0 grammar `G` via dominoes. -/
inductive PadSym (T N : Type*)
  /-- Output terminal symbol matching the input word `w`. -/
  | out (a : T)
  /-- Working copy of a nonterminal `A ∈ N`. -/
  | workNT (A : N)
  /-- Working copy of a terminal `a ∈ T`. -/
  | workT (a : T)
  /-- Padding blank symbol `□`. -/
  | blank
  /-- Left boundary end-marker `e`. -/
  | markE
  /-- Input delimiter `#`. -/
  | markH
deriving DecidableEq

/-- Translate a grammar symbol `Symbol T N` into its working copy inside `PadSym T N`. -/
def toWork {T N : Type*} : Symbol T N → PadSym T N
  | .terminal a => .workT a
  | .nonterminal A => .workNT A

/-- `toWork` on a terminal. -/
@[simp]
theorem toWork_terminal {T N : Type*} (a : T) :
    toWork (N := N) (.terminal a) = .workT a := by rfl

/-- `toWork` on a nonterminal. -/
@[simp]
theorem toWork_nonterminal {T N : Type*} (A : N) :
    toWork (T := T) (.nonterminal A) = .workNT A := by rfl

/-- Erase blanks and boundary markers back to `Symbol T N`. -/
def eraseBlank {T N : Type*} : List (PadSym T N) → List (Symbol T N)
  | [] => []
  | .workNT A :: xs => .nonterminal A :: eraseBlank xs
  | .workT a :: xs => .terminal a :: eraseBlank xs
  | _ :: xs => eraseBlank xs

/-- `eraseBlank` on `[]`. -/
@[simp]
theorem eraseBlank_nil {T N : Type*} : eraseBlank (T := T) (N := N) [] = [] := by rfl

/-- `eraseBlank` on `.workNT A :: xs`. -/
@[simp]
theorem eraseBlank_cons_workNT {T N : Type*} (A : N) (xs : List (PadSym T N)) :
    eraseBlank (.workNT A :: xs) = .nonterminal A :: eraseBlank xs := by rfl

/-- `eraseBlank` on `.workT a :: xs`. -/
@[simp]
theorem eraseBlank_cons_workT {T N : Type*} (a : T) (xs : List (PadSym T N)) :
    eraseBlank (.workT a :: xs) = .terminal a :: eraseBlank xs := by rfl

/-- `eraseBlank` on `.blank :: xs`. -/
@[simp]
theorem eraseBlank_cons_blank {T N : Type*} (xs : List (PadSym T N)) :
    eraseBlank (.blank :: xs) = eraseBlank xs := by rfl

/-- `eraseBlank` on `.markE :: xs`. -/
@[simp]
theorem eraseBlank_cons_markE {T N : Type*} (xs : List (PadSym T N)) :
    eraseBlank (.markE :: xs) = eraseBlank xs := by rfl

/-- `eraseBlank` distributes over append. -/
theorem eraseBlank_append {T N : Type*} (u v : List (PadSym T N)) :
    eraseBlank (u ++ v) = eraseBlank u ++ eraseBlank v := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> simp [eraseBlank, ih]

/-- `eraseBlank` is a left inverse to `List.map toWork`. -/
theorem eraseBlank_map_toWork {T N : Type*} (u : List (Symbol T N)) :
    eraseBlank (u.map toWork) = u := by
  induction u with
  | nil => rfl
  | cons s u ih => cases s <;> simp [toWork, ih]

/-- `eraseBlank` erases a block of blanks. -/
theorem eraseBlank_replicate_blank {T N : Type*} (k : ℕ) :
    eraseBlank (T := T) (N := N) (List.replicate k .blank) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Finite list of nonterminals occurring in `G` (including `G.initial`). -/
noncomputable def usedNTs {T : Type*} (G : Type0Grammar T) : List G.NT := by
  classical
  let s : Finset G.NT := insert G.initial <|
    G.rules.biUnion fun r ↦
      ((r.lhs ++ r.rhs).filterMap fun sym ↦ match sym with
        | .nonterminal A => some A
        | .terminal _ => none).toFinset
  exact s.toList

/-- Finite list of terminals occurring in `G.rules`. -/
noncomputable def usedTerms {T : Type*} (G : Type0Grammar T) : List T := by
  classical
  let s : Finset T :=
    G.rules.biUnion fun r ↦
      ((r.lhs ++ r.rhs).filterMap fun sym ↦ match sym with
        | .terminal a => some a
        | .nonterminal _ => none).toFinset
  exact s.toList

/-- `G.initial` always belongs to `usedNTs G`. -/
theorem initial_mem_usedNTs {T : Type*} (G : Type0Grammar T) :
    G.initial ∈ usedNTs G := by
  classical
  simp [usedNTs]

/-- Predicate asserting that a grammar symbol appears in `usedNTs G` or `usedTerms G`. -/
def IsUsedSym {T : Type*} (G : Type0Grammar T) : Symbol T G.NT → Prop
  | .nonterminal A => A ∈ usedNTs G
  | .terminal a => a ∈ usedTerms G

/-- `IsUsedSym` on a nonterminal. -/
@[simp]
theorem isUsedSym_nonterminal {T : Type*} {G : Type0Grammar T} (A : G.NT) :
    IsUsedSym G (.nonterminal A) ↔ A ∈ usedNTs G :=
  Iff.rfl

/-- `IsUsedSym` on a terminal. -/
@[simp]
theorem isUsedSym_terminal {T : Type*} {G : Type0Grammar T} (a : T) :
    IsUsedSym G (.terminal a) ↔ a ∈ usedTerms G :=
  Iff.rfl

/-- Every symbol appearing in a rule of `G` belongs to `usedNTs G` or `usedTerms G`. -/
theorem mem_used_of_mem_rule {T : Type*} (G : Type0Grammar T)
    {r : Type0Rule T G.NT} (hr : r ∈ G.rules) {s : Symbol T G.NT}
    (hs : s ∈ r.lhs ++ r.rhs) :
    IsUsedSym G s := by
  classical
  cases s with
  | nonterminal A =>
    simp only [IsUsedSym, usedNTs, Finset.mem_toList, Finset.mem_insert, Finset.mem_biUnion,
      List.mem_toFinset, List.mem_filterMap]
    exact Or.inr ⟨r, hr, .nonterminal A, hs, rfl⟩
  | terminal a =>
    simp only [IsUsedSym, usedTerms, Finset.mem_toList, Finset.mem_biUnion,
      List.mem_toFinset, List.mem_filterMap]
    exact ⟨r, hr, .terminal a, hs, rfl⟩

/-- Every symbol in a sentential form derived from `G.initial` belongs to `usedNTs G` or
`usedTerms G`. -/
theorem mem_usedTerms_of_derives {T : Type*} {G : Type0Grammar T}
    {u : List (Symbol T G.NT)} (h : G.Derives [.nonterminal G.initial] u) :
    ∀ s ∈ u, IsUsedSym G s := by
  induction h with
  | refl =>
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact initial_mem_usedNTs G
  | tail _ hstep ih =>
    obtain ⟨r, hr, hrw⟩ := Type0Grammar.produces_iff.mp hstep
    obtain ⟨p, q, hpq, rfl⟩ := Type0Rule.rewrites_iff.mp hrw
    intro s hs
    simp only [List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · exact ih s (by rw [hpq]; simp [hs])
    · exact mem_used_of_mem_rule G hr (List.mem_append_right _ hs)
    · exact ih s (by rw [hpq]; simp [hs])

/-- Padded rewriting dominoes on `PadSym T G.NT` simulating reversed `G`-derivations with
non-length-increasing rules plus `[.markE] → [.markE, .blank]`. -/
inductive PadRule {T : Type*} (G : Type0Grammar T) : Domino (PadSym T G.NT) → Prop
  /-- Padded reversed grammar rule `□^k ++ lhs^R → rhs^R`. -/
  | grammar (r : Type0Rule T G.NT) (hr : r ∈ G.rules) :
      PadRule G
        ⟨List.replicate ((r.rhs.map toWork).reverse.length - (r.lhs.map toWork).reverse.length)
            .blank ++ (r.lhs.map toWork).reverse,
          (r.rhs.map toWork).reverse⟩
  /-- Right swap `x □ → □ x`. -/
  | swapR (x : PadSym T G.NT) (hx : (∃ A ∈ usedNTs G, x = .workNT A) ∨
      (∃ a ∈ usedTerms G, x = .workT a)) :
      PadRule G ⟨[x, .blank], [.blank, x]⟩
  /-- Left swap `□ x → x □`. -/
  | swapL (x : PadSym T G.NT) (hx : (∃ A ∈ usedNTs G, x = .workNT A) ∨
      (∃ a ∈ usedTerms G, x = .workT a)) :
      PadRule G ⟨[.blank, x], [x, .blank]⟩
  /-- Erase a single blank `□ → ε`. -/
  | eraseBlankRule : PadRule G ⟨[.blank], []⟩
  /-- Generate a single blank next to the left marker `e → e □`. -/
  | genBlank : PadRule G ⟨[.markE], [.markE, .blank]⟩

private theorem padRule_blank_swap_left {T : Type*} {G : Type0Grammar T}
    {u : List (PadSym T G.NT)}
    (hu : ∀ x ∈ u, (∃ A ∈ usedNTs G, x = .workNT A) ∨ (∃ a ∈ usedTerms G, x = .workT a)) :
    Relation.ReflTransGen (Rewrites (PadRule G)) (.blank :: u) (u ++ [.blank]) := by
  induction u with
  | nil => exact .refl
  | cons x u ih =>
    have hx := hu x List.mem_cons_self
    have h1 : Rewrites (PadRule G) (.blank :: x :: u) (x :: .blank :: u) :=
      ⟨[], ⟨[.blank, x], [x, .blank]⟩, u, .swapL x hx, rfl, rfl⟩
    have h2 := reflTransGen_rewrites_append_left
      (ih (fun y hy ↦ hu y (List.mem_cons_of_mem x hy))) [x]
    exact Relation.ReflTransGen.head h1 h2

private theorem padRule_gen_blanks {T : Type*} {G : Type0Grammar T} (k : ℕ) :
    Relation.ReflTransGen (Rewrites (PadRule G))
      [.markE] (.markE :: List.replicate k .blank) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    have hstep : Rewrites (PadRule G) (.markE :: List.replicate k .blank)
        (.markE :: List.replicate (k + 1) .blank) :=
      ⟨[], ⟨[.markE], [.markE, .blank]⟩, List.replicate k .blank, .genBlank, rfl, by
        simp [List.replicate_succ]⟩
    exact ih.tail hstep

private theorem padRule_blanks_swap_left {T : Type*} {G : Type0Grammar T} (k : ℕ)
    {u : List (PadSym T G.NT)}
    (hu : ∀ x ∈ u, (∃ A ∈ usedNTs G, x = .workNT A) ∨ (∃ a ∈ usedTerms G, x = .workT a)) :
    Relation.ReflTransGen (Rewrites (PadRule G))
      (List.replicate k .blank ++ u) (u ++ List.replicate k .blank) := by
  induction k with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have h1 := reflTransGen_rewrites_append_left ih [.blank]
    have h2 : Relation.ReflTransGen (Rewrites (PadRule G))
        (.blank :: u ++ List.replicate k .blank)
        (u ++ [.blank] ++ List.replicate k .blank) :=
      reflTransGen_rewrites_append_right (padRule_blank_swap_left hu) (List.replicate k .blank)
    refine h1.trans ?_
    simpa [List.append_assoc, List.replicate_succ] using h2

/-- Completeness of `PadRule G`: every `G`-derivation is simulated by `PadRule G` in reverse. -/
theorem padRule_complete {T : Type*} {G : Type0Grammar T}
    {u : List (Symbol T G.NT)} (h : G.Derives [.nonterminal G.initial] u) :
    Relation.ReflTransGen (Rewrites (PadRule G))
      [.markE, .workNT G.initial] (.markE :: (u.map toWork).reverse) := by
  induction h with
  | refl => exact .refl
  | @tail u v hder hstep ih =>
    have hused := mem_usedTerms_of_derives hder
    obtain ⟨r, hr, hrw⟩ := Type0Grammar.produces_iff.mp hstep
    obtain ⟨p, q, hpq, rfl⟩ := Type0Rule.rewrites_iff.mp hrw
    have hq_used : ∀ x ∈ (q.map toWork).reverse,
        (∃ A ∈ usedNTs G, x = .workNT A) ∨ (∃ a ∈ usedTerms G, x = .workT a) := by
      intro x hx
      rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have hs' := hused s (by rw [hpq]; simp [hs])
      cases s with
      | nonterminal A => exact Or.inl ⟨A, hs', rfl⟩
      | terminal a => exact Or.inr ⟨a, hs', rfl⟩
    let lhs' := (r.lhs.map toWork).reverse
    let rhs' := (r.rhs.map toWork).reverse
    let k := rhs'.length - lhs'.length
    have hstep1 : Relation.ReflTransGen (Rewrites (PadRule G))
        (.markE :: ((p ++ r.lhs ++ q).map toWork).reverse)
        (.markE :: (List.replicate k .blank ++ (q.map toWork).reverse ++
          lhs' ++ (p.map toWork).reverse)) := by
      have hgen := reflTransGen_rewrites_append_right (padRule_gen_blanks (G := G) k)
        (((p ++ r.lhs ++ q).map toWork).reverse)
      simpa [lhs', List.map_append, List.reverse_append, List.append_assoc] using hgen
    have hstep2 : Relation.ReflTransGen (Rewrites (PadRule G))
        (.markE :: (List.replicate k .blank ++ (q.map toWork).reverse ++
          lhs' ++ (p.map toWork).reverse))
        (.markE :: ((q.map toWork).reverse ++ List.replicate k .blank ++
          lhs' ++ (p.map toWork).reverse)) := by
      have hsw := padRule_blanks_swap_left k hq_used
      have hsw1 := reflTransGen_rewrites_append_right hsw (lhs' ++ (p.map toWork).reverse)
      have hsw2 := reflTransGen_rewrites_append_left hsw1 [.markE]
      simpa [List.append_assoc] using hsw2
    have hstep3 : Rewrites (PadRule G)
        (.markE :: ((q.map toWork).reverse ++ List.replicate k .blank ++
          lhs' ++ (p.map toWork).reverse))
        (.markE :: ((q.map toWork).reverse ++ rhs' ++ (p.map toWork).reverse)) :=
      ⟨.markE :: (q.map toWork).reverse,
        ⟨List.replicate k .blank ++ lhs', rhs'⟩, (p.map toWork).reverse,
        .grammar r hr, by simp [List.append_assoc], by simp [List.append_assoc]⟩
    have htarget : .markE :: ((q.map toWork).reverse ++ rhs' ++ (p.map toWork).reverse) =
        .markE :: ((p ++ r.rhs ++ q).map toWork).reverse := by
      simp [rhs', List.map_append, List.reverse_append, List.append_assoc]
    rw [hpq] at ih
    exact (ih.trans hstep1).trans (hstep2.tail (htarget ▸ hstep3))

/-- Soundness of `PadRule G`: erasing blanks and reversing yields a valid `G`-derivation. -/
theorem padRule_sound {T : Type*} {G : Type0Grammar T}
    {u v : List (PadSym T G.NT)}
    (h : Relation.ReflTransGen (Rewrites (PadRule G)) u v) :
    G.Derives (eraseBlank u).reverse (eraseBlank v).reverse := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨p, d, q, hd, rfl, rfl⟩ := hstep
    refine ih.trans ?_
    cases hd with
    | grammar r hr =>
      simp only [eraseBlank_append, eraseBlank_replicate_blank, List.nil_append,
        List.reverse_append]
      have h1 : (eraseBlank (r.lhs.map toWork).reverse).reverse = r.lhs := by
        rw [← List.map_reverse, eraseBlank_map_toWork, List.reverse_reverse]
      have h2 : (eraseBlank (r.rhs.map toWork).reverse).reverse = r.rhs := by
        rw [← List.map_reverse, eraseBlank_map_toWork, List.reverse_reverse]
      rw [h1, h2]
      refine Relation.ReflTransGen.single (Type0Grammar.produces_iff.mpr ⟨r, hr, ?_⟩)
      rw [Type0Rule.rewrites_iff]
      exact ⟨(eraseBlank q).reverse, (eraseBlank p).reverse,
        by simp [List.append_assoc], by simp [List.append_assoc]⟩
    | swapR x _ =>
      cases x <;> simpa [eraseBlank_append, eraseBlank] using Relation.ReflTransGen.refl
    | swapL x _ =>
      cases x <;> simpa [eraseBlank_append, eraseBlank] using Relation.ReflTransGen.refl
    | eraseBlankRule =>
      simpa [eraseBlank_append, eraseBlank] using Relation.ReflTransGen.refl
    | genBlank =>
      simpa [eraseBlank_append, eraseBlank] using Relation.ReflTransGen.refl

/-- Finite list of all dominoes used to encode `G` into the third Geffert normal form. -/
noncomputable def allPadDominoes {T : Type*} (G : Type0Grammar T) :
    List (Domino (PadSym T G.NT)) := by
  classical
  let workSyms : List (PadSym T G.NT) :=
    (usedNTs G).map .workNT ++ (usedTerms G).map .workT
  let gramDoms : List (Domino (PadSym T G.NT)) :=
    G.rules.toList.map fun r ↦
      let lhs' := (r.lhs.map toWork).reverse
      let rhs' := (r.rhs.map toWork).reverse
      ⟨List.replicate (rhs'.length - lhs'.length) .blank ++ lhs', rhs'⟩
  let swapRDoms : List (Domino (PadSym T G.NT)) :=
    workSyms.map fun x ↦ ⟨[x, .blank], [.blank, x]⟩
  let swapLDoms : List (Domino (PadSym T G.NT)) :=
    workSyms.map fun x ↦ ⟨[.blank, x], [x, .blank]⟩
  let copyDoms : List (Domino (PadSym T G.NT)) :=
    (workSyms ++ [PadSym.blank, PadSym.markE]).map copy
  let firstDoms : List (Domino (PadSym T G.NT)) :=
    (usedTerms G).map fun a ↦ ⟨[.markH, .markE, .workT a], [.out a]⟩
  let midDoms : List (Domino (PadSym T G.NT)) :=
    (usedTerms G).map fun a ↦ ⟨[.workT a], [.out a]⟩
  let lastDoms : List (Domino (PadSym T G.NT)) :=
    (usedTerms G).map fun a ↦ ⟨[.workT a], [.out a, .markH]⟩
  let singleDoms : List (Domino (PadSym T G.NT)) :=
    (usedTerms G).map fun a ↦ ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩
  exact [⟨[.blank], []⟩, ⟨[.markE], [.markE, .blank]⟩] ++
    gramDoms ++ swapRDoms ++ swapLDoms ++ copyDoms ++
    firstDoms ++ midDoms ++ lastDoms ++ singleDoms

/-- Finite alphabet covering every symbol occurring in `allPadDominoes G` and output words. -/
noncomputable def padElems {T : Type*} (G : Type0Grammar T) : List (PadSym T G.NT) :=
  (usedTerms G).map .out ++ (usedNTs G).map .workNT ++ (usedTerms G).map .workT ++
    [.blank, .markE, .markH]

/-- Membership of `padElems G` for markers and blanks. -/
theorem markers_mem_padElems {T : Type*} (G : Type0Grammar T) :
    PadSym.blank ∈ padElems G ∧ PadSym.markE ∈ padElems G ∧ PadSym.markH ∈ padElems G := by
  simp [padElems]

/-- Membership of `padElems G` for `out a`. -/
theorem out_mem_padElems {T : Type*} {G : Type0Grammar T} {a : T} (ha : a ∈ usedTerms G) :
    PadSym.out a ∈ padElems G := by
  simp [padElems, ha]

/-- Membership of `padElems G` for `workNT A`. -/
theorem workNT_mem_padElems {T : Type*} {G : Type0Grammar T} {A : G.NT} (hA : A ∈ usedNTs G) :
    PadSym.workNT A ∈ padElems G := by
  simp [padElems, hA]

/-- Core (non-input) dominoes: padded rewriting rules and copies of working symbols. -/
inductive IsCoreDom {T : Type*} (G : Type0Grammar T) (d : Domino (PadSym T G.NT)) : Prop
  /-- A padded grammar/swap/blank rule. -/
  | pad (h : PadRule G d) : IsCoreDom G d
  /-- A copy domino on a working symbol, blank, or left end-marker `markE`. -/
  | copyWork (x : PadSym T G.NT) (hx : (∃ A ∈ usedNTs G, x = .workNT A) ∨
      (∃ a ∈ usedTerms G, x = .workT a) ∨ x = .blank ∨ x = .markE) :
      d = copy x → IsCoreDom G d

/-- Classification of every domino in `allPadDominoes G`. -/
theorem mem_allPadDominoes_iff {T : Type*} {G : Type0Grammar T}
    {d : Domino (PadSym T G.NT)} :
    d ∈ allPadDominoes G ↔
      IsCoreDom G d ∨
      (∃ a ∈ usedTerms G, d = ⟨[.markH, .markE, .workT a], [.out a]⟩) ∨
      (∃ a ∈ usedTerms G, d = ⟨[.workT a], [.out a]⟩) ∨
      (∃ a ∈ usedTerms G, d = ⟨[.workT a], [.out a, .markH]⟩) ∨
      (∃ a ∈ usedTerms G, d = ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩) := by
  classical
  simp only [allPadDominoes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, Finset.mem_toList]
  constructor
  · intro h
    rcases h with (((((((((h1 | h2) | ⟨r, hr, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
        ⟨x, hx, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact Or.inl (.pad (h1 ▸ .eraseBlankRule))
    · exact Or.inl (.pad (h2 ▸ .genBlank))
    · exact Or.inl (.pad (.grammar r hr))
    · refine Or.inl (.pad (.swapR x ?_))
      rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩
      · exact Or.inl ⟨A, hA, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩
    · refine Or.inl (.pad (.swapL x ?_))
      rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩
      · exact Or.inl ⟨A, hA, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩
    · refine Or.inl (.copyWork x ?_ rfl)
      rcases hx with (⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩) | (rfl | rfl)
      · exact Or.inl ⟨A, hA, rfl⟩
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩)))
  · intro h
    rcases h with (⟨hpad⟩ | ⟨x, hx, rfl⟩) | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ |
        ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · cases hpad with
      | grammar r hr => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inr ⟨r, hr, rfl⟩)))))))
      | swapR x hx =>
        refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, ?_, rfl⟩))))))
        rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Or.inl ⟨A, hA, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
      | swapL x hx =>
        refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, ?_, rfl⟩)))))
        rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Or.inl ⟨A, hA, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
      | eraseBlankRule => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inl rfl))))))))
      | genBlank => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inr rfl))))))))
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, ?_, rfl⟩))))
      rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl
      · exact Or.inl (Or.inl ⟨A, hA, rfl⟩)
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inr ⟨a, ha, rfl⟩

/-- Every symbol appearing in any domino of `allPadDominoes G` belongs to `padElems G`. -/
theorem allPadDominoes_mem_padElems {T : Type*} (G : Type0Grammar T)
    {d : Domino (PadSym T G.NT)} (hd : d ∈ allPadDominoes G) :
    (∀ x ∈ d.top, x ∈ padElems G) ∧ (∀ x ∈ d.bottom, x ∈ padElems G) := by
  have hmem_work : ∀ s : Symbol T G.NT, IsUsedSym G s → toWork s ∈ padElems G := by
    intro s hs
    cases s with
    | nonterminal A =>
      simp only [IsUsedSym] at hs
      simp [padElems, hs]
    | terminal a =>
      simp only [IsUsedSym] at hs
      simp [padElems, hs]
  rw [mem_allPadDominoes_iff] at hd
  rcases hd with (⟨hpad⟩ | ⟨x, hx, rfl⟩) | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ |
      ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · cases hpad with
    | grammar r hr =>
      constructor
      · intro x hx
        simp only [List.mem_append, List.mem_replicate, List.mem_reverse, List.mem_map] at hx
        rcases hx with ⟨-, rfl⟩ | ⟨s, hs, rfl⟩
        · simp [padElems]
        · exact hmem_work s (mem_used_of_mem_rule G hr (List.mem_append_left _ hs))
      · intro x hx
        simp only [List.mem_reverse, List.mem_map] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        exact hmem_work s (mem_used_of_mem_rule G hr (List.mem_append_right _ hs))
    | swapR x hx =>
      rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩
      · simp [padElems, hA]
      · simp [padElems, ha]
    | swapL x hx =>
      rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩
      · simp [padElems, hA]
      · simp [padElems, ha]
    | eraseBlankRule => simp [padElems]
    | genBlank => simp [padElems]
  · rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl
    · simp [copy, padElems, hA]
    · simp [copy, padElems, ha]
    · simp [copy, padElems]
    · simp [copy, padElems]
  · simp [padElems, ha]
  · simp [padElems, ha]
  · simp [padElems, ha]
  · simp [padElems, ha]

/-- Structural invariants of core dominoes. -/
theorem isCoreDom_props {T : Type*} {G : Type0Grammar T}
    {d : Domino (PadSym T G.NT)} (hd : IsCoreDom G d) :
    (PadRule G d ∨ d.top = d.bottom) ∧
    (PadSym.markH ∉ d.top ∧ PadSym.markH ∉ d.bottom) ∧
    (∀ a : T, PadSym.out a ∉ d.top ∧ PadSym.out a ∉ d.bottom) ∧
    (d.top = [.markE] ∧ (d.bottom = [.markE] ∨ d.bottom = [.markE, .blank]) ∨
      (PadSym.markE ∉ d.top ∧ PadSym.markE ∉ d.bottom ∧ d.bottom.length ≤ d.top.length)) := by
  have hno_work : ∀ u : List (Symbol T G.NT),
      PadSym.markH ∉ (u.map toWork).reverse ∧
      PadSym.markE ∉ (u.map toWork).reverse ∧
      ∀ a : T, PadSym.out a ∉ (u.map toWork).reverse := by
    intro u
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp only [List.mem_reverse, List.mem_map] at h
      obtain ⟨s, -, hs⟩ := h; cases s <;> simp at hs
    · intro h; simp only [List.mem_reverse, List.mem_map] at h
      obtain ⟨s, -, hs⟩ := h; cases s <;> simp at hs
    · intro a h; simp only [List.mem_reverse, List.mem_map] at h
      obtain ⟨s, -, hs⟩ := h; cases s <;> simp at hs
  cases hd with
  | pad hpad =>
    cases hpad with
    | grammar r hr =>
      obtain ⟨hH1, hE1, hO1⟩ := hno_work r.lhs
      obtain ⟨hH2, hE2, hO2⟩ := hno_work r.rhs
      refine ⟨Or.inl (.grammar r hr), ⟨?_, hH2⟩, fun a ↦ ⟨?_, hO2 a⟩, Or.inr ⟨?_, hE2, ?_⟩⟩
      · simp [hH1]
      · simp [hO1 a]
      · simp [hE1]
      · simp; omega
    | swapR x hx =>
      rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨Or.inl (.swapR _ (Or.inl ⟨A, hA, rfl⟩)), by simp, fun _ ↦ by simp,
          Or.inr ⟨by simp, by simp, by simp⟩⟩
      · exact ⟨Or.inl (.swapR _ (Or.inr ⟨a, ha, rfl⟩)), by simp, fun _ ↦ by simp,
          Or.inr ⟨by simp, by simp, by simp⟩⟩
    | swapL x hx =>
      rcases hx with ⟨A, hA, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨Or.inl (.swapL _ (Or.inl ⟨A, hA, rfl⟩)), by simp, fun _ ↦ by simp,
          Or.inr ⟨by simp, by simp, by simp⟩⟩
      · exact ⟨Or.inl (.swapL _ (Or.inr ⟨a, ha, rfl⟩)), by simp, fun _ ↦ by simp,
          Or.inr ⟨by simp, by simp, by simp⟩⟩
    | eraseBlankRule =>
      exact ⟨Or.inl .eraseBlankRule, by simp, fun _ ↦ by simp, Or.inr ⟨by simp, by simp, by simp⟩⟩
    | genBlank =>
      exact ⟨Or.inl .genBlank, by simp, fun _ ↦ by simp, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  | copyWork x hx heq =>
    subst heq
    rcases hx with ⟨A, -, rfl⟩ | ⟨a, -, rfl⟩ | rfl | rfl
    · exact ⟨Or.inr rfl, by simp [copy], fun _ ↦ by simp [copy],
        Or.inr ⟨by simp [copy], by simp [copy], le_rfl⟩⟩
    · exact ⟨Or.inr rfl, by simp [copy], fun _ ↦ by simp [copy],
        Or.inr ⟨by simp [copy], by simp [copy], le_rfl⟩⟩
    · exact ⟨Or.inr rfl, by simp [copy], fun _ ↦ by simp [copy],
        Or.inr ⟨by simp [copy], by simp [copy], le_rfl⟩⟩
    · exact ⟨Or.inr rfl, by simp [copy], fun _ ↦ by simp [copy], Or.inl ⟨rfl, Or.inl rfl⟩⟩

/-- Core domino soundness: if `σ` uses only core dominoes and
`(.markE :: v) ++ tops σ = bottoms σ ++ [.markE, .workNT G.initial]` with `.markE ∉ v`,
then `[.markE, .workNT G.initial] ⇒_{PadRule}^* .markE :: v`. -/
theorem padRule_of_core_dominoes {T : Type*} {G : Type0Grammar T} :
    ∀ (n : ℕ) (σ : List (Domino (PadSym T G.NT))) (v : List (PadSym T G.NT)),
      σ.length = n →
      (∀ d ∈ σ, IsCoreDom G d) →
      PadSym.markE ∉ v →
      (.markE :: v) ++ tops σ = bottoms σ ++ [.markE, .workNT G.initial] →
      Relation.ReflTransGen (Rewrites (PadRule G))
        [.markE, .workNT G.initial] (.markE :: v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ v hn hσ hv heq
  have hrule : ∀ τ : List (Domino (PadSym T G.NT)), (∀ d ∈ τ, IsCoreDom G d) →
      Relation.ReflTransGen (Rewrites (PadRule G)) (tops τ) (bottoms τ) :=
    fun τ hτ ↦ reflTransGen_tops_bottoms fun d hd ↦ (isCoreDom_props (hτ d hd)).1
  by_cases hEbot : PadSym.markE ∈ bottoms σ
  · have hmem : ∃ d ∈ σ, PadSym.markE ∈ d.bottom := by
      simpa [bottoms, List.mem_flatMap] using hEbot
    obtain ⟨σ₁, d, σ₂, rfl, hdE, hσ₁⟩ := List.exists_eq_append_cons_of_exists_mem hmem
    have hnotE_bot1 : PadSym.markE ∉ bottoms σ₁ := by
      intro hm
      obtain ⟨d', hd', hm'⟩ := List.mem_flatMap.mp hm
      exact hσ₁ d' hd' hm'
    have hdcore : IsCoreDom G d := hσ d (by simp)
    have hdE_form : d.top = [.markE] ∧ (d.bottom = [.markE] ∨ d.bottom = [.markE, .blank]) := by
      rcases (isCoreDom_props hdcore).2.2.2 with h1 | ⟨-, hnoE, -⟩
      · exact h1
      · exact absurd hdE hnoE
    obtain ⟨hdtop, hdbot⟩ := hdE_form
    obtain ⟨r, hr_eq, hr_noE⟩ : ∃ r, d.bottom = .markE :: r ∧ PadSym.markE ∉ r := by
      rcases hdbot with h1 | h1
      · exact ⟨[], h1, by simp⟩
      · exact ⟨[.blank], h1, by simp⟩
    have hnotE_top1 : PadSym.markE ∉ tops σ₁ := by
      intro hm
      obtain ⟨d', hd', hm'⟩ := List.mem_flatMap.mp hm
      rcases (isCoreDom_props (hσ d' (by simp [hd']))).2.2.2 with ⟨-, hb⟩ | ⟨hnt, -, -⟩
      · rcases hb with hb | hb <;> exact hσ₁ d' hd' (by simp [hb])
      · exact hnt hm'
    have hsplit1 : ([] : List (PadSym T G.NT)) ++
        .markE :: (v ++ tops σ₁ ++ .markE :: tops σ₂) =
        bottoms σ₁ ++ .markE :: (r ++ bottoms σ₂ ++ [.markE, .workNT G.initial]) := by
      simpa [tops_append, tops_cons, bottoms_append, bottoms_cons, hdtop, hr_eq,
        List.append_assoc] using heq
    obtain ⟨hbot1, heq2⟩ :=
      (List.append_cons_inj_of_notMem_prefix (by simp) hnotE_bot1).mp hsplit1
    have htop1_erase : Relation.ReflTransGen (Rewrites (PadRule G)) (tops σ₁) [] := by
      simpa [← hbot1] using hrule σ₁ (fun d' hd' ↦ hσ d' (by simp [hd']))
    by_cases hEbot2 : PadSym.markE ∈ bottoms σ₂
    · have hmem2 : ∃ d' ∈ σ₂, PadSym.markE ∈ d'.bottom := by
        simpa [bottoms, List.mem_flatMap] using hEbot2
      obtain ⟨σ₂a, d', σ₂b, rfl, hd'E, hσ₂a⟩ := List.exists_eq_append_cons_of_exists_mem hmem2
      have hnotE_bot2a : PadSym.markE ∉ bottoms σ₂a := by
        intro hm
        obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp hm
        exact hσ₂a x hx hxm
      have hnotE_top2a : PadSym.markE ∉ tops σ₂a := by
        intro hm
        obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp hm
        rcases (isCoreDom_props (hσ x (by simp [hx]))).2.2.2 with ⟨-, hb⟩ | ⟨hnt, -, -⟩
        · rcases hb with hb | hb <;> exact hσ₂a x hx (by simp [hb])
        · exact hnt hxm
      have hd'core : IsCoreDom G d' := hσ d' (by simp)
      obtain ⟨hd'top, r', hr'_eq⟩ : ∃ (h1 : d'.top = [.markE]) (r' : List (PadSym T G.NT)),
          d'.bottom = .markE :: r' := by
        rcases (isCoreDom_props hd'core).2.2.2 with ⟨ht, hb⟩ | ⟨-, hnoE, -⟩
        · rcases hb with hb | hb
          · exact ⟨ht, [], hb⟩
          · exact ⟨ht, [.blank], hb⟩
        · exact absurd hd'E hnoE
      have hsplit2 : (v ++ tops σ₁) ++ .markE :: (tops σ₂a ++ .markE :: tops σ₂b) =
          (r ++ bottoms σ₂a) ++ .markE :: (r' ++ bottoms σ₂b ++ [.markE, .workNT G.initial]) := by
        simpa [tops_append, tops_cons, bottoms_append, bottoms_cons, hd'top, hr'_eq,
          List.append_assoc] using heq2
      have hno1 : PadSym.markE ∉ v ++ tops σ₁ := by simp [hv, hnotE_top1]
      have hno2 : PadSym.markE ∉ r ++ bottoms σ₂a := by simp [hr_noE, hnotE_bot2a]
      obtain ⟨hv_eq, hrem⟩ := (List.append_cons_inj_of_notMem_prefix hno1 hno2).mp hsplit2
      have hrec_eq : (.markE :: tops σ₂a) ++ tops (d' :: σ₂b) =
          bottoms (d' :: σ₂b) ++ [.markE, .workNT G.initial] := by
        simp only [tops_cons, bottoms_cons, hd'top, hr'_eq, List.cons_append, List.append_assoc]
        exact congrArg (List.cons PadSym.markE) (by simpa [List.append_assoc] using hrem)
      have hlt : (d' :: σ₂b).length < n := by
        rw [← hn]
        simp
        omega
      have hih := ih (d' :: σ₂b).length hlt (d' :: σ₂b) (tops σ₂a) rfl
        (fun x hx ↦ hσ x (by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp
          · simp [hx]))
        hnotE_top2a hrec_eq
      have hstep_mid : Relation.ReflTransGen (Rewrites (PadRule G))
          (.markE :: tops σ₂a) (.markE :: (r ++ bottoms σ₂a)) := by
        have := hrule (d :: σ₂a) (fun x hx ↦ hσ x (by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp
          · simp [hx]))
        simpa [tops_cons, bottoms_cons, hdtop, hr_eq] using this
      have hstep_end : Relation.ReflTransGen (Rewrites (PadRule G))
          (.markE :: (v ++ tops σ₁)) (.markE :: v) := by
        simpa [List.append_assoc] using reflTransGen_rewrites_append_left htop1_erase (.markE :: v)
      exact (hih.trans hstep_mid).trans (hv_eq ▸ hstep_end)
    · have hsplit2 : (v ++ tops σ₁) ++ .markE :: tops σ₂ =
          (r ++ bottoms σ₂) ++ .markE :: [.workNT G.initial] := by
        simpa [List.append_assoc] using heq2
      have hno1 : PadSym.markE ∉ v ++ tops σ₁ := by simp [hv, hnotE_top1]
      have hno2 : PadSym.markE ∉ r ++ bottoms σ₂ := by simp [hr_noE, hEbot2]
      obtain ⟨hv_eq, htop2⟩ := (List.append_cons_inj_of_notMem_prefix hno1 hno2).mp hsplit2
      have hstep_mid : Relation.ReflTransGen (Rewrites (PadRule G))
          [.markE, .workNT G.initial] (.markE :: (r ++ bottoms σ₂)) := by
        have := hrule (d :: σ₂) (fun x hx ↦ hσ x (by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp
          · simp [hx]))
        simpa [tops_cons, bottoms_cons, hdtop, hr_eq, htop2] using this
      have hstep_end : Relation.ReflTransGen (Rewrites (PadRule G))
          (.markE :: (v ++ tops σ₁)) (.markE :: v) := by
        simpa [List.append_assoc] using reflTransGen_rewrites_append_left htop1_erase (.markE :: v)
      exact hstep_mid.trans (hv_eq ▸ hstep_end)
  · have hsplit : ([] : List (PadSym T G.NT)) ++ .markE :: (v ++ tops σ) =
        bottoms σ ++ .markE :: [.workNT G.initial] := by
      simpa [List.append_assoc] using heq
    obtain ⟨hbot, htop⟩ := (List.append_cons_inj_of_notMem_prefix (by simp) hEbot).mp hsplit
    have htop_erase : Relation.ReflTransGen (Rewrites (PadRule G)) (tops σ) [] := by
      simpa [← hbot] using hrule σ hσ
    have hstep := reflTransGen_rewrites_append_left htop_erase (.markE :: v)
    simpa [htop] using hstep

end Papers.arxiv_2208_14728

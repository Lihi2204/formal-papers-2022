module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.EffectiveClosure
public import Papers.arxiv_2212_01301.ParikhCFG

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sections
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections

/-!
# Computable Effective Parikh's Theorem for Raw Context-Free Grammars (`RawCFG`)

This module defines a `Primcodable` encoding `RawCFG` of context-free grammars over `Fin d`,
implements a primitive-recursive Parikh semilinear enumeration `rawCFGParikh` based on the
height-bounded tree/context decomposition `parikhImage_cfg_height_decomp`, and proves:

1. `primrec_rawCFGParikh`: `rawCFGParikh d` is primitive recursive.
2. `eval_rawCFGParikh`:
   `SemilinearRep.eval (rawSLToRep d (rawCFGParikh d G)) = parikhImage (G.lang d)`.
3. `effective_decidable_of_mem_effWeakCodingSemilinearFamily` and
   `effWeakCodingSemilinearFamily_lt_recursiveFamily`: effective semilinearity, decidable
   emptiness/infiniteness/membership (`IsRecursive`), and strict containment in `recursiveFamily`
   for every family contained in `effWeakCodingSemilinearFamily`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib Cslib.Language Cslib.Automata

/-! ### Effective Decidability Consequences of `effWeakCodingSemilinearFamily` -/

/-- Any language `L ∈ effWeakCodingSemilinearFamily.mem (Fin d)` admits a computable map
`f : RawDFA → RawSL` computing `parikhImage (L ⊓ D.lang d)`, deciding emptiness and infiniteness
of `L ⊓ D.lang d`, and deciding membership (`IsRecursive L`). -/
theorem effective_decidable_of_isEffWeakCodingSemilinear {d : ℕ} {L : Language (Fin d)}
    (hL : IsEffWeakCodingSemilinear L) :
    (∃ f : RawDFA → RawSL, Computable f ∧
      (∀ D : RawDFA,
        SemilinearRep.eval (rawSLToRep d (f D)) = parikhImage (L ⊓ D.lang d)) ∧
      (∀ D : RawDFA, rawSLIsEmpty (f D) = true ↔ L ⊓ D.lang d = 0) ∧
      (∀ D : RawDFA, rawSLIsInfinite d (f D) = true ↔ (L ⊓ D.lang d).Infinite)) ∧
    IsRecursive L := by
  let idHom : Language.Hom (Fin d) (Fin d) := Language.Hom.lift fun a => [a]
  have hid_wc : IsWeakCoding idHom := by
    rw [isWeakCoding_iff]; intro a; simp [idHom, Language.Hom.lift_eq_flatMap]
  have hpre_id : L.preimage idHom = L := by
    ext w
    rw [Language.mem_preimage]
    have hid : idHom w = w := by
      dsimp only [idHom]
      rw [Language.Hom.lift_eq_flatMap]
      induction w with
      | nil => rfl
      | cons a w ih => simp [ih]
    rw [hid]
  obtain ⟨f, hf, hspec⟩ := isEffWeakCodingSemilinear_iff.mp hL d idHom hid_wc
  simp only [hpre_id] at hspec
  have hempty : ∀ D : RawDFA, rawSLIsEmpty (f D) = true ↔ L ⊓ D.lang d = 0 := by
    intro D
    rw [rawSLIsEmpty_iff d, hspec D]
    constructor
    · intro h
      ext w
      refine ⟨fun hw => ?_, fun h0 => False.elim h0⟩
      have hp : parikh w ∈ parikhImage (L ⊓ D.lang d) := mem_parikhImage.mpr ⟨w, hw, rfl⟩
      rw [h] at hp; exact hp
    · intro h
      rw [h]; ext v; simp only [mem_parikhImage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hw, _⟩; exact hw
  have hinf : ∀ D : RawDFA, rawSLIsInfinite d (f D) = true ↔ (L ⊓ D.lang d).Infinite := by
    intro D
    rw [rawSLIsInfinite_iff d, hspec D]
    constructor
    · intro hpi hfin
      have hpi_eq : parikhImage (L ⊓ D.lang d) =
          parikh '' (L ⊓ D.lang d : Set (List (Fin d))) :=
        Set.ext fun v => mem_parikhImage
      rw [hpi_eq] at hpi
      exact hpi (hfin.image parikh)
    · intro hLinf
      by_contra hpi_fin
      rw [Set.not_infinite] at hpi_fin
      have hlen_bdd : ∃ B : ℕ, ∀ v ∈ parikhImage (L ⊓ D.lang d), ∑ i : Fin d, v i ≤ B := by
        let img : Set ℕ :=
          (fun v : Fin d → ℕ => ∑ i : Fin d, v i) '' parikhImage (L ⊓ D.lang d)
        have hfin_img : img.Finite := hpi_fin.image _
        exact ⟨hfin_img.toFinset.sup id, fun v hv =>
          Finset.le_sup (f := id) (hfin_img.mem_toFinset.mpr ⟨v, hv, rfl⟩)⟩
      obtain ⟨B, hB⟩ := hlen_bdd
      have hsub : (L ⊓ D.lang d : Set (List (Fin d))) ⊆ { w | w.length ≤ B } := by
        intro w hw
        have hle := hB (parikh w) (mem_parikhImage.mpr ⟨w, hw, rfl⟩)
        rwa [sum_parikh_eq_length] at hle
      have hfin_len : ({ w : List (Fin d) | w.length ≤ B }).Finite := by
        have hlists : ({ w : List (Fin d) | w.length ≤ B } : Set (List (Fin d))) =
            ⋃ k ∈ Finset.range (B + 1),
              ((List.replicate k (List.finRange d)).sections.toFinset : Set (List (Fin d))) := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
            Finset.mem_coe, List.mem_toFinset, List.mem_sections_replicate]
          constructor
          · intro hw; exact ⟨w.length, hw, rfl, fun a _ => List.mem_finRange a⟩
          · rintro ⟨k, hk, hwk, _⟩; omega
        rw [hlists]
        exact (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ => Finset.finite_toSet _
      exact hLinf (hfin_len.subset hsub)
  have hrec : IsRecursive L := by
    rw [isRecursive_iff]
    let dec : List (Fin d) → Bool := fun w => !(rawSLIsEmpty (f (wordRawDFA d w)))
    have hdec_comp : Computable dec :=
      Primrec.not.to_comp.comp
        (primrec_rawSLIsEmpty.to_comp.comp (hf.comp (primrec_wordRawDFA d).to_comp))
    refine ComputablePred.computable_iff.mpr ⟨dec, hdec_comp, ?_⟩
    funext w
    apply propext
    simp only [dec, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hempty, lang_wordRawDFA]
    constructor
    · intro hw hemp
      have hmem : w ∈ (L ⊓ ({w} : Language (Fin d))) := ⟨hw, rfl⟩
      rw [hemp] at hmem; exact hmem
    · intro hne
      by_contra hnot
      apply hne
      ext u
      refine ⟨?_, fun h0 => False.elim h0⟩
      rintro ⟨huL, rfl⟩
      exact hnot huL
  exact ⟨⟨f, hf, hspec, hempty, hinf⟩, hrec⟩

/-- `effWeakCodingSemilinearFamily` is strictly contained in `recursiveFamily`. -/
theorem effWeakCodingSemilinearFamily_lt_recursiveFamily :
    effWeakCodingSemilinearFamily < recursiveFamily := by
  have hle : effWeakCodingSemilinearFamily ≤ recursiveFamily := by
    intro α _ L hL
    obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    let eHom : Language.Hom (Fin d) α := Language.Hom.lift fun i => [e.symm i]
    have hpre : L.preimage eHom ∈ effWeakCodingSemilinearFamily.mem (Fin d) :=
      isFullAFL_effWeakCodingSemilinearFamily.invHom hL eHom
    exact mem_recursiveFamily_iff.mpr
      (isRecursiveLang_iff.mpr
        ⟨d, e, (effective_decidable_of_isEffWeakCodingSemilinear
          (mem_effWeakCodingSemilinearFamily_iff.mp hpre)).2⟩)
  refine lt_of_le_of_ne hle fun heq => ?_
  exact not_isHomClosed_recursiveFamily (heq ▸ isFullAFL_effWeakCodingSemilinearFamily.hom)

/-! ### Raw Computable Context-Free Grammar Encoding (`RawCFG`) -/

/-- A raw context-free grammar encoded over `ℕ` and `List`:
- nonterminals are indices `0 .. numNT - 1`,
- start nonterminal is `start`,
- each rule `(A, rhs)` has `rhs : List (Bool × ℕ)` where `(false, B)` denotes nonterminal `B`
  and `(true, a)` denotes terminal `a`. -/
@[ext]
structure RawCFG where
  /-- Number of nonterminals (`0 .. numNT - 1`). -/
  numNT : ℕ
  /-- Start nonterminal index. -/
  start : ℕ
  /-- Production list `(A, rhs)` where `(false, B)` is nonterminal `B`, `(true, a)` terminal `a`. -/
  rules : List (ℕ × List (Bool × ℕ))

/-- Equivalence identifying `RawCFG` with its tuple of fields for `Primcodable` encoding. -/
@[expose] def rawCFGEquiv : RawCFG ≃ ℕ × ℕ × List (ℕ × List (Bool × ℕ)) where
  toFun G := (G.numNT, G.start, G.rules)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RawCFG :=
  Primcodable.ofEquiv (ℕ × ℕ × List (ℕ × List (Bool × ℕ))) rawCFGEquiv

private theorem primrec_rawCFG_toEquiv : Primrec rawCFGEquiv :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)

private theorem primrec_rawCFG_ofEquiv : Primrec rawCFGEquiv.symm :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)

theorem primrec_rawCFG_numNT : Primrec RawCFG.numNT :=
  Primrec.fst.comp primrec_rawCFG_toEquiv

theorem primrec_rawCFG_start : Primrec RawCFG.start :=
  (Primrec.fst.comp Primrec.snd).comp primrec_rawCFG_toEquiv

theorem primrec_rawCFG_rules : Primrec RawCFG.rules :=
  (Primrec.snd.comp Primrec.snd).comp primrec_rawCFG_toEquiv

theorem primrec_rawCFG_mk {α : Type*} [Primcodable α]
    {f1 f2 : α → ℕ} {f3 : α → List (ℕ × List (Bool × ℕ))}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) :
    Primrec (fun a => RawCFG.mk (f1 a) (f2 a) (f3 a)) :=
  primrec_rawCFG_ofEquiv.comp (h1.pair (h2.pair h3))

/-- Decode a raw CFG symbol `(isTerm, val)` over terminal alphabet `Fin d` and nonterminals
`Fin n`. -/
def decodeRawSym (d n : ℕ) : Bool × ℕ → Option (Symbol (Fin d) (Fin n))
  | (false, B) => if h : B < n then some (Symbol.nonterminal ⟨B, h⟩) else none
  | (true, a) => if h : a < d then some (Symbol.terminal ⟨a, h⟩) else none

/-- Decode a raw CFG right-hand side over `Fin d` and `Fin n`. -/
def decodeRawRhs (d n : ℕ) : List (Bool × ℕ) → Option (List (Symbol (Fin d) (Fin n)))
  | [] => some []
  | s :: ss =>
    match decodeRawSym d n s, decodeRawRhs d n ss with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- Decode a raw CFG rule `(A, rhs)` into a Mathlib `ContextFreeRule (Fin d) (Fin n)`. -/
def decodeRawRule (d n : ℕ) (r : ℕ × List (Bool × ℕ)) : Option (ContextFreeRule (Fin d) (Fin n)) :=
  if h : r.1 < n then
    (decodeRawRhs d n r.2).map (ContextFreeRule.mk ⟨r.1, h⟩)
  else none

/-- Encode a Mathlib `Symbol (Fin d) (Fin n)` into a raw symbol `Bool × ℕ`. -/
def encodeSym {d n : ℕ} : Symbol (Fin d) (Fin n) → Bool × ℕ
  | Symbol.nonterminal B => (false, B.1)
  | Symbol.terminal a => (true, a.1)

theorem encodeSym_nonterminal {d n : ℕ} (B : Fin n) :
    encodeSym (d := d) (Symbol.nonterminal B) = (false, B.1) := by rfl

theorem encodeSym_terminal {d n : ℕ} (a : Fin d) :
    encodeSym (n := n) (Symbol.terminal a) = (true, a.1) := by rfl

private lemma decodeRawSym_encodeSym {d n : ℕ} (s : Symbol (Fin d) (Fin n)) :
    decodeRawSym d n (encodeSym s) = some s := by
  cases s with
  | nonterminal B => simp [encodeSym, decodeRawSym, B.2]
  | terminal a => simp [encodeSym, decodeRawSym, a.2]

private lemma decodeRawRhs_map_encodeSym {d n : ℕ} (rhs : List (Symbol (Fin d) (Fin n))) :
    decodeRawRhs d n (rhs.map encodeSym) = some rhs := by
  induction rhs with
  | nil => rfl
  | cons s ss ih => simp [decodeRawRhs, decodeRawSym_encodeSym, ih]

private lemma encodeSym_of_decodeRawSym {d n : ℕ} {x : Bool × ℕ} {s : Symbol (Fin d) (Fin n)}
    (h : decodeRawSym d n x = some s) : x = encodeSym s := by
  rcases x with ⟨false | true, v⟩
  · simp only [decodeRawSym] at h
    split_ifs at h with hv
    injection h with hs; subst hs; rfl
  · simp only [decodeRawSym] at h
    split_ifs at h with hv
    injection h with hs; subst hs; rfl

private lemma map_encodeSym_of_decodeRawRhs {d n : ℕ} {rhs : List (Bool × ℕ)}
    {ss : List (Symbol (Fin d) (Fin n))} (h : decodeRawRhs d n rhs = some ss) :
    rhs = ss.map encodeSym := by
  induction rhs generalizing ss with
  | nil => simp only [decodeRawRhs, Option.some.injEq] at h; subst h; rfl
  | cons x xs ih =>
    simp only [decodeRawRhs] at h
    cases hx : decodeRawSym d n x with
    | none => rw [hx] at h; cases h
    | some s =>
      cases hxs : decodeRawRhs d n xs with
      | none => rw [hx, hxs] at h; cases h
      | some ss' =>
        rw [hx, hxs] at h; injection h with heq; subst heq
        rw [List.map_cons, encodeSym_of_decodeRawSym hx, ih hxs]

/-- Exact characterization of when `decodeRawRule d n r₀` produces a rule `r`. -/
theorem decodeRawRule_eq_some_iff {d n : ℕ} {r₀ : ℕ × List (Bool × ℕ)}
    {r : ContextFreeRule (Fin d) (Fin n)} :
    decodeRawRule d n r₀ = some r ↔ r₀ = (r.input.1, r.output.map encodeSym) := by
  constructor
  · intro hdec
    simp only [decodeRawRule] at hdec
    split_ifs at hdec with hr1
    cases hR : decodeRawRhs d n r₀.2 with
    | none => rw [hR] at hdec; cases hdec
    | some ss =>
      rw [hR] at hdec; simp only [Option.map_some, Option.some.injEq] at hdec
      have h1 : r₀.1 = r.input.1 := congrArg (fun x => x.input.1) hdec
      have h2 : ss = r.output := congrArg ContextFreeRule.output hdec
      subst h2
      exact Prod.ext h1 (map_encodeSym_of_decodeRawRhs hR)
  · rintro rfl
    simp [decodeRawRule, r.input.2, decodeRawRhs_map_encodeSym]

/-- Convert a valid `RawCFG` into a Mathlib `ContextFreeGrammar (Fin d)`. -/
abbrev RawCFG.toCFG (d : ℕ) (G : RawCFG) (hs : G.start < G.numNT) :
    ContextFreeGrammar (Fin d) where
  NT := Fin G.numNT
  initial := ⟨G.start, hs⟩
  rules := (G.rules.filterMap (decodeRawRule d G.numNT)).toFinset

theorem RawCFG.mem_toCFG_rules {d : ℕ} {G : RawCFG} (hs : G.start < G.numNT)
    {r : ContextFreeRule (Fin d) (Fin G.numNT)} :
    r ∈ (G.toCFG d hs).rules ↔ ∃ raw ∈ G.rules, decodeRawRule d G.numNT raw = some r := by
  change r ∈ (G.rules.filterMap (decodeRawRule d G.numNT)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_filterMap]

/-- Language over `Fin d` generated by `G : RawCFG`. -/
def RawCFG.lang (d : ℕ) (G : RawCFG) : Language (Fin d) :=
  if h : G.start < G.numNT then (G.toCFG d h).language else 0

theorem RawCFG.lang_of_start_lt {d : ℕ} {G : RawCFG} (hs : G.start < G.numNT) :
    G.lang d = (G.toCFG d hs).language := by
  simp [RawCFG.lang, hs]

/-- Transport `ContextFreeGrammar.language` across a bijection of nonterminal types. -/
theorem cfg_language_eq_of_equiv {α : Type} (g₁ g₂ : ContextFreeGrammar α) (e : g₁.NT ≃ g₂.NT)
    (hinit : e g₁.initial = g₂.initial)
    (hrules : ∀ (A : g₁.NT) (rhs : List (Symbol α g₁.NT)),
      ⟨A, rhs⟩ ∈ g₁.rules ↔
        ⟨e A, rhs.map (fun | Symbol.nonterminal B => Symbol.nonterminal (e B)
                           | Symbol.terminal a => Symbol.terminal a)⟩ ∈ g₂.rules) :
    g₁.language = g₂.language := by
  let mapS : Symbol α g₁.NT → Symbol α g₂.NT
    | Symbol.nonterminal B => Symbol.nonterminal (e B)
    | Symbol.terminal a => Symbol.terminal a
  let mapSInv : Symbol α g₂.NT → Symbol α g₁.NT
    | Symbol.nonterminal B => Symbol.nonterminal (e.symm B)
    | Symbol.terminal a => Symbol.terminal a
  have hmap_inv : ∀ s : List (Symbol α g₂.NT), (s.map mapSInv).map mapS = s := by
    intro s; induction s with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [mapS, mapSInv, ih]
  have hinv_map : ∀ s : List (Symbol α g₁.NT), (s.map mapS).map mapSInv = s := by
    intro s; induction s with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [mapS, mapSInv, ih]
  have hfwd : ∀ {s₁ s₂ : List (Symbol α g₁.NT)},
      g₁.Derives s₁ s₂ → g₂.Derives (s₁.map mapS) (s₂.map mapS) := by
    intro s₁ s₂ hd
    induction hd using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | @head a b hprod _ ih =>
      rcases hprod with ⟨⟨A, rhs⟩, hr, hrew⟩
      rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
      have hr2 : ⟨e A, rhs.map mapS⟩ ∈ g₂.rules := (hrules A rhs).mp hr
      have hstep : g₂.Produces (p.map mapS ++ [Symbol.nonterminal (e A)] ++ q.map mapS)
          (p.map mapS ++ rhs.map mapS ++ q.map mapS) :=
        ⟨⟨e A, rhs.map mapS⟩, hr2,
          (ContextFreeRule.Rewrites.input_output.append_left (p.map mapS)).append_right
            (q.map mapS)⟩
      rw [List.map_append, List.map_append] at ih
      simpa [List.map_append, mapS] using hstep.trans_derives ih
  have hbwd : ∀ {s₁ s₂ : List (Symbol α g₂.NT)},
      g₂.Derives s₁ s₂ → g₁.Derives (s₁.map mapSInv) (s₂.map mapSInv) := by
    intro s₁ s₂ hd
    induction hd using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | @head a b hprod _ ih =>
      rcases hprod with ⟨⟨A, rhs⟩, hr, hrew⟩
      rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
      have hr1 : ⟨e.symm A, rhs.map mapSInv⟩ ∈ g₁.rules := by
        rw [hrules, e.apply_symm_apply, hmap_inv]; exact hr
      have hstep : g₁.Produces (p.map mapSInv ++ [Symbol.nonterminal (e.symm A)] ++ q.map mapSInv)
          (p.map mapSInv ++ rhs.map mapSInv ++ q.map mapSInv) :=
        ⟨⟨e.symm A, rhs.map mapSInv⟩, hr1,
          (ContextFreeRule.Rewrites.input_output.append_left (p.map mapSInv)).append_right
            (q.map mapSInv)⟩
      rw [List.map_append, List.map_append] at ih
      simpa [List.map_append, mapSInv] using hstep.trans_derives ih
  ext w
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hw
    have := hfwd hw
    simpa [mapS, hinit, List.map_map, Function.comp_def] using this
  · intro hw
    have := hbwd hw
    have hinit' : e.symm g₂.initial = g₁.initial := by rw [← hinit, e.symm_apply_apply]
    simpa [mapSInv, hinit', List.map_map, Function.comp_def] using this

/-! ### Primitive-Recursive Helpers for Height-Bounded Parikh Enumeration -/

/-- Unit vector `e_a` of dimension `d`. -/
def rawUnitVec (d a : ℕ) : RawVec :=
  (List.range d).map fun k => if k = a then 1 else 0

private theorem primrec_rawUnitVec (d : ℕ) : Primrec (rawUnitVec d) :=
  Primrec.list_map (Primrec.const (List.range d))
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd Primrec.fst)
      (Primrec.const 1) (Primrec.const 0))

private theorem rawVecToFun_unitVec {d a : ℕ} (ha : a < d) :
    rawVecToFun d (rawUnitVec d a) = parikh [⟨a, ha⟩] := by
  funext i
  rw [rawVecToFun_apply, parikh_singleton_apply]
  simp only [rawUnitVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, Option.map_some, Option.getD_some]
  by_cases h : i.1 = a
  · have hi : i = (⟨a, ha⟩ : Fin d) := Fin.ext h
    simp [hi]
  · have hi : i ≠ (⟨a, ha⟩ : Fin d) := fun heq => h (congrArg Fin.val heq)
    simp [h, hi]

/-- Sum of a list of `RawVec`s in dimension `d`. -/
def rawVecSum (d : ℕ) (vs : List RawVec) : RawVec :=
  vs.foldr (rawVecAdd d) (rawVecZero d)

private theorem primrec_rawVecSum (d : ℕ) : Primrec (rawVecSum d) :=
  Primrec.list_foldr Primrec.id (Primrec.const (rawVecZero d))
    ((primrec₂_rawVecAdd d).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private theorem rawVecToFun_sum (d : ℕ) (vs : List RawVec) :
    rawVecToFun d (rawVecSum d vs) = (vs.map (rawVecToFun d)).sum := by
  induction vs with
  | nil => simp [rawVecSum, rawVecToFun_zero]
  | cons v vs ih =>
    rw [rawVecSum, List.foldr_cons, rawVecToFun_add, List.map_cons, List.sum_cons]
    exact congrArg (rawVecToFun d v + ·) ih

/-- Powerset of a list of natural numbers (preserving `Nodup` and order). -/
def rawPowerset (xs : List ℕ) : List (List ℕ) :=
  xs.foldr (fun a acc => acc ++ acc.map (a :: ·)) [[]]

private theorem primrec_rawPowerset : Primrec rawPowerset := by
  unfold rawPowerset
  have h1 : Primrec (fun p : (List ℕ × (ℕ × List (List ℕ))) × List ℕ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have h2 : Primrec (fun p : (List ℕ × (ℕ × List (List ℕ))) × List ℕ => p.2) := Primrec.snd
  have hcons : Primrec (fun p : (List ℕ × (ℕ × List (List ℕ))) × List ℕ => p.1.2.1 :: p.2) :=
    Primrec.list_cons.comp h1 h2
  have hmap : Primrec (fun q : List ℕ × (ℕ × List (List ℕ)) =>
      q.2.2.map fun s : List ℕ => q.2.1 :: s) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd) hcons.to₂
  have hstep : Primrec₂ (fun (_ : List ℕ) (q : ℕ × List (List ℕ)) =>
      q.2 ++ q.2.map (q.1 :: ·)) :=
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) hmap).to₂
  exact Primrec.list_foldr (Primrec.id (α := List ℕ))
    (Primrec.const ([[]] : List (List ℕ))) hstep

private lemma rawPowerset_sub_nodup : ∀ {xs U : List ℕ},
    xs.Nodup → U ∈ rawPowerset xs → U.Nodup ∧ ∀ x ∈ U, x ∈ xs
  | [], U, _, hU => by
    simp only [rawPowerset, List.foldr_nil, List.mem_singleton] at hU
    subst hU; exact ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | a :: xs, U, hnd, hU => by
    rw [List.nodup_cons] at hnd
    simp only [rawPowerset, List.foldr_cons, List.mem_append, List.mem_map] at hU
    rcases hU with h1 | ⟨U', hU', rfl⟩
    · obtain ⟨hndU, hsub⟩ := rawPowerset_sub_nodup hnd.2 h1
      exact ⟨hndU, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
    · obtain ⟨hndU, hsub⟩ := rawPowerset_sub_nodup hnd.2 hU'
      refine ⟨List.nodup_cons.mpr ⟨fun ha => hnd.1 (hsub a ha), hndU⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (hsub x hx')

private lemma exists_mem_rawPowerset_of_pred (xs : List ℕ) (P : ℕ → Prop) :
    ∃ U ∈ rawPowerset xs, ∀ x, x ∈ U ↔ x ∈ xs ∧ P x := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp [rawPowerset], by simp⟩
  | cons a xs ih =>
    obtain ⟨U, hU, hspec⟩ := ih
    by_cases ha : P a
    · refine ⟨a :: U, ?_, fun x => ?_⟩
      · simp only [rawPowerset, List.foldr_cons, List.mem_append, List.mem_map]
        exact Or.inr ⟨U, hU, rfl⟩
      · simp only [List.mem_cons, hspec]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, ha⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
    · refine ⟨U, ?_, fun x => ?_⟩
      · simp only [rawPowerset, List.foldr_cons, List.mem_append]
        exact Or.inl hU
      · simp only [List.mem_cons, hspec]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact False.elim (ha h2)
          · exact ⟨h1, h2⟩

private lemma primrecRel_nat_mem_list : PrimrecRel (fun (x : ℕ) (l : List ℕ) => x ∈ l) := by
  have h1 : Primrec (fun p : ℕ × List ℕ => p.2.any fun y => decide (y = p.1)) := by
    refine Primrec.list_any Primrec.snd ?_
    exact (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.const true) (Primrec.const false)).of_eq fun p => by
      by_cases h : p.2 = p.1.1 <;> simp [h]
  exact PrimrecPred.of_eq (PrimrecRel.comp Primrec.eq h1 (Primrec.const true)) fun p => by
    simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right]

/-- Normalize a list of variable indices relative to `U`. -/
def normSub (U S : List ℕ) : List ℕ :=
  U.filter fun x => decide (x ∈ S)

private theorem primrec₂_normSub : Primrec₂ normSub :=
  (PrimrecRel.listFilter primrecRel_nat_mem_list).of_eq fun _ _ => rfl

private lemma mem_normSub {U S : List ℕ} {x : ℕ} : x ∈ normSub U S ↔ x ∈ U ∧ x ∈ S := by
  simp [normSub]

/-- Predicate checking that a raw rule `(A, rhs)` is well-typed over terminal alphabet `Fin d`
and nonterminal subset `U` (where all entries of `U` are `< n`). -/
def rawRuleValidIn (d : ℕ) (U : List ℕ) (r : ℕ × List (Bool × ℕ)) : Bool :=
  decide (r.1 ∈ U) &&
    !(r.2.any fun sym => if sym.1 then !(decide (sym.2 < d)) else !(decide (sym.2 ∈ U)))

private theorem primrec₂_rawRuleValidIn (d : ℕ) : Primrec₂ (rawRuleValidIn d) := by
  have h1 : Primrec (fun p : List ℕ × (ℕ × List (Bool × ℕ)) => decide (p.2.1 ∈ p.1)) :=
    (Primrec.ite (primrecRel_nat_mem_list.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.const true) (Primrec.const false)).of_eq fun p => by
      by_cases h : p.2.1 ∈ p.1 <;> simp [h]
  have h2 : Primrec (fun p : List ℕ × (ℕ × List (Bool × ℕ)) =>
      p.2.2.any fun sym => if sym.1 then !(decide (sym.2 < d)) else !(decide (sym.2 ∈ p.1))) := by
    refine Primrec.list_any (Primrec.snd.comp Primrec.snd) ?_
    have hlt : Primrec (fun q : (List ℕ × (ℕ × List (Bool × ℕ))) × (Bool × ℕ) =>
        !(decide (q.2.2 < d))) :=
      Primrec.not.comp ((Primrec.ite (PrimrecRel.comp Primrec.nat_lt
        (Primrec.snd.comp Primrec.snd) (Primrec.const d))
        (Primrec.const true) (Primrec.const false)).of_eq fun q => by
        by_cases h : q.2.2 < d <;> simp [h])
    have hmem : Primrec (fun q : (List ℕ × (ℕ × List (Bool × ℕ))) × (Bool × ℕ) =>
        !(decide (q.2.2 ∈ q.1.1))) :=
      Primrec.not.comp ((Primrec.ite (primrecRel_nat_mem_list.comp
        (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
        (Primrec.const true) (Primrec.const false)).of_eq fun q => by
        by_cases h : q.2.2 ∈ q.1.1 <;> simp [h])
    exact (Primrec.cond (Primrec.fst.comp Primrec.snd) hlt hmem).of_eq fun q => by
      cases h : q.2.1 <;> simp [h]
  exact (Primrec.and.comp h1 (Primrec.not.comp h2)).to₂.of_eq fun _ _ => rfl

private lemma rawRuleValidIn_eq_true {d : ℕ} {U : List ℕ} {r : ℕ × List (Bool × ℕ)} :
    rawRuleValidIn d U r = true ↔
      r.1 ∈ U ∧ ∀ sym ∈ r.2, if sym.1 then sym.2 < d else sym.2 ∈ U := by
  simp only [rawRuleValidIn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.any_eq_true, not_exists, not_and]
  refine and_congr_right fun _ => ⟨fun h sym hsym => ?_, fun h sym hsym => ?_⟩
  · have hs := h sym hsym
    cases h1 : sym.1
    · simpa [h1] using hs
    · simpa [h1] using hs
  · have hs := h sym hsym
    cases h1 : sym.1
    · simpa [h1] using hs
    · simpa [h1] using hs

/-- Choices `(usedVars, vec)` for a single RHS symbol from a height-bounded tree table `prev`. -/
def symTreeChoices (d : ℕ) (prev : List (ℕ × List ℕ × RawVec)) (sym : Bool × ℕ) :
    List (List ℕ × RawVec) :=
  if sym.1 then [([], rawUnitVec d sym.2)]
  else prev.filterMap fun e => if e.1 = sym.2 then some e.2 else none

private theorem primrec₂_symTreeChoices (d : ℕ) : Primrec₂ (symTreeChoices d) := by
  have hT : Primrec (fun p : List (ℕ × List ℕ × RawVec) × (Bool × ℕ) =>
      ([([], rawUnitVec d p.2.2)] : List (List ℕ × RawVec))) :=
    Primrec.list_cons.comp
      ((Primrec.const ([] : List ℕ)).pair ((primrec_rawUnitVec d).comp
        (Primrec.snd.comp Primrec.snd)))
      (Primrec.const ([] : List (List ℕ × RawVec)))
  have hNT : Primrec (fun p : List (ℕ × List ℕ × RawVec) × (Bool × ℕ) =>
      p.1.filterMap fun e => if e.1 = p.2.2 then some e.2 else none) := by
    refine Primrec.listFilterMap Primrec.fst ?_
    exact Primrec.ite
      (PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const (none : Option (List ℕ × RawVec)))
  exact (Primrec.cond (Primrec.fst.comp Primrec.snd) hT hNT).to₂.of_eq fun p s => by
    cases h : s.1 <;> simp [symTreeChoices, h]

/-- One height step of the bounded-height parse-tree table. -/
def treeStep (d : ℕ) (rulesU : List (ℕ × List (Bool × ℕ))) (U : List ℕ)
    (prev : List (ℕ × List ℕ × RawVec)) : List (ℕ × List ℕ × RawVec) :=
  rulesU.flatMap fun r =>
    (r.2.map (symTreeChoices d prev)).sections.map fun sec =>
      (r.1, normSub U (r.1 :: sec.flatMap Prod.fst), rawVecSum d (sec.map Prod.snd))

private theorem primrec_treeStep (d : ℕ) :
    Primrec (fun p : (List (ℕ × List (Bool × ℕ)) × List ℕ) × List (ℕ × List ℕ × RawVec) =>
      treeStep d p.1.1 p.1.2 p.2) := by
  unfold treeStep
  refine Primrec.list_flatMap (Primrec.fst.comp Primrec.fst) ?_
  have hchoices : Primrec (fun q :
      ((List (ℕ × List (Bool × ℕ)) × List ℕ) × List (ℕ × List ℕ × RawVec)) ×
        (ℕ × List (Bool × ℕ)) =>
      q.2.2.map (symTreeChoices d q.1.2)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd)
      ((primrec₂_symTreeChoices d).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd)
  have hsecs := Primrec.list_sections.comp hchoices
  refine Primrec.list_map hsecs ?_
  have hA : Primrec (fun x :
      (((List (ℕ × List (Bool × ℕ)) × List ℕ) × List (ℕ × List ℕ × RawVec)) ×
        (ℕ × List (Bool × ℕ))) × List (List ℕ × RawVec) => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hU : Primrec (fun x :
      (((List (ℕ × List (Bool × ℕ)) × List ℕ) × List (ℕ × List ℕ × RawVec)) ×
        (ℕ × List (Bool × ℕ))) × List (List ℕ × RawVec) => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hvars : Primrec (fun x :
      (((List (ℕ × List (Bool × ℕ)) × List ℕ) × List (ℕ × List ℕ × RawVec)) ×
        (ℕ × List (Bool × ℕ))) × List (List ℕ × RawVec) =>
      normSub x.1.1.1.2 (x.1.2.1 :: x.2.flatMap Prod.fst)) :=
    primrec₂_normSub.comp hU
      (Primrec.list_cons.comp hA (Primrec.list_flatMap Primrec.snd (Primrec.fst.comp Primrec.snd)))
  have hvec : Primrec (fun x :
      (((List (ℕ × List (Bool × ℕ)) × List ℕ) × List (ℕ × List ℕ × RawVec)) ×
        (ℕ × List (Bool × ℕ))) × List (List ℕ × RawVec) =>
      rawVecSum d (x.2.map Prod.snd)) :=
    (primrec_rawVecSum d).comp
      (Primrec.list_map Primrec.snd (Primrec.snd.comp Primrec.snd).to₂)
  exact hA.pair (hvars.pair hvec)

/-- All Parikh vectors of parse forests for `rhs` using trees from `trees`. -/
def forestVecs (d : ℕ) (trees : List (ℕ × List ℕ × RawVec)) (rhs : List (Bool × ℕ)) :
    List RawVec :=
  (rhs.map (symTreeChoices d trees)).sections.map fun sec => rawVecSum d (sec.map Prod.snd)

private theorem primrec₂_forestVecs (d : ℕ) : Primrec₂ (forestVecs d) := by
  unfold forestVecs
  have hchoices : Primrec (fun p : List (ℕ × List ℕ × RawVec) × List (Bool × ℕ) =>
      p.2.map (symTreeChoices d p.1)) :=
    Primrec.list_map Primrec.snd
      ((primrec₂_symTreeChoices d).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_map (Primrec.list_sections.comp hchoices)
    ((primrec_rawVecSum d).comp
      (Primrec.list_map Primrec.snd (Primrec.snd.comp Primrec.snd).to₂)).to₂).to₂

/-- One height step of the bounded-height context table. -/
def ctxStep (d : ℕ) (rulesU : List (ℕ × List (Bool × ℕ))) (U : List ℕ)
    (trees : List (ℕ × List ℕ × RawVec)) (prevCtx : List (ℕ × ℕ × RawVec)) :
    List (ℕ × ℕ × RawVec) :=
  (U.map fun B => (B, B, rawVecZero d)) ++
  rulesU.flatMap fun r =>
    (List.range r.2.length).flatMap fun idx =>
      match r.2[idx]? with
      | some (false, C) =>
        let ls := forestVecs d trees (r.2.take idx)
        let rs := forestVecs d trees (r.2.drop (idx + 1))
        let cs := prevCtx.filterMap fun e => if e.1 = C then some e.2 else none
        ls.flatMap fun vl => cs.flatMap fun cb => rs.map fun vr =>
          (r.1, cb.1, rawVecAdd d (rawVecAdd d vl cb.2) vr)
      | _ => []

private theorem primrec_ctxStep (d : ℕ) :
    Primrec (fun p : (List (ℕ × List (Bool × ℕ)) × List ℕ) ×
        (List (ℕ × List ℕ × RawVec) × List (ℕ × ℕ × RawVec)) =>
      ctxStep d p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold ctxStep
  have hholes : Primrec (fun p : (List (ℕ × List (Bool × ℕ)) × List ℕ) ×
      (List (ℕ × List ℕ × RawVec) × List (ℕ × ℕ × RawVec)) =>
      p.1.2.map fun B => (B, B, rawVecZero d)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.pair (Primrec.snd.pair (Primrec.const (rawVecZero d))))
  have hstep : Primrec (fun p : (List (ℕ × List (Bool × ℕ)) × List ℕ) ×
      (List (ℕ × List ℕ × RawVec) × List (ℕ × ℕ × RawVec)) =>
      p.1.1.flatMap fun r =>
        (List.range r.2.length).flatMap fun idx =>
          match r.2[idx]? with
          | some (false, C) =>
            let ls := forestVecs d p.2.1 (r.2.take idx)
            let rs := forestVecs d p.2.1 (r.2.drop (idx + 1))
            let cs := p.2.2.filterMap fun e => if e.1 = C then some e.2 else none
            ls.flatMap fun vl => cs.flatMap fun cb => rs.map fun vr =>
              (r.1, cb.1, rawVecAdd d (rawVecAdd d vl cb.2) vr)
          | _ => []) := by
    refine Primrec.list_flatMap (Primrec.fst.comp Primrec.fst) ?_
    refine Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))) ?_
    let T := (((List (ℕ × List (Bool × ℕ)) × List ℕ) ×
      (List (ℕ × List ℕ × RawVec) × List (ℕ × ℕ × RawVec))) × (ℕ × List (Bool × ℕ))) × ℕ
    have hget : Primrec (fun q : T => q.1.2.2[q.2]?) :=
      Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    have hbranch : Primrec (fun x : T × (Bool × ℕ) =>
        if x.2.1 then ([] : List (ℕ × ℕ × RawVec))
        else
          let ls := forestVecs d x.1.1.1.2.1 (x.1.1.2.2.take x.1.2)
          let rs := forestVecs d x.1.1.1.2.1 (x.1.1.2.2.drop (x.1.2 + 1))
          let cs := x.1.1.1.2.2.filterMap fun e => if e.1 = x.2.2 then some e.2 else none
          ls.flatMap fun vl => cs.flatMap fun cb => rs.map fun vr =>
            (x.1.1.2.1, cb.1, rawVecAdd d (rawVecAdd d vl cb.2) vr)) := by
      have htrees : Primrec (fun x : T × (Bool × ℕ) => x.1.1.1.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      have hpctx : Primrec (fun x : T × (Bool × ℕ) => x.1.1.1.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      have hrhs : Primrec (fun x : T × (Bool × ℕ) => x.1.1.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      have hidx : Primrec (fun x : T × (Bool × ℕ) => x.1.2) :=
        Primrec.snd.comp Primrec.fst
      have hls : Primrec (fun x : T × (Bool × ℕ) =>
          forestVecs d x.1.1.1.2.1 (x.1.1.2.2.take x.1.2)) :=
        (primrec₂_forestVecs d).comp htrees (Primrec.list_take.comp hidx hrhs)
      have hrs : Primrec (fun x : T × (Bool × ℕ) =>
          forestVecs d x.1.1.1.2.1 (x.1.1.2.2.drop (x.1.2 + 1))) :=
        (primrec₂_forestVecs d).comp htrees
          (Primrec.list_drop.comp (Primrec.succ.comp hidx) hrhs)
      have hcs : Primrec (fun x : T × (Bool × ℕ) =>
          x.1.1.1.2.2.filterMap fun e => if e.1 = x.2.2 then some e.2 else none) :=
        Primrec.listFilterMap hpctx
          (Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const (none : Option (ℕ × RawVec))))
      have hinner : Primrec (fun x : T × (Bool × ℕ) =>
          (forestVecs d x.1.1.1.2.1 (x.1.1.2.2.take x.1.2)).flatMap fun vl =>
            (x.1.1.1.2.2.filterMap fun e => if e.1 = x.2.2 then some e.2 else none).flatMap
              fun cb =>
                (forestVecs d x.1.1.1.2.1 (x.1.1.2.2.drop (x.1.2 + 1))).map fun vr =>
                  (x.1.1.2.1, cb.1, rawVecAdd d (rawVecAdd d vl cb.2) vr)) := by
        refine Primrec.list_flatMap hls ?_
        refine Primrec.list_flatMap (hcs.comp Primrec.fst) ?_
        refine Primrec.list_map (hrs.comp (Primrec.fst.comp Primrec.fst)) ?_
        have hA : Primrec (fun z : (((T × (Bool × ℕ)) × RawVec) × (ℕ × RawVec)) × RawVec =>
            z.1.1.1.1.1.2.1) :=
          Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
        have hB : Primrec (fun z : (((T × (Bool × ℕ)) × RawVec) × (ℕ × RawVec)) × RawVec =>
            z.1.2.1) :=
          Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
        have hvl : Primrec (fun z : (((T × (Bool × ℕ)) × RawVec) × (ℕ × RawVec)) × RawVec =>
            z.1.1.2) :=
          Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
        have hvc : Primrec (fun z : (((T × (Bool × ℕ)) × RawVec) × (ℕ × RawVec)) × RawVec =>
            z.1.2.2) :=
          Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
        have hsum := (primrec₂_rawVecAdd d).comp
          ((primrec₂_rawVecAdd d).comp hvl hvc) Primrec.snd
        exact hA.pair (hB.pair hsum)
      exact (Primrec.cond (Primrec.fst.comp Primrec.snd)
        (Primrec.const ([] : List (ℕ × ℕ × RawVec))) hinner).of_eq fun x => by
        cases h : x.2.1 <;> simp
    exact (Primrec.option_casesOn hget
      (Primrec.const ([] : List (ℕ × ℕ × RawVec))) hbranch.to₂).of_eq fun q => by
      cases h : q.1.2.2[q.2]? with
      | none => simp [h]
      | some sym => rcases sym with ⟨false | true, C⟩ <;> simp [h]
  exact Primrec.list_append.comp hholes hstep

/-- Simultaneous height-bounded parse-tree and context tables up to height `h`. -/
def treeCtxTable (d : ℕ) (rulesU : List (ℕ × List (Bool × ℕ))) (U : List ℕ) :
    ℕ → List (ℕ × List ℕ × RawVec) × List (ℕ × ℕ × RawVec)
  | 0 => ([], U.map fun B => (B, B, rawVecZero d))
  | h + 1 =>
    let p := treeCtxTable d rulesU U h
    (treeStep d rulesU U p.1, ctxStep d rulesU U p.1 p.2)

private theorem primrec_treeCtxTable (d : ℕ) :
    Primrec (fun p : (List (ℕ × List (Bool × ℕ)) × List ℕ) × ℕ =>
      treeCtxTable d p.1.1 p.1.2 p.2) := by
  have hbase : Primrec (fun p : (List (ℕ × List (Bool × ℕ)) × List ℕ) × ℕ =>
      (([] : List (ℕ × List ℕ × RawVec)), p.1.2.map fun B => (B, B, rawVecZero d))) :=
    (Primrec.const ([] : List (ℕ × List ℕ × RawVec))).pair
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.pair (Primrec.snd.pair (Primrec.const (rawVecZero d)))))
  have hrec : Primrec₂ (fun (p : (List (ℕ × List (Bool × ℕ)) × List ℕ) × ℕ)
      (q : ℕ × (List (ℕ × List ℕ × RawVec) × List (ℕ × ℕ × RawVec))) =>
      (treeStep d p.1.1 p.1.2 q.2.1, ctxStep d p.1.1 p.1.2 q.2.1 q.2.2)) :=
    (((primrec_treeStep d).comp
        ((Primrec.fst.comp Primrec.fst).pair
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
      ((primrec_ctxStep d).comp
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.nat_rec' Primrec.snd hbase hrec).of_eq fun p => by
    rcases p with ⟨⟨rulesU, U⟩, h⟩
    induction h with
    | zero => rfl
    | succ h ih => simp [treeCtxTable, ih]

/-- Primitive-recursive Parikh semilinear representation of a `RawCFG` over `Fin d`. -/
def rawCFGParikh (d : ℕ) (G : RawCFG) : RawSL :=
  if G.start < G.numNT then
    ((rawPowerset (List.range G.numNT)).filter fun U => decide (G.start ∈ U)).flatMap fun U =>
      let rulesU := G.rules.filter fun r => rawRuleValidIn d U r
      let hBase := U.length + U.length * (U.length + 1)
      let hPer := 2 * U.length + 1
      let bases := (treeCtxTable d rulesU U hBase).1.filterMap fun e =>
        if e.1 = G.start ∧ !(U.any fun x => !(decide (x ∈ e.2.1))) then some e.2.2 else none
      let periods := (treeCtxTable d rulesU U hPer).2.filterMap fun e =>
        if e.1 = e.2.1 then some e.2.2 else none
      bases.map fun b => (b, periods)
  else []

/-- `rawCFGParikh d` is primitive recursive. -/
theorem primrec_rawCFGParikh (d : ℕ) : Primrec (rawCFGParikh d) := by
  unfold rawCFGParikh
  have hcond : PrimrecPred (fun G : RawCFG => G.start < G.numNT) :=
    PrimrecRel.comp Primrec.nat_lt primrec_rawCFG_start primrec_rawCFG_numNT
  have hsubs : Primrec (fun G : RawCFG =>
      (rawPowerset (List.range G.numNT)).filter fun U => decide (G.start ∈ U)) := by
    have hrel : PrimrecRel (fun (U : List ℕ) (G : RawCFG) => G.start ∈ U) :=
      primrecRel_nat_mem_list.comp (primrec_rawCFG_start.comp Primrec.snd) Primrec.fst
    exact (PrimrecRel.listFilter hrel).comp
      (primrec_rawPowerset.comp (Primrec.list_range.comp primrec_rawCFG_numNT)) Primrec.id
  have hbody : Primrec (fun G : RawCFG =>
      ((rawPowerset (List.range G.numNT)).filter fun U => decide (G.start ∈ U)).flatMap fun U =>
        let rulesU := G.rules.filter fun r => rawRuleValidIn d U r
        let hBase := U.length + U.length * (U.length + 1)
        let hPer := 2 * U.length + 1
        let bases := (treeCtxTable d rulesU U hBase).1.filterMap fun e =>
          if e.1 = G.start ∧ !(U.any fun x => !(decide (x ∈ e.2.1))) then some e.2.2 else none
        let periods := (treeCtxTable d rulesU U hPer).2.filterMap fun e =>
          if e.1 = e.2.1 then some e.2.2 else none
        bases.map fun b => (b, periods)) := by
    refine Primrec.list_flatMap hsubs ?_
    have hrulesU : Primrec (fun p : RawCFG × List ℕ =>
        p.1.rules.filter fun r => rawRuleValidIn d p.2 r) := by
      have hrel : PrimrecRel (fun (r : ℕ × List (Bool × ℕ)) (U : List ℕ) =>
          rawRuleValidIn d U r = true) :=
        PrimrecRel.comp Primrec.eq ((primrec₂_rawRuleValidIn d).comp Primrec.snd Primrec.fst)
          (Primrec.const true)
      exact ((PrimrecRel.listFilter hrel).comp (primrec_rawCFG_rules.comp Primrec.fst)
        Primrec.snd).of_eq fun p => by
        simp [Bool.decide_eq_true]
    have hlen : Primrec (fun p : RawCFG × List ℕ => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hhBase : Primrec (fun p : RawCFG × List ℕ =>
        p.2.length + p.2.length * (p.2.length + 1)) :=
      Primrec.nat_add.comp hlen (Primrec.nat_mul.comp hlen (Primrec.succ.comp hlen))
    have hhPer : Primrec (fun p : RawCFG × List ℕ => 2 * p.2.length + 1) :=
      Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hlen)
    have htabBase : Primrec (fun p : RawCFG × List ℕ =>
        (treeCtxTable d (p.1.rules.filter fun r => rawRuleValidIn d p.2 r) p.2
          (p.2.length + p.2.length * (p.2.length + 1))).1) :=
      Primrec.fst.comp ((primrec_treeCtxTable d).comp ((hrulesU.pair Primrec.snd).pair hhBase))
    have htabPer : Primrec (fun p : RawCFG × List ℕ =>
        (treeCtxTable d (p.1.rules.filter fun r => rawRuleValidIn d p.2 r) p.2
          (2 * p.2.length + 1)).2) :=
      Primrec.snd.comp ((primrec_treeCtxTable d).comp ((hrulesU.pair Primrec.snd).pair hhPer))
    have hbases : Primrec (fun p : RawCFG × List ℕ =>
        (treeCtxTable d (p.1.rules.filter fun r => rawRuleValidIn d p.2 r) p.2
          (p.2.length + p.2.length * (p.2.length + 1))).1.filterMap fun e =>
          if e.1 = p.1.start ∧ !(p.2.any fun x => !(decide (x ∈ e.2.1))) then some e.2.2
          else none) := by
      refine Primrec.listFilterMap htabBase ?_
      have hc1 : PrimrecPred (fun q : (RawCFG × List ℕ) × (ℕ × List ℕ × RawVec) =>
          q.2.1 = q.1.1.start) :=
        PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd)
          (primrec_rawCFG_start.comp (Primrec.fst.comp Primrec.fst))
      have hany : Primrec (fun q : (RawCFG × List ℕ) × (ℕ × List ℕ × RawVec) =>
          q.1.2.any fun x => !(decide (x ∈ q.2.2.1))) := by
        refine Primrec.list_any (Primrec.snd.comp Primrec.fst) ?_
        exact Primrec.not.comp ((Primrec.ite (primrecRel_nat_mem_list.comp Primrec.snd
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.const true) (Primrec.const false)).of_eq fun z => by
          by_cases h : z.2 ∈ z.1.2.2.1 <;> simp [h])
      have hc2 : PrimrecPred (fun q : (RawCFG × List ℕ) × (ℕ × List ℕ × RawVec) =>
          !(q.1.2.any fun x => !(decide (x ∈ q.2.2.1))) = true) :=
        PrimrecRel.comp Primrec.eq (Primrec.not.comp hany) (Primrec.const true)
      exact Primrec.ite (hc1.and hc2)
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const (none : Option RawVec))
    have hperiods : Primrec (fun p : RawCFG × List ℕ =>
        (treeCtxTable d (p.1.rules.filter fun r => rawRuleValidIn d p.2 r) p.2
          (2 * p.2.length + 1)).2.filterMap fun e =>
          if e.1 = e.2.1 then some e.2.2 else none) := by
      refine Primrec.listFilterMap htabPer ?_
      exact Primrec.ite
        (PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const (none : Option RawVec))
    exact Primrec.list_map hbases (Primrec.snd.pair (hperiods.comp Primrec.fst))
  exact Primrec.ite hcond hbody (Primrec.const ([] : RawSL))

/-! ### Semantic Correctness of `rawCFGParikh` -/

private lemma decodeRawRhs_of_valid {d n : ℕ} {U : List ℕ} (hU_lt : ∀ x ∈ U, x < n)
    {rhs : List (Bool × ℕ)} (hv : ∀ sym ∈ rhs, if sym.1 then sym.2 < d else sym.2 ∈ U) :
    ∃ ss : List (Symbol (Fin d) (Fin n)), decodeRawRhs d n rhs = some ss ∧ rhs = ss.map encodeSym
      ∧ ∀ B : Fin n, Symbol.nonterminal B ∈ ss → B.1 ∈ U := by
  induction rhs with
  | nil => exact ⟨[], rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨ss, hdec, hmap, hnt⟩ := ih fun y hy => hv y (List.mem_cons_of_mem _ hy)
    have hx := hv x List.mem_cons_self
    rcases x with ⟨false | true, v⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx
      have hv_lt : v < n := hU_lt v hx
      refine ⟨Symbol.nonterminal ⟨v, hv_lt⟩ :: ss, ?_, ?_, ?_⟩
      · simp [decodeRawRhs, decodeRawSym, hv_lt, hdec]
      · simp [encodeSym, hmap]
      · intro B hB
        rcases List.mem_cons.mp hB with hEq | hmem
        · injection hEq with hBv; subst hBv; exact hx
        · exact hnt B hmem
    · simp only [↓reduceIte] at hx
      refine ⟨Symbol.terminal ⟨v, hx⟩ :: ss, ?_, ?_, ?_⟩
      · simp [decodeRawRhs, decodeRawSym, hx, hdec]
      · simp [encodeSym, hmap]
      · intro B hB
        rcases List.mem_cons.mp hB with hEq | hmem
        · cases hEq
        · exact hnt B hmem

private lemma mem_pforest_vars_consNT {α : Type} {g : ContextFreeGrammar α} {A : g.NT}
    {s : List (Symbol α g.NT)} (t : PTree g A) (rest : PForest g s) (x : g.NT) :
    x ∈ (PForest.consNT t rest).vars ↔ x ∈ t.vars ∨ x ∈ rest.vars := by
  classical
  simp [PForest.vars_consNT]

private lemma pforest_vars_consNT_subset_iff {α : Type} {g : ContextFreeGrammar α} {A : g.NT}
    {s : List (Symbol α g.NT)} (t : PTree g A) (rest : PForest g s) {U : Finset g.NT} :
    (PForest.consNT t rest).vars ⊆ U ↔ t.vars ⊆ U ∧ rest.vars ⊆ U := by
  constructor
  · intro h
    exact ⟨fun x hx => h ((mem_pforest_vars_consNT t rest x).mpr (Or.inl hx)),
      fun x hx => h ((mem_pforest_vars_consNT t rest x).mpr (Or.inr hx))⟩
  · rintro ⟨ht, hr⟩ x hx
    rcases (mem_pforest_vars_consNT t rest x).mp hx with hx' | hx'
    · exact ht hx'
    · exact hr hx'

private lemma mem_ptree_vars_node {α : Type} {g : ContextFreeGrammar α} {A : g.NT}
    {rhs : List (Symbol α g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs) (x : g.NT) :
    x ∈ (PTree.node hr ch).vars ↔ x = A ∨ x ∈ ch.vars :=
  PTree.mem_vars_node hr ch x

private lemma ptree_vars_node_subset_iff {α : Type} {g : ContextFreeGrammar α} {A : g.NT}
    {rhs : List (Symbol α g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs)
    {U : Finset g.NT} :
    (PTree.node hr ch).vars ⊆ U ↔ A ∈ U ∧ ch.vars ⊆ U := by
  constructor
  · intro h
    exact ⟨h ((mem_ptree_vars_node hr ch A).mpr (Or.inl rfl)),
      fun x hx => h ((mem_ptree_vars_node hr ch x).mpr (Or.inr hx))⟩
  · rintro ⟨hA, hch⟩ x hx
    rcases (mem_ptree_vars_node hr ch x).mp hx with rfl | hx'
    · exact hA
    · exact hch hx'

private lemma pcontext_vars_step_subset_iff {α : Type} {g : ContextFreeGrammar α} {A B C : g.NT}
    {l r : List (Symbol α g.NT)} (hr : ⟨A, l ++ [Symbol.nonterminal C] ++ r⟩ ∈ g.rules)
    (fl : PForest g l) (ctx : PContext g B C) (fr : PForest g r) {U : Finset g.NT} :
    (PContext.step hr fl ctx fr).vars ⊆ U ↔
      A ∈ U ∧ fl.vars ⊆ U ∧ ctx.vars ⊆ U ∧ fr.vars ⊆ U := by
  simp only [Finset.subset_iff, PContext.mem_vars_step]
  constructor
  · intro h
    exact ⟨h (Or.inl rfl), fun x hx => h (Or.inr (Or.inl hx)),
      fun x hx => h (Or.inr (Or.inr (Or.inl hx))),
      fun x hx => h (Or.inr (Or.inr (Or.inr hx)))⟩
  · rintro ⟨hA, hfl, hctx, hfr⟩ x (rfl | hx | hx | hx)
    · exact hA
    · exact hfl hx
    · exact hctx hx
    · exact hfr hx

private lemma pcontext_root_mem_vars {α : Type} {g : ContextFreeGrammar α} {B A : g.NT}
    (ctx : PContext g B A) : A ∈ ctx.vars := by
  cases ctx with
  | hole => simp
  | step hr fl ctx fr => exact (PContext.mem_vars_step hr fl ctx fr _).mpr (Or.inl rfl)

private lemma pforest_nts_subset {α : Type} {g : ContextFreeGrammar α}
    {U : Finset g.NT} :
    ∀ {ss : List (Symbol α g.NT)} (f : PForest g ss),
      f.vars ⊆ U → ∀ B : g.NT, Symbol.nonterminal B ∈ ss → B ∈ U
  | _, .nil, _, _, hB => False.elim (List.not_mem_nil hB)
  | _, .consTerm _ rest, hf, B, hB => by
      rcases List.mem_cons.mp hB with hEq | hmem
      · cases hEq
      · exact pforest_nts_subset rest hf B hmem
  | _, .consNode (A := A') _ ch rest, hf, B, hB => by
      classical
      rcases List.mem_cons.mp hB with hEq | hmem
      · injection hEq with hBA; subst hBA
        exact hf (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · exact pforest_nts_subset rest (Finset.Subset.trans Finset.subset_union_right hf) B hmem

private lemma forest_complete_aux {d : ℕ} {G : RawCFG} (hs : G.start < G.numNT)
    (U_fin : Finset (Fin G.numNT)) {h : ℕ} {trees : List (ℕ × List ℕ × RawVec)}
    (ht_comp : ∀ (A : Fin G.numNT) (t : PTree (G.toCFG d hs) A),
      t.height ≤ h → t.vars ⊆ U_fin →
      ∃ S v, (A.1, S, v) ∈ trees ∧
        (∀ x : Fin G.numNT, x.1 ∈ S ↔ x ∈ t.vars) ∧
        rawVecToFun d v = parikh t.yield) :
    ∀ {ss : List (Symbol (Fin d) (Fin G.numNT))} (f : PForest (G.toCFG d hs) ss),
      f.height ≤ h → f.vars ⊆ U_fin →
      ∃ sec ∈ ((ss.map encodeSym).map (symTreeChoices d trees)).sections,
        (∀ x : Fin G.numNT, x.1 ∈ sec.flatMap Prod.fst ↔ x ∈ f.vars) ∧
        rawVecToFun d (rawVecSum d (sec.map Prod.snd)) = parikh f.yield
  | _, .nil, _, _ =>
      ⟨[], by simp [List.sections],
        fun _ => by simp only [List.flatMap_nil, List.not_mem_nil, PForest.vars_nil,
          Finset.notMem_empty],
        by simp [rawVecSum, rawVecToFun_zero]⟩
  | _, .consTerm a rest, hh, hv => by
      obtain ⟨sec', hsec', hfs, hfvec⟩ := forest_complete_aux hs U_fin ht_comp rest hh hv
      refine ⟨([], rawUnitVec d a.1) :: sec', ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sections, List.mem_flatMap, List.mem_map]
        exact ⟨sec', hsec', ([], rawUnitVec d a.1), by simp [encodeSym, symTreeChoices], rfl⟩
      · intro x; simpa using hfs x
      · simp only [List.map_cons, rawVecSum, List.foldr_cons, rawVecToFun_add,
          rawVecToFun_unitVec a.2, PForest.yield_consTerm]
        change parikh [a] + rawVecToFun d (rawVecSum d (sec'.map Prod.snd)) =
          parikh ([a] ++ rest.yield)
        rw [hfvec, parikh_append]
  | _, .consNode (A := A) hr ch rest, hh, hv => by
      classical
      let t : PTree (G.toCFG d hs) A := .node hr ch
      have hth : t.height ≤ h := le_trans (le_max_left _ _) hh
      have hrh : rest.height ≤ h := le_trans (le_max_right _ _) hh
      obtain ⟨htv, hrv⟩ := (pforest_vars_consNT_subset_iff t rest).mp hv
      obtain ⟨S, v, htmem, hts, htvec⟩ := ht_comp A t hth htv
      obtain ⟨sec', hsec', hfs, hfvec⟩ := forest_complete_aux hs U_fin ht_comp rest hrh hrv
      refine ⟨(S, v) :: sec', ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sections, List.mem_flatMap, List.mem_map]
        refine ⟨sec', hsec', (S, v), ?_, rfl⟩
        simp only [encodeSym, symTreeChoices, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
        exact ⟨(A.1, S, v), htmem, by simp⟩
      · intro x
        change x.1 ∈ ((S, v) :: sec').flatMap Prod.fst ↔ x ∈ (PForest.consNT t rest).vars
        rw [List.flatMap_cons, List.mem_append, mem_pforest_vars_consNT t rest x, hts x, hfs x]
      · simp only [List.map_cons, rawVecSum, List.foldr_cons, rawVecToFun_add,
          PForest.yield_consNode, parikh_append]
        change rawVecToFun d v + rawVecToFun d (rawVecSum d (sec'.map Prod.snd)) = _
        rw [htvec, hfvec]; rfl

private lemma forest_sound_complete {d : ℕ} {G : RawCFG} (hs : G.start < G.numNT)
    (U_fin : Finset (Fin G.numNT))
    {h : ℕ} {trees : List (ℕ × List ℕ × RawVec)}
    (ht_sound : ∀ A S v, (A, S, v) ∈ trees →
      ∃ hA : A < G.numNT, ∃ t : PTree (G.toCFG d hs) ⟨A, hA⟩,
        t.height ≤ h ∧ t.vars ⊆ U_fin ∧
        (∀ x : Fin G.numNT, x.1 ∈ S ↔ x ∈ t.vars) ∧
        rawVecToFun d v = parikh t.yield)
    (ht_comp : ∀ (A : Fin G.numNT) (t : PTree (G.toCFG d hs) A),
      t.height ≤ h → t.vars ⊆ U_fin →
      ∃ S v, (A.1, S, v) ∈ trees ∧
        (∀ x : Fin G.numNT, x.1 ∈ S ↔ x ∈ t.vars) ∧
        rawVecToFun d v = parikh t.yield) :
    (∀ (ss : List (Symbol (Fin d) (Fin G.numNT))) (sec : List (List ℕ × RawVec)),
      sec ∈ ((ss.map encodeSym).map (symTreeChoices d trees)).sections →
      ∃ f : PForest (G.toCFG d hs) ss,
        f.height ≤ h ∧ f.vars ⊆ U_fin ∧
        (∀ x : Fin G.numNT, x.1 ∈ sec.flatMap Prod.fst ↔ x ∈ f.vars) ∧
        rawVecToFun d (rawVecSum d (sec.map Prod.snd)) = parikh f.yield) ∧
    (∀ (ss : List (Symbol (Fin d) (Fin G.numNT))) (f : PForest (G.toCFG d hs) ss),
      f.height ≤ h → f.vars ⊆ U_fin →
      ∃ sec ∈ ((ss.map encodeSym).map (symTreeChoices d trees)).sections,
        (∀ x : Fin G.numNT, x.1 ∈ sec.flatMap Prod.fst ↔ x ∈ f.vars) ∧
        rawVecToFun d (rawVecSum d (sec.map Prod.snd)) = parikh f.yield) := by
  classical
  refine ⟨?_, fun _ f hh hv => forest_complete_aux hs U_fin ht_comp f hh hv⟩
  intro ss
  induction ss with
  | nil =>
    intro sec hsec
    simp only [List.map_nil, List.sections, List.mem_singleton] at hsec
    subst hsec
    exact ⟨.nil, Nat.zero_le _, Finset.empty_subset _,
      fun _ => by simp only [List.flatMap_nil, List.not_mem_nil, PForest.vars_nil,
        Finset.notMem_empty],
      by simp [rawVecSum, rawVecToFun_zero]⟩
  | cons sym ss ih =>
    intro sec hsec
    simp only [List.map_cons, List.sections, List.mem_flatMap, List.mem_map] at hsec
    rcases hsec with ⟨sec', hsec', pair, hpair, rfl⟩
    obtain ⟨f, hfh, hfv, hfs, hfvec⟩ := ih sec' hsec'
    cases sym with
    | terminal a =>
      simp only [encodeSym, symTreeChoices, ↓reduceIte, List.mem_singleton] at hpair
      subst hpair
      refine ⟨.consTerm a f, hfh, hfv, ?_, ?_⟩
      · intro x; simpa using hfs x
      · simp only [List.map_cons, rawVecSum, List.foldr_cons, rawVecToFun_add,
          rawVecToFun_unitVec a.2, PForest.yield_consTerm]
        change parikh [a] + rawVecToFun d (rawVecSum d (sec'.map Prod.snd)) =
          parikh ([a] ++ f.yield)
        rw [hfvec, parikh_append]
    | nonterminal B =>
      simp only [encodeSym, symTreeChoices, Bool.false_eq_true, ↓reduceIte,
        List.mem_filterMap] at hpair
      rcases hpair with ⟨⟨A, S, v⟩, hmem, hif⟩
      by_cases hAB : A = B.1
      · simp only [hAB, ↓reduceIte, Option.some.injEq] at hif
        subst hif; subst hAB
        rcases B with ⟨Bv, hBv⟩
        obtain ⟨hA, t, hth, htv, hts, htvec⟩ := ht_sound Bv S v hmem
        refine ⟨PForest.consNT t f, ?_, ?_, ?_, ?_⟩
        · rw [PForest.height_consNT]; exact max_le hth hfh
        · exact (pforest_vars_consNT_subset_iff t f).mpr ⟨htv, hfv⟩
        · intro x
          rw [mem_pforest_vars_consNT t f x]
          simp only [List.flatMap_cons, List.mem_append, hts x, hfs x]
        · simp only [List.map_cons, rawVecSum, List.foldr_cons, rawVecToFun_add,
            PForest.yield_consNT, parikh_append]
          change rawVecToFun d v + rawVecToFun d (rawVecSum d (sec'.map Prod.snd)) = _
          rw [htvec, hfvec]
      · simp [hAB] at hif

private lemma treeCtxTable_spec {d : ℕ} {G : RawCFG} (hs : G.start < G.numNT)
    {U : List ℕ} (hU_lt : ∀ x ∈ U, x < G.numNT)
    (U_fin : Finset (Fin G.numNT)) (hU_spec : ∀ x : Fin G.numNT, x ∈ U_fin ↔ x.1 ∈ U) :
    let rulesU := G.rules.filter fun r => rawRuleValidIn d U r
    ∀ h : ℕ,
      (∀ A S v, (A, S, v) ∈ (treeCtxTable d rulesU U h).1 →
        ∃ hA : A < G.numNT, ∃ t : PTree (G.toCFG d hs) ⟨A, hA⟩,
          t.height ≤ h ∧ t.vars ⊆ U_fin ∧
          (∀ x : Fin G.numNT, x.1 ∈ S ↔ x ∈ t.vars) ∧
          rawVecToFun d v = parikh t.yield) ∧
      (∀ (A : Fin G.numNT) (t : PTree (G.toCFG d hs) A),
        t.height ≤ h → t.vars ⊆ U_fin →
        ∃ S v, (A.1, S, v) ∈ (treeCtxTable d rulesU U h).1 ∧
          (∀ x : Fin G.numNT, x.1 ∈ S ↔ x ∈ t.vars) ∧
          rawVecToFun d v = parikh t.yield) ∧
      (∀ A B v, (A, B, v) ∈ (treeCtxTable d rulesU U h).2 →
        ∃ (hA : A < G.numNT) (hB : B < G.numNT),
          ∃ p : PContext (G.toCFG d hs) ⟨B, hB⟩ ⟨A, hA⟩,
            ⟨B, hB⟩ ∈ U_fin ∧ p.vars ⊆ U_fin ∧ p.height ≤ h ∧ rawVecToFun d v = p.pvec) ∧
      (∀ (A B : Fin G.numNT) (p : PContext (G.toCFG d hs) B A),
        B ∈ U_fin → p.vars ⊆ U_fin → p.height ≤ h →
        ∃ v, (A.1, B.1, v) ∈ (treeCtxTable d rulesU U h).2 ∧ rawVecToFun d v = p.pvec) := by
  classical
  intro rulesU h
  have hrule_mem : ∀ r ∈ rulesU,
      ∃ hA : r.1 < G.numNT, ∃ ss : List (Symbol (Fin d) (Fin G.numNT)),
        r.2 = ss.map encodeSym ∧
        (⟨⟨r.1, hA⟩, ss⟩ : ContextFreeRule (Fin d) (Fin G.numNT)) ∈ (G.toCFG d hs).rules ∧
        ⟨r.1, hA⟩ ∈ U_fin := by
    intro r hr
    rcases List.mem_filter.mp hr with ⟨hrG, hval⟩
    rcases rawRuleValidIn_eq_true.mp hval with ⟨hAU, hsym⟩
    have hA : r.1 < G.numNT := hU_lt r.1 hAU
    obtain ⟨ss, hdec, hmap, _⟩ := decodeRawRhs_of_valid hU_lt hsym
    refine ⟨hA, ss, hmap, ?_, (hU_spec ⟨r.1, hA⟩).mpr hAU⟩
    rw [RawCFG.mem_toCFG_rules hs]
    exact ⟨r, hrG, by simp [decodeRawRule, hA, hdec]⟩
  have hrule_in_rulesU : ∀ {A : Fin G.numNT} {ss : List (Symbol (Fin d) (Fin G.numNT))},
      ⟨A, ss⟩ ∈ (G.toCFG d hs).rules → A ∈ U_fin →
      (∀ B : Fin G.numNT, Symbol.nonterminal B ∈ ss → B ∈ U_fin) →
      (A.1, ss.map encodeSym) ∈ rulesU := by
    intro A ss hr hAU hssU
    rw [RawCFG.mem_toCFG_rules hs] at hr
    rcases hr with ⟨r, hrG, hdec⟩
    simp only [decodeRawRule] at hdec
    split_ifs at hdec with hA
    · cases hdecR : decodeRawRhs d G.numNT r.2 with
      | none => rw [hdecR] at hdec; cases hdec
      | some ss' =>
        rw [hdecR] at hdec; simp only [Option.map_some, Option.some.injEq] at hdec
        have hAeq : (⟨r.1, hA⟩ : Fin G.numNT) = A := congrArg ContextFreeRule.input hdec
        have hsseq : ss' = ss := congrArg ContextFreeRule.output hdec
        subst hAeq; subst hsseq
        have hr2 : r.2 = ss'.map encodeSym := map_encodeSym_of_decodeRawRhs hdecR
        have hreq : (r.1, ss'.map encodeSym) = r := Prod.ext rfl hr2.symm
        refine List.mem_filter.mpr ⟨hreq.symm ▸ hrG, rawRuleValidIn_eq_true.mpr ⟨?_, ?_⟩⟩
        · exact (hU_spec ⟨r.1, hA⟩).mp hAU
        · intro sym hsym
          rcases List.mem_map.mp hsym with ⟨x, hx, rfl⟩
          cases x with
          | nonterminal B => exact (hU_spec B).mp (hssU B hx)
          | terminal a => exact a.2
  have hforest_nts : ∀ {ss : List (Symbol (Fin d) (Fin G.numNT))} (f : PForest (G.toCFG d hs) ss),
      f.vars ⊆ U_fin → ∀ B : Fin G.numNT, Symbol.nonterminal B ∈ ss → B ∈ U_fin :=
    fun f hf B hB => pforest_nts_subset f hf B hB
  induction h with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ hm; cases hm
    · intro A t hh _; have := t.height_pos; omega
    · intro A B v hm
      simp only [treeCtxTable, List.mem_map] at hm
      rcases hm with ⟨B₀, hBU, hEq⟩
      injection hEq with hA hpair; injection hpair with hB hv; subst hA; subst hB; subst hv
      have hBlt : B₀ < G.numNT := hU_lt B₀ hBU
      refine ⟨hBlt, hBlt, .hole, (hU_spec ⟨B₀, hBlt⟩).mpr hBU, ?_, le_rfl, rawVecToFun_zero d⟩
      exact Finset.singleton_subset_iff.mpr ((hU_spec ⟨B₀, hBlt⟩).mpr hBU)
    · intro A B p hBU _ hh
      match p with
      | .hole =>
        refine ⟨rawVecZero d, ?_, rawVecToFun_zero d⟩
        simp only [treeCtxTable, List.mem_map]
        exact ⟨B.1, (hU_spec B).mp hBU, rfl⟩
      | .step _ _ _ _ => simp at hh
  | succ h ih =>
    rcases ih with ⟨ht_s, ht_c, hc_s, hc_c⟩
    have hf_sc := forest_sound_complete hs U_fin ht_s ht_c
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A S v hm
      simp only [treeCtxTable, treeStep, List.mem_flatMap, List.mem_map] at hm
      rcases hm with ⟨r, hrU, sec, hsec, hEq⟩
      injection hEq with hA hpair; injection hpair with hS hv; subst hA; subst hS; subst hv
      obtain ⟨hAlt, ss, hrmap, hrG, hAU⟩ := hrule_mem r hrU
      rw [hrmap] at hsec
      obtain ⟨ch, hchh, hchv, hchs, hchvec⟩ := hf_sc.1 ss sec hsec
      refine ⟨hAlt, .node hrG ch, by simp only [PTree.height_node]; omega,
        (ptree_vars_node_subset_iff hrG ch).mpr ⟨hAU, hchv⟩, ?_, hchvec⟩
      intro x
      rw [mem_ptree_vars_node hrG ch x]
      simp only [mem_normSub, List.mem_cons, hchs x]
      constructor
      · rintro ⟨_, h1 | h2⟩
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr h2
      · rintro (rfl | h2)
        · exact ⟨(hU_spec ⟨r.1, hAlt⟩).mp hAU, Or.inl rfl⟩
        · exact ⟨(hU_spec x).mp (hchv h2), Or.inr h2⟩
    · intro A t hh hv
      cases t with
      | @node rhs hr ch =>
        simp only [PTree.height_node] at hh
        obtain ⟨hAU, hchv⟩ := (ptree_vars_node_subset_iff hr ch).mp hv
        have hrU : (A.1, rhs.map encodeSym) ∈ rulesU :=
          hrule_in_rulesU hr hAU (hforest_nts ch hchv)
        obtain ⟨sec, hsec, hchs, hchvec⟩ := hf_sc.2 rhs ch (by omega) hchv
        refine ⟨normSub U (A.1 :: sec.flatMap Prod.fst), rawVecSum d (sec.map Prod.snd),
          ?_, ?_, hchvec⟩
        · simp only [treeCtxTable, treeStep, List.mem_flatMap, List.mem_map]
          exact ⟨(A.1, rhs.map encodeSym), hrU, sec, hsec, rfl⟩
        · intro x
          rw [mem_ptree_vars_node hr ch x]
          simp only [mem_normSub, List.mem_cons, hchs x]
          constructor
          · rintro ⟨_, h1 | h2⟩
            · exact Or.inl (Fin.ext h1)
            · exact Or.inr h2
          · rintro (rfl | h2)
            · exact ⟨(hU_spec x).mp hAU, Or.inl rfl⟩
            · exact ⟨(hU_spec x).mp (hchv h2), Or.inr h2⟩
    · intro A B v hm
      simp only [treeCtxTable, ctxStep, List.mem_append, List.mem_map, List.mem_flatMap] at hm
      rcases hm with ⟨B₀, hBU, hEq⟩ | ⟨r, hrU, idx, hidx, hmem⟩
      · injection hEq with hA hpair; injection hpair with hB hv; subst hA; subst hB; subst hv
        have hBlt : B₀ < G.numNT := hU_lt B₀ hBU
        refine ⟨hBlt, hBlt, .hole, (hU_spec ⟨B₀, hBlt⟩).mpr hBU, ?_, Nat.zero_le _,
          rawVecToFun_zero d⟩
        exact Finset.singleton_subset_iff.mpr ((hU_spec ⟨B₀, hBlt⟩).mpr hBU)
      · obtain ⟨hAlt, ss, hrmap, hrG, hAU⟩ := hrule_mem r hrU
        rw [hrmap, List.mem_range, List.length_map] at hidx
        rw [hrmap] at hmem
        have hget : (ss.map encodeSym)[idx]? = some (encodeSym (ss[idx]'hidx)) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hidx]; rfl
        rw [hget] at hmem
        cases hss : ss[idx]'hidx with
        | terminal a =>
          rw [hss] at hmem
          simp [encodeSym] at hmem
        | nonterminal C =>
          rw [hss] at hmem
          simp only [encodeSym, List.mem_flatMap, List.mem_map, List.mem_filterMap] at hmem
          rcases hmem with ⟨vl, hvl, ⟨B₀, vc⟩, ⟨⟨C', B', vc'⟩, hcmem, hif⟩, vr, hvr, hEq⟩
          by_cases hCC : C' = C.1
          · simp only [hCC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
            rcases hif with ⟨rfl, rfl⟩
            subst hCC
            injection hEq with hA hpair; injection hpair with hB hv; subst hA; subst hB; subst hv
            simp only [forestVecs, List.mem_map] at hvl hvr
            rcases hvl with ⟨secl, hsecl, rfl⟩
            rcases hvr with ⟨secr, hsecr, rfl⟩
            rw [← List.map_take] at hsecl
            rw [← List.map_drop] at hsecr
            obtain ⟨fl, hflh, hflv, _, hflvec⟩ := hf_sc.1 (ss.take idx) secl hsecl
            obtain ⟨fr, hfrh, hfrv, _, hfrvec⟩ := hf_sc.1 (ss.drop (idx + 1)) secr hsecr
            obtain ⟨hClt, hBlt, ctx, hBU, hctxv, hctxh, hctxvec⟩ := hc_s C.1 B' vc' hcmem
            rcases C with ⟨Cv, hCv⟩
            have hsplit : ss = ss.take idx ++ [Symbol.nonterminal ⟨Cv, hCv⟩] ++
                ss.drop (idx + 1) := by
              rw [← hss, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hidx,
                List.take_append_drop]
            have hrG' : ⟨⟨r.1, hAlt⟩,
                ss.take idx ++ [Symbol.nonterminal ⟨Cv, hCv⟩] ++ ss.drop (idx + 1)⟩ ∈
                (G.toCFG d hs).rules := hsplit ▸ hrG
            refine ⟨hAlt, hBlt, .step hrG' fl ctx fr, hBU, ?_, ?_, ?_⟩
            · exact (pcontext_vars_step_subset_iff hrG' fl ctx fr).mpr ⟨hAU, hflv, hctxv, hfrv⟩
            · simp only [PContext.height_step]; omega
            · simp only [PContext.pvec_step, rawVecToFun_add, hflvec, hctxvec, hfrvec]
          · simp [hCC] at hif
    · intro A B p hBU hpv hph
      match p with
      | .hole =>
        refine ⟨rawVecZero d, ?_, rawVecToFun_zero d⟩
        simp only [treeCtxTable, ctxStep, List.mem_append, List.mem_map]
        exact Or.inl ⟨B.1, (hU_spec B).mp hBU, rfl⟩
      | .step (C := C) (l := l) (r := r) hr fl ctx fr =>
        simp only [PContext.height_step] at hph
        obtain ⟨hAU, hflv, hctxv, hfrv⟩ := (pcontext_vars_step_subset_iff hr fl ctx fr).mp hpv
        have hCU : C ∈ U_fin := hctxv (pcontext_root_mem_vars ctx)
        have hrU : (A.1, (l ++ [Symbol.nonterminal C] ++ r).map encodeSym) ∈ rulesU := by
          refine hrule_in_rulesU hr hAU fun X hX => ?_
          simp only [List.mem_append, List.mem_singleton] at hX
          rcases hX with (hX | hX) | hX
          · exact hforest_nts fl hflv X hX
          · injection hX with hXC; subst hXC; exact hCU
          · exact hforest_nts fr hfrv X hX
        obtain ⟨secl, hsecl, _, hflvec⟩ := hf_sc.2 l fl (by omega) hflv
        obtain ⟨secr, hsecr, _, hfrvec⟩ := hf_sc.2 r fr (by omega) hfrv
        obtain ⟨vc, hcmem, hctxvec⟩ := hc_c C B ctx hBU hctxv (by omega)
        let vl := rawVecSum d (secl.map Prod.snd)
        let vr := rawVecSum d (secr.map Prod.snd)
        refine ⟨rawVecAdd d (rawVecAdd d vl vc) vr, ?_, ?_⟩
        · simp only [treeCtxTable, ctxStep, List.mem_append, List.mem_flatMap]
          refine Or.inr ⟨(A.1, (l ++ [Symbol.nonterminal C] ++ r).map encodeSym), hrU, l.length,
            by simp, ?_⟩
          have hget : ((l ++ [Symbol.nonterminal C] ++ r).map encodeSym)[l.length]? =
              some (false, C.1) := by
            rw [List.getElem?_map, List.append_assoc, List.getElem?_append_right le_rfl,
              Nat.sub_self]
            rfl
          have htake : ((l ++ [Symbol.nonterminal C] ++ r).map encodeSym).take l.length =
              l.map encodeSym := by
            rw [← List.map_take, List.append_assoc, List.take_left]
          have hdrop : ((l ++ [Symbol.nonterminal C] ++ r).map encodeSym).drop (l.length + 1) =
              r.map encodeSym := by
            rw [← List.map_drop, List.drop_append_of_le_length (by simp)]
            simp
          rw [hget, htake, hdrop]
          simp only [List.mem_flatMap, List.mem_map, List.mem_filterMap, forestVecs]
          exact ⟨vl, ⟨secl, hsecl, rfl⟩, (B.1, vc), ⟨(C.1, B.1, vc), hcmem, by simp⟩,
            vr, ⟨secr, hsecr, rfl⟩, rfl⟩
        · simp only [PContext.pvec_step, rawVecToFun_add, vl, vr, hflvec, hctxvec, hfrvec]

/-- Semantic correctness of `rawCFGParikh`: for every `RawCFG`, its primitive-recursive Parikh
encoding evaluates to the exact Parikh image `parikhImage (G.lang d)`. -/
theorem eval_rawCFGParikh (d : ℕ) (G : RawCFG) :
    SemilinearRep.eval (rawSLToRep d (rawCFGParikh d G)) = parikhImage (G.lang d) := by
  classical
  by_cases hs : G.start < G.numNT
  · let g := G.toCFG d hs
    have hlang : G.lang d = g.language := RawCFG.lang_of_start_lt hs
    rw [hlang]
    have hdecomp_univ : parikhImage g.language =
        ⋃ U ∈ (Finset.univ : Finset (Fin G.numNT)).powerset.filter (fun U => g.initial ∈ U),
          ⋃ c ∈ { v | ∃ t : PTree g g.initial, t.vars = U ∧
              t.height ≤ U.card + U.card * (U.card + 1) ∧ parikh t.yield = v },
            c +ᵥ (AddSubmonoid.closure
              { v | ∃ (B : Fin G.numNT) (p : PContext g B B),
                  B ∈ U ∧ p.vars ⊆ U ∧ p.height ≤ 2 * U.card + 1 ∧ p.pvec = v } :
              Set (Fin d → ℕ)) := by
      rw [parikhImage_cfg_height_decomp g]
      ext v
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
      constructor
      · rintro ⟨U, ⟨_, hi⟩, c, hc, y, hy, hcy⟩
        exact ⟨U, hi, c, hc, y, hy, hcy⟩
      · rintro ⟨U, hi, c, ⟨t, htv, hth, hty⟩, y, hy, hcy⟩
        exact ⟨U, ⟨htv ▸ t.vars_subset_usedNT, hi⟩, c, ⟨t, htv, hth, hty⟩, y, hy, hcy⟩
    rw [hdecomp_univ]
    have hraw : rawCFGParikh d G =
        ((rawPowerset (List.range G.numNT)).filter fun U => decide (G.start ∈ U)).flatMap fun U =>
          let rulesU := G.rules.filter fun r => rawRuleValidIn d U r
          let hBase := U.length + U.length * (U.length + 1)
          let hPer := 2 * U.length + 1
          let bases := (treeCtxTable d rulesU U hBase).1.filterMap fun e =>
            if e.1 = G.start ∧ !(U.any fun x => !(decide (x ∈ e.2.1))) then some e.2.2 else none
          let periods := (treeCtxTable d rulesU U hPer).2.filterMap fun e =>
            if e.1 = e.2.1 then some e.2.2 else none
          bases.map fun b => (b, periods) := by
      simp [rawCFGParikh, hs]
    rw [hraw, rawSLToRep_flatMap, SemilinearRep.eval_flatMap]
    -- Helper: relate a `List ℕ` subset `U` in `rawPowerset (List.range G.numNT)` to a `Finset`.
    have hcard_eq : ∀ {U : List ℕ} (hnd : U.Nodup) (hlt : ∀ x ∈ U, x < G.numNT)
        (U_fin : Finset (Fin G.numNT)) (hspec : ∀ x : Fin G.numNT, x ∈ U_fin ↔ x.1 ∈ U),
        U.length = U_fin.card := by
      intro U hnd hlt U_fin hspec
      have hmap : U_fin.image Fin.val = U.toFinset := by
        ext x
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact (hspec i).mp hi
        · intro hx; exact ⟨⟨x, hlt x hx⟩, (hspec ⟨x, hlt x hx⟩).mpr hx, rfl⟩
      rw [← List.toFinset_card_of_nodup hnd, ← hmap,
        Finset.card_image_of_injective _ Fin.val_injective]
    ext v
    simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨U, ⟨hU_pow, hstart_U⟩, hv⟩
      obtain ⟨hnd, hsub⟩ := rawPowerset_sub_nodup List.nodup_range hU_pow
      have hU_lt : ∀ x ∈ U, x < G.numNT := fun x hx => List.mem_range.mp (hsub x hx)
      let U_fin : Finset (Fin G.numNT) := Finset.univ.filter fun x => x.1 ∈ U
      have hU_spec : ∀ x : Fin G.numNT, x ∈ U_fin ↔ x.1 ∈ U := fun x => by simp [U_fin]
      have hU_card : U.length = U_fin.card := hcard_eq hnd hU_lt U_fin hU_spec
      have hinit_U : g.initial ∈ U_fin := (hU_spec g.initial).mpr hstart_U
      have htabB := treeCtxTable_spec (d := d) hs hU_lt U_fin hU_spec
        (U.length + U.length * (U.length + 1))
      have htabP := treeCtxTable_spec (d := d) hs hU_lt U_fin hU_spec (2 * U.length + 1)
      simp only [rawSLToRep_eq_map, SemilinearRep.mem_eval, List.mem_map, List.mem_filterMap] at hv
      rcases hv with ⟨_, ⟨_, ⟨b, ⟨⟨A, S, b'⟩, hbm, hifb⟩, rfl⟩, rfl⟩, hvb⟩
      split_ifs at hifb with hcondb
      injection hifb with hbb
      rw [← hbb] at hvb
      obtain ⟨hAlt, t, hth, htv, hts, htvec⟩ := htabB.1 A S b' hbm
      have hA_eq : A = G.start := hcondb.1
      subst hA_eq
      have hvars_eq : t.vars = U_fin := by
        apply Finset.Subset.antisymm htv
        intro x hx
        have hmemU : x.1 ∈ U := (hU_spec x).mp hx
        have hall : ∀ y ∈ U, y ∈ S := by
          have := hcondb.2
          simpa [Bool.not_eq_true', List.any_eq_true] using this
        exact (hts x).mp (hall x.1 hmemU)
      rw [LinearRep.eval_eq_vadd_closure, rawLinToRep_base] at hvb
      rcases hvb with ⟨y, hy, rfl⟩
      refine ⟨U_fin, hinit_U, rawVecToFun d b', ⟨t, hvars_eq, hU_card ▸ hth, htvec.symm⟩, ?_⟩
      refine ⟨y, ?_, rfl⟩
      refine AddSubmonoid.closure_mono (fun w hw => ?_) hy
      rw [Finset.mem_coe, List.mem_toFinset, rawLinToRep_periods, List.mem_map] at hw
      rcases hw with ⟨pv, hpvm, rfl⟩
      rw [List.mem_filterMap] at hpvm
      rcases hpvm with ⟨⟨A', B', pv'⟩, hpm, hifp⟩
      by_cases hAB' : A' = B'
      · simp only [hAB', ↓reduceIte, Option.some.injEq] at hifp
        subst hifp
        obtain ⟨hA', hB', p, hBU, hpv, hph, hpvec⟩ := htabP.2.2.1 A' B' pv' hpm
        subst hAB'
        exact ⟨⟨A', hA'⟩, p, hBU, hpv, hU_card ▸ hph, hpvec.symm⟩
      · simp [hAB'] at hifp
    · rintro ⟨U_fin, hinit_U, c, ⟨t, htv, hth, rfl⟩, y, hy, rfl⟩
      obtain ⟨U, hU_pow, hU_iff⟩ := exists_mem_rawPowerset_of_pred (List.range G.numNT)
        (fun x => ∃ hx : x < G.numNT, (⟨x, hx⟩ : Fin G.numNT) ∈ U_fin)
      obtain ⟨hnd, hsub⟩ := rawPowerset_sub_nodup List.nodup_range hU_pow
      have hU_lt : ∀ x ∈ U, x < G.numNT := fun x hx => List.mem_range.mp (hsub x hx)
      have hU_spec : ∀ x : Fin G.numNT, x ∈ U_fin ↔ x.1 ∈ U := fun x => by
        rw [hU_iff]; simp [x.2]
      have hU_card : U.length = U_fin.card := hcard_eq hnd hU_lt U_fin hU_spec
      have hstart_U : G.start ∈ U := (hU_spec g.initial).mp hinit_U
      have htabB := treeCtxTable_spec (d := d) hs hU_lt U_fin hU_spec
        (U.length + U.length * (U.length + 1))
      have htabP := treeCtxTable_spec (d := d) hs hU_lt U_fin hU_spec (2 * U.length + 1)
      obtain ⟨S, b, hbm, hts, hbvec⟩ := htabB.2.1 g.initial t (hU_card.symm ▸ hth) (htv ▸ le_rfl)
      have hS_all : ∀ x ∈ U, x ∈ S := fun x hx =>
        (hts ⟨x, hU_lt x hx⟩).mpr (htv.symm ▸ (hU_spec ⟨x, hU_lt x hx⟩).mpr hx)
      refine ⟨U, ⟨hU_pow, hstart_U⟩, ?_⟩
      simp only [rawSLToRep_eq_map, SemilinearRep.mem_eval, List.mem_map, List.mem_filterMap]
      refine ⟨rawLinToRep d (b, _), ⟨(b, _), ⟨b, ⟨(G.start, S, b), hbm, ?_⟩, rfl⟩, rfl⟩, ?_⟩
      · have hnot : (!(U.any fun x => !(decide (x ∈ S)))) = true := by
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, not_exists,
            not_and, decide_eq_true_eq, not_not]
          exact hS_all
        simp only [true_and, hnot, ↓reduceIte]
      · rw [LinearRep.eval_eq_vadd_closure, rawLinToRep_base, hbvec]
        refine ⟨y, ?_, rfl⟩
        refine AddSubmonoid.closure_mono (fun w hw => ?_) hy
        rcases hw with ⟨B, p, hBU, hpv, hph, rfl⟩
        obtain ⟨pv, hpm, hpvec⟩ := htabP.2.2.2 B B p hBU hpv (hU_card.symm ▸ hph)
        rw [Finset.mem_coe, List.mem_toFinset, rawLinToRep_periods, List.mem_map]
        exact ⟨pv, List.mem_filterMap.mpr ⟨(B.1, B.1, pv), hpm, by simp⟩, hpvec⟩
  · have hraw : rawCFGParikh d G = [] := by simp [rawCFGParikh, hs]
    have hlang : G.lang d = 0 := by simp [RawCFG.lang, hs]
    rw [hraw, hlang, rawSLToRep_nil, SemilinearRep.eval_nil]
    ext v
    simp only [Set.mem_empty_iff_false, mem_parikhImage, false_iff, not_exists, not_and]
    intro _ hw _; exact hw

end Papers.arxiv_2212_01301

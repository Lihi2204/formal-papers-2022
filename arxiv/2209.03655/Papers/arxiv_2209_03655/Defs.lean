module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Hammer, Zbyněk Křivka, "Practical
   Aspects of Membership Problem of Watson-Crick Context-free Grammars", arXiv:2209.03655,
   https://arxiv.org/abs/2209.03655, DOI: https://doi.org/10.4204/EPTCS.367.7. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Tactic.Linarith

/-!
# Watson-Crick Context-Free Grammars: Core Definitions and Leftmost Derivations

Core definitions for Watson-Crick (WK) context-free grammars, double-stranded strings,
Watson-Crick domains, normalized (merged) WK-words, leftmost derivations, and acceptance
criteria, following Section 2 (`main.tex:61-91`) and Section 4.1 (`main.tex:125-158`) of
Hammer and Křivka (`arXiv:2209.03655`).

## Main definitions

* `DSString`, `WKLetter`, `WKWord`: double-stranded strings, WK-letters, and WK-words built on
  Mathlib's `Symbol (List T × List T) N`.
* `inWKDomain`: the Watson-Crick domain `[(T/T)_ρ]*` of valid double strands (`main.tex:68-70`).
* `WKCFG`: a Watson-Crick context-free grammar `G = (N, T, ρ, P, S)` built on Mathlib's
  `ContextFreeGrammar (DSString T)` with symmetric complementarity relation `ρ` (`main.tex:66`).
* `WKCFG.DerivesDS`, `WKCFG.language`: derivation of flattened DS-strings and generated
  Watson-Crick language `L(G)` (`main.tex:72-76`).
* `normalizeWK`, `IsNormalized`: merging adjacent DS-strings and erasing empty DS-strings
  (`main.tex:145`).
* `WKCFG.ProducesLeftmost`, `WKCFG.ProducesLeftmostMerged`, `WKCFG.IsAccepting`: leftmost
  merged derivations and the four acceptance criteria (`main.tex:126, 147-156`).

## Main results

* `inWKDomain_iff_exists_pairs`, `inWKDomain_length_eq`: equivalence with sequences of
  `ρ`-complementary symbol pairs and equal strand length (`main.tex:69-70`).
* `WKCFG.ofCFG_language`: every ordinary `ContextFreeGrammar` embeds into `WKCFG` preserving its
  language (`main.tex:80-90`).
* `WKCFG.derivesLeftmost_iff_derives_of_terminal`: leftmost derivations generate the exact same
  terminal words as unrestricted derivations (`main.tex:126`).
* `WKCFG.mem_language_iff_exists_leftmostMerged_accepting`: soundness and completeness of
  leftmost merged derivations with the four acceptance criteria (`main.tex:126, 145-158`).
-/

public section

namespace Papers.arxiv_2209_03655

universe u v

/-! ### Double-stranded strings, WK-letters, and WK-words -/

/-- A double-stranded string (DS-string) over terminal alphabet `T`, i.e., a pair `(w₁, w₂)` in
`T* × T*` (`main.tex:78`). -/
abbrev DSString (T : Type u) := List T × List T

/-- A WK-letter over terminal alphabet `T` and non-terminal alphabet `N`, i.e., an element of
`N ∪ (T* × T*)` (`main.tex:78`). -/
abbrev WKLetter (T : Type u) (N : Type v) := Symbol (DSString T) N

/-- A Watson-Crick word (WK-word), i.e., a string of WK-letters (`main.tex:78`). -/
abbrev WKWord (T : Type u) (N : Type v) := List (WKLetter T N)

/-- Componentwise concatenation of two DS-strings: `(u₁, v₁) · (u₂, v₂) = (u₁ ++ u₂, v₁ ++ v₂)`. -/
@[expose] def concatDS {T : Type u} (p q : DSString T) : DSString T :=
  (p.1 ++ q.1, p.2 ++ q.2)

@[simp] theorem concatDS_fst {T : Type u} (p q : DSString T) :
    (concatDS p q).1 = p.1 ++ q.1 := rfl

@[simp] theorem concatDS_snd {T : Type u} (p q : DSString T) :
    (concatDS p q).2 = p.2 ++ q.2 := rfl

/-- Pair-constructor reduction for `concatDS`. -/
theorem concatDS_mk {T : Type u} (u₁ v₁ u₂ v₂ : List T) :
    concatDS (u₁, v₁) (u₂, v₂) = (u₁ ++ u₂, v₁ ++ v₂) := rfl

@[simp] theorem concatDS_nil_left {T : Type u} (p : DSString T) :
    concatDS ([], []) p = p := by
  rcases p with ⟨u, v⟩
  rfl

@[simp] theorem concatDS_nil_right {T : Type u} (p : DSString T) :
    concatDS p ([], []) = p := by
  rcases p with ⟨u, v⟩
  simp [concatDS]

theorem concatDS_assoc {T : Type u} (p q r : DSString T) :
    concatDS (concatDS p q) r = concatDS p (concatDS q r) := by
  simp [concatDS, List.append_assoc]

/-- Flatten a list of DS-strings into a single DS-string by concatenating upper and lower strands
separately. -/
@[expose] def flattenDS {T : Type u} (ds : List (DSString T)) : DSString T :=
  (ds.flatMap Prod.fst, ds.flatMap Prod.snd)

@[simp] theorem flattenDS_nil {T : Type u} : flattenDS ([] : List (DSString T)) = ([], []) := rfl

@[simp] theorem flattenDS_cons {T : Type u} (p : DSString T) (ds : List (DSString T)) :
    flattenDS (p :: ds) = concatDS p (flattenDS ds) := rfl

/-- Flattening a singleton list of double-stranded strings returns its sole element. -/
theorem flattenDS_singleton {T : Type u} (p : DSString T) :
    flattenDS [p] = p := by
  simp [flattenDS]

@[simp] theorem flattenDS_append {T : Type u} (ds₁ ds₂ : List (DSString T)) :
    flattenDS (ds₁ ++ ds₂) = concatDS (flattenDS ds₁) (flattenDS ds₂) := by
  simp [flattenDS, concatDS, List.flatMap_append]

/-- Total number of upper-strand terminal symbols in a WK-word (`|upper|`, `main.tex:182`). -/
@[expose] def upperLen {T : Type u} {N : Type v} : WKWord T N → ℕ
  | [] => 0
  | .terminal p :: rest => p.1.length + upperLen rest
  | .nonterminal _ :: rest => upperLen rest

/-- Total number of lower-strand terminal symbols in a WK-word (`|lower|`, `main.tex:182`). -/
@[expose] def lowerLen {T : Type u} {N : Type v} : WKWord T N → ℕ
  | [] => 0
  | .terminal p :: rest => p.2.length + lowerLen rest
  | .nonterminal _ :: rest => lowerLen rest

/-- The list of non-terminals occurring in a WK-word, in left-to-right order. -/
@[expose] def ntList {T : Type u} {N : Type v} : WKWord T N → List N
  | [] => []
  | .terminal _ :: rest => ntList rest
  | .nonterminal A :: rest => A :: ntList rest

/-- The number of non-terminal occurrences in a WK-word (`main.tex:219`). -/
@[expose] def ntCount {T : Type u} {N : Type v} (ω : WKWord T N) : ℕ :=
  (ntList ω).length

/-- Concatenate all terminal DS-strings appearing in a WK-word, ignoring non-terminals. -/
@[expose] def evalTerminal {T : Type u} {N : Type v} : WKWord T N → DSString T
  | [] => ([], [])
  | .terminal p :: rest => concatDS p (evalTerminal rest)
  | .nonterminal _ :: rest => evalTerminal rest

/-- A WK-word is terminal iff it contains no non-terminals (`main.tex:149`). -/
@[expose] def isTerminalWord {T : Type u} {N : Type v} (ω : WKWord T N) : Prop :=
  ntList ω = []

/-- Computable Boolean check for whether a WK-word contains no non-terminals. -/
@[expose] def isTerminalWordBool {T : Type u} {N : Type v} : WKWord T N → Bool
  | [] => true
  | .terminal _ :: rest => isTerminalWordBool rest
  | .nonterminal _ :: _ => false

@[simp] theorem upperLen_nil {T : Type u} {N : Type v} : upperLen ([] : WKWord T N) = 0 := rfl

@[simp] theorem upperLen_cons_terminal {T : Type u} {N : Type v} (p : DSString T)
    (ω : WKWord T N) : upperLen (.terminal p :: ω) = p.1.length + upperLen ω := rfl

@[simp] theorem upperLen_cons_nonterminal {T : Type u} {N : Type v} (A : N) (ω : WKWord T N) :
    upperLen (.nonterminal A :: ω) = upperLen ω := rfl

@[simp] theorem upperLen_append {T : Type u} {N : Type v} (u v : WKWord T N) :
    upperLen (u ++ v) = upperLen u + upperLen v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [ih, Nat.add_assoc]

@[simp] theorem lowerLen_nil {T : Type u} {N : Type v} : lowerLen ([] : WKWord T N) = 0 := rfl

@[simp] theorem lowerLen_cons_terminal {T : Type u} {N : Type v} (p : DSString T)
    (ω : WKWord T N) : lowerLen (.terminal p :: ω) = p.2.length + lowerLen ω := rfl

@[simp] theorem lowerLen_cons_nonterminal {T : Type u} {N : Type v} (A : N) (ω : WKWord T N) :
    lowerLen (.nonterminal A :: ω) = lowerLen ω := rfl

@[simp] theorem lowerLen_append {T : Type u} {N : Type v} (u v : WKWord T N) :
    lowerLen (u ++ v) = lowerLen u + lowerLen v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [ih, Nat.add_assoc]

@[simp] theorem ntList_nil {T : Type u} {N : Type v} : ntList ([] : WKWord T N) = [] := rfl

@[simp] theorem ntList_cons_terminal {T : Type u} {N : Type v} (p : DSString T)
    (ω : WKWord T N) : ntList (.terminal p :: ω) = ntList ω := rfl

@[simp] theorem ntList_cons_nonterminal {T : Type u} {N : Type v} (A : N) (ω : WKWord T N) :
    ntList (.nonterminal A :: ω) = A :: ntList ω := rfl

@[simp] theorem ntList_append {T : Type u} {N : Type v} (u v : WKWord T N) :
    ntList (u ++ v) = ntList u ++ ntList v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [ih]

@[simp] theorem ntList_map_terminal {T : Type u} {N : Type v} (ds : List (DSString T)) :
    ntList (ds.map (Symbol.terminal (N := N))) = [] := by
  induction ds with
  | nil => rfl
  | cons p ds ih => simpa using ih

@[simp] theorem ntCount_nil {T : Type u} {N : Type v} : ntCount ([] : WKWord T N) = 0 := rfl

@[simp] theorem ntCount_cons_terminal {T : Type u} {N : Type v} (p : DSString T)
    (ω : WKWord T N) : ntCount (.terminal p :: ω) = ntCount ω := rfl

@[simp] theorem ntCount_cons_nonterminal {T : Type u} {N : Type v} (A : N) (ω : WKWord T N) :
    ntCount (.nonterminal A :: ω) = ntCount ω + 1 := rfl

@[simp] theorem ntCount_append {T : Type u} {N : Type v} (u v : WKWord T N) :
    ntCount (u ++ v) = ntCount u + ntCount v := by
  simp [ntCount]

/-- A WK-word has zero non-terminals iff its non-terminal list is empty. -/
theorem ntCount_eq_zero_iff {T : Type u} {N : Type v} {ω : WKWord T N} :
    ntCount ω = 0 ↔ ntList ω = [] :=
  List.length_eq_zero_iff

@[simp] theorem evalTerminal_nil {T : Type u} {N : Type v} :
    evalTerminal ([] : WKWord T N) = ([], []) := rfl

@[simp] theorem evalTerminal_cons_terminal {T : Type u} {N : Type v} (p : DSString T)
    (ω : WKWord T N) : evalTerminal (.terminal p :: ω) = concatDS p (evalTerminal ω) := rfl

@[simp] theorem evalTerminal_cons_nonterminal {T : Type u} {N : Type v} (A : N)
    (ω : WKWord T N) : evalTerminal (.nonterminal A :: ω) = evalTerminal ω := rfl

@[simp] theorem evalTerminal_append {T : Type u} {N : Type v} (u v : WKWord T N) :
    evalTerminal (u ++ v) = concatDS (evalTerminal u) (evalTerminal v) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [ih, concatDS_assoc]

@[simp] theorem evalTerminal_map_terminal {T : Type u} {N : Type v} (ds : List (DSString T)) :
    evalTerminal (ds.map (Symbol.terminal (N := N))) = flattenDS ds := by
  induction ds with
  | nil => rfl
  | cons p ds ih => simp [ih]

theorem evalTerminal_fst_length {T : Type u} {N : Type v} (ω : WKWord T N) :
    (evalTerminal ω).1.length = upperLen ω := by
  induction ω with
  | nil => rfl
  | cons x ω ih =>
    cases x <;> simp [ih]

theorem evalTerminal_snd_length {T : Type u} {N : Type v} (ω : WKWord T N) :
    (evalTerminal ω).2.length = lowerLen ω := by
  induction ω with
  | nil => rfl
  | cons x ω ih =>
    cases x <;> simp [ih]

/-- The empty WK-word is terminal. -/
theorem isTerminalWord_nil {T : Type u} {N : Type v} :
    isTerminalWord ([] : WKWord T N) := rfl

@[simp] theorem isTerminalWord_cons_terminal {T : Type u} {N : Type v} (p : DSString T)
    (ω : WKWord T N) : isTerminalWord (.terminal p :: ω) ↔ isTerminalWord ω := Iff.rfl

@[simp] theorem isTerminalWord_cons_nonterminal {T : Type u} {N : Type v} (A : N)
    (ω : WKWord T N) : ¬ isTerminalWord (.nonterminal A :: ω) := by
  simp [isTerminalWord]

theorem isTerminalWordBool_eq_true_iff {T : Type u} {N : Type v} (ω : WKWord T N) :
    isTerminalWordBool ω = true ↔ isTerminalWord ω := by
  induction ω with
  | nil => simp [isTerminalWordBool, isTerminalWord]
  | cons x ω ih =>
    cases x with
    | terminal p => simpa [isTerminalWordBool, isTerminalWord] using ih
    | nonterminal A => simp [isTerminalWordBool, isTerminalWord]

theorem isTerminalWord_iff_exists_map {T : Type u} {N : Type v} (ω : WKWord T N) :
    isTerminalWord ω ↔ ∃ ds : List (DSString T), ω = ds.map .terminal := by
  constructor
  · intro h
    induction ω with
    | nil => exact ⟨[], rfl⟩
    | cons x ω ih =>
      cases x with
      | terminal p =>
        obtain ⟨ds, rfl⟩ := ih h
        exact ⟨p :: ds, rfl⟩
      | nonterminal A => simp [isTerminalWord] at h
  · rintro ⟨ds, rfl⟩
    simp [isTerminalWord]

/-! ### Watson-Crick domain `[(T/T)_ρ]*` -/

/-- A DS-string `(w₁, w₂)` lies in the Watson-Crick domain `[(T/T)_ρ]*` (`main.tex:68-70`) iff
both strands have the same length and corresponding symbols are related by `ρ`. -/
@[expose] def inWKDomain {T : Type u} (ρ : T → T → Prop) (p : DSString T) : Prop :=
  List.Forall₂ ρ p.1 p.2

@[simp] theorem inWKDomain_nil {T : Type u} (ρ : T → T → Prop) : inWKDomain ρ ([], []) :=
  List.Forall₂.nil

theorem inWKDomain_cons {T : Type u} {ρ : T → T → Prop} {a b : T} {u v : List T} :
    inWKDomain ρ (a :: u, b :: v) ↔ ρ a b ∧ inWKDomain ρ (u, v) :=
  List.forall₂_cons

theorem inWKDomain_length_eq {T : Type u} {ρ : T → T → Prop} {p : DSString T}
    (h : inWKDomain ρ p) : p.1.length = p.2.length :=
  h.length_eq

theorem inWKDomain_append {T : Type u} {ρ : T → T → Prop} {p q : DSString T}
    (hp : inWKDomain ρ p) (hq : inWKDomain ρ q) : inWKDomain ρ (concatDS p q) := by
  rcases p with ⟨u₁, v₁⟩
  rcases q with ⟨u₂, v₂⟩
  change List.Forall₂ ρ u₁ v₁ at hp
  change List.Forall₂ ρ u₂ v₂ at hq
  change List.Forall₂ ρ (u₁ ++ u₂) (v₁ ++ v₂)
  induction hp with
  | nil => exact hq
  | cons hab _ ih => exact .cons hab ih

theorem inWKDomain_symm {T : Type u} {ρ : T → T → Prop} (hρ : ∀ a b, ρ a b → ρ b a)
    {w₁ w₂ : List T} (h : inWKDomain ρ (w₁, w₂)) : inWKDomain ρ (w₂, w₁) := by
  change List.Forall₂ ρ w₁ w₂ at h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hρ _ _ hab) ih

theorem inWKDomain_eq_iff {T : Type u} (p : DSString T) :
    inWKDomain (Eq : T → T → Prop) p ↔ p.1 = p.2 := by
  simp [inWKDomain]

/-- Exact correspondence with the set-builder formula in `main.tex:69`: `[(T/T)_ρ]*` is the set of
concatenations of symbol pairs `(a, b)` with `(a, b) ∈ ρ`. -/
theorem inWKDomain_iff_exists_pairs {T : Type u} {ρ : T → T → Prop} (w₁ w₂ : List T) :
    inWKDomain ρ (w₁, w₂) ↔
      ∃ ps : List (T × T),
        (∀ p ∈ ps, ρ p.1 p.2) ∧ ps.map Prod.fst = w₁ ∧ ps.map Prod.snd = w₂ := by
  constructor
  · intro h
    change List.Forall₂ ρ w₁ w₂ at h
    induction h with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | @cons a b l₁ l₂ hab _ ih =>
      obtain ⟨ps, hps, h1, h2⟩ := ih
      refine ⟨(a, b) :: ps, ?_, by simp [h1], by simp [h2]⟩
      rintro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hab
      · exact hps p hp'
  · rintro ⟨ps, hps, rfl, rfl⟩
    induction ps with
    | nil => exact List.Forall₂.nil
    | cons p ps ih =>
      exact List.Forall₂.cons (hps p List.mem_cons_self)
        (ih fun q hq => hps q (List.mem_cons_of_mem p hq))

/-- Structurally recursive helper for `inWKDomainBool`. -/
@[expose] def inWKDomainBoolAux {T : Type u} (ρ : T → T → Prop) [DecidableRel ρ] :
    List T → List T → Bool
  | [], [] => true
  | a :: u, b :: v => decide (ρ a b) && inWKDomainBoolAux ρ u v
  | _, _ => false

/-- Computable Boolean check for membership in the Watson-Crick domain `[(T/T)_ρ]*`. -/
@[expose] def inWKDomainBool {T : Type u} (ρ : T → T → Prop) [DecidableRel ρ]
    (p : DSString T) : Bool :=
  inWKDomainBoolAux ρ p.1 p.2

theorem inWKDomainBool_eq_true_iff {T : Type u} (ρ : T → T → Prop) [DecidableRel ρ]
    (p : DSString T) : inWKDomainBool ρ p = true ↔ inWKDomain ρ p := by
  rcases p with ⟨u, v⟩
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [inWKDomainBool, inWKDomainBoolAux]
    | cons b v => simp [inWKDomainBool, inWKDomainBoolAux, inWKDomain]
  | cons a u ih =>
    cases v with
    | nil => simp [inWKDomainBool, inWKDomainBoolAux, inWKDomain]
    | cons b v =>
      simp only [inWKDomainBool, inWKDomainBoolAux, Bool.and_eq_true, decide_eq_true_eq,
        inWKDomain_cons]
      exact and_congr_right fun _ => ih v

/-! ### Watson-Crick context-free grammars -/

/-- A Watson-Crick context-free grammar `G = (N, T, ρ, P, S)` (`main.tex:66`), represented by a
Mathlib `ContextFreeGrammar (DSString T)` together with a symmetric complementarity relation `ρ`
on `T`. -/
@[ext] structure WKCFG (T : Type*) where
  /-- Underlying context-free grammar over double-stranded terminal alphabet `DSString T`. -/
  cfg : ContextFreeGrammar (DSString T)
  /-- Complementarity relation `ρ ⊆ T × T`. -/
  rho : T → T → Prop
  /-- Symmetry of the complementarity relation (`main.tex:66`). -/
  rho_symm : ∀ a b, rho a b → rho b a

namespace WKCFG

variable {T : Type*} (G : WKCFG T)

/-- Type of non-terminals `N` of `G`. -/
abbrev NT : Type := G.cfg.NT

/-- Starting non-terminal `S ∈ N` of `G`. -/
abbrev initial : G.NT := G.cfg.initial

/-- Finite set of rules `P` of `G`. -/
abbrev rules : Finset (ContextFreeRule (DSString T) G.NT) := G.cfg.rules

/-- Rule-set projection for a `WKCFG` constructed from `(cfg, rho, rho_symm)`. -/
theorem rules_mk {cfg : ContextFreeGrammar (DSString T)} {rho : T → T → Prop}
    {hsymm : ∀ a b, rho a b → rho b a} :
    (WKCFG.mk cfg rho hsymm).rules = cfg.rules := rfl

/-- Direct derivation `x ⇒ y` (`main.tex:72-73`). -/
abbrev Produces : WKWord T G.NT → WKWord T G.NT → Prop := G.cfg.Produces

/-- Reflexive-transitive closure `x ⇒* y` of direct derivation (`main.tex:76`). -/
abbrev Derives : WKWord T G.NT → WKWord T G.NT → Prop := G.cfg.Derives

/-- `G.DerivesDS u p` holds iff the WK-word `u` derives a terminal WK-word whose concatenated
DS-strings equal `p` (`main.tex:75, 145`). -/
def DerivesDS (u : WKWord T G.NT) (p : DSString T) : Prop :=
  ∃ ds : List (DSString T), G.Derives u (ds.map .terminal) ∧ flattenDS ds = p

/-- Unfolding characterization of `DerivesDS`. -/
theorem derivesDS_iff {G : WKCFG T} {u : WKWord T G.NT} {p : DSString T} :
    G.DerivesDS u p ↔ ∃ ds : List (DSString T), G.Derives u (ds.map .terminal) ∧ flattenDS ds = p :=
  Iff.rfl

/-- The Watson-Crick language `L(G)` generated by `G` (`main.tex:75`):
`L(G) = { w₁ | S ⇒* (w₁, w₂) ∧ (w₁, w₂) ∈ [(T/T)_ρ]* }`. -/
def language : Language T :=
  { w₁ | ∃ w₂, G.DerivesDS [.nonterminal G.initial] (w₁, w₂) ∧ inWKDomain G.rho (w₁, w₂) }

variable {G}

theorem mem_language_iff {w₁ : List T} :
    w₁ ∈ G.language ↔
      ∃ w₂, G.DerivesDS [.nonterminal G.initial] (w₁, w₂) ∧ inWKDomain G.rho (w₁, w₂) := Iff.rfl

theorem mem_language_of_rho_eq (hρ : G.rho = Eq) {w : List T} :
    w ∈ G.language ↔ G.DerivesDS [.nonterminal G.initial] (w, w) := by
  simp only [mem_language_iff, hρ, inWKDomain_eq_iff]
  constructor
  · rintro ⟨w₂, hder, rfl⟩
    exact hder
  · intro hder
    exact ⟨w, hder, rfl⟩

theorem derivesDS_of_derives {u v : WKWord T G.NT} {p : DSString T}
    (huv : G.Derives u v) (hvp : G.DerivesDS v p) : G.DerivesDS u p := by
  obtain ⟨ds, hds, rfl⟩ := hvp
  exact ⟨ds, huv.trans hds, rfl⟩

theorem derivesDS_nil_iff {p : DSString T} :
    G.DerivesDS [] p ↔ p = ([], []) := by
  constructor
  · rintro ⟨ds, hder, rfl⟩
    have hmap := (ContextFreeGrammar.derives_map_terminal_iff (g := G.cfg) (w := [])).mp hder
    have hds : ds = [] := List.map_eq_nil_iff.mp hmap
    subst hds
    rfl
  · rintro rfl
    exact ⟨[], .refl _, rfl⟩

theorem derivesDS_terminal_iff {q p : DSString T} :
    G.DerivesDS [.terminal q] p ↔ p = q := by
  constructor
  · rintro ⟨ds, hder, rfl⟩
    have hmap := (ContextFreeGrammar.derives_map_terminal_iff (g := G.cfg) (w := [q])).mp hder
    have hds : ds = [q] :=
      List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap
    subst hds
    simp
  · rintro rfl
    exact ⟨[p], .refl _, by simp⟩

theorem derivesDS_append_iff {u v : WKWord T G.NT} {p : DSString T} :
    G.DerivesDS (u ++ v) p ↔
      ∃ p₁ p₂, G.DerivesDS u p₁ ∧ G.DerivesDS v p₂ ∧ p = concatDS p₁ p₂ := by
  constructor
  · rintro ⟨ds, hder, rfl⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := ContextFreeGrammar.Derives.append_split hder
    obtain ⟨ds₁, ds₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
    exact ⟨flattenDS ds₁, flattenDS ds₂, ⟨ds₁, hx, rfl⟩, ⟨ds₂, hy, rfl⟩, by simp⟩
  · rintro ⟨p₁, p₂, ⟨ds₁, h₁, rfl⟩, ⟨ds₂, h₂, rfl⟩, rfl⟩
    refine ⟨ds₁ ++ ds₂, ?_, by simp⟩
    rw [List.map_append]
    exact ContextFreeGrammar.Derives.append h₁ h₂

theorem derivesDS_cons_terminal_iff {q : DSString T} {u : WKWord T G.NT} {p : DSString T} :
    G.DerivesDS (.terminal q :: u) p ↔ ∃ p₂, G.DerivesDS u p₂ ∧ p = concatDS q p₂ := by
  have h := derivesDS_append_iff (G := G) (u := [.terminal q]) (v := u) (p := p)
  simp only [List.singleton_append, derivesDS_terminal_iff] at h
  rw [h]
  constructor
  · rintro ⟨p₁, p₂, rfl, h₂, rfl⟩
    exact ⟨p₂, h₂, rfl⟩
  · rintro ⟨p₂, h₂, rfl⟩
    exact ⟨q, p₂, rfl, h₂, rfl⟩

theorem derivesDS_cons_nonterminal_iff {A : G.NT} {u : WKWord T G.NT} {p : DSString T} :
    G.DerivesDS (.nonterminal A :: u) p ↔
      ∃ p₁ p₂, G.DerivesDS [.nonterminal A] p₁ ∧ G.DerivesDS u p₂ ∧ p = concatDS p₁ p₂ := by
  simpa using derivesDS_append_iff (G := G) (u := [.nonterminal A]) (v := u) (p := p)

theorem derivesDS_nonterminal_iff {A : G.NT} {p : DSString T} :
    G.DerivesDS [.nonterminal A] p ↔
      ∃ r ∈ G.rules, r.input = A ∧ G.DerivesDS r.output p := by
  constructor
  · rintro ⟨ds, hder, rfl⟩
    rcases ContextFreeGrammar.derives_nonterminal_iff.mp hder with h | ⟨r, hr, hA, hro⟩
    · obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp h
      cases ha
    · exact ⟨r, hr, hA, ds, hro, rfl⟩
  · rintro ⟨r, hr, hA, ds, hro, rfl⟩
    exact ⟨ds, ContextFreeGrammar.derives_nonterminal_iff.mpr (Or.inr ⟨r, hr, hA, hro⟩), rfl⟩

theorem derivesDS_of_rule {r : ContextFreeRule (DSString T) G.NT} (hr : r ∈ G.rules)
    {p : DSString T} (h : G.DerivesDS r.output p) :
    G.DerivesDS [.nonterminal r.input] p :=
  derivesDS_nonterminal_iff.mpr ⟨r, hr, rfl, h⟩

private def liftCFGSymbol {N : Type*} : Symbol T N → WKLetter T N
  | .terminal a => .terminal ([a], [a])
  | .nonterminal A => .nonterminal A

/-- Embedding any ordinary `ContextFreeGrammar T` into a `WKCFG T` with identity complementarity
by duplicating each terminal `a` into `(a, a)` (`main.tex:80-90`). -/
noncomputable def ofCFG (g : ContextFreeGrammar T) : WKCFG T where
  cfg :=
    { NT := g.NT
      initial := g.initial
      rules := by
        classical
        exact g.rules.image fun r => ⟨r.input, r.output.map liftCFGSymbol⟩ }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private theorem derives_ofCFG_iff {g : ContextFreeGrammar T} {u : List (Symbol T g.NT)}
    {v : WKWord T g.NT} :
    (ofCFG g).Derives (u.map liftCFGSymbol) v ↔
      ∃ v₀ : List (Symbol T g.NT), g.Derives u v₀ ∧ v = v₀.map liftCFGSymbol := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨u, .refl _, rfl⟩
    | tail _ hp ih =>
      obtain ⟨v₀, hv₀, rfl⟩ := ih
      obtain ⟨r, hr, hrw⟩ := hp
      classical
      obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      rw [List.append_assoc, List.singleton_append] at hpq
      obtain ⟨p₀, rest₀, rfl, rfl, hrest⟩ := List.map_eq_append_iff.mp hpq
      cases rest₀ with
      | nil => simp at hrest
      | cons x q₀ =>
        simp only [List.map_cons] at hrest
        obtain ⟨hx, hq⟩ := List.cons.inj hrest
        subst hq
        have hx' : x = .nonterminal r₀.input := by
          cases x with
          | terminal a => simp [liftCFGSymbol] at hx
          | nonterminal B =>
            exact congrArg Symbol.nonterminal (Symbol.nonterminal.inj hx)
        subst hx'
        refine ⟨p₀ ++ r₀.output ++ q₀, hv₀.trans_produces ⟨r₀, hr₀, ?_⟩, ?_⟩
        · simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r₀ p₀ q₀
        · simp only [List.map_append]
          rfl
  · rintro ⟨v₀, hder, rfl⟩
    induction hder with
    | refl => exact .refl _
    | tail _ hp ih =>
      obtain ⟨r₀, hr₀, hrw⟩ := hp
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      refine ih.trans_produces ⟨⟨r₀.input, r₀.output.map liftCFGSymbol⟩, ?_, ?_⟩
      · classical
        exact Finset.mem_image.mpr ⟨r₀, hr₀, rfl⟩
      · simp only [List.map_append, List.map_singleton, liftCFGSymbol]
        exact ContextFreeRule.rewrites_of_exists_parts _ _ _

private theorem liftCFGSymbol_eq_terminal_map {N : Type*} {v₀ : List (Symbol T N)}
    {ds : List (DSString T)} (h : v₀.map liftCFGSymbol = ds.map .terminal) :
    v₀ = (flattenDS ds).1.map .terminal := by
  induction v₀ generalizing ds with
  | nil =>
    simp only [List.map_nil] at h
    have hds : ds = [] := List.map_eq_nil_iff.mp h.symm
    subst hds
    rfl
  | cons x xs ih =>
    cases ds with
    | nil => simp at h
    | cons p ds' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hx, hrest⟩ := h
      cases x with
      | nonterminal A => simp [liftCFGSymbol] at hx
      | terminal a =>
        simp only [liftCFGSymbol, Symbol.terminal.injEq] at hx
        subst hx
        simp [flattenDS_cons, concatDS_fst, ih hrest]

/-- Every context-free grammar embeds faithfully into a Watson-Crick context-free grammar with
identity complementarity (`main.tex:80-90`). -/
theorem ofCFG_language (g : ContextFreeGrammar T) : (ofCFG g).language = g.language := by
  ext w
  rw [mem_language_of_rho_eq (G := ofCFG g) rfl, ContextFreeGrammar.mem_language_iff]
  constructor
  · rintro ⟨ds, hder, hflat⟩
    have hder' :
        (ofCFG g).Derives ([.nonterminal g.initial].map liftCFGSymbol) (ds.map .terminal) := hder
    obtain ⟨v₀, hv₀, hv₀eq⟩ := derives_ofCFG_iff.mp hder'
    have hw_eq : v₀ = w.map .terminal := by
      have h1 : (flattenDS ds).1 = w := congrArg Prod.fst hflat
      rw [← h1]
      exact liftCFGSymbol_eq_terminal_map hv₀eq.symm
    exact hw_eq ▸ hv₀
  · intro hder
    refine ⟨w.map (fun a => ([a], [a])), ?_, ?_⟩
    · have h := derives_ofCFG_iff.mpr ⟨w.map .terminal, hder, rfl⟩
      have hmap : (w.map Symbol.terminal).map (liftCFGSymbol (N := g.NT)) =
          (w.map (fun a => ([a], [a]))).map Symbol.terminal := by
        simp [List.map_map, Function.comp_def, liftCFGSymbol]
      rw [hmap] at h
      exact h
    · clear hder
      induction w with
      | nil => rfl
      | cons a w ih =>
        simp only [List.map_cons, flattenDS_cons, ih]
        rfl

/-! ### Lambda-rules and lambda-free grammars -/

/-- A rule is a `λ`-rule if its right-hand side contains no non-terminals and produces no terminal
symbols on either strand (`main.tex:78, 184`). -/
def IsLambdaRule {N : Type*} (r : ContextFreeRule (DSString T) N) : Prop :=
  upperLen r.output = 0 ∧ lowerLen r.output = 0 ∧ ntCount r.output = 0

/-- Characterization of `IsLambdaRule`. -/
theorem isLambdaRule_iff {N : Type*} {r : ContextFreeRule (DSString T) N} :
    IsLambdaRule r ↔ upperLen r.output = 0 ∧ lowerLen r.output = 0 ∧ ntCount r.output = 0 :=
  Iff.rfl

/-- A WK-CFG is `λ`-free if it contains no `λ`-rules (`main.tex:184`). -/
def IsLambdaFree (G : WKCFG T) : Prop :=
  ∀ r ∈ G.rules, ¬ IsLambdaRule r

/-- Characterization of `IsLambdaFree`. -/
theorem isLambdaFree_iff {G : WKCFG T} :
    G.IsLambdaFree ↔ ∀ r ∈ G.rules, ¬ IsLambdaRule r := Iff.rfl

/-! ### Normalized (merged) WK-words (`main.tex:145`) -/

/-- Prepend a DS-string to a normalized WK-word, dropping `([], [])` and merging adjacent
DS-strings (`main.tex:145`). -/
@[expose] def consDS {T : Type u} {N : Type v} (p : DSString T) (ω : WKWord T N) : WKWord T N :=
  if p.1.isEmpty && p.2.isEmpty then ω
  else match ω with
    | .terminal q :: rest => .terminal (concatDS p q) :: rest
    | rest => .terminal p :: rest

/-- Normalize a WK-word by merging adjacent DS-strings and removing empty DS-strings
`([], [])` (`main.tex:145`). -/
@[expose] def normalizeWK {T : Type u} {N : Type v} : WKWord T N → WKWord T N
  | [] => []
  | .nonterminal A :: rest => .nonterminal A :: normalizeWK rest
  | .terminal p :: rest => consDS p (normalizeWK rest)

/-- Predicate characterizing normalized (merged) WK-words: no empty DS-string `([], [])` and no
two adjacent DS-string letters (`main.tex:145`). -/
inductive IsNormalized {T : Type u} {N : Type v} : WKWord T N → Prop
  | nil : IsNormalized []
  | nonterminal (A : N) {rest : WKWord T N} :
      IsNormalized rest → IsNormalized (.nonterminal A :: rest)
  | terminal_nil (p : DSString T) : p ≠ ([], []) → IsNormalized [.terminal p]
  | terminal_nonterminal (p : DSString T) (A : N) {rest : WKWord T N} :
      p ≠ ([], []) → IsNormalized (.nonterminal A :: rest) →
      IsNormalized (.terminal p :: .nonterminal A :: rest)

private theorem isEmpty_and_iff {T : Type u} (p : DSString T) :
    (p.1.isEmpty && p.2.isEmpty) = true ↔ p = ([], []) := by
  rcases p with ⟨u, v⟩
  cases u <;> cases v <;> simp

private theorem concatDS_ne_nil_of_left {T : Type u} {p q : DSString T} (hp : p ≠ ([], [])) :
    concatDS p q ≠ ([], []) := by
  rcases p with ⟨u₁, v₁⟩
  rcases q with ⟨u₂, v₂⟩
  intro h
  simp only [concatDS, Prod.mk.injEq, List.append_eq_nil_iff] at h
  exact hp (Prod.ext h.1.1 h.2.1)

theorem consDS_isNormalized {T : Type u} {N : Type v} (p : DSString T) {ω : WKWord T N}
    (hω : IsNormalized ω) : IsNormalized (consDS p ω) := by
  unfold consDS
  split_ifs with hp
  · exact hω
  · have hp' : p ≠ ([], []) := by
      intro h; exact hp ((isEmpty_and_iff p).mpr h)
    cases hω with
    | nil => exact .terminal_nil p hp'
    | nonterminal A hrest => exact .terminal_nonterminal p A hp' (.nonterminal A hrest)
    | terminal_nil q _ => exact .terminal_nil (concatDS p q) (concatDS_ne_nil_of_left hp')
    | terminal_nonterminal q A _ hrest =>
      exact .terminal_nonterminal (concatDS p q) A (concatDS_ne_nil_of_left hp') hrest

theorem normalizeWK_isNormalized {T : Type u} {N : Type v} (ω : WKWord T N) :
    IsNormalized (normalizeWK ω) := by
  induction ω with
  | nil => exact .nil
  | cons x ω ih =>
    cases x with
    | terminal p => exact consDS_isNormalized p ih
    | nonterminal A => exact .nonterminal A ih

theorem normalizeWK_eq_self_of_isNormalized {T : Type u} {N : Type v} {ω : WKWord T N}
    (hω : IsNormalized ω) : normalizeWK ω = ω := by
  induction hω with
  | nil => rfl
  | nonterminal A _ ih => simp [normalizeWK, ih]
  | terminal_nil p hp =>
    have hfalse : (p.1.isEmpty && p.2.isEmpty) = false := by
      cases hb : (p.1.isEmpty && p.2.isEmpty)
      · rfl
      · exact absurd ((isEmpty_and_iff p).mp hb) hp
    simp [normalizeWK, consDS, hfalse]
  | terminal_nonterminal p A hp _ ih =>
    have hfalse : (p.1.isEmpty && p.2.isEmpty) = false := by
      cases hb : (p.1.isEmpty && p.2.isEmpty)
      · rfl
      · exact absurd ((isEmpty_and_iff p).mp hb) hp
    simp only [normalizeWK, List.cons.injEq, true_and] at ih
    simp [normalizeWK, consDS, hfalse, ih]

@[simp] theorem normalizeWK_idem {T : Type u} {N : Type v} (ω : WKWord T N) :
    normalizeWK (normalizeWK ω) = normalizeWK ω :=
  normalizeWK_eq_self_of_isNormalized (normalizeWK_isNormalized ω)

@[simp] theorem upperLen_consDS {T : Type u} {N : Type v} (p : DSString T) (ω : WKWord T N) :
    upperLen (consDS p ω) = p.1.length + upperLen ω := by
  unfold consDS
  split_ifs with hp
  · obtain rfl := (isEmpty_and_iff p).mp hp
    simp
  · cases ω with
    | nil => simp
    | cons x rest =>
      cases x <;> simp [Nat.add_assoc]

@[simp] theorem lowerLen_consDS {T : Type u} {N : Type v} (p : DSString T) (ω : WKWord T N) :
    lowerLen (consDS p ω) = p.2.length + lowerLen ω := by
  unfold consDS
  split_ifs with hp
  · obtain rfl := (isEmpty_and_iff p).mp hp
    simp
  · cases ω with
    | nil => simp
    | cons x rest =>
      cases x <;> simp [Nat.add_assoc]

@[simp] theorem ntList_consDS {T : Type u} {N : Type v} (p : DSString T) (ω : WKWord T N) :
    ntList (consDS p ω) = ntList ω := by
  unfold consDS
  split_ifs
  · rfl
  · cases ω with
    | nil => rfl
    | cons x rest => cases x <;> rfl

@[simp] theorem evalTerminal_consDS {T : Type u} {N : Type v} (p : DSString T) (ω : WKWord T N) :
    evalTerminal (consDS p ω) = concatDS p (evalTerminal ω) := by
  unfold consDS
  split_ifs with hp
  · obtain rfl := (isEmpty_and_iff p).mp hp
    simp
  · cases ω with
    | nil => simp
    | cons x rest =>
      cases x <;> simp [concatDS_assoc]

@[simp] theorem upperLen_normalizeWK {T : Type u} {N : Type v} (ω : WKWord T N) :
    upperLen (normalizeWK ω) = upperLen ω := by
  induction ω with
  | nil => rfl
  | cons x ω ih => cases x <;> simp [normalizeWK, ih]

@[simp] theorem lowerLen_normalizeWK {T : Type u} {N : Type v} (ω : WKWord T N) :
    lowerLen (normalizeWK ω) = lowerLen ω := by
  induction ω with
  | nil => rfl
  | cons x ω ih => cases x <;> simp [normalizeWK, ih]

@[simp] theorem ntList_normalizeWK {T : Type u} {N : Type v} (ω : WKWord T N) :
    ntList (normalizeWK ω) = ntList ω := by
  induction ω with
  | nil => rfl
  | cons x ω ih => cases x <;> simp [normalizeWK, ih]

@[simp] theorem ntCount_normalizeWK {T : Type u} {N : Type v} (ω : WKWord T N) :
    ntCount (normalizeWK ω) = ntCount ω := by
  simp [ntCount]

@[simp] theorem evalTerminal_normalizeWK {T : Type u} {N : Type v} (ω : WKWord T N) :
    evalTerminal (normalizeWK ω) = evalTerminal ω := by
  induction ω with
  | nil => rfl
  | cons x ω ih => cases x <;> simp [normalizeWK, ih]

theorem consDS_concatDS {T : Type u} {N : Type v} (p q : DSString T) (ω : WKWord T N) :
    consDS p (consDS q ω) = consDS (concatDS p q) ω := by
  by_cases hp : (p.1.isEmpty && p.2.isEmpty) = true
  · obtain rfl := (isEmpty_and_iff p).mp hp
    simp [consDS]
  · by_cases hq : (q.1.isEmpty && q.2.isEmpty) = true
    · obtain rfl := (isEmpty_and_iff q).mp hq
      simp [consDS]
    · have hp_ne : p ≠ ([], []) := fun h => hp ((isEmpty_and_iff p).mpr h)
      have hpq : ((concatDS p q).1.isEmpty && (concatDS p q).2.isEmpty) = false := by
        cases hb : ((concatDS p q).1.isEmpty && (concatDS p q).2.isEmpty)
        · rfl
        · exact absurd ((isEmpty_and_iff _).mp hb) (concatDS_ne_nil_of_left hp_ne)
      have hp' : (p.1.isEmpty && p.2.isEmpty) = false := Bool.eq_false_iff.mpr hp
      have hq' : (q.1.isEmpty && q.2.isEmpty) = false := Bool.eq_false_iff.mpr hq
      cases ω with
      | nil => simp only [consDS, hp', hq', hpq, Bool.false_eq_true, ↓reduceIte]
      | cons x rest =>
        cases x with
        | terminal r =>
          simp only [consDS, hp', hq', hpq, Bool.false_eq_true, ↓reduceIte, concatDS_assoc]
        | nonterminal A =>
          simp only [consDS, hp', hq', hpq, Bool.false_eq_true, ↓reduceIte]

theorem consDS_append {T : Type u} {N : Type v} (p : DSString T) (u v : WKWord T N) :
    normalizeWK (consDS p u ++ v) = consDS p (normalizeWK (u ++ v)) := by
  by_cases hp : (p.1.isEmpty && p.2.isEmpty) = true
  · obtain rfl := (isEmpty_and_iff p).mp hp
    simp [consDS]
  · have hp' : (p.1.isEmpty && p.2.isEmpty) = false := Bool.eq_false_iff.mpr hp
    cases u with
    | nil => simp only [consDS, hp', Bool.false_eq_true, ↓reduceIte, List.singleton_append,
        List.nil_append, normalizeWK]
    | cons x rest =>
      cases x with
      | terminal q =>
        have hstep : consDS p (.terminal q :: rest) = .terminal (concatDS p q) :: rest := by
          simp only [consDS, hp', Bool.false_eq_true, ↓reduceIte]
        rw [hstep, List.cons_append, normalizeWK, List.cons_append, normalizeWK]
        exact (consDS_concatDS p q (normalizeWK (rest ++ v))).symm
      | nonterminal A =>
        have hstep : consDS p (.nonterminal A :: rest) = .terminal p :: .nonterminal A :: rest := by
          simp only [consDS, hp', Bool.false_eq_true, ↓reduceIte]
        rw [hstep, List.cons_append, normalizeWK, List.cons_append, normalizeWK]

theorem normalizeWK_append_left {T : Type u} {N : Type v} (u v : WKWord T N) :
    normalizeWK (normalizeWK u ++ v) = normalizeWK (u ++ v) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | terminal p =>
      simp only [normalizeWK, List.cons_append, consDS_append, ih]
    | nonterminal A =>
      simp only [normalizeWK, List.cons_append, ih]

theorem normalizeWK_append_right {T : Type u} {N : Type v} (u v : WKWord T N) :
    normalizeWK (u ++ normalizeWK v) = normalizeWK (u ++ v) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x with
    | terminal p => simp only [List.cons_append, normalizeWK, ih]
    | nonterminal A => simp only [List.cons_append, normalizeWK, ih]

theorem normalizeWK_append {T : Type u} {N : Type v} (u v : WKWord T N) :
    normalizeWK (normalizeWK u ++ normalizeWK v) = normalizeWK (u ++ v) := by
  rw [normalizeWK_append_left, normalizeWK_append_right]

theorem normalizeWK_map_terminal {T : Type u} {N : Type v} (ds : List (DSString T)) :
    normalizeWK (ds.map (Symbol.terminal (N := N))) = consDS (flattenDS ds) [] := by
  induction ds with
  | nil => simp [normalizeWK, consDS]
  | cons p ds ih =>
    simp only [List.map_cons, normalizeWK, ih, flattenDS_cons]
    exact consDS_concatDS p (flattenDS ds) []

theorem isTerminalWord_isNormalized_cases {T : Type u} {N : Type v} {ω : WKWord T N}
    (hnorm : IsNormalized ω) (hterm : isTerminalWord ω) :
    ω = [] ∨ ∃ p : DSString T, p ≠ ([], []) ∧ ω = [.terminal p] := by
  cases hnorm with
  | nil => exact Or.inl rfl
  | nonterminal A _ => simp [isTerminalWord] at hterm
  | terminal_nil p hp => exact Or.inr ⟨p, hp, rfl⟩
  | terminal_nonterminal _ _ _ _ => simp [isTerminalWord] at hterm

theorem derivesDS_consDS_iff {p : DSString T} {u : WKWord T G.NT} {q : DSString T} :
    G.DerivesDS (consDS p u) q ↔ G.DerivesDS (.terminal p :: u) q := by
  unfold consDS
  split_ifs with hp
  · obtain rfl := (isEmpty_and_iff p).mp hp
    simp [derivesDS_cons_terminal_iff]
  · cases u with
    | nil => rfl
    | cons x rest =>
      cases x with
      | terminal r =>
        simp only [derivesDS_cons_terminal_iff]
        constructor
        · rintro ⟨p₂, h₂, rfl⟩
          exact ⟨concatDS r p₂, ⟨p₂, h₂, rfl⟩, concatDS_assoc p r p₂⟩
        · rintro ⟨_, ⟨p₂, h₂, rfl⟩, rfl⟩
          exact ⟨p₂, h₂, (concatDS_assoc p r p₂).symm⟩
      | nonterminal A => rfl

theorem derivesDS_normalizeWK_iff {u : WKWord T G.NT} {p : DSString T} :
    G.DerivesDS (normalizeWK u) p ↔ G.DerivesDS u p := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | terminal q =>
      simp only [normalizeWK, derivesDS_consDS_iff, derivesDS_cons_terminal_iff, ih]
    | nonterminal A =>
      rw [normalizeWK, derivesDS_cons_nonterminal_iff, derivesDS_cons_nonterminal_iff]
      simp only [ih]

/-- Concrete merging example from `main.tex:145`:
`(abc, λ) A (b, b)` after applying `A → (λ, a)` merges to the single letter `(abcb, ab)`. -/
theorem paper_merge_example :
    normalizeWK (N := Unit)
      [.terminal (['a', 'b', 'c'], []), .terminal ([], ['a']), .terminal (['b'], ['b'])] =
      [.terminal (['a', 'b', 'c', 'b'], ['a', 'b'])] := by
  decide

/-! ### Leftmost derivations and merged state-space transitions (`main.tex:126, 145-158`) -/

/-- One-step leftmost derivation: rewrite the first non-terminal in `u` (`main.tex:126`). -/
def ProducesLeftmost (G : WKCFG T) (u v : WKWord T G.NT) : Prop :=
  ∃ (ts : List (DSString T)) (r : ContextFreeRule (DSString T) G.NT) (q : WKWord T G.NT),
    r ∈ G.rules ∧
    u = ts.map .terminal ++ [.nonterminal r.input] ++ q ∧
    v = ts.map .terminal ++ r.output ++ q

/-- Characterization of `ProducesLeftmost`. -/
theorem producesLeftmost_iff {u v : WKWord T G.NT} :
    G.ProducesLeftmost u v ↔
      ∃ (ts : List (DSString T)) (r : ContextFreeRule (DSString T) G.NT) (q : WKWord T G.NT),
        r ∈ G.rules ∧
        u = ts.map .terminal ++ [.nonterminal r.input] ++ q ∧
        v = ts.map .terminal ++ r.output ++ q := Iff.rfl

/-- Reflexive-transitive closure of leftmost derivation. -/
abbrev DerivesLeftmost (G : WKCFG T) : WKWord T G.NT → WKWord T G.NT → Prop :=
  Relation.ReflTransGen G.ProducesLeftmost

/-- One-step leftmost derivation followed by DS-string normalization (`main.tex:126, 145`). -/
def ProducesLeftmostMerged (G : WKCFG T) (u v : WKWord T G.NT) : Prop :=
  ∃ v', G.ProducesLeftmost u v' ∧ v = normalizeWK v'

/-- Characterization of `ProducesLeftmostMerged`. -/
theorem producesLeftmostMerged_iff {u v : WKWord T G.NT} :
    G.ProducesLeftmostMerged u v ↔ ∃ v', G.ProducesLeftmost u v' ∧ v = normalizeWK v' := Iff.rfl

/-- Reflexive-transitive closure of leftmost merged derivation. -/
abbrev DerivesLeftmostMerged (G : WKCFG T) : WKWord T G.NT → WKWord T G.NT → Prop :=
  Relation.ReflTransGen G.ProducesLeftmostMerged

theorem ProducesLeftmost.produces {u v : WKWord T G.NT} (h : G.ProducesLeftmost u v) :
    G.Produces u v := by
  obtain ⟨ts, r, q, hr, rfl, rfl⟩ := h
  exact ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r (ts.map .terminal) q⟩

theorem DerivesLeftmost.derives {u v : WKWord T G.NT} (h : G.DerivesLeftmost u v) :
    G.Derives u v := by
  induction h with
  | refl => exact .refl _
  | tail _ hp ih => exact ih.trans_produces hp.produces

theorem ProducesLeftmost.append_left_terminal {u v : WKWord T G.NT} (h : G.ProducesLeftmost u v)
    (ts₁ : List (DSString T)) :
    G.ProducesLeftmost (ts₁.map .terminal ++ u) (ts₁.map .terminal ++ v) := by
  obtain ⟨ts, r, q, hr, rfl, rfl⟩ := h
  refine ⟨ts₁ ++ ts, r, q, hr, ?_, ?_⟩ <;> simp [List.map_append, List.append_assoc]

theorem ProducesLeftmost.append_right {u v : WKWord T G.NT} (h : G.ProducesLeftmost u v)
    (q₁ : WKWord T G.NT) :
    G.ProducesLeftmost (u ++ q₁) (v ++ q₁) := by
  obtain ⟨ts, r, q, hr, rfl, rfl⟩ := h
  refine ⟨ts, r, q ++ q₁, hr, ?_, ?_⟩ <;> simp [List.append_assoc]

theorem DerivesLeftmost.append_left_terminal {u v : WKWord T G.NT} (h : G.DerivesLeftmost u v)
    (ts₁ : List (DSString T)) :
    G.DerivesLeftmost (ts₁.map .terminal ++ u) (ts₁.map .terminal ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ hp ih => exact ih.tail (hp.append_left_terminal ts₁)

theorem DerivesLeftmost.append_right {u v : WKWord T G.NT} (h : G.DerivesLeftmost u v)
    (q₁ : WKWord T G.NT) :
    G.DerivesLeftmost (u ++ q₁) (v ++ q₁) := by
  induction h with
  | refl => exact .refl
  | tail _ hp ih => exact ih.tail (hp.append_right q₁)

/-- Exact-step derivation relation `u ⇒^k v`, used for induction on derivation length and
step-count lower bounds. -/
inductive DerivesIn (G : WKCFG T) : ℕ → WKWord T G.NT → WKWord T G.NT → Prop
  | refl (u : WKWord T G.NT) : DerivesIn G 0 u u
  | head {k : ℕ} {u v w : WKWord T G.NT} :
      G.Produces u v → DerivesIn G k v w → DerivesIn G (k + 1) u w

theorem derivesIn_iff_derives {u v : WKWord T G.NT} :
    (∃ k, G.DerivesIn k u v) ↔ G.Derives u v := by
  constructor
  · rintro ⟨k, h⟩
    induction h with
    | refl _ => exact .refl _
    | head hp _ ih => exact hp.trans_derives ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head hp _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, .head hp hk⟩

theorem DerivesIn.append_left {k : ℕ} {u v : WKWord T G.NT} (h : G.DerivesIn k u v)
    (p : WKWord T G.NT) : G.DerivesIn k (p ++ u) (p ++ v) := by
  induction h with
  | refl _ => exact .refl _
  | head hp _ ih => exact .head (hp.append_left p) ih

theorem DerivesIn.append_right {k : ℕ} {u v : WKWord T G.NT} (h : G.DerivesIn k u v)
    (p : WKWord T G.NT) : G.DerivesIn k (u ++ p) (v ++ p) := by
  induction h with
  | refl _ => exact .refl _
  | head hp _ ih => exact .head (hp.append_right p) ih

theorem DerivesIn.trans {k₁ k₂ : ℕ} {u v w : WKWord T G.NT}
    (h₁ : G.DerivesIn k₁ u v) (h₂ : G.DerivesIn k₂ v w) :
    G.DerivesIn (k₁ + k₂) u w := by
  induction h₁ with
  | refl _ => simpa using h₂
  | head hp _ ih =>
    rw [Nat.add_right_comm]
    exact .head hp (ih h₂)

theorem DerivesIn.append_split {k : ℕ} {u v w : WKWord T G.NT}
    (h : G.DerivesIn k (u ++ v) w) :
    ∃ k₁ k₂ x y, k₁ + k₂ = k ∧ G.DerivesIn k₁ u x ∧ G.DerivesIn k₂ v y ∧ w = x ++ y := by
  induction k generalizing u v w with
  | zero =>
    cases h
    exact ⟨0, 0, u, v, rfl, .refl _, .refl _, rfl⟩
  | succ k ih =>
    cases h with
    | head hp hrest =>
      obtain ⟨r, hr, hrw⟩ := hp
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      rw [List.append_assoc, List.singleton_append, List.append_eq_append_iff] at hpq
      rcases hpq with ⟨c, rfl, rfl⟩ | ⟨_ | ⟨d, c⟩, rfl, hc⟩
      · have hrest' : G.DerivesIn k (u ++ (c ++ r.output ++ q)) w := by
          simpa [List.append_assoc] using hrest
        obtain ⟨k₁, k₂, x, y, hsum, hx, hy, rfl⟩ := ih hrest'
        refine ⟨k₁, k₂ + 1, x, y, by omega, hx, .head ⟨r, hr, ?_⟩ hy, rfl⟩
        simpa using ContextFreeRule.rewrites_of_exists_parts r c q
      · rw [List.nil_append] at hc
        subst hc
        have hrest' : G.DerivesIn k (p ++ (r.output ++ q)) w := by
          simpa [List.append_assoc] using hrest
        obtain ⟨k₁, k₂, x, y, hsum, hx, hy, rfl⟩ := ih hrest'
        refine ⟨k₁, k₂ + 1, x, y, by omega, by simpa using hx, .head ⟨r, hr, ?_⟩ hy, rfl⟩
        simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
      · rw [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hrest' : G.DerivesIn k ((p ++ r.output ++ c) ++ v) w := by
          simpa [List.append_assoc] using hrest
        obtain ⟨k₁, k₂, x, y, hsum, hx, hy, rfl⟩ := ih hrest'
        refine ⟨k₁ + 1, k₂, x, y, by omega, .head ⟨r, hr, ?_⟩ hx, hy, rfl⟩
        simpa using ContextFreeRule.rewrites_of_exists_parts r p c

private theorem derivesLeftmost_of_derivesIn_terminal :
    ∀ k (u : WKWord T G.NT) (ds : List (DSString T)),
      G.DerivesIn k u (ds.map .terminal) → G.DerivesLeftmost u (ds.map .terminal) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro u
    induction u with
    | nil =>
      intro ds h
      have hder := derivesIn_iff_derives.mp ⟨k, h⟩
      have hmap := (ContextFreeGrammar.derives_map_terminal_iff (g := G.cfg) (w := [])).mp hder
      rw [hmap]
      exact .refl
    | cons x rest ihu =>
      intro ds h
      cases x with
      | terminal p =>
        have hsplit := h.append_split (u := [.terminal p]) (v := rest)
        obtain ⟨k₁, k₂, x', y', hsum, hx', hy', hxy⟩ := hsplit
        have hxder := derivesIn_iff_derives.mp ⟨k₁, hx'⟩
        have hx_eq : x' = [.terminal p] :=
          (ContextFreeGrammar.derives_map_terminal_iff (g := G.cfg) (w := [p])).mp hxder
        subst hx_eq
        cases ds with
        | nil => simp at hxy
        | cons p' ds' =>
          simp only [List.map_cons, List.singleton_append, List.cons.injEq,
            Symbol.terminal.injEq] at hxy
          obtain ⟨rfl, rfl⟩ := hxy
          have hrest : G.DerivesLeftmost rest (ds'.map .terminal) := by
            by_cases hk₂ : k₂ < k
            · exact ihk k₂ hk₂ rest ds' hy'
            · have hk₂eq : k₂ = k := by omega
              exact ihu ds' (hk₂eq ▸ hy')
          simpa using hrest.append_left_terminal [p']
      | nonterminal A =>
        have hsplit := h.append_split (u := [.nonterminal A]) (v := rest)
        obtain ⟨k₁, k₂, x', y', hsum, hx', hy', hxy⟩ := hsplit
        obtain ⟨ds₁, ds₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
        generalize ht : ds₁.map Symbol.terminal = t at hx'
        cases hx' with
        | refl =>
          obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp ht
          cases ha
        | @head k₁' _ v' _ hp hrest₁ =>
          subst ht
          obtain ⟨r, hr, hA, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
          have h1 : G.DerivesLeftmost r.output (ds₁.map .terminal) :=
            ihk k₁' (by omega) r.output ds₁ hrest₁
          have hstep : G.ProducesLeftmost ([.nonterminal A] ++ rest) (r.output ++ rest) :=
            ⟨[], r, rest, hr, by simp [hA], by simp⟩
          have hleft : G.DerivesLeftmost (.nonterminal A :: rest) (ds₁.map .terminal ++ rest) :=
            Relation.ReflTransGen.head hstep (h1.append_right rest)
          have h2 : G.DerivesLeftmost rest (ds₂.map .terminal) :=
            ihk k₂ (by omega) rest ds₂ hy'
          rw [List.map_append]
          exact hleft.trans (h2.append_left_terminal ds₁)

/-- **Leftmost derivation equivalence (`main.tex:126`)**: restricting derivations to rewrite only
the leftmost non-terminal generates the exact same set of terminal WK-words as unrestricted
derivations. -/
theorem derivesLeftmost_iff_derives_of_terminal {u : WKWord T G.NT} {ds : List (DSString T)} :
    G.DerivesLeftmost u (ds.map .terminal) ↔ G.Derives u (ds.map .terminal) :=
  ⟨DerivesLeftmost.derives, fun h => by
    obtain ⟨k, hk⟩ := derivesIn_iff_derives.mpr h
    exact derivesLeftmost_of_derivesIn_terminal k u ds hk⟩

theorem producesLeftmostMerged_normalizeWK {u v : WKWord T G.NT} (h : G.ProducesLeftmost u v) :
    G.ProducesLeftmostMerged (normalizeWK u) (normalizeWK v) := by
  obtain ⟨ts, r, q, hr, rfl, rfl⟩ := h
  have hnorm_u :
      normalizeWK (ts.map .terminal ++ [.nonterminal r.input] ++ q) =
        consDS (flattenDS ts) [] ++ [.nonterminal r.input] ++ normalizeWK q := by
    rw [List.append_assoc, ← normalizeWK_append, normalizeWK_map_terminal]
    simp only [List.singleton_append, normalizeWK]
    unfold consDS
    split_ifs <;> simp [normalizeWK, consDS, *]
  have hts_form : ∃ ts' : List (DSString T),
      consDS (flattenDS ts) [] = (ts'.map .terminal : WKWord T G.NT) := by
    unfold consDS
    split_ifs
    · exact ⟨[], rfl⟩
    · exact ⟨[flattenDS ts], rfl⟩
  obtain ⟨ts', hts'⟩ := hts_form
  refine ⟨ts'.map .terminal ++ r.output ++ normalizeWK q, ?_, ?_⟩
  · refine ⟨ts', r, normalizeWK q, hr, ?_, rfl⟩
    rw [hnorm_u, hts']
  · rw [← hts', ← normalizeWK_map_terminal]
    calc
      normalizeWK (ts.map .terminal ++ r.output ++ q)
          = normalizeWK (ts.map .terminal ++ (r.output ++ q)) := by rw [List.append_assoc]
      _ = normalizeWK (normalizeWK (ts.map .terminal) ++ (r.output ++ q)) :=
            (normalizeWK_append_left _ _).symm
      _ = normalizeWK (normalizeWK (ts.map .terminal) ++ r.output ++ q) := by
            rw [List.append_assoc]
      _ = normalizeWK (normalizeWK (ts.map .terminal) ++ r.output ++ normalizeWK q) :=
            (normalizeWK_append_right _ _).symm

theorem derivesLeftmostMerged_of_derivesLeftmost {u v : WKWord T G.NT}
    (h : G.DerivesLeftmost u v) :
    G.DerivesLeftmostMerged (normalizeWK u) (normalizeWK v) := by
  induction h with
  | refl => exact .refl
  | tail _ hp ih => exact ih.tail (producesLeftmostMerged_normalizeWK hp)

theorem derivesDS_of_derivesLeftmostMerged {u v : WKWord T G.NT} {p : DSString T}
    (h : G.DerivesLeftmostMerged u v) (hv : G.DerivesDS v p) : G.DerivesDS u p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hp _ ih =>
    obtain ⟨v', hp', rfl⟩ := hp
    exact derivesDS_of_derives hp'.produces.single (derivesDS_normalizeWK_iff.mp ih)

theorem isNormalized_of_derivesLeftmostMerged {u v : WKWord T G.NT}
    (hu : IsNormalized u) (h : G.DerivesLeftmostMerged u v) : IsNormalized v := by
  cases h with
  | refl => exact hu
  | tail _ hp =>
    obtain ⟨v', -, rfl⟩ := hp
    exact normalizeWK_isNormalized v'

/-- The four acceptance criteria for a state-space search node (`main.tex:147-156`):
1. no non-terminals (`isTerminalWord ω`),
2. equal strand lengths (implied by `inWKDomain`),
3. pairwise complementarity `ρ` at every index (`inWKDomain G.rho (evalTerminal ω)`),
4. upper strand equals the input string `w`. -/
def IsAccepting (G : WKCFG T) (w : List T) (ω : WKWord T G.NT) : Prop :=
  isTerminalWord ω ∧ inWKDomain G.rho (evalTerminal ω) ∧ (evalTerminal ω).1 = w

/-- Characterization of `IsAccepting`. -/
theorem isAccepting_iff {w : List T} {ω : WKWord T G.NT} :
    G.IsAccepting w ω ↔
      isTerminalWord ω ∧ inWKDomain G.rho (evalTerminal ω) ∧ (evalTerminal ω).1 = w := Iff.rfl

/-- Computable Boolean acceptance check corresponding to `IsAccepting` (`main.tex:147-156`). -/
@[expose] def isAcceptingBool (G : WKCFG T) [DecidableEq T] [DecidableRel G.rho]
    (w : List T) (ω : WKWord T G.NT) : Bool :=
  isTerminalWordBool ω && inWKDomainBool G.rho (evalTerminal ω) &&
    decide ((evalTerminal ω).1 = w)

theorem isAcceptingBool_eq_true_iff (G : WKCFG T) [DecidableEq T] [DecidableRel G.rho]
    {w : List T} {ω : WKWord T G.NT} :
    G.isAcceptingBool w ω = true ↔ G.IsAccepting w ω := by
  simp only [isAcceptingBool, Bool.and_eq_true, isTerminalWordBool_eq_true_iff,
    inWKDomainBool_eq_true_iff, decide_eq_true_eq, IsAccepting, and_assoc]

/-- **Soundness and completeness of leftmost merged state-space reachability (`main.tex:126,
145-158`)**: `w ∈ L(G)` iff starting from `[S]`, some accepting normalized WK-word is reachable
by leftmost merged derivations. -/
theorem mem_language_iff_exists_leftmostMerged_accepting {w : List T} :
    w ∈ G.language ↔
      ∃ ω, G.DerivesLeftmostMerged [.nonterminal G.initial] ω ∧ G.IsAccepting w ω := by
  constructor
  · rintro ⟨w₂, ⟨ds, hder, hflat⟩, hdom⟩
    have hleft := derivesLeftmost_iff_derives_of_terminal.mpr hder
    have hmerged := derivesLeftmostMerged_of_derivesLeftmost hleft
    have hstart :
        normalizeWK ([.nonterminal G.initial] : WKWord T G.NT) = [.nonterminal G.initial] := rfl
    rw [hstart] at hmerged
    refine ⟨normalizeWK (ds.map .terminal), hmerged, ?_, ?_, ?_⟩
    · simp [isTerminalWord]
    · simp [hflat, hdom]
    · simp [hflat]
  · rintro ⟨ω, hreach, hterm, hdom, hw⟩
    obtain ⟨ds, rfl⟩ := (isTerminalWord_iff_exists_map ω).mp hterm
    have hderDS : G.DerivesDS [.nonterminal G.initial] (flattenDS ds) :=
      derivesDS_of_derivesLeftmostMerged hreach ⟨ds, .refl _, rfl⟩
    have hev : evalTerminal (ds.map (Symbol.terminal (N := G.NT))) = flattenDS ds :=
      evalTerminal_map_terminal ds
    rw [hev] at hdom hw
    refine ⟨(flattenDS ds).2, ?_, ?_⟩
    · rw [← hw]
      exact hderDS
    · rw [← hw]
      exact hdom

end WKCFG

end Papers.arxiv_2209_03655

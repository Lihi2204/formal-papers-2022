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

public import Papers.arxiv_2209_03655.Defs
import Mathlib.Tactic.Linarith

/-!
# Watson-Crick Chomsky Normal Form and the WK-CYK Algorithm

Formalization of Watson-Crick Chomsky normal form (WK-CNF), the WK-CYK dynamic programming
algorithm (`SetsConstruction` and `ComputeSet`), and Section 3 Remark 1 from Section 3
(`main.tex:93-111`) and Appendix A (`main.tex:427-489`) of Hammer and Křivka (`arXiv:2209.03655`).
Operation-count complexity bounds (Section 3 Remark 2) and non-vacuity witnesses live in
`Papers.arxiv_2209_03655.WKCYKBounds`.

## Main definitions

* `WKCNFRule`, `WKCNFGrammar`: grammars in Watson-Crick Chomsky normal form (`main.tex:96-105`),
  following the design of `Cslib.ChomskyNormalFormGrammar`.
* `WKCYKTable`, `computeSet`, `wkCYKTable`, `wkCYKTableOriginal`, `wkCYK`, `wkCYKOriginal`:
  computable WK-CYK algorithm with both the original `β ∈ [0, n]` loop (`main.tex:438`) and the
  tightened `β ∈ [max(y - n, 0), min(n, y)]` loop (`main.tex:111`).

## Main results

* `WKCNFGrammar.derivesDS_iff_of_ne_nil`: exact structural decomposition of non-empty derivations
  in WK-CNF.
* `beta_valid_range_iff` (Section 3 Remark 1, `main.tex:107-111`): exact integer equivalence
  `(0 ≤ β ≤ n ∧ 0 ≤ y - β ≤ n) ↔ max (y - n) 0 ≤ β ∧ β ≤ min n y`.
* `setsConstructionOriginal_eq_tight` (Section 3 Remark 1, `main.tex:111`): the original and
  tightened `β` loops produce identical WK-CYK tables.
* `mem_wkCYKTable_iff`, `wkCYK_eq_true_iff` (Appendix A, `main.tex:457, 478-486`): soundness and
  completeness of WK-CYK (`w ∈ L(G) ↔ S ∈ X_{1:n,1:n}`), yielding computable decidability.
-/

public section

namespace Papers.arxiv_2209_03655

/-! ### Watson-Crick Chomsky normal form (`main.tex:96-105`) -/

/-- A non-empty rule of a grammar in Watson-Crick Chomsky normal form (`main.tex:98-101`):
* `upper A a` represents `A → (a, λ)`,
* `lower A a` represents `A → (λ, a)`,
* `node A B C` represents `A → B C`. -/
inductive WKCNFRule (T N : Type*)
  /-- The rule `A → (a, λ)`. -/
  | upper (A : N) (a : T)
  /-- The rule `A → (λ, a)`. -/
  | lower (A : N) (a : T)
  /-- The rule `A → B C`. -/
  | node (A B C : N)
deriving DecidableEq, Repr

namespace WKCNFRule

variable {T N : Type*}

/-- Left-hand side non-terminal of a WK-CNF rule. -/
@[expose] def input : WKCNFRule T N → N
  | upper A _ => A
  | lower A _ => A
  | node A _ _ => A

/-- Right-hand side WK-word of a WK-CNF rule. -/
@[expose] def output : WKCNFRule T N → WKWord T N
  | upper _ a => [.terminal ([a], [])]
  | lower _ a => [.terminal ([], [a])]
  | node _ B C => [.nonterminal B, .nonterminal C]

/-- Convert a WK-CNF rule to a Mathlib `ContextFreeRule (DSString T) N`. -/
@[expose] def toContextFreeRule (r : WKCNFRule T N) : ContextFreeRule (DSString T) N :=
  ⟨r.input, r.output⟩

@[simp] theorem input_toContextFreeRule (r : WKCNFRule T N) :
    r.toContextFreeRule.input = r.input := rfl

@[simp] theorem output_toContextFreeRule (r : WKCNFRule T N) :
    r.toContextFreeRule.output = r.output := rfl

end WKCNFRule

/-- A Watson-Crick context-free grammar in Watson-Crick Chomsky normal form (WK-CNF) with identity
complementarity relation (`main.tex:96-105, 476`). When `nilRule = true`, the start symbol `S` has
the rule `S → (λ, λ)` and occurs on no right-hand side of `rules`. -/
structure WKCNFGrammar (T : Type*) where
  /-- Type of non-terminals `N`. -/
  NT : Type
  /-- Starting non-terminal `S`. -/
  initial : NT
  /-- List of WK-CNF rules `A → (a, λ)`, `A → (λ, a)`, and `A → B C`. -/
  rules : List (WKCNFRule T NT)
  /-- Whether the grammar includes `S → (λ, λ)` to accept the empty string (`main.tex:102`). -/
  nilRule : Bool
  /-- When `nilRule` is set, `initial` occurs on no right-hand side of `rules`. -/
  initial_notMem_output :
    nilRule = true → ∀ r ∈ rules, Symbol.nonterminal initial ∉ r.output

namespace WKCNFGrammar

variable {T : Type*} (G : WKCNFGrammar T)

/-- View a WK-CNF grammar as a `WKCFG T` with identity complementarity (`main.tex:476`). -/
noncomputable abbrev toWKCFG : WKCFG T where
  cfg :=
    { NT := G.NT
      initial := G.initial
      rules := by
        classical
        exact (G.rules.map WKCNFRule.toContextFreeRule).toFinset ∪
          if G.nilRule then {⟨G.initial, [.terminal ([], [])]⟩} else ∅ }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Characterization of the rule set of `G.toWKCFG`. -/
theorem mem_toWKCFG_rules {r : ContextFreeRule (DSString T) G.NT} :
    r ∈ G.toWKCFG.rules ↔
      (∃ r' ∈ G.rules, r'.toContextFreeRule = r) ∨
        (G.nilRule = true ∧ r = ⟨G.initial, [.terminal ([], [])]⟩) := by
  classical
  simp only [toWKCFG, WKCFG.rules_mk]
  split_ifs with h <;> simp [h, or_comm]

variable {G}

private theorem eq_empty_or_initial_of_derivesDS_nil {u : WKWord T G.NT}
    (h : G.toWKCFG.DerivesDS u ([], [])) :
    ∀ s ∈ u, s = .terminal ([], []) ∨ (s = .nonterminal G.initial ∧ G.nilRule = true) := by
  obtain ⟨ds, hder, hflat⟩ := WKCFG.derivesDS_iff.mp h
  clear h
  induction hder using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro s hs
    simp only [List.mem_map] at hs
    obtain ⟨⟨u₁, v₁⟩, hp, rfl⟩ := hs
    left
    have h1 : u₁ = [] := List.flatMap_eq_nil_iff.mp (congrArg Prod.fst hflat) (u₁, v₁) hp
    have h2 : v₁ = [] := List.flatMap_eq_nil_iff.mp (congrArg Prod.snd hflat) (u₁, v₁) hp
    simp [h1, h2]
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    intro s hs
    simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | rfl) | hs
    · exact ih s (by simp [hs])
    · rcases G.mem_toWKCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨hn, rfl⟩
      · cases r' with
        | upper A a =>
          have hmem := ih (.terminal ([a], [])) (by simp [WKCNFRule.output])
          simp at hmem
        | lower A a =>
          have hmem := ih (.terminal ([], [a])) (by simp [WKCNFRule.output])
          simp at hmem
        | node A B C =>
          have hB := ih (.nonterminal B) (by simp [WKCNFRule.output])
          simp only [reduceCtorEq, false_or, Symbol.nonterminal.injEq] at hB
          obtain ⟨rfl, hn⟩ := hB
          exact absurd (by simp [WKCNFRule.output]) (G.initial_notMem_output hn _ hr')
      · exact Or.inr ⟨rfl, hn⟩
    · exact ih s (by simp [hs])

/-- A non-terminal in a WK-CNF grammar derives `(λ, λ)` iff `nilRule = true` and it is `initial`. -/
theorem derivesDS_nil_iff {A : G.NT} :
    G.toWKCFG.DerivesDS [.nonterminal A] ([], []) ↔ G.nilRule = true ∧ A = G.initial := by
  constructor
  · intro h
    have hA := eq_empty_or_initial_of_derivesDS_nil h (.nonterminal A) List.mem_cons_self
    simp only [reduceCtorEq, false_or, Symbol.nonterminal.injEq] at hA
    exact ⟨hA.2, hA.1⟩
  · rintro ⟨hn, rfl⟩
    refine WKCFG.derivesDS_of_rule (G := G.toWKCFG)
      (r := ⟨G.initial, [.terminal ([], [])]⟩) (G.mem_toWKCFG_rules.mpr (Or.inr ⟨hn, rfl⟩)) ?_
    exact WKCFG.derivesDS_terminal_iff.mpr rfl

/-- The empty string belongs to `L(G)` iff `G.nilRule = true` (`main.tex:102`). -/
theorem mem_language_nil_iff : [] ∈ G.toWKCFG.language ↔ G.nilRule = true := by
  rw [WKCFG.mem_language_of_rho_eq (G := G.toWKCFG) rfl]
  exact derivesDS_nil_iff.trans (and_iff_left rfl)

/-- **Structural decomposition of non-empty WK-CNF derivations**: a non-terminal `A` derives a
non-empty DS-string `(u, v) ≠ ([], [])` iff either `(u, v) = ([a], [])` with `A → (a, λ)`, or
`(u, v) = ([], [a])` with `A → (λ, a)`, or there is a binary rule `A → B C` splitting `(u, v)` into
two non-empty DS-strings derived from `B` and `C`. -/
theorem derivesDS_iff_of_ne_nil {A : G.NT} {u v : List T} (huv : u ≠ [] ∨ v ≠ []) :
    G.toWKCFG.DerivesDS [.nonterminal A] (u, v) ↔
      (∃ a, u = [a] ∧ v = [] ∧ .upper A a ∈ G.rules) ∨
      (∃ a, u = [] ∧ v = [a] ∧ .lower A a ∈ G.rules) ∨
      ∃ B C u₁ u₂ v₁ v₂,
        .node A B C ∈ G.rules ∧
        (u₁ ≠ [] ∨ v₁ ≠ []) ∧ (u₂ ≠ [] ∨ v₂ ≠ []) ∧
        u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧
        G.toWKCFG.DerivesDS [.nonterminal B] (u₁, v₁) ∧
        G.toWKCFG.DerivesDS [.nonterminal C] (u₂, v₂) := by
  rw [WKCFG.derivesDS_nonterminal_iff]
  constructor
  · rintro ⟨r, hr, hA, hro⟩
    rcases G.mem_toWKCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨hn, rfl⟩
    · cases r' with
      | upper A' a =>
        simp only [WKCNFRule.input_toContextFreeRule, WKCNFRule.input] at hA
        subst hA
        simp only [WKCNFRule.output_toContextFreeRule, WKCNFRule.output,
          WKCFG.derivesDS_terminal_iff, Prod.mk.injEq] at hro
        exact Or.inl ⟨a, hro.1, hro.2, hr'⟩
      | lower A' a =>
        simp only [WKCNFRule.input_toContextFreeRule, WKCNFRule.input] at hA
        subst hA
        simp only [WKCNFRule.output_toContextFreeRule, WKCNFRule.output,
          WKCFG.derivesDS_terminal_iff, Prod.mk.injEq] at hro
        exact Or.inr (Or.inl ⟨a, hro.1, hro.2, hr'⟩)
      | node A' B C =>
        simp only [WKCNFRule.input_toContextFreeRule, WKCNFRule.input] at hA
        subst hA
        simp only [WKCNFRule.output_toContextFreeRule, WKCNFRule.output] at hro
        have hsplit := (WKCFG.derivesDS_append_iff (G := G.toWKCFG)
          (u := [.nonterminal B]) (v := [.nonterminal C]) (p := (u, v))).mp hro
        obtain ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, hB, hC, hcat⟩ := hsplit
        simp only [concatDS_mk, Prod.mk.injEq] at hcat
        have hneB : u₁ ≠ [] ∨ v₁ ≠ [] := by
          by_contra h; push Not at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hn, rfl⟩ := derivesDS_nil_iff.mp hB
          exact G.initial_notMem_output hn _ hr' (by simp [WKCNFRule.output])
        have hneC : u₂ ≠ [] ∨ v₂ ≠ [] := by
          by_contra h; push Not at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hn, rfl⟩ := derivesDS_nil_iff.mp hC
          exact G.initial_notMem_output hn _ hr' (by simp [WKCNFRule.output])
        exact Or.inr (Or.inr ⟨B, C, u₁, u₂, v₁, v₂, hr', hneB, hneC, hcat.1, hcat.2, hB, hC⟩)
    · dsimp only at hro
      have hro' := WKCFG.derivesDS_terminal_iff.mp hro
      simp only [Prod.mk.injEq] at hro'
      rcases huv with hu | hv
      · exact absurd hro'.1 hu
      · exact absurd hro'.2 hv
  · rintro (⟨a, rfl, rfl, hr⟩ | ⟨a, rfl, rfl, hr⟩ |
      ⟨B, C, u₁, u₂, v₁, v₂, hr, -, -, rfl, rfl, hB, hC⟩)
    · exact ⟨(WKCNFRule.upper A a).toContextFreeRule,
        G.mem_toWKCFG_rules.mpr (Or.inl ⟨_, hr, rfl⟩), rfl, WKCFG.derivesDS_terminal_iff.mpr rfl⟩
    · exact ⟨(WKCNFRule.lower A a).toContextFreeRule,
        G.mem_toWKCFG_rules.mpr (Or.inl ⟨_, hr, rfl⟩), rfl, WKCFG.derivesDS_terminal_iff.mpr rfl⟩
    · refine ⟨(WKCNFRule.node A B C).toContextFreeRule,
        G.mem_toWKCFG_rules.mpr (Or.inl ⟨_, hr, rfl⟩), rfl, ?_⟩
      exact (WKCFG.derivesDS_append_iff (G := G.toWKCFG)
        (u := [.nonterminal B]) (v := [.nonterminal C])).mpr
        ⟨(u₁, v₁), (u₂, v₂), hB, hC, rfl⟩

end WKCNFGrammar

/-! ### The WK-CYK Algorithm (`main.tex:93-116, 427-489`) -/

section WKCYKDefs

variable {T : Type*} (G : WKCNFGrammar T)

/-- A WK-CYK dynamic-programming table indexed by `(i, α, k, β)`, representing the paper's
`X_{i+1 : i+α, k+1 : k+β}` (`α = 0` represents `0:0` on upper strand; `β = 0` on lower strand,
`main.tex:478`). -/
abbrev WKCYKTable (G : WKCNFGrammar T) := ℕ → ℕ → ℕ → ℕ → List G.NT

/-- Overwrite a single cell `(i, α, k, β)` of a WK-CYK table. -/
@[expose] def setWKCell (tbl : WKCYKTable G) (i α k β : ℕ) (c : List G.NT) : WKCYKTable G :=
  fun i' α' k' β' => if i' = i ∧ α' = α ∧ k' = k ∧ β' = β then c else tbl i' α' k' β'

/-- Match an upper-strand terminal rule `A → (a, λ)` against `x = some a`. -/
@[expose] def wkUpperMatch [DecidableEq T] (x : Option T) : WKCNFRule T G.NT → Option G.NT
  | .upper A a => if x = some a then some A else none
  | _ => none

/-- Match a lower-strand terminal rule `A → (λ, a)` against `x = some a`. -/
@[expose] def wkLowerMatch [DecidableEq T] (x : Option T) : WKCNFRule T G.NT → Option G.NT
  | .lower A a => if x = some a then some A else none
  | _ => none

/-- Match a binary rule `A → B C` against two candidate non-terminal lists `L` and `R`. -/
@[expose] def wkNodeMatch [DecidableEq G.NT] (L R : List G.NT) : WKCNFRule T G.NT → Option G.NT
  | .node A B C => if B ∈ L ∧ C ∈ R then some A else none
  | _ => none

/-- Scan all rules of `G`, inserting every matched left-hand side into `acc` without duplicates. -/
@[expose] def wkScan [DecidableEq G.NT] (f : WKCNFRule T G.NT → Option G.NT) (acc : List G.NT) :
    List G.NT :=
  G.rules.foldl (fun acc r => (f r).elim acc (acc.insert ·)) acc

/-- Procedure `ComputeSet` of WK-CYK (Appendix A, Listing 2, `main.tex:460-473`). -/
@[expose] def computeSet [DecidableEq G.NT] (tbl : WKCYKTable G) (i α k β : ℕ) : List G.NT :=
  if α = 0 then
    (List.range (β - 1)).foldl (fun acc t =>
      wkScan G (wkNodeMatch G (tbl 0 0 k (t + 1)) (tbl 0 0 (k + t + 1) (β - t - 1))) acc) []
  else if β = 0 then
    (List.range (α - 1)).foldl (fun acc s =>
      wkScan G (wkNodeMatch G (tbl i (s + 1) 0 0) (tbl (i + s + 1) (α - s - 1) 0 0)) acc) []
  else
    let acc₀ :=
      wkScan G (wkNodeMatch G (tbl 0 0 k β) (tbl i α 0 0))
        (wkScan G (wkNodeMatch G (tbl i α 0 0) (tbl 0 0 k β)) [])
    let acc₁ :=
      (List.range (α - 1)).foldl (fun acc s =>
        (List.range (β - 1)).foldl (fun acc' t =>
          wkScan G (wkNodeMatch G (tbl i (s + 1) k (t + 1))
            (tbl (i + s + 1) (α - s - 1) (k + t + 1) (β - t - 1))) acc') acc) acc₀
    let acc₂ :=
      (List.range (α - 1)).foldl (fun acc s =>
        let acc' := wkScan G (wkNodeMatch G (tbl i (s + 1) k β)
          (tbl (i + s + 1) (α - s - 1) 0 0)) acc
        wkScan G (wkNodeMatch G (tbl i (s + 1) 0 0)
          (tbl (i + s + 1) (α - s - 1) k β)) acc') acc₁
    (List.range (β - 1)).foldl (fun acc t =>
      let acc' := wkScan G (wkNodeMatch G (tbl i α k (t + 1))
        (tbl 0 0 (k + t + 1) (β - t - 1))) acc
      wkScan G (wkNodeMatch G (tbl 0 0 k (t + 1))
        (tbl i α (k + t + 1) (β - t - 1))) acc') acc₂

/-- Initialization step of `SetsConstruction` (lines 4–6 of Listing 1, `main.tex:433-435`). -/
@[expose] def initWKTable [DecidableEq T] [DecidableEq G.NT] (w : List T) : WKCYKTable G :=
  (List.range w.length).foldl (fun tbl i =>
    let tbl₁ := setWKCell G tbl i 1 0 0 (wkScan G (wkUpperMatch G w[i]?) [])
    setWKCell G tbl₁ 0 0 i 1 (wkScan G (wkLowerMatch G w[i]?) [])) (fun _ _ _ _ => [])

/-- Execute the inner body of `SetsConstruction` for total length `y` and lower-strand length `β`
(`main.tex:439-455`). Out-of-range `β > y` or `y - β > n` leave all cells unchanged
(`main.tex:107-111`). -/
@[expose] def fillAlphaBeta [DecidableEq G.NT] (w : List T) (tbl : WKCYKTable G) (y β : ℕ) :
    WKCYKTable G :=
  let n := w.length
  if y < β then
    tbl
  else
    let α := y - β
    if α > n then
      tbl
    else if α = 0 then
      (List.range (n + 1 - β)).foldl
        (fun t k => setWKCell G t 0 0 k β (computeSet G tbl 0 0 k β)) tbl
    else if β = 0 then
      (List.range (n + 1 - α)).foldl
        (fun t i => setWKCell G t i α 0 0 (computeSet G tbl i α 0 0)) tbl
    else
      (List.range (n + 1 - α)).foldl (fun t₁ i =>
        (List.range (n + 1 - β)).foldl (fun t₂ k =>
          setWKCell G t₂ i α k β (computeSet G tbl i α k β)) t₁) tbl

/-- Fill level `y` using the original `β ∈ [0, n]` loop (Listing 1 line 9, `main.tex:438`). -/
@[expose] def fillLevelOriginal [DecidableEq G.NT] (w : List T) (tbl : WKCYKTable G) (y : ℕ) :
    WKCYKTable G :=
  (List.range (w.length + 1)).foldl (fun t β => fillAlphaBeta G w t y β) tbl

/-- Fill level `y` using the tightened `β ∈ [max(y - n, 0), min(n, y)]` loop (`main.tex:111`). -/
@[expose] def fillLevelTight [DecidableEq G.NT] (w : List T) (tbl : WKCYKTable G) (y : ℕ) :
    WKCYKTable G :=
  let n := w.length
  let lo := y - n
  let hi := min n y
  (List.range (hi + 1 - lo)).foldl (fun t d => fillAlphaBeta G w t y (lo + d)) tbl

/-- Build the WK-CYK table up to total substring length `Y` with the tightened loop
(`main.tex:111`). -/
@[expose] def wkCYKTable [DecidableEq T] [DecidableEq G.NT] (w : List T) : ℕ → WKCYKTable G
  | 0 => fun _ _ _ _ => []
  | 1 => initWKTable G w
  | Y + 2 => fillLevelTight G w (wkCYKTable w (Y + 1)) (Y + 2)

/-- Build the WK-CYK table up to total substring length `Y` with the original `β ∈ [0, n]` loop
(`main.tex:438`). -/
@[expose] def wkCYKTableOriginal [DecidableEq T] [DecidableEq G.NT] (w : List T) :
    ℕ → WKCYKTable G
  | 0 => fun _ _ _ _ => []
  | 1 => initWKTable G w
  | Y + 2 => fillLevelOriginal G w (wkCYKTableOriginal w (Y + 1)) (Y + 2)

/-- The computable WK-CYK membership decision procedure (`main.tex:457, 111`). -/
@[expose] def wkCYK [DecidableEq T] [DecidableEq G.NT] (w : List T) : Bool :=
  if w = [] then G.nilRule else G.initial ∈ wkCYKTable G w (2 * w.length) 0 w.length 0 w.length

/-- The computable WK-CYK membership procedure using the original `β ∈ [0, n]` loop
(`main.tex:438, 457`). -/
@[expose] def wkCYKOriginal [DecidableEq T] [DecidableEq G.NT] (w : List T) : Bool :=
  if w = [] then G.nilRule
  else G.initial ∈ wkCYKTableOriginal G w (2 * w.length) 0 w.length 0 w.length

end WKCYKDefs

/-! ### Section 3 Remark 1: Exact `β` range equivalence (`main.tex:107-111`) -/

/-- **Section 3 Remark 1 (`main.tex:107-111`)**: over integers, valid `(α, β)` with `α = y - β`,
`0 ≤ β ≤ n`, and `0 ≤ α ≤ n` are characterized exactly by `max (y - n) 0 ≤ β ≤ min n y`. -/
theorem beta_valid_range_iff (n y β : ℤ) :
    (0 ≤ β ∧ β ≤ n ∧ 0 ≤ y - β ∧ y - β ≤ n) ↔ max (y - n) 0 ≤ β ∧ β ≤ min n y := by
  omega

/-! ### Correctness proofs for WK-CYK -/

section WKCYKProofs

variable {T : Type*} {G : WKCNFGrammar T}

private theorem mem_foldl_insert {α β : Type*} [DecidableEq β] (f : α → Option β) (l : List α)
    (acc : List β) (b : β) :
    b ∈ l.foldl (fun acc r => (f r).elim acc (acc.insert ·)) acc ↔
      b ∈ acc ∨ ∃ r ∈ l, f r = some b := by
  induction l generalizing acc with
  | nil => simp
  | cons r l ih =>
    rw [List.foldl_cons, ih]
    cases h : f r with
    | none => simp [h]
    | some c =>
      simp only [Option.elim_some, List.mem_insert_iff, List.mem_cons, exists_eq_or_imp, h,
        Option.some.injEq, eq_comm (a := c)]
      tauto

private theorem mem_wkScan [DecidableEq G.NT] {f : WKCNFRule T G.NT → Option G.NT}
    {acc : List G.NT} {A : G.NT} :
    A ∈ wkScan G f acc ↔ A ∈ acc ∨ ∃ r ∈ G.rules, f r = some A :=
  mem_foldl_insert f G.rules acc A

private theorem exists_wkNodeMatch_iff [DecidableEq G.NT] {L R : List G.NT} {A : G.NT} :
    (∃ r ∈ G.rules, wkNodeMatch G L R r = some A) ↔
      ∃ B C, WKCNFRule.node A B C ∈ G.rules ∧ B ∈ L ∧ C ∈ R := by
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | upper _ _ => simp [wkNodeMatch] at h
    | lower _ _ => simp [wkNodeMatch] at h
    | node A' B C =>
      simp only [wkNodeMatch, Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact ⟨B, C, h.2 ▸ hr, h.1.1, h.1.2⟩
  · rintro ⟨B, C, hr, hB, hC⟩
    exact ⟨.node A B C, hr, by simp [wkNodeMatch, hB, hC]⟩

private theorem mem_foldl_wkScan [DecidableEq G.NT] {α : Type*} (l : List α)
    (L R : α → List G.NT) (acc : List G.NT) (A : G.NT) :
    A ∈ l.foldl (fun a x => wkScan G (wkNodeMatch G (L x) (R x)) a) acc ↔
      A ∈ acc ∨ ∃ x ∈ l, ∃ B C, WKCNFRule.node A B C ∈ G.rules ∧ B ∈ L x ∧ C ∈ R x := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, mem_wkScan, exists_wkNodeMatch_iff, List.mem_cons,
      exists_eq_or_imp, or_assoc]

private theorem mem_foldl_wkScan2 [DecidableEq G.NT] {α : Type*} (l : List α)
    (L₁ R₁ L₂ R₂ : α → List G.NT) (acc : List G.NT) (A : G.NT) :
    A ∈ l.foldl (fun a x =>
      let a' := wkScan G (wkNodeMatch G (L₁ x) (R₁ x)) a
      wkScan G (wkNodeMatch G (L₂ x) (R₂ x)) a') acc ↔
      A ∈ acc ∨ ∃ x ∈ l, ∃ B C, WKCNFRule.node A B C ∈ G.rules ∧
        ((B ∈ L₁ x ∧ C ∈ R₁ x) ∨ (B ∈ L₂ x ∧ C ∈ R₂ x)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, mem_wkScan, exists_wkNodeMatch_iff, List.mem_cons]
    constructor
    · rintro (((hA | ⟨B, C, hr, hB, hC⟩) | ⟨B, C, hr, hB, hC⟩) | ⟨y, hy, B, C, hr, hBC⟩)
      · exact Or.inl hA
      · exact Or.inr ⟨x, Or.inl rfl, B, C, hr, Or.inl ⟨hB, hC⟩⟩
      · exact Or.inr ⟨x, Or.inl rfl, B, C, hr, Or.inr ⟨hB, hC⟩⟩
      · exact Or.inr ⟨y, Or.inr hy, B, C, hr, hBC⟩
    · rintro (hA | ⟨y, rfl | hy, B, C, hr, ⟨hB, hC⟩ | ⟨hB, hC⟩⟩)
      · exact Or.inl (Or.inl (Or.inl hA))
      · exact Or.inl (Or.inl (Or.inr ⟨B, C, hr, hB, hC⟩))
      · exact Or.inl (Or.inr ⟨B, C, hr, hB, hC⟩)
      · exact Or.inr ⟨y, hy, B, C, hr, Or.inl ⟨hB, hC⟩⟩
      · exact Or.inr ⟨y, hy, B, C, hr, Or.inr ⟨hB, hC⟩⟩

private theorem mem_foldl_nested_wkScan [DecidableEq G.NT] {α β : Type*} (l₁ : List α)
    (l₂ : List β) (L R : α → β → List G.NT) (acc : List G.NT) (A : G.NT) :
    A ∈ l₁.foldl (fun a x =>
      l₂.foldl (fun a' y => wkScan G (wkNodeMatch G (L x y) (R x y)) a') a) acc ↔
      A ∈ acc ∨ ∃ x ∈ l₁, ∃ y ∈ l₂, ∃ B C, WKCNFRule.node A B C ∈ G.rules ∧
        B ∈ L x y ∧ C ∈ R x y := by
  induction l₁ generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, mem_foldl_wkScan, List.mem_cons, exists_eq_or_imp, or_assoc]

private theorem foldl_setWKCell_k (c : ℕ → List G.NT) (β : ℕ) (ks : List ℕ) (tbl : WKCYKTable G)
    (i' α' k' β' : ℕ) :
    ks.foldl (fun t k => setWKCell G t 0 0 k β (c k)) tbl i' α' k' β' =
      if i' = 0 ∧ α' = 0 ∧ k' ∈ ks ∧ β' = β then c k' else tbl i' α' k' β' := by
  induction ks generalizing tbl with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons, ih]
    by_cases h1 : i' = 0 ∧ α' = 0 ∧ β' = β
    · by_cases h2 : k' ∈ ks <;> by_cases h3 : k' = k <;> simp_all [setWKCell]
    · have ha : ¬ (i' = 0 ∧ α' = 0 ∧ k' ∈ k :: ks ∧ β' = β) := fun h => h1 ⟨h.1, h.2.1, h.2.2.2⟩
      have hb : ¬ (i' = 0 ∧ α' = 0 ∧ k' ∈ ks ∧ β' = β) := fun h => h1 ⟨h.1, h.2.1, h.2.2.2⟩
      have hc : ¬ (i' = 0 ∧ α' = 0 ∧ k' = k ∧ β' = β) := fun h => h1 ⟨h.1, h.2.1, h.2.2.2⟩
      simp only [ha, hb, setWKCell, hc, ↓reduceIte]

private theorem foldl_setWKCell_i (c : ℕ → List G.NT) (α : ℕ) (is : List ℕ) (tbl : WKCYKTable G)
    (i' α' k' β' : ℕ) :
    is.foldl (fun t i => setWKCell G t i α 0 0 (c i)) tbl i' α' k' β' =
      if i' ∈ is ∧ α' = α ∧ k' = 0 ∧ β' = 0 then c i' else tbl i' α' k' β' := by
  induction is generalizing tbl with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih]
    by_cases h1 : α' = α ∧ k' = 0 ∧ β' = 0
    · by_cases h2 : i' ∈ is <;> by_cases h3 : i' = i <;> simp_all [setWKCell]
    · have ha : ¬ (i' ∈ i :: is ∧ α' = α ∧ k' = 0 ∧ β' = 0) := fun h => h1 h.2
      have hb : ¬ (i' ∈ is ∧ α' = α ∧ k' = 0 ∧ β' = 0) := fun h => h1 h.2
      have hc : ¬ (i' = i ∧ α' = α ∧ k' = 0 ∧ β' = 0) := fun h => h1 h.2
      simp only [ha, hb, setWKCell, hc, ↓reduceIte]

private theorem foldl_setWKCell_ik (c : ℕ → ℕ → List G.NT) (α β : ℕ) (is ks : List ℕ)
    (tbl : WKCYKTable G) (i' α' k' β' : ℕ) :
    is.foldl (fun t₁ i => ks.foldl (fun t₂ k => setWKCell G t₂ i α k β (c i k)) t₁)
      tbl i' α' k' β' =
      if i' ∈ is ∧ α' = α ∧ k' ∈ ks ∧ β' = β then c i' k' else tbl i' α' k' β' := by
  have inner (i : ℕ) (t₁ : WKCYKTable G) :
      ks.foldl (fun t₂ k => setWKCell G t₂ i α k β (c i k)) t₁ i' α' k' β' =
        if i' = i ∧ α' = α ∧ k' ∈ ks ∧ β' = β then c i k' else t₁ i' α' k' β' := by
    induction ks generalizing t₁ with
    | nil => simp
    | cons k ks ihk =>
      rw [List.foldl_cons, ihk]
      by_cases h1 : i' = i ∧ α' = α ∧ β' = β
      · by_cases h2 : k' ∈ ks <;> by_cases h3 : k' = k <;> simp_all [setWKCell]
      · have ha : ¬ (i' = i ∧ α' = α ∧ k' ∈ k :: ks ∧ β' = β) := fun h => h1 ⟨h.1, h.2.1, h.2.2.2⟩
        have hb : ¬ (i' = i ∧ α' = α ∧ k' ∈ ks ∧ β' = β) := fun h => h1 ⟨h.1, h.2.1, h.2.2.2⟩
        have hc : ¬ (i' = i ∧ α' = α ∧ k' = k ∧ β' = β) := fun h => h1 ⟨h.1, h.2.1, h.2.2.2⟩
        simp only [ha, hb, setWKCell, hc, ↓reduceIte]
  induction is generalizing tbl with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, inner]
    by_cases h1 : α' = α ∧ k' ∈ ks ∧ β' = β
    · by_cases h2 : i' ∈ is <;> by_cases h3 : i' = i <;> simp_all
    · have ha : ¬ (i' ∈ i :: is ∧ α' = α ∧ k' ∈ ks ∧ β' = β) := fun h => h1 h.2
      have hb : ¬ (i' ∈ is ∧ α' = α ∧ k' ∈ ks ∧ β' = β) := fun h => h1 h.2
      have hc : ¬ (i' = i ∧ α' = α ∧ k' ∈ ks ∧ β' = β) := fun h => h1 h.2
      simp only [ha, hb, hc, ↓reduceIte]

private theorem fillAlphaBeta_apply [DecidableEq G.NT] (w : List T) (tbl : WKCYKTable G)
    (y β i' α' k' β' : ℕ) (hy : 1 ≤ y) :
    fillAlphaBeta G w tbl y β i' α' k' β' =
      if β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
          (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧
          i' + α' ≤ w.length ∧ k' + β' ≤ w.length then
        computeSet G tbl i' α' k' β'
      else tbl i' α' k' β' := by
  unfold fillAlphaBeta
  dsimp only
  by_cases hlt : y < β
  · rw [ite_eq_left hlt]
    have hc : ¬ (β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
        (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length) := by
      omega
    rw [ite_eq_right (fun h => absurd h hc)]
  · rw [ite_eq_right (fun h => absurd h hlt)]
    by_cases hgt : y - β > w.length
    · rw [ite_eq_left hgt]
      have hc : ¬ (β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
          (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length) := by
        omega
      rw [ite_eq_right (fun h => absurd h hc)]
    · rw [ite_eq_right (fun h => absurd h hgt)]
      by_cases hα0 : y - β = 0
      · rw [ite_eq_left hα0, foldl_setWKCell_k]
        by_cases hcond : i' = 0 ∧ α' = 0 ∧ k' ∈ List.range (w.length + 1 - β) ∧ β' = β
        · have hcond' : β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
              (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length := by
            simp only [List.mem_range] at hcond
            exact ⟨by omega, by omega, by omega, by omega, hcond.2.2.2, fun _ => hcond.1,
              fun h => by omega, by omega, by omega⟩
          rw [ite_eq_left hcond, ite_eq_left hcond', hcond.1, hcond.2.1, hcond.2.2.2]
        · have hcond' : ¬ (β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
              (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length) := by
            intro h; apply hcond
            exact ⟨h.2.2.2.2.2.1 (by omega), by omega, List.mem_range.mpr (by omega), h.2.2.2.2.1⟩
          rw [ite_eq_right (fun h => absurd h hcond), ite_eq_right (fun h => absurd h hcond')]
      · rw [ite_eq_right (fun h => absurd h hα0)]
        by_cases hβ0 : β = 0
        · rw [ite_eq_left hβ0, foldl_setWKCell_i]
          by_cases hcond :
              i' ∈ List.range (w.length + 1 - (y - β)) ∧ α' = y - β ∧ k' = 0 ∧ β' = 0
          · have hcond' : β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
                (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧
                i' + α' ≤ w.length ∧ k' + β' ≤ w.length := by
              simp only [List.mem_range] at hcond
              exact ⟨by omega, by omega, by omega, hcond.2.1, by omega, fun h => by omega,
                fun _ => hcond.2.2.1, by omega, by omega⟩
            rw [ite_eq_left hcond, ite_eq_left hcond', hcond.2.1, hcond.2.2.1, hcond.2.2.2]
          · have hcond' : ¬ (β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
                (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧
                i' + α' ≤ w.length ∧ k' + β' ≤ w.length) := by
              intro h; apply hcond
              exact ⟨List.mem_range.mpr (by omega), h.2.2.2.1,
                h.2.2.2.2.2.2.1 (by omega), by omega⟩
            rw [ite_eq_right (fun h => absurd h hcond), ite_eq_right (fun h => absurd h hcond')]
        · rw [ite_eq_right (fun h => absurd h hβ0), foldl_setWKCell_ik]
          by_cases hcond : i' ∈ List.range (w.length + 1 - (y - β)) ∧ α' = y - β ∧
              k' ∈ List.range (w.length + 1 - β) ∧ β' = β
          · have hcond' : β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
                (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧
                i' + α' ≤ w.length ∧ k' + β' ≤ w.length := by
              simp only [List.mem_range] at hcond
              exact ⟨by omega, by omega, by omega, hcond.2.1, hcond.2.2.2, fun h => by omega,
                fun h => by omega, by omega, by omega⟩
            rw [ite_eq_left hcond, ite_eq_left hcond', hcond.2.1, hcond.2.2.2]
          · have hcond' : ¬ (β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
                (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧
                i' + α' ≤ w.length ∧ k' + β' ≤ w.length) := by
              intro h; apply hcond
              exact ⟨List.mem_range.mpr (by omega), h.2.2.2.1, List.mem_range.mpr (by omega),
                h.2.2.2.2.1⟩
            rw [ite_eq_right (fun h => absurd h hcond), ite_eq_right (fun h => absurd h hcond')]

private theorem foldl_congr {α β : Type*} {f g : β → α → β} {l : List α} {init : β}
    (h : ∀ acc, ∀ x ∈ l, f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x List.mem_cons_self]
    exact ih (fun acc y hy => h acc y (List.mem_cons_of_mem x hy))

private theorem computeSet_congr_lt [DecidableEq G.NT] {tbl₁ tbl₂ : WKCYKTable G} {i α k β : ℕ}
    (h : ∀ i' α' k' β', α' + β' < α + β → tbl₁ i' α' k' β' = tbl₂ i' α' k' β') :
    computeSet G tbl₁ i α k β = computeSet G tbl₂ i α k β := by
  unfold computeSet
  split_ifs with hα hβ
  · apply foldl_congr
    intro acc t ht
    simp only [List.mem_range] at ht
    rw [h 0 0 k (t + 1) (by omega), h 0 0 (k + t + 1) (β - t - 1) (by omega)]
  · apply foldl_congr
    intro acc s hs
    simp only [List.mem_range] at hs
    rw [h i (s + 1) 0 0 (by omega), h (i + s + 1) (α - s - 1) 0 0 (by omega)]
  · have h₀ :
        wkScan G (wkNodeMatch G (tbl₁ 0 0 k β) (tbl₁ i α 0 0))
          (wkScan G (wkNodeMatch G (tbl₁ i α 0 0) (tbl₁ 0 0 k β)) []) =
        wkScan G (wkNodeMatch G (tbl₂ 0 0 k β) (tbl₂ i α 0 0))
          (wkScan G (wkNodeMatch G (tbl₂ i α 0 0) (tbl₂ 0 0 k β)) []) := by
      rw [h 0 0 k β (by omega), h i α 0 0 (by omega)]
    have h₁ : ∀ acc,
        (List.range (α - 1)).foldl (fun acc s =>
          (List.range (β - 1)).foldl (fun acc' t =>
            wkScan G (wkNodeMatch G (tbl₁ i (s + 1) k (t + 1))
              (tbl₁ (i + s + 1) (α - s - 1) (k + t + 1) (β - t - 1))) acc') acc) acc =
        (List.range (α - 1)).foldl (fun acc s =>
          (List.range (β - 1)).foldl (fun acc' t =>
            wkScan G (wkNodeMatch G (tbl₂ i (s + 1) k (t + 1))
              (tbl₂ (i + s + 1) (α - s - 1) (k + t + 1) (β - t - 1))) acc') acc) acc := by
      intro acc
      apply foldl_congr
      intro _ s hs
      simp only [List.mem_range] at hs
      apply foldl_congr
      intro _ t ht
      simp only [List.mem_range] at ht
      rw [h i (s + 1) k (t + 1) (by omega),
        h (i + s + 1) (α - s - 1) (k + t + 1) (β - t - 1) (by omega)]
    have h₂ : ∀ acc,
        (List.range (α - 1)).foldl (fun acc s =>
          let acc' := wkScan G (wkNodeMatch G (tbl₁ i (s + 1) k β)
            (tbl₁ (i + s + 1) (α - s - 1) 0 0)) acc
          wkScan G (wkNodeMatch G (tbl₁ i (s + 1) 0 0)
            (tbl₁ (i + s + 1) (α - s - 1) k β)) acc') acc =
        (List.range (α - 1)).foldl (fun acc s =>
          let acc' := wkScan G (wkNodeMatch G (tbl₂ i (s + 1) k β)
            (tbl₂ (i + s + 1) (α - s - 1) 0 0)) acc
          wkScan G (wkNodeMatch G (tbl₂ i (s + 1) 0 0)
            (tbl₂ (i + s + 1) (α - s - 1) k β)) acc') acc := by
      intro acc
      apply foldl_congr
      intro _ s hs
      simp only [List.mem_range] at hs
      rw [h i (s + 1) k β (by omega), h (i + s + 1) (α - s - 1) 0 0 (by omega),
        h i (s + 1) 0 0 (by omega), h (i + s + 1) (α - s - 1) k β (by omega)]
    have h₃ : ∀ acc,
        (List.range (β - 1)).foldl (fun acc t =>
          let acc' := wkScan G (wkNodeMatch G (tbl₁ i α k (t + 1))
            (tbl₁ 0 0 (k + t + 1) (β - t - 1))) acc
          wkScan G (wkNodeMatch G (tbl₁ 0 0 k (t + 1))
            (tbl₁ i α (k + t + 1) (β - t - 1))) acc') acc =
        (List.range (β - 1)).foldl (fun acc t =>
          let acc' := wkScan G (wkNodeMatch G (tbl₂ i α k (t + 1))
            (tbl₂ 0 0 (k + t + 1) (β - t - 1))) acc
          wkScan G (wkNodeMatch G (tbl₂ 0 0 k (t + 1))
            (tbl₂ i α (k + t + 1) (β - t - 1))) acc') acc := by
      intro acc
      apply foldl_congr
      intro _ t ht
      simp only [List.mem_range] at ht
      rw [h i α k (t + 1) (by omega), h 0 0 (k + t + 1) (β - t - 1) (by omega),
        h 0 0 k (t + 1) (by omega), h i α (k + t + 1) (β - t - 1) (by omega)]
    dsimp only
    rw [h₀, h₁, h₂, h₃]

private theorem foldl_fillAlphaBeta_apply [DecidableEq G.NT] (w : List T) (y : ℕ) (hy : 1 ≤ y)
    (βs : List ℕ) (tbl : WKCYKTable G) (i' α' k' β' : ℕ) :
    βs.foldl (fun t β => fillAlphaBeta G w t y β) tbl i' α' k' β' =
      if β' ∈ βs ∧ α' + β' = y ∧ α' ≤ w.length ∧ β' ≤ w.length ∧
          (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧
          i' + α' ≤ w.length ∧ k' + β' ≤ w.length then
        computeSet G tbl i' α' k' β'
      else tbl i' α' k' β' := by
  induction βs generalizing tbl with
  | nil => simp
  | cons β βs ih =>
    rw [List.foldl_cons, ih]
    have hlt_eq : ∀ i₀ α₀ k₀ β₀, α₀ + β₀ < y →
        fillAlphaBeta G w tbl y β i₀ α₀ k₀ β₀ = tbl i₀ α₀ k₀ β₀ := by
      intro i₀ α₀ k₀ β₀ hlt
      rw [fillAlphaBeta_apply w tbl y β i₀ α₀ k₀ β₀ hy]
      have hc : ¬ (β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α₀ = y - β ∧ β₀ = β ∧
          (α₀ = 0 → i₀ = 0) ∧ (β₀ = 0 → k₀ = 0) ∧ i₀ + α₀ ≤ w.length ∧ k₀ + β₀ ≤ w.length) := by
        omega
      rw [ite_eq_right (fun h => absurd h hc)]
    by_cases hvalid : α' + β' = y ∧ α' ≤ w.length ∧ β' ≤ w.length ∧
        (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length
    · have hcs : computeSet G (fillAlphaBeta G w tbl y β) i' α' k' β' =
          computeSet G tbl i' α' k' β' :=
        computeSet_congr_lt fun i₀ α₀ k₀ β₀ hlt => hlt_eq i₀ α₀ k₀ β₀ (by omega)
      by_cases hmem : β' ∈ βs
      · rw [ite_eq_left ⟨hmem, hvalid⟩, ite_eq_left ⟨List.mem_cons_of_mem β hmem, hvalid⟩, hcs]
      · by_cases heq : β' = β
        · subst heq
          rw [ite_eq_right (fun h => hmem h.1), ite_eq_left ⟨List.mem_cons_self, hvalid⟩,
            fillAlphaBeta_apply w tbl y β' i' α' k' β' hy]
          have hc : β' ≤ y ∧ y - β' ≤ w.length ∧ β' ≤ w.length ∧ α' = y - β' ∧ β' = β' ∧
              (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length :=
            ⟨by omega, by omega, hvalid.2.2.1, by omega, rfl, hvalid.2.2.2.1,
              hvalid.2.2.2.2.1, hvalid.2.2.2.2.2.1, hvalid.2.2.2.2.2.2⟩
          rw [ite_eq_left hc]
        · have hnot : β' ∉ β :: βs := by simp [heq, hmem]
          rw [ite_eq_right (fun h => hmem h.1), ite_eq_right (fun h => hnot h.1),
            fillAlphaBeta_apply w tbl y β i' α' k' β' hy]
          have hc : ¬ (β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
              (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length) :=
            fun h => heq h.2.2.2.2.1
          rw [ite_eq_right (fun h => absurd h hc)]
    · have h1 : ¬ (β' ∈ βs ∧ α' + β' = y ∧ α' ≤ w.length ∧ β' ≤ w.length ∧
          (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length) :=
        fun h => hvalid h.2
      have h2 : ¬ (β' ∈ β :: βs ∧ α' + β' = y ∧ α' ≤ w.length ∧ β' ≤ w.length ∧
          (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length) :=
        fun h => hvalid h.2
      rw [ite_eq_right (fun h => absurd h h1), ite_eq_right (fun h => absurd h h2),
        fillAlphaBeta_apply w tbl y β i' α' k' β' hy]
      have h3 : ¬ (β ≤ y ∧ y - β ≤ w.length ∧ β ≤ w.length ∧ α' = y - β ∧ β' = β ∧
          (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length) := by
        intro h; apply hvalid
        exact ⟨by omega, by omega, h.2.2.2.2.1 ▸ h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
      rw [ite_eq_right (fun h => absurd h h3)]

/-- Applying `fillLevelTight` at level `y ≥ 1` updates every valid cell with `α' + β' = y` using
`computeSet` and leaves all other cells unchanged. -/
theorem fillLevelTight_apply (G : WKCNFGrammar T) [DecidableEq G.NT] (w : List T)
    (tbl : WKCYKTable G) (y : ℕ)
    (hy : 1 ≤ y) (i' α' k' β' : ℕ) :
    fillLevelTight G w tbl y i' α' k' β' =
      if α' + β' = y ∧ α' ≤ w.length ∧ β' ≤ w.length ∧
          (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧
          i' + α' ≤ w.length ∧ k' + β' ≤ w.length then
        computeSet G tbl i' α' k' β'
      else tbl i' α' k' β' := by
  unfold fillLevelTight
  have hfold :
      (List.range (min w.length y + 1 - (y - w.length))).foldl
        (fun t d => fillAlphaBeta G w t y (y - w.length + d)) tbl =
      ((List.range (min w.length y + 1 - (y - w.length))).map (fun d => y - w.length + d)).foldl
        (fun t β => fillAlphaBeta G w t y β) tbl := by
    rw [List.foldl_map]
  rw [hfold, foldl_fillAlphaBeta_apply w y hy]
  by_cases hvalid : α' + β' = y ∧ α' ≤ w.length ∧ β' ≤ w.length ∧
      (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length
  · have hmem : β' ∈ (List.range (min w.length y + 1 - (y - w.length))).map
        (fun d => y - w.length + d) := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨β' - (y - w.length), by omega, by omega⟩
    simp [hvalid, hmem]
  · simp [hvalid]

/-- Applying `fillLevelOriginal` at level `y ≥ 1` produces the exact same table as `fillLevelTight`
(Section 3 Remark 1, `main.tex:111`). -/
theorem fillLevelOriginal_eq_fillLevelTight (G : WKCNFGrammar T) [DecidableEq G.NT] (w : List T)
    (tbl : WKCYKTable G)
    (y : ℕ) (hy : 1 ≤ y) :
    fillLevelOriginal G w tbl y = fillLevelTight G w tbl y := by
  funext i' α' k' β'
  unfold fillLevelOriginal
  rw [foldl_fillAlphaBeta_apply w y hy, fillLevelTight_apply G w tbl y hy]
  by_cases hvalid : α' + β' = y ∧ α' ≤ w.length ∧ β' ≤ w.length ∧
      (α' = 0 → i' = 0) ∧ (β' = 0 → k' = 0) ∧ i' + α' ≤ w.length ∧ k' + β' ≤ w.length
  · have hmem : β' ∈ List.range (w.length + 1) := List.mem_range.mpr (by omega)
    simp [hvalid, hmem]
  · simp [hvalid]

/-- **Section 3 Remark 1 (`main.tex:107-111`)**: the original WK-CYK table with `β ∈ [0, n]` and
the tightened WK-CYK table with `β ∈ [max(y - n, 0), min(n, y)]` are identically equal at every
stage `Y`. -/
theorem setsConstructionOriginal_eq_tight (G : WKCNFGrammar T) [DecidableEq T] [DecidableEq G.NT]
    (w : List T) (Y : ℕ) :
    wkCYKTableOriginal G w Y = wkCYKTable G w Y := by
  induction Y with
  | zero => rfl
  | succ Y ih =>
    cases Y with
    | zero => rfl
    | succ Y' =>
      simp only [wkCYKTableOriginal, wkCYKTable, ih]
      exact fillLevelOriginal_eq_fillLevelTight G w (wkCYKTable G w (Y' + 1)) (Y' + 2) (by omega)

/-- Consequently, `wkCYKOriginal` and `wkCYK` return the exact same Boolean answer on all inputs. -/
theorem wkCYKOriginal_eq_wkCYK (G : WKCNFGrammar T) [DecidableEq T] [DecidableEq G.NT]
    (w : List T) :
    wkCYKOriginal G w = wkCYK G w := by
  simp [wkCYKOriginal, wkCYK, setsConstructionOriginal_eq_tight]

private theorem initWKTable_apply [DecidableEq T] [DecidableEq G.NT] (w : List T)
    (i' α' k' β' : ℕ) :
    initWKTable G w i' α' k' β' =
      if α' = 1 ∧ β' = 0 ∧ k' = 0 ∧ i' < w.length then
        wkScan G (wkUpperMatch G w[i']?) []
      else if α' = 0 ∧ β' = 1 ∧ i' = 0 ∧ k' < w.length then
        wkScan G (wkLowerMatch G w[k']?) []
      else [] := by
  unfold initWKTable
  suffices h : ∀ (is : List ℕ) (tbl : WKCYKTable G),
      is.foldl (fun t i =>
        let t₁ := setWKCell G t i 1 0 0 (wkScan G (wkUpperMatch G w[i]?) [])
        setWKCell G t₁ 0 0 i 1 (wkScan G (wkLowerMatch G w[i]?) [])) tbl i' α' k' β' =
      if α' = 1 ∧ β' = 0 ∧ k' = 0 ∧ i' ∈ is then
        wkScan G (wkUpperMatch G w[i']?) []
      else if α' = 0 ∧ β' = 1 ∧ i' = 0 ∧ k' ∈ is then
        wkScan G (wkLowerMatch G w[k']?) []
      else tbl i' α' k' β' by
    simpa [List.mem_range] using h (List.range w.length) (fun _ _ _ _ => [])
  intro is
  induction is with
  | nil => intro tbl; simp
  | cons i is ih =>
    intro tbl
    rw [List.foldl_cons, ih]
    by_cases h1 : α' = 1 ∧ β' = 0 ∧ k' = 0
    · by_cases hmem : i' ∈ is <;> by_cases heq : i' = i <;> simp_all [setWKCell]
    · by_cases h2 : α' = 0 ∧ β' = 1 ∧ i' = 0
      · by_cases hmem : k' ∈ is <;> by_cases heq : k' = i <;> simp_all [setWKCell]
      · have ha : ¬ (α' = 1 ∧ β' = 0 ∧ k' = 0 ∧ i' ∈ i :: is) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
        have hb : ¬ (α' = 1 ∧ β' = 0 ∧ k' = 0 ∧ i' ∈ is) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
        have hc : ¬ (α' = 0 ∧ β' = 1 ∧ i' = 0 ∧ k' ∈ i :: is) := fun h => h2 ⟨h.1, h.2.1, h.2.2.1⟩
        have hd : ¬ (α' = 0 ∧ β' = 1 ∧ i' = 0 ∧ k' ∈ is) := fun h => h2 ⟨h.1, h.2.1, h.2.2.1⟩
        have he : ¬ (i' = 0 ∧ α' = 0 ∧ k' = i ∧ β' = 1) := fun h => h2 ⟨h.2.1, h.2.2.2, h.1⟩
        have hf : ¬ (i' = i ∧ α' = 1 ∧ k' = 0 ∧ β' = 0) := fun h => h1 ⟨h.2.1, h.2.2.2, h.2.2.1⟩
        simp only [ha, hb, hc, hd, setWKCell, he, hf, ↓reduceIte]

private theorem mem_initWKTable_upper [DecidableEq T] [DecidableEq G.NT] {w : List T} {i : ℕ}
    (hi : i < w.length) {A : G.NT} :
    A ∈ initWKTable G w i 1 0 0 ↔ WKCNFRule.upper A w[i] ∈ G.rules := by
  rw [initWKTable_apply]
  simp only [true_and, hi, ↓reduceIte, mem_wkScan, List.not_mem_nil, false_or,
    List.getElem?_eq_getElem hi]
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | upper A' a =>
      simp only [wkUpperMatch, Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact h.1 ▸ h.2 ▸ hr
    | lower _ _ => simp [wkUpperMatch] at h
    | node _ _ _ => simp [wkUpperMatch] at h
  · intro hr
    exact ⟨.upper A w[i], hr, by simp [wkUpperMatch]⟩

private theorem mem_initWKTable_lower [DecidableEq T] [DecidableEq G.NT] {w : List T} {k : ℕ}
    (hk : k < w.length) {A : G.NT} :
    A ∈ initWKTable G w 0 0 k 1 ↔ WKCNFRule.lower A w[k] ∈ G.rules := by
  rw [initWKTable_apply]
  simp only [Nat.zero_ne_one, false_and, ↓reduceIte, true_and, hk, mem_wkScan, List.not_mem_nil,
    false_or, List.getElem?_eq_getElem hk]
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | lower A' a =>
      simp only [wkLowerMatch, Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact h.1 ▸ h.2 ▸ hr
    | upper _ _ => simp [wkLowerMatch] at h
    | node _ _ _ => simp [wkLowerMatch] at h
  · intro hr
    exact ⟨.lower A w[k], hr, by simp [wkLowerMatch]⟩

private theorem slice_split {w : List T} {i l s : ℕ} (hs : s ≤ l) :
    ((w.drop i).take l).take s = (w.drop i).take s ∧
    ((w.drop i).take l).drop s = (w.drop (i + s)).take (l - s) :=
  ⟨by rw [List.take_take, Nat.min_eq_left hs], by rw [List.drop_take, List.drop_drop]⟩

private theorem slice_eq_append_parts {w u₁ u₂ : List T} {i l : ℕ} (hl : i + l ≤ w.length)
    (heq : (w.drop i).take l = u₁ ++ u₂) :
    u₁ = (w.drop i).take u₁.length ∧
    u₂ = (w.drop (i + u₁.length)).take (l - u₁.length) ∧
    u₁.length + u₂.length = l := by
  have hlen : u₁.length + u₂.length = l := by
    have := congrArg List.length heq
    simp only [List.length_take, List.length_drop, List.length_append] at this
    omega
  obtain ⟨ht, hd⟩ := slice_split (w := w) (i := i) (l := l) (s := u₁.length) (by omega)
  refine ⟨?_, ?_, hlen⟩
  · rw [← ht, heq, List.take_left]
  · rw [← hd, heq, List.drop_left]

private theorem mem_computeSet_iff [DecidableEq G.NT] {w : List T} {tbl : WKCYKTable G}
    {i α k β : ℕ} (hy : 2 ≤ α + β) (hi : i + α ≤ w.length) (hk : k + β ≤ w.length)
    (hα0 : α = 0 → i = 0) (hβ0 : β = 0 → k = 0)
    (htbl : ∀ i' α' k' β', 1 ≤ α' + β' → α' + β' < α + β →
      (α' = 0 → i' = 0) → (β' = 0 → k' = 0) →
      i' + α' ≤ w.length → k' + β' ≤ w.length →
      ∀ A : G.NT, A ∈ tbl i' α' k' β' ↔
        G.toWKCFG.DerivesDS [.nonterminal A] ((w.drop i').take α', (w.drop k').take β'))
    (A : G.NT) :
    A ∈ computeSet G tbl i α k β ↔
      G.toWKCFG.DerivesDS [.nonterminal A] ((w.drop i).take α, (w.drop k).take β) := by
  set u := (w.drop i).take α with hu_def
  set v := (w.drop k).take β with hv_def
  have hulen : u.length = α := by simp only [hu_def, List.length_take, List.length_drop]; omega
  have hvlen : v.length = β := by simp only [hv_def, List.length_take, List.length_drop]; omega
  have huv : u ≠ [] ∨ v ≠ [] := by
    by_cases hα : α = 0
    · exact Or.inr (List.ne_nil_of_length_pos (by omega))
    · exact Or.inl (List.ne_nil_of_length_pos (by omega))
  rw [WKCNFGrammar.derivesDS_iff_of_ne_nil huv]
  have hno_u : ¬ ∃ a, u = [a] ∧ v = [] ∧ WKCNFRule.upper A a ∈ G.rules := by
    rintro ⟨a, h1, h2, -⟩
    have h1' := congrArg List.length h1
    have h2' := congrArg List.length h2
    simp only [List.length_singleton, List.length_nil] at h1' h2'
    omega
  have hno_l : ¬ ∃ a, u = [] ∧ v = [a] ∧ WKCNFRule.lower A a ∈ G.rules := by
    rintro ⟨a, h1, h2, -⟩
    have h1' := congrArg List.length h1
    have h2' := congrArg List.length h2
    simp only [List.length_singleton, List.length_nil] at h1' h2'
    omega
  rw [or_iff_right hno_u, or_iff_right hno_l]
  unfold computeSet
  split_ifs with hα hβ
  · -- Branch 1: α = 0, β ≥ 2
    subst hα; obtain rfl := hα0 rfl
    have hu_nil : u = [] := by simp [hu_def]
    rw [mem_foldl_wkScan]; simp only [List.not_mem_nil, false_or, List.mem_range]
    constructor
    · rintro ⟨t, ht, B, C, hr, hB, hC⟩
      obtain ⟨hvt, hvd⟩ := slice_split (w := w) (i := k) (l := β) (s := t + 1) (by omega)
      refine ⟨B, C, [], [], v.take (t + 1), v.drop (t + 1), hr,
        Or.inr (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
        Or.inr (List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)),
        by simp [hu_nil], (List.take_append_drop (t + 1) v).symm, ?_, ?_⟩
      · simpa [hv_def, hvt] using
          (htbl 0 0 k (t + 1) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega)
            (by omega) B).mp hB
      · have h1 : β - (t + 1) = β - t - 1 := by omega
        have h2 : k + (t + 1) = k + t + 1 := by omega
        simpa [hv_def, hvd, h1, h2] using
          (htbl 0 0 (k + t + 1) (β - t - 1) (by omega) (by omega) (fun _ => rfl) (by omega)
            (by omega) (by omega) C).mp hC
    · rintro ⟨B, C, u₁, u₂, v₁, v₂, hr, hne₁, hne₂, hu_eq, hv_eq, hB, hC⟩
      rw [hu_nil] at hu_eq; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu_eq.symm
      obtain ⟨hv₁, hv₂, hvsum⟩ := slice_eq_append_parts hk hv_eq
      have hv₁pos := List.length_pos_of_ne_nil (hne₁.resolve_left (by simp))
      have hv₂pos := List.length_pos_of_ne_nil (hne₂.resolve_left (by simp))
      refine ⟨v₁.length - 1, by omega, B, C, hr, ?_, ?_⟩
      · have hs1 : v₁.length - 1 + 1 = v₁.length := by omega
        exact (htbl 0 0 k (v₁.length - 1 + 1) (by omega) (by omega) (fun _ => rfl) (by omega)
          (by omega) (by omega) B).mpr (by simpa [hs1, ← hv₁] using hB)
      · have h1 : k + (v₁.length - 1) + 1 = k + v₁.length := by omega
        have h2 : β - (v₁.length - 1) - 1 = β - v₁.length := by omega
        exact (htbl 0 0 (k + (v₁.length - 1) + 1) (β - (v₁.length - 1) - 1) (by omega) (by omega)
          (fun _ => rfl) (by omega) (by omega) (by omega) C).mpr
          (by simpa [h1, h2, ← hv₂] using hC)
  · -- Branch 2: β = 0, α ≥ 2
    subst hβ; obtain rfl := hβ0 rfl
    have hv_nil : v = [] := by simp [hv_def]
    rw [mem_foldl_wkScan]; simp only [List.not_mem_nil, false_or, List.mem_range]
    constructor
    · rintro ⟨s, hs, B, C, hr, hB, hC⟩
      obtain ⟨hut, hud⟩ := slice_split (w := w) (i := i) (l := α) (s := s + 1) (by omega)
      refine ⟨B, C, u.take (s + 1), u.drop (s + 1), [], [], hr,
        Or.inl (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
        Or.inl (List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)),
        (List.take_append_drop (s + 1) u).symm, by simp [hv_nil], ?_, ?_⟩
      · simpa [hu_def, hut] using
          (htbl i (s + 1) 0 0 (by omega) (by omega) (by omega) (fun _ => rfl) (by omega)
            (by omega) B).mp hB
      · have h1 : α - (s + 1) = α - s - 1 := by omega
        have h2 : i + (s + 1) = i + s + 1 := by omega
        simpa [hu_def, hud, h1, h2] using
          (htbl (i + s + 1) (α - s - 1) 0 0 (by omega) (by omega) (by omega) (fun _ => rfl)
            (by omega) (by omega) C).mp hC
    · rintro ⟨B, C, u₁, u₂, v₁, v₂, hr, hne₁, hne₂, hu_eq, hv_eq, hB, hC⟩
      rw [hv_nil] at hv_eq; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv_eq.symm
      obtain ⟨hu₁, hu₂, husum⟩ := slice_eq_append_parts hi hu_eq
      have hu₁pos := List.length_pos_of_ne_nil (hne₁.resolve_right (by simp))
      have hu₂pos := List.length_pos_of_ne_nil (hne₂.resolve_right (by simp))
      refine ⟨u₁.length - 1, by omega, B, C, hr, ?_, ?_⟩
      · have hs1 : u₁.length - 1 + 1 = u₁.length := by omega
        exact (htbl i (u₁.length - 1 + 1) 0 0 (by omega) (by omega) (by omega) (fun _ => rfl)
          (by omega) (by omega) B).mpr (by simpa [hs1, ← hu₁] using hB)
      · have h1 : i + (u₁.length - 1) + 1 = i + u₁.length := by omega
        have h2 : α - (u₁.length - 1) - 1 = α - u₁.length := by omega
        exact (htbl (i + (u₁.length - 1) + 1) (α - (u₁.length - 1) - 1) 0 0 (by omega) (by omega)
          (by omega) (fun _ => rfl) (by omega) (by omega) C).mpr
          (by simpa [h1, h2, ← hu₂] using hC)
  · -- Branch 3: α ≥ 1 and β ≥ 1 (all 7 splits)
    have hαpos : 1 ≤ α := Nat.pos_of_ne_zero hα
    have hβpos : 1 ≤ β := Nat.pos_of_ne_zero hβ
    dsimp only
    rw [mem_foldl_wkScan2, mem_foldl_wkScan2, mem_foldl_nested_wkScan, mem_wkScan, mem_wkScan]
    simp only [List.not_mem_nil, false_or, exists_wkNodeMatch_iff, List.mem_range]
    constructor
    · rintro ((((⟨B, C, hr, hB, hC⟩ | ⟨B, C, hr, hB, hC⟩) |
        ⟨s, hs, t, ht, B, C, hr, hB, hC⟩) |
        ⟨s, hs, B, C, hr, ⟨hB, hC⟩ | ⟨hB, hC⟩⟩) |
        ⟨t, ht, B, C, hr, ⟨hB, hC⟩ | ⟨hB, hC⟩⟩)
      · refine ⟨B, C, u, [], [], v, hr,
          Or.inl (List.ne_nil_of_length_pos (by omega)),
          Or.inr (List.ne_nil_of_length_pos (by omega)), by simp, by simp, ?_, ?_⟩
        · simpa [hu_def] using (htbl i α 0 0 (by omega) (by omega) (by omega) (fun _ => rfl)
            (by omega) (by omega) B).mp hB
        · simpa [hv_def] using (htbl 0 0 k β (by omega) (by omega) (fun _ => rfl) (by omega)
            (by omega) (by omega) C).mp hC
      · refine ⟨B, C, [], u, v, [], hr,
          Or.inr (List.ne_nil_of_length_pos (by omega)),
          Or.inl (List.ne_nil_of_length_pos (by omega)), by simp, by simp, ?_, ?_⟩
        · simpa [hv_def] using (htbl 0 0 k β (by omega) (by omega) (fun _ => rfl) (by omega)
            (by omega) (by omega) B).mp hB
        · simpa [hu_def] using (htbl i α 0 0 (by omega) (by omega) (by omega) (fun _ => rfl)
            (by omega) (by omega) C).mp hC
      · obtain ⟨hut, hud⟩ := slice_split (w := w) (i := i) (l := α) (s := s + 1) (by omega)
        obtain ⟨hvt, hvd⟩ := slice_split (w := w) (i := k) (l := β) (s := t + 1) (by omega)
        refine ⟨B, C, u.take (s + 1), u.drop (s + 1), v.take (t + 1), v.drop (t + 1), hr,
          Or.inl (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
          Or.inl (List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)),
          (List.take_append_drop (s + 1) u).symm, (List.take_append_drop (t + 1) v).symm, ?_, ?_⟩
        · simpa [hu_def, hv_def, hut, hvt] using
            (htbl i (s + 1) k (t + 1) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) B).mp hB
        · have hs' : α - (s + 1) = α - s - 1 := by omega
          have hi' : i + (s + 1) = i + s + 1 := by omega
          have ht' : β - (t + 1) = β - t - 1 := by omega
          have hk' : k + (t + 1) = k + t + 1 := by omega
          simpa [hu_def, hv_def, hud, hvd, hs', hi', ht', hk'] using
            (htbl (i + s + 1) (α - s - 1) (k + t + 1) (β - t - 1) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) C).mp hC
      · obtain ⟨hut, hud⟩ := slice_split (w := w) (i := i) (l := α) (s := s + 1) (by omega)
        refine ⟨B, C, u.take (s + 1), u.drop (s + 1), v, [], hr,
          Or.inl (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
          Or.inl (List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)),
          (List.take_append_drop (s + 1) u).symm, by simp, ?_, ?_⟩
        · simpa [hu_def, hv_def, hut] using
            (htbl i (s + 1) k β (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) B).mp hB
        · have hs' : α - (s + 1) = α - s - 1 := by omega
          have hi' : i + (s + 1) = i + s + 1 := by omega
          simpa [hu_def, hud, hs', hi'] using
            (htbl (i + s + 1) (α - s - 1) 0 0 (by omega) (by omega) (by omega)
              (fun _ => rfl) (by omega) (by omega) C).mp hC
      · obtain ⟨hut, hud⟩ := slice_split (w := w) (i := i) (l := α) (s := s + 1) (by omega)
        refine ⟨B, C, u.take (s + 1), u.drop (s + 1), [], v, hr,
          Or.inl (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
          Or.inl (List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)),
          (List.take_append_drop (s + 1) u).symm, by simp, ?_, ?_⟩
        · simpa [hu_def, hut] using
            (htbl i (s + 1) 0 0 (by omega) (by omega) (by omega) (fun _ => rfl)
              (by omega) (by omega) B).mp hB
        · have hs' : α - (s + 1) = α - s - 1 := by omega
          have hi' : i + (s + 1) = i + s + 1 := by omega
          simpa [hu_def, hv_def, hud, hs', hi'] using
            (htbl (i + s + 1) (α - s - 1) k β (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) C).mp hC
      · obtain ⟨hvt, hvd⟩ := slice_split (w := w) (i := k) (l := β) (s := t + 1) (by omega)
        refine ⟨B, C, u, [], v.take (t + 1), v.drop (t + 1), hr,
          Or.inl (List.ne_nil_of_length_pos (by omega)),
          Or.inr (List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)),
          by simp, (List.take_append_drop (t + 1) v).symm, ?_, ?_⟩
        · simpa [hu_def, hv_def, hvt] using
            (htbl i α k (t + 1) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) B).mp hB
        · have ht' : β - (t + 1) = β - t - 1 := by omega
          have hk' : k + (t + 1) = k + t + 1 := by omega
          simpa [hv_def, hvd, ht', hk'] using
            (htbl 0 0 (k + t + 1) (β - t - 1) (by omega) (by omega) (fun _ => rfl)
              (by omega) (by omega) (by omega) C).mp hC
      · obtain ⟨hvt, hvd⟩ := slice_split (w := w) (i := k) (l := β) (s := t + 1) (by omega)
        refine ⟨B, C, [], u, v.take (t + 1), v.drop (t + 1), hr,
          Or.inr (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
          Or.inl (List.ne_nil_of_length_pos (by omega)),
          by simp, (List.take_append_drop (t + 1) v).symm, ?_, ?_⟩
        · simpa [hv_def, hvt] using
            (htbl 0 0 k (t + 1) (by omega) (by omega) (fun _ => rfl) (by omega)
              (by omega) (by omega) B).mp hB
        · have ht' : β - (t + 1) = β - t - 1 := by omega
          have hk' : k + (t + 1) = k + t + 1 := by omega
          simpa [hu_def, hv_def, hvd, ht', hk'] using
            (htbl i α (k + t + 1) (β - t - 1) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) C).mp hC
    · rintro ⟨B, C, u₁, u₂, v₁, v₂, hr, hne₁, hne₂, hu_eq, hv_eq, hB, hC⟩
      obtain ⟨hu₁s, hu₂s, husum⟩ := slice_eq_append_parts hi hu_eq
      obtain ⟨hv₁s, hv₂s, hvsum⟩ := slice_eq_append_parts hk hv_eq
      by_cases hu₁ : u₁ = []
      · subst hu₁; simp only [List.nil_append] at hu_eq; subst hu_eq
        have hv₁pos := List.length_pos_of_ne_nil (hne₁.resolve_left (by simp))
        by_cases hv₂ : v₂ = []
        · subst hv₂; simp only [List.append_nil] at hv_eq; subst hv_eq
          left; left; left; right
          exact ⟨B, C, hr,
            (htbl 0 0 k β (by omega) (by omega) (fun _ => rfl) (by omega)
              (by omega) (by omega) B).mpr (by simpa [hv_def] using hB),
            (htbl i α 0 0 (by omega) (by omega) (by omega) (fun _ => rfl)
              (by omega) (by omega) C).mpr (by simpa [hu_def] using hC)⟩
        · right
          have hv₂pos := List.length_pos_of_ne_nil hv₂
          have ht1 : v₁.length - 1 + 1 = v₁.length := by omega
          have h1 : k + (v₁.length - 1) + 1 = k + v₁.length := by omega
          have h2 : β - (v₁.length - 1) - 1 = β - v₁.length := by omega
          refine ⟨v₁.length - 1, by omega, B, C, hr, Or.inr ⟨?_, ?_⟩⟩
          · exact (htbl 0 0 k (v₁.length - 1 + 1) (by omega) (by omega) (fun _ => rfl) (by omega)
              (by omega) (by omega) B).mpr (by simpa [ht1, ← hv₁s] using hB)
          · exact (htbl i α (k + (v₁.length - 1) + 1) (β - (v₁.length - 1) - 1) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) C).mpr
              (by simpa [hu_def, h1, h2, ← hv₂s] using hC)
      · by_cases hu₂ : u₂ = []
        · subst hu₂; simp only [List.append_nil] at hu_eq; subst hu_eq
          have hv₂pos := List.length_pos_of_ne_nil (hne₂.resolve_left (by simp))
          by_cases hv₁ : v₁ = []
          · subst hv₁; simp only [List.nil_append] at hv_eq; subst hv_eq
            left; left; left; left
            exact ⟨B, C, hr,
              (htbl i α 0 0 (by omega) (by omega) (by omega) (fun _ => rfl)
                (by omega) (by omega) B).mpr (by simpa [hu_def] using hB),
              (htbl 0 0 k β (by omega) (by omega) (fun _ => rfl) (by omega)
                (by omega) (by omega) C).mpr (by simpa [hv_def] using hC)⟩
          · right
            have hv₁pos := List.length_pos_of_ne_nil hv₁
            have ht1 : v₁.length - 1 + 1 = v₁.length := by omega
            have h1 : k + (v₁.length - 1) + 1 = k + v₁.length := by omega
            have h2 : β - (v₁.length - 1) - 1 = β - v₁.length := by omega
            refine ⟨v₁.length - 1, by omega, B, C, hr, Or.inl ⟨?_, ?_⟩⟩
            · exact (htbl i α k (v₁.length - 1 + 1) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) B).mpr (by simpa [hu_def, ht1, ← hv₁s] using hB)
            · exact (htbl 0 0 (k + (v₁.length - 1) + 1) (β - (v₁.length - 1) - 1) (by omega)
                (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) C).mpr
                (by simpa [h1, h2, ← hv₂s] using hC)
        · have hu₁pos := List.length_pos_of_ne_nil hu₁
          have hu₂pos := List.length_pos_of_ne_nil hu₂
          have hs1 : u₁.length - 1 + 1 = u₁.length := by omega
          have hi1 : i + (u₁.length - 1) + 1 = i + u₁.length := by omega
          have hα1 : α - (u₁.length - 1) - 1 = α - u₁.length := by omega
          by_cases hv₁ : v₁ = []
          · subst hv₁; simp only [List.nil_append] at hv_eq; subst hv_eq
            left; right
            refine ⟨u₁.length - 1, by omega, B, C, hr, Or.inr ⟨?_, ?_⟩⟩
            · exact (htbl i (u₁.length - 1 + 1) 0 0 (by omega) (by omega) (by omega)
                (fun _ => rfl) (by omega) (by omega) B).mpr (by simpa [hs1, ← hu₁s] using hB)
            · exact (htbl (i + (u₁.length - 1) + 1) (α - (u₁.length - 1) - 1) k β (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) C).mpr
                (by simpa [hi1, hα1, ← hu₂s, hv_def] using hC)
          · by_cases hv₂ : v₂ = []
            · subst hv₂; simp only [List.append_nil] at hv_eq; subst hv_eq
              left; right
              refine ⟨u₁.length - 1, by omega, B, C, hr, Or.inl ⟨?_, ?_⟩⟩
              · exact (htbl i (u₁.length - 1 + 1) k β (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) B).mpr (by simpa [hs1, ← hu₁s, hv_def] using hB)
              · exact (htbl (i + (u₁.length - 1) + 1) (α - (u₁.length - 1) - 1) 0 0 (by omega)
                  (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) C).mpr
                  (by simpa [hi1, hα1, ← hu₂s] using hC)
            · left; left; right
              have hv₁pos := List.length_pos_of_ne_nil hv₁
              have hv₂pos := List.length_pos_of_ne_nil hv₂
              have ht1 : v₁.length - 1 + 1 = v₁.length := by omega
              have hk1 : k + (v₁.length - 1) + 1 = k + v₁.length := by omega
              have hβ1 : β - (v₁.length - 1) - 1 = β - v₁.length := by omega
              refine ⟨u₁.length - 1, by omega, v₁.length - 1, by omega, B, C, hr, ?_, ?_⟩
              · exact (htbl i (u₁.length - 1 + 1) k (v₁.length - 1 + 1) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) B).mpr
                  (by simpa [hs1, ht1, ← hu₁s, ← hv₁s] using hB)
              · exact (htbl (i + (u₁.length - 1) + 1) (α - (u₁.length - 1) - 1)
                  (k + (v₁.length - 1) + 1) (β - (v₁.length - 1) - 1) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) C).mpr
                  (by simpa [hi1, hα1, hk1, hβ1, ← hu₂s, ← hv₂s] using hC)

/-- **Correctness of the WK-CYK table (`main.tex:478-486`)**: after filling all levels up to `Y`,
every valid table entry `(i, α, k, β)` with `1 ≤ α + β ≤ Y` contains exactly the non-terminals `A`
that derive the double-stranded substring `(w[i .. i+α), w[k .. k+β))`. -/
theorem mem_wkCYKTable_iff (G : WKCNFGrammar T) [DecidableEq T] [DecidableEq G.NT]
    {w : List T} {Y i α k β : ℕ}
    (hpos : 1 ≤ α + β) (hY : α + β ≤ Y)
    (hα0 : α = 0 → i = 0) (hβ0 : β = 0 → k = 0)
    (hi : i + α ≤ w.length) (hk : k + β ≤ w.length) (A : G.NT) :
    A ∈ wkCYKTable G w Y i α k β ↔
      G.toWKCFG.DerivesDS [.nonterminal A] ((w.drop i).take α, (w.drop k).take β) := by
  induction Y generalizing i α k β A with
  | zero => omega
  | succ Y ih =>
    cases Y with
    | zero =>
      have hcases : (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl := hβ0 rfl
        have hi' : i < w.length := by omega
        have hslice : (w.drop i).take 1 = [w[i]] := by rw [List.drop_eq_getElem_cons hi']; rfl
        simp only [wkCYKTable, mem_initWKTable_upper hi', hslice, List.take_zero]
        rw [WKCNFGrammar.derivesDS_iff_of_ne_nil (Or.inl (by simp))]
        constructor
        · intro hr; exact Or.inl ⟨w[i], rfl, rfl, hr⟩
        · rintro (⟨a, ha, -, hr⟩ | ⟨a, h0, -, -⟩ |
            ⟨B, C, u₁, u₂, v₁, v₂, -, hne₁, hne₂, hu_eq, hv_eq, -⟩)
          · exact (List.singleton_inj.mp ha) ▸ hr
          · simp at h0
          · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv_eq.symm
            have h1 := List.length_pos_of_ne_nil (hne₁.resolve_right (by simp))
            have h2 := List.length_pos_of_ne_nil (hne₂.resolve_right (by simp))
            have hlen := congrArg List.length hu_eq
            simp only [List.length_singleton, List.length_append] at hlen; omega
      · obtain rfl := hα0 rfl
        have hk' : k < w.length := by omega
        have hslice : (w.drop k).take 1 = [w[k]] := by rw [List.drop_eq_getElem_cons hk']; rfl
        simp only [wkCYKTable, mem_initWKTable_lower hk', hslice, List.take_zero]
        rw [WKCNFGrammar.derivesDS_iff_of_ne_nil (Or.inr (by simp))]
        constructor
        · intro hr; exact Or.inr (Or.inl ⟨w[k], rfl, rfl, hr⟩)
        · rintro (⟨a, -, h0, -⟩ | ⟨a, -, ha, hr⟩ |
            ⟨B, C, u₁, u₂, v₁, v₂, -, hne₁, hne₂, hu_eq, hv_eq, -⟩)
          · simp at h0
          · exact (List.singleton_inj.mp ha) ▸ hr
          · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu_eq.symm
            have h1 := List.length_pos_of_ne_nil (hne₁.resolve_left (by simp))
            have h2 := List.length_pos_of_ne_nil (hne₂.resolve_left (by simp))
            have hlen := congrArg List.length hv_eq
            simp only [List.length_singleton, List.length_append] at hlen; omega
    | succ Y' =>
      rw [wkCYKTable, fillLevelTight_apply G w _ (Y' + 2) (by omega)]
      by_cases heq : α + β = Y' + 2
      · have hcond : α + β = Y' + 2 ∧ α ≤ w.length ∧ β ≤ w.length ∧
            (α = 0 → i = 0) ∧ (β = 0 → k = 0) ∧ i + α ≤ w.length ∧ k + β ≤ w.length :=
          ⟨heq, by omega, by omega, hα0, hβ0, hi, hk⟩
        rw [ite_eq_left hcond]
        exact mem_computeSet_iff (by omega) hi hk hα0 hβ0
          (fun i' α' k' β' h1 hlt h0a h0b hi' hk' B => ih h1 (by omega) h0a h0b hi' hk' B) A
      · have hcond : ¬ (α + β = Y' + 2 ∧ α ≤ w.length ∧ β ≤ w.length ∧
            (α = 0 → i = 0) ∧ (β = 0 → k = 0) ∧ i + α ≤ w.length ∧ k + β ≤ w.length) :=
          fun h => heq h.1
        rw [ite_eq_right (fun h => absurd h hcond)]
        exact ih hpos (by omega) hα0 hβ0 hi hk A

/-- **Soundness and completeness of WK-CYK (Appendix A, `main.tex:457`)**:
`w ∈ L(G)` iff `wkCYK G w = true` (i.e., `S ∈ X_{1:n,1:n}` for non-empty `w`, and `nilRule = true`
for `w = []`). -/
theorem wkCYK_eq_true_iff (G : WKCNFGrammar T) [DecidableEq T] [DecidableEq G.NT] (w : List T) :
    wkCYK G w = true ↔ w ∈ G.toWKCFG.language := by
  unfold wkCYK
  split_ifs with hw
  · subst hw
    exact WKCNFGrammar.mem_language_nil_iff.symm
  · have hpos : 1 ≤ w.length := List.length_pos_of_ne_nil hw
    rw [WKCFG.mem_language_of_rho_eq (G := G.toWKCFG) rfl]
    simp only [decide_eq_true_eq]
    have hmem := mem_wkCYKTable_iff G (w := w) (Y := 2 * w.length)
      (i := 0) (α := w.length) (k := 0) (β := w.length)
      (by omega) (by omega) (fun _ => rfl) (fun _ => rfl) (by omega) (by omega) G.initial
    simpa using hmem

/-- Computable decidability of membership in any WK-CNF language via WK-CYK. -/
instance instDecidableMemWKCNFLanguage [DecidableEq T] (G : WKCNFGrammar T) [DecidableEq G.NT] :
    DecidablePred (· ∈ G.toWKCFG.language) :=
  fun w => decidable_of_iff (wkCYK G w = true) (wkCYK_eq_true_iff G w)

end WKCYKProofs

end Papers.arxiv_2209_03655

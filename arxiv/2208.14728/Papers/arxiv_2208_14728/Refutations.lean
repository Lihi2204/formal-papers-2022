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

public import Papers.arxiv_2208_14728.Defs
public import Papers.arxiv_2208_14728.GeffertCancellation
public import Papers.arxiv_2208_14728.GeffertNormalForm
public import Papers.arxiv_2208_14728.ExamplesAndRightLinear
public import Papers.arxiv_2208_14728.PumpingLemma
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card

/-!
# Disproofs of Refuted Section 3 Claims and Non-Vacuity Witnesses

This module proves counterexamples to the four refuted key results in Section 3 of
`arXiv:2208.14728` — Theorem 3.1 (`thm:lcsc`), Theorem 3.2 (`th:eq`), Corollary 3.3 (`cor:lcsc`),
and Theorem 3.5 (`lemma:complexity`) — together with the partial repair for the self-loop
construction `H_Δ` on nonempty words, a concrete counterexample to the paper's Geffert-to-CTCG
construction, and joint non-vacuity witnesses for all standing definitions.

## Main definitions

* `thm31CTCG`: 4-rule union-free CTCG witnessing `_{lc}L(H) ⊈ _{sc}L(H)` (refuting Theorem 3.1).
* `TreeControlledGrammar.addSelfLoop`: the modified CTCG `H_Δ = (G_Δ, R)` from the proof of
  Theorem 3.1 (`main.tex:315-317`).
* `emptyLongCTCG`: 3-rule CTCG showing `[] ∈ _{lc}L(H)` yet `[] ∉ _{sc}L(H_Δ)`.
* `pow2Language`, `pow2Grammar`: the recursively enumerable language `{a^(2^n) | n ≥ 0}` and an
  explicit 9-rule type-0 grammar generating it.
* `singletonGeffertGrammar`, `paperConstructionCTCG`, `constructionCounterexampleTree`: direct
  counterexample to the paper's Geffert-to-CTCG construction (`main.tex:348-368`).

## Main results

* `not_theorem_lcsc`, `not_theorem_lcsc_unionFree`: disproofs of Theorem 3.1 (`thm:lcsc`).
* `mem_shortConclusiveLanguage_addSelfLoop_of_ne_nil`,
  `not_nil_mem_shortConclusiveLanguage_addSelfLoop`: exact characterization of `H_Δ`.
* `pow2Grammar_language`, `pow2Language_isType0`: `{a^(2^n) | n ≥ 0} ∈ RE`.
* `not_isCTC_pow2Language`, `not_isShortCTC_pow2Language`: `{a^(2^n) | n ≥ 0} ∉ CTC ∪ sCTC`.
* `not_theorem_eq`, `not_corollary_lcsc_ctc`, `not_corollary_lcsc_shortCTC`,
  `not_theorem_complexity`: disproofs of Theorem 3.2, Corollary 3.3, and Theorem 3.5.
* `paperConstruction_counterexample`: `[(), ()]` is accepted by the paper's construction (under
  both `R` and `R̂`) while `[(), ()] ∉ L(Q)`.
* `standing_hypotheses_nonvacuous`: joint non-vacuity witness for all standing definitions.
-/

namespace Papers.arxiv_2208_14728

public section

open scoped Computability

/-! ### Private Structural Helpers for Mutually Inductive Derivation Trees -/

private theorem forest_nil_eq' {T : Type*} {G : ContextFreeGrammar T}
    (f : DerivationForest G []) : f = .nil :=
  match f with | .nil => rfl

private theorem forest_cons_cases' {T : Type*} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} {ss : List (Symbol T G.NT)}
    (f : DerivationForest G (s :: ss)) :
    ∃ (hd : DerivationTree G s) (tl : DerivationForest G ss), f = .cons hd tl :=
  match f with | .cons hd tl => ⟨hd, tl, rfl⟩

private theorem tree_term_eq' {T : Type*} {G : ContextFreeGrammar T} {a : T}
    (t : DerivationTree G (.terminal a)) : t = .term a :=
  match t with | .term _ => rfl

/-! ### Disproof of Theorem 3.1 (`thm:lcsc`, `main.tex:311-313`) -/

/-- Nonterminals `{S, A, B, C}` of the Theorem 3.1 counterexample CTCG. -/
inductive Thm31NT : Type
  /-- Start nonterminal `S`. -/
  | S
  /-- Chain nonterminal `A`. -/
  | A
  /-- Chain nonterminal `B`. -/
  | B
  /-- Chain nonterminal `C`. -/
  | C
deriving DecidableEq, Repr

instance : Fintype Thm31NT where
  elems := {.S, .A, .B, .C}
  complete x := by cases x <;> simp

/-- Underlying 4-rule CFG `P = {S → ()A, A → B, B → C, C → ε}` for the Theorem 3.1 disproof. -/
abbrev thm31CFG : ContextFreeGrammar Unit where
  NT := Thm31NT
  initial := .S
  rules :=
    { ⟨.S, [.terminal (), .nonterminal .A]⟩,
      ⟨.A, [.nonterminal .B]⟩,
      ⟨.B, [.nonterminal .C]⟩,
      ⟨.C, []⟩ }

/-- Union-free regular control language `R = {B}* {C}*` for the Theorem 3.1 disproof. -/
def thm31R : Language (Symbol Unit Thm31NT) :=
  ({[.nonterminal .B]}∗) * ({[.nonterminal .C]}∗)

/-- `thm31R` is a union-free regular language. -/
theorem thm31R_isUnionFreeRegular : IsUnionFreeRegular thm31R :=
  .mul (.kstar (.char _)) (.kstar (.char _))

/-- Counterexample CTCG `H = (thm31CFG, thm31R)` refuting Theorem 3.1 (`thm:lcsc`). -/
abbrev thm31CTCG : TreeControlledGrammar Unit where
  G := thm31CFG
  R := thm31R
  isRegular_R := thm31R_isUnionFreeRegular.isRegular

/-- The unique derivation tree of `thm31CFG` rooted at `S`. -/
def thm31UniqueTree : DerivationTree thm31CFG (.nonterminal .S) :=
  .node (G := thm31CFG) .S (by simp) (by simp [thm31CFG])
    (.cons (.term ())
      (.cons (.node (G := thm31CFG) .A (by simp) (by simp [thm31CFG])
        (.cons (.node (G := thm31CFG) .B (by simp) (by simp [thm31CFG])
          (.cons (.nodeEps (G := thm31CFG) .C (by simp [thm31CFG])) .nil)) .nil)) .nil))

/-- Every derivation tree of `thm31CFG` rooted at `C` is `nodeEps .C`. -/
private theorem thm31_tree_unique_C (t : DerivationTree thm31CFG (.nonterminal .C)) :
    t = .nodeEps (G := thm31CFG) .C (by simp [thm31CFG]) :=
  match t with
  | .nodeEps _ _ => rfl
  | .node _ hne hr _ => by
    simp only [thm31CFG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr | hr <;> cases hr
    exact absurd rfl hne

/-- Every derivation tree of `thm31CFG` rooted at `B` is `B → C → ε`. -/
private theorem thm31_tree_unique_B (t : DerivationTree thm31CFG (.nonterminal .B)) :
    t = .node (G := thm31CFG) .B (by simp) (by simp [thm31CFG])
      (.cons (.nodeEps (G := thm31CFG) .C (by simp [thm31CFG])) .nil) :=
  match t with
  | .nodeEps _ hr => by simp [thm31CFG] at hr
  | .node _ _ hr cs => by
    simp only [thm31CFG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr | hr <;> cases hr
    obtain ⟨tC, csC, rfl⟩ := forest_cons_cases' cs
    obtain rfl := forest_nil_eq' csC
    rw [thm31_tree_unique_C tC]

/-- Every derivation tree of `thm31CFG` rooted at `A` is `A → B → C → ε`. -/
private theorem thm31_tree_unique_A (t : DerivationTree thm31CFG (.nonterminal .A)) :
    t = .node (G := thm31CFG) .A (by simp) (by simp [thm31CFG])
      (.cons (.node (G := thm31CFG) .B (by simp) (by simp [thm31CFG])
        (.cons (.nodeEps (G := thm31CFG) .C (by simp [thm31CFG])) .nil)) .nil) :=
  match t with
  | .nodeEps _ hr => by simp [thm31CFG] at hr
  | .node _ _ hr cs => by
    simp only [thm31CFG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr | hr <;> cases hr
    obtain ⟨tB, csB, rfl⟩ := forest_cons_cases' cs
    obtain rfl := forest_nil_eq' csB
    rw [thm31_tree_unique_B tB]

/-- Every derivation tree of `thm31CFG` rooted at `S` equals `thm31UniqueTree`. -/
private theorem thm31_tree_unique (t : DerivationTree thm31CFG (.nonterminal .S)) :
    t = thm31UniqueTree :=
  match t with
  | .nodeEps _ hr => by simp [thm31CFG] at hr
  | .node _ _ hr cs => by
    simp only [thm31CFG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr | hr <;> cases hr
    obtain ⟨t₁, cs₁, rfl⟩ := forest_cons_cases' cs
    obtain ⟨tA, cs₂, rfl⟩ := forest_cons_cases' cs₁
    obtain rfl := forest_nil_eq' cs₂
    obtain rfl := tree_term_eq' t₁
    rw [thm31_tree_unique_A tA]
    rfl

/-- `[()]` belongs to `thm31CTCG.longConclusiveLanguage` (`m_T = 1 < 2 = n_T`). -/
theorem thm31CTCG_mem_longConclusiveLanguage :
    [()] ∈ thm31CTCG.longConclusiveLanguage := by
  rw [mem_longConclusiveLanguage_iff]
  change ∃ t : DerivationTree thm31CFG (.nonterminal .S),
    t.frontier = [()] ∧ t.IsLongConclusion ∧ ConclusiveCondition thm31R t
  refine ⟨thm31UniqueTree, by simp [thm31UniqueTree], ?_, ?_⟩
  · rw [DerivationTree.isLongConclusion_iff, DerivationTree.conclusiveDepth_eq]
    simp [thm31UniqueTree]
  · rw [conclusiveCondition_iff]
    intro i hi hd
    have hgen : thm31UniqueTree.generativeDepth = 1 := by simp [thm31UniqueTree]
    have hdep : thm31UniqueTree.depth = 4 := by simp [thm31UniqueTree]
    rw [hgen] at hi
    rw [hdep] at hd
    have hcases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · refine Language.mem_mul.mpr ⟨[.nonterminal .B], ?_, [], Language.nil_mem_kstar _, by
        simp [thm31UniqueTree]⟩
      exact Language.mem_kstar.mpr ⟨[[.nonterminal .B]], by simp, by simp⟩
    · refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [.nonterminal .C], ?_, by
        simp [thm31UniqueTree]⟩
      exact Language.mem_kstar.mpr ⟨[[.nonterminal .C]], by simp, by simp⟩
    · refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [], Language.nil_mem_kstar _, ?_⟩
      simp [thm31UniqueTree]

/-- `thm31CTCG.shortConclusiveLanguage` is empty (`0`). -/
theorem thm31CTCG_shortConclusiveLanguage_eq_zero :
    thm31CTCG.shortConclusiveLanguage = 0 := by
  ext w
  constructor
  · intro hw
    rw [mem_shortConclusiveLanguage_iff] at hw
    obtain ⟨t, -, hshort, -⟩ := hw
    have huniq : t = thm31UniqueTree := thm31_tree_unique t
    subst huniq
    rw [DerivationTree.isShortConclusion_iff, DerivationTree.conclusiveDepth_eq] at hshort
    simp [thm31UniqueTree] at hshort
  · rintro ⟨⟩

/-- Disproof of Theorem 3.1 (`thm:lcsc`, `main.tex:311-313`): `_{lc}L(H) ⊆ _{sc}L(H)` fails for
a fixed CTCG `H`, even when `H.R` is union-free regular. -/
theorem not_theorem_lcsc_unionFree :
    ¬ (∀ H : TreeControlledGrammar Unit, IsUnionFreeRegular H.R →
      H.longConclusiveLanguage ≤ H.shortConclusiveLanguage) := by
  intro hall
  have hsub := hall thm31CTCG thm31R_isUnionFreeRegular
  have hmem := hsub thm31CTCG_mem_longConclusiveLanguage
  rw [thm31CTCG_shortConclusiveLanguage_eq_zero] at hmem
  exact hmem

/-- Direct disproof of Theorem 3.1 (`thm:lcsc`, `main.tex:311-313`) under its exact statement. -/
theorem not_theorem_lcsc :
    ¬ (∀ H : TreeControlledGrammar Unit,
      H.longConclusiveLanguage ≤ H.shortConclusiveLanguage) :=
  fun hall ↦ not_theorem_lcsc_unionFree fun H _ ↦ hall H

/-! ### Exact Analysis of the Self-Loop Construction `H_Δ` from Theorem 3.1's Proof -/

/-- Rule set `P ∪ {S → S}` of the self-loop CTCG `H_Δ` from `main.tex:315-317`. -/
noncomputable def addSelfLoopRules {T : Type} (G : ContextFreeGrammar T) :
    Finset (ContextFreeRule T G.NT) :=
  let _ : DecidableEq (ContextFreeRule T G.NT) := Classical.decEq _
  insert ⟨G.initial, [.nonterminal G.initial]⟩ G.rules

/-- Membership characterization of `addSelfLoopRules`. -/
theorem mem_addSelfLoopRules_iff {T : Type} (G : ContextFreeGrammar T)
    (r : ContextFreeRule T G.NT) :
    r ∈ addSelfLoopRules G ↔ r = ⟨G.initial, [.nonterminal G.initial]⟩ ∨ r ∈ G.rules := by
  unfold addSelfLoopRules
  exact @Finset.mem_insert _ (Classical.decEq _) _ _ _

/-- The modified CTCG `H_Δ = (G_Δ, R)` obtained by adjoining the self-loop `S → S` to `H.G`, as
introduced in the proof of Theorem 3.1 (`main.tex:315-317`). -/
noncomputable abbrev TreeControlledGrammar.addSelfLoop {T : Type}
    (H : TreeControlledGrammar T) : TreeControlledGrammar T where
  G :=
    { NT := H.G.NT
      initial := H.G.initial
      rules := addSelfLoopRules H.G }
  R := H.R
  isRegular_R := H.isRegular_R

mutual
/-- Lift a derivation tree of `H.G` into `H.addSelfLoop.G` preserving frontier, depth,
`hasTerminal`, `generativeDepth`, and every level. -/
private theorem lift_to_addSelfLoop_tree {T : Type} (H : TreeControlledGrammar T) :
    ∀ {s : Symbol T H.G.NT} (t : DerivationTree H.G s),
      ∃ t' : DerivationTree H.addSelfLoop.G s,
        t'.frontier = t.frontier ∧
        t'.depth = t.depth ∧
        t'.hasTerminal = t.hasTerminal ∧
        t'.generativeDepth = t.generativeDepth ∧
        ∀ i : ℕ, t'.level i = t.level i
  | _, .term a =>
    ⟨.term a, by simp, by simp, by simp, by simp, fun i ↦ by cases i <;> simp⟩
  | _, .nodeEps nt hr => by
    have hr' : ⟨nt, []⟩ ∈ H.addSelfLoop.G.rules :=
      (mem_addSelfLoopRules_iff H.G _).mpr (Or.inr hr)
    exact ⟨.nodeEps (G := H.addSelfLoop.G) nt hr', by simp, by simp, by simp, by simp,
      fun i ↦ by cases i <;> simp⟩
  | _, .node nt hne hr cs => by
    have hr' : ⟨nt, _⟩ ∈ H.addSelfLoop.G.rules :=
      (mem_addSelfLoopRules_iff H.G _).mpr (Or.inr hr)
    obtain ⟨cs', hf, hd, hht, hgd, hl⟩ := lift_to_addSelfLoop_forest H cs
    refine ⟨.node (G := H.addSelfLoop.G) nt hne hr' cs',
      by simpa using hf, by simp [hd], by simpa using hht,
      by simp [hht, hgd], fun i ↦ by cases i <;> simp [hl]⟩

/-- Forest counterpart of `lift_to_addSelfLoop_tree`. -/
private theorem lift_to_addSelfLoop_forest {T : Type} (H : TreeControlledGrammar T) :
    ∀ {ss : List (Symbol T H.G.NT)} (f : DerivationForest H.G ss),
      ∃ f' : DerivationForest H.addSelfLoop.G ss,
        f'.frontier = f.frontier ∧
        f'.depth = f.depth ∧
        f'.hasTerminal = f.hasTerminal ∧
        f'.generativeDepth = f.generativeDepth ∧
        ∀ i : ℕ, f'.level i = f.level i
  | _, .nil => ⟨.nil, by simp, by simp, by simp, by simp, fun _ ↦ by simp⟩
  | _, .cons hd tl => by
    obtain ⟨hd', hf1, hd1, hht1, hgd1, hl1⟩ := lift_to_addSelfLoop_tree H hd
    obtain ⟨tl', hf2, hd2, hht2, hgd2, hl2⟩ := lift_to_addSelfLoop_forest H tl
    refine ⟨.cons hd' tl', by simp [hf1, hf2], by simp [hd1, hd2], by simp [hht1, hht2],
      by simp [hht1, hht2, hgd1, hgd2], fun i ↦ by simp [hl1, hl2]⟩
end

/-- Partial repair of Theorem 3.1: for every *nonempty* word `w ∈ _c L(H)` (in particular every
nonempty `w ∈ _{lc} L(H)`), adjoining `S → S` yields `w ∈ _{sc} L(H_Δ)`. -/
theorem mem_shortConclusiveLanguage_addSelfLoop_of_ne_nil {T : Type}
    (H : TreeControlledGrammar T) {w : List T} (hw : w ∈ H.conclusiveLanguage) (hne : w ≠ []) :
    w ∈ H.addSelfLoop.shortConclusiveLanguage := by
  rw [mem_conclusiveLanguage_iff] at hw
  obtain ⟨t₀, rfl, hcc₀⟩ := hw
  obtain ⟨t, htf, htd, htht, htgd, htl⟩ := lift_to_addSelfLoop_tree H t₀
  have hruleS : ⟨H.addSelfLoop.G.initial, [.nonterminal H.addSelfLoop.G.initial]⟩ ∈
      H.addSelfLoop.G.rules :=
    (mem_addSelfLoopRules_iff H.G _).mpr (Or.inl rfl)
  have hht : t.hasTerminal = true := by
    rw [t.hasTerminal_eq_true_iff, htf]
    exact hne
  let wrap : ℕ → DerivationTree H.addSelfLoop.G (.nonterminal H.addSelfLoop.G.initial) :=
    Nat.rec t (fun _ acc ↦ .node H.addSelfLoop.G.initial (by simp) hruleS (.cons acc .nil))
  have hwrap : ∀ k : ℕ,
      (wrap k).frontier = t.frontier ∧
      (wrap k).depth = k + t.depth ∧
      (wrap k).hasTerminal = true ∧
      (wrap k).generativeDepth = k + t.generativeDepth ∧
      ∀ i : ℕ, (wrap k).level (k + i) = t.level i := by
    intro k
    induction k with
    | zero => exact ⟨rfl, by simp [wrap], hht, by simp [wrap], fun _ ↦ by simp [wrap]⟩
    | succ k ih =>
      obtain ⟨hf, hd, hhtk, hgd, hl⟩ := ih
      refine ⟨by simpa [wrap] using hf, ?_, ?_, ?_, fun i ↦ ?_⟩
      · simp only [wrap, DerivationTree.depth_node, DerivationForest.depth_cons,
          DerivationForest.depth_nil, Nat.max_zero, hd]
        omega
      · simp [wrap, hhtk]
      · simp only [wrap, DerivationTree.generativeDepth_node, DerivationForest.hasTerminal_cons,
          DerivationForest.hasTerminal_nil, DerivationForest.generativeDepth_cons,
          hhtk, Bool.or_false, ↓reduceIte, hgd]
        omega
      · have hidx : k + 1 + i = (k + i) + 1 := by omega
        rw [hidx]
        simp only [wrap, DerivationTree.level_node_succ, DerivationForest.level_cons,
          DerivationForest.level_nil, List.append_nil]
        exact hl i
  let k := t.conclusiveDepth
  obtain ⟨hf, hd, _, hgd, hl⟩ := hwrap k
  rw [mem_shortConclusiveLanguage_iff]
  refine ⟨wrap k, hf.trans htf, ?_, ?_⟩
  · rw [DerivationTree.isShortConclusion_iff, DerivationTree.conclusiveDepth_eq, hd, hgd]
    have hk : k = t.depth - (t.generativeDepth + 1) := DerivationTree.conclusiveDepth_eq t
    omega
  · rw [conclusiveCondition_iff] at hcc₀ ⊢
    intro i hi1 hi2
    rw [hgd] at hi1
    rw [hd] at hi2
    have hik : k + (i - k) = i := by omega
    rw [← hik, hl (i - k), htl (i - k)]
    exact hcc₀ (i - k) (by omega) (by omega)

/-- Nonterminals `{S, A, B}` for the `ε`-word counterexample to `H_Δ`. -/
inductive EmptyLongNT : Type
  /-- Start nonterminal `S`. -/
  | S
  /-- Intermediate nonterminal `A`. -/
  | A
  /-- Terminal-erasing nonterminal `B`. -/
  | B
deriving DecidableEq, Repr

/-- Underlying 3-rule CFG `P = {S → A, A → B, B → ε}` generating only `ε` at depth `3`. -/
abbrev emptyLongCFG : ContextFreeGrammar Unit where
  NT := EmptyLongNT
  initial := .S
  rules := { ⟨.S, [.nonterminal .A]⟩, ⟨.A, [.nonterminal .B]⟩, ⟨.B, []⟩ }

/-- CTCG `H = (emptyLongCFG, ⊤)` showing `H_Δ` fails on the empty word `ε`. -/
abbrev emptyLongCTCG : TreeControlledGrammar Unit where
  G := emptyLongCFG
  R := ⊤
  isRegular_R := Cslib.Language.IsRegular.top

private theorem emptyLong_addSelfLoop_depth_B
    (tB : DerivationTree emptyLongCTCG.addSelfLoop.G (.nonterminal .B)) :
    1 ≤ tB.depth :=
  match tB with
  | .nodeEps _ _ => by simp
  | .node _ _ _ _ => by simp

private theorem emptyLong_addSelfLoop_depth_A
    (tA : DerivationTree emptyLongCTCG.addSelfLoop.G (.nonterminal .A)) :
    2 ≤ tA.depth :=
  match tA with
  | .nodeEps _ hrA => by
    rw [mem_addSelfLoopRules_iff] at hrA
    simp [emptyLongCFG] at hrA
  | .node _ _ hrA csA => by
    rw [mem_addSelfLoopRules_iff] at hrA
    simp only [emptyLongCFG, Finset.mem_insert, Finset.mem_singleton] at hrA
    rcases hrA with hrA | hrA | hrA | hrA <;> cases hrA
    obtain ⟨tB, csB, rfl⟩ := forest_cons_cases' csA
    obtain rfl := forest_nil_eq' csB
    have hB := emptyLong_addSelfLoop_depth_B tB
    simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
      DerivationForest.depth_nil, Nat.max_zero]
    omega

/-- For `emptyLongCTCG`, `[] ∈ _{lc}L(H)` yet `[] ∉ _{sc}L(H_Δ)`: adding `S → S` does not fix
`ε`-words because `generativeDepth` stays `0` while `depth` grows. -/
theorem not_nil_mem_shortConclusiveLanguage_addSelfLoop :
    [] ∈ emptyLongCTCG.longConclusiveLanguage ∧
    [] ∉ emptyLongCTCG.addSelfLoop.shortConclusiveLanguage := by
  constructor
  · rw [mem_longConclusiveLanguage_iff]
    let t : DerivationTree emptyLongCFG (.nonterminal .S) :=
      .node (G := emptyLongCFG) .S (by simp) (by simp [emptyLongCFG])
        (.cons (.node (G := emptyLongCFG) .A (by simp) (by simp [emptyLongCFG])
          (.cons (.nodeEps (G := emptyLongCFG) .B (by simp [emptyLongCFG])) .nil)) .nil)
    refine ⟨t, by simp [t], ?_, conclusiveCondition_iff.mpr fun _ _ _ ↦ trivial⟩
    rw [DerivationTree.isLongConclusion_iff, DerivationTree.conclusiveDepth_eq]
    simp [t]
  · rw [mem_shortConclusiveLanguage_iff]
    rintro ⟨t, hf, hshort, -⟩
    have hgd0 : t.generativeDepth = 0 := by
      have hhtf : t.hasTerminal = false := t.hasTerminal_eq_false_iff.mpr hf
      cases t with
      | nodeEps _ _ => simp
      | node _ _ _ cs =>
        simp only [DerivationTree.hasTerminal_node] at hhtf
        simp [hhtf]
    have hdep_ge : ∀ n : ℕ,
        ∀ (u : DerivationTree emptyLongCTCG.addSelfLoop.G (.nonterminal .S)),
        u.depth ≤ n → 3 ≤ u.depth := by
      intro n
      induction n with
      | zero =>
        intro u hu
        cases u with
        | nodeEps _ _ =>
          rw [DerivationTree.depth_nodeEps] at hu
          omega
        | node _ _ _ _ =>
          rw [DerivationTree.depth_node] at hu
          omega
      | succ n ih =>
        intro u hu
        cases u with
        | nodeEps _ hr =>
          rw [mem_addSelfLoopRules_iff] at hr
          simp [emptyLongCFG] at hr
        | node _ _ hr cs =>
          rw [mem_addSelfLoopRules_iff] at hr
          simp only [emptyLongCFG, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with hr | hr | hr | hr <;> cases hr
          · obtain ⟨u₁, cs₁, rfl⟩ := forest_cons_cases' cs
            obtain rfl := forest_nil_eq' cs₁
            simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
              DerivationForest.depth_nil, Nat.max_zero] at hu ⊢
            have hge := ih u₁ (by omega)
            omega
          · obtain ⟨tA, cs₁, rfl⟩ := forest_cons_cases' cs
            obtain rfl := forest_nil_eq' cs₁
            have hA := emptyLong_addSelfLoop_depth_A tA
            simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
              DerivationForest.depth_nil, Nat.max_zero]
            omega
    have hge3 := hdep_ge t.depth t le_rfl
    rw [DerivationTree.isShortConclusion_iff, DerivationTree.conclusiveDepth_eq, hgd0] at hshort
    omega

/-! ### The Power-of-Two Type-0 Language `{()^(2^n) | n ≥ 0} ∈ RE \ (CTC ∪ sCTC)` -/

/-- The unary power-of-two language `{()^(2^n) | n ≥ 0}` over `Unit`. -/
def pow2Language : Language Unit :=
  { w : List Unit | ∃ n : ℕ, w = List.replicate (2 ^ n) () }

/-- Nonterminals of the 9-rule type-0 grammar generating `pow2Language`. -/
inductive Pow2NT : Type
  /-- Start symbol `S`. -/
  | S
  /-- Left sentinel ready to start a doubling pass or terminate. -/
  | Lready
  /-- Left sentinel waiting for the return signal `B`. -/
  | Lwait
  /-- Right-moving doubling head `D`. -/
  | D
  /-- Left-moving return signal `B`. -/
  | B
  /-- Right-moving cleanup head `C`. -/
  | C
  /-- Right sentinel `R`. -/
  | R
deriving DecidableEq, Repr

/-- The 9 explicit production rules of `pow2Grammar`. -/
private def pow2Rules : List (Type0Rule Unit Pow2NT) :=
  [ ⟨[.nonterminal .S], [.nonterminal .Lready, .terminal (), .nonterminal .R], ⟨.S, by simp⟩⟩,
    ⟨[.nonterminal .Lready], [.nonterminal .Lwait, .nonterminal .D], ⟨.Lready, by simp⟩⟩,
    ⟨[.nonterminal .D, .terminal ()], [.terminal (), .terminal (), .nonterminal .D],
      ⟨.D, by simp⟩⟩,
    ⟨[.nonterminal .D, .nonterminal .R], [.nonterminal .B, .nonterminal .R], ⟨.D, by simp⟩⟩,
    ⟨[.terminal (), .nonterminal .B], [.nonterminal .B, .terminal ()], ⟨.B, by simp⟩⟩,
    ⟨[.nonterminal .Lwait, .nonterminal .B], [.nonterminal .Lready], ⟨.Lwait, by simp⟩⟩,
    ⟨[.nonterminal .Lready], [.nonterminal .C], ⟨.Lready, by simp⟩⟩,
    ⟨[.nonterminal .C, .terminal ()], [.terminal (), .nonterminal .C], ⟨.C, by simp⟩⟩,
    ⟨[.nonterminal .C, .nonterminal .R], [], ⟨.C, by simp⟩⟩ ]

/-- Finite rule set of `pow2Grammar`. -/
noncomputable def pow2RulesFinset : Finset (Type0Rule Unit Pow2NT) :=
  let _ : DecidableEq (Type0Rule Unit Pow2NT) := Classical.decEq _
  pow2Rules.toFinset

private theorem mem_pow2RulesFinset_iff (r : Type0Rule Unit Pow2NT) :
    r ∈ pow2RulesFinset ↔ r ∈ pow2Rules := by
  unfold pow2RulesFinset
  exact @List.mem_toFinset _ (Classical.decEq _) _ _

/-- Explicit 9-rule deterministic type-0 grammar generating `pow2Language`. -/
noncomputable abbrev pow2Grammar : Type0Grammar Unit where
  NT := Pow2NT
  initial := .S
  rules := pow2RulesFinset

/-- Unique-occurrence list splitting helper. -/
private theorem list_split_unique {α : Type*} {x : α} {a b p q : List α}
    (ha : x ∉ a) (hb : x ∉ b) (h : p ++ x :: q = a ++ x :: b) :
    p = a ∧ q = b := by
  induction p generalizing a with
  | nil =>
    cases a with
    | nil => simpa using h
    | cons y a' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (by intro heq; exact ha (by simp [heq]))
  | cons y p' ih =>
    cases a with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (by rw [← h.2]; simp : x ∈ b) hb
    | cons z a' =>
      simp only [List.cons_append, List.cons.injEq] at h
      have ⟨hp, hq⟩ := ih (fun hm ↦ ha (List.mem_cons_of_mem z hm)) h.2
      exact ⟨by rw [h.1, hp], hq⟩

/-- Helper: terminal `()` replicated `k` times contains no nonterminals. -/
private theorem notMem_nt_replicate_unit (nt : Pow2NT) (k : ℕ) :
    (Symbol.nonterminal nt : Symbol Unit Pow2NT) ∉ List.replicate k (.terminal ()) := by
  intro h
  have := (List.mem_replicate.mp h).2
  cases this

/-- Exact sentential-form invariant of `pow2Grammar`. -/
private inductive Pow2Inv : List (Symbol Unit Pow2NT) → Prop
  | init : Pow2Inv [.nonterminal .S]
  | ready (n : ℕ) :
      Pow2Inv ([.nonterminal .Lready] ++ List.replicate (2 ^ n) (.terminal ()) ++
        [.nonterminal .R])
  | dbl (n k : ℕ) (hk : k ≤ 2 ^ n) :
      Pow2Inv ([.nonterminal .Lwait] ++ List.replicate (2 * k) (.terminal ()) ++
        [.nonterminal .D] ++ List.replicate (2 ^ n - k) (.terminal ()) ++ [.nonterminal .R])
  | ret (n k : ℕ) (hk : k ≤ 2 ^ (n + 1)) :
      Pow2Inv ([.nonterminal .Lwait] ++ List.replicate k (.terminal ()) ++
        [.nonterminal .B] ++ List.replicate (2 ^ (n + 1) - k) (.terminal ()) ++
        [.nonterminal .R])
  | clean (n k : ℕ) (hk : k ≤ 2 ^ n) :
      Pow2Inv (List.replicate k (.terminal ()) ++ [.nonterminal .C] ++
        List.replicate (2 ^ n - k) (.terminal ()) ++ [.nonterminal .R])
  | done (n : ℕ) : Pow2Inv (List.replicate (2 ^ n) (.terminal ()))

/-- `Pow2Inv` is preserved by every single rewrite step of `pow2Grammar`. -/
private theorem pow2Inv_step {u v : List (Symbol Unit Pow2NT)}
    (hu : Pow2Inv u) (hp : pow2Grammar.Produces u v) : Pow2Inv v := by
  rw [Type0Grammar.produces_iff] at hp
  obtain ⟨r, hr, hrw⟩ := hp
  rw [Type0Rule.rewrites_iff] at hrw
  obtain ⟨p, q, hpq, rfl⟩ := hrw
  rw [mem_pow2RulesFinset_iff] at hr
  simp only [pow2Rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hmem_of_hpq : ∀ x ∈ r.lhs, x ∈ u := fun x hx ↦ by rw [hpq]; simp [hx]
  cases hu with
  | init =>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpq' : p ++ .nonterminal .S :: q = [] ++ .nonterminal .S :: [] := by
        simpa using hpq.symm
      obtain ⟨rfl, rfl⟩ := list_split_unique (by simp) (by simp) hpq'
      simpa using Pow2Inv.ready 0
    all_goals
      exfalso
      have h1 := hmem_of_hpq _ List.mem_cons_self
      simp at h1
  | ready n =>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .S) (by simp); simp at h1
    · have hpq' : p ++ .nonterminal .Lready :: q =
          [] ++ .nonterminal .Lready ::
            (List.replicate (2 ^ n) (.terminal ()) ++ [.nonterminal .R]) := by
        simpa [List.append_assoc] using hpq.symm
      obtain ⟨rfl, rfl⟩ := list_split_unique (by simp) (by simp) hpq'
      simpa [List.append_assoc] using Pow2Inv.dbl n 0 (Nat.zero_le _)
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .D) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .D) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .B) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .Lwait) (by simp); simp at h1
    · have hpq' : p ++ .nonterminal .Lready :: q =
          [] ++ .nonterminal .Lready ::
            (List.replicate (2 ^ n) (.terminal ()) ++ [.nonterminal .R]) := by
        simpa [List.append_assoc] using hpq.symm
      obtain ⟨rfl, rfl⟩ := list_split_unique (by simp) (by simp) hpq'
      simpa [List.append_assoc, Nat.sub_zero] using Pow2Inv.clean n 0 (Nat.zero_le _)
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .C) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .C) (by simp); simp at h1
  | dbl n k hk =>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .S) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .Lready) (by simp); simp at h1
    · have hpq' : p ++ .nonterminal .D :: (.terminal () :: q) =
          ([.nonterminal .Lwait] ++ List.replicate (2 * k) (.terminal ())) ++
          .nonterminal .D :: (List.replicate (2 ^ n - k) (.terminal ()) ++ [.nonterminal .R]) := by
        simpa [List.append_assoc] using hpq.symm
      obtain ⟨rfl, hq⟩ := list_split_unique (by simp) (by simp) hpq'
      cases hm : 2 ^ n - k with
      | zero =>
        simp only [hm, List.replicate_zero, List.nil_append] at hq
        cases hq
      | succ m =>
        rw [hm, List.replicate_succ, List.cons_append] at hq
        simp only [List.cons.injEq, true_and] at hq
        subst hq
        have hk1 : k + 1 ≤ 2 ^ n := by omega
        have hm' : 2 ^ n - (k + 1) = m := by omega
        have hrep : List.replicate (2 * k) (Symbol.terminal (N := Pow2NT) ()) ++
            [.terminal (), .terminal ()] = List.replicate (2 * (k + 1)) (.terminal ()) := by
          have : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [this, ← List.replicate_append_replicate]
          rfl
        have h := Pow2Inv.dbl n (k + 1) hk1
        rw [← hrep, hm'] at h
        simpa [List.append_assoc] using h
    · have hpq' : p ++ .nonterminal .D :: (.nonterminal .R :: q) =
          ([.nonterminal .Lwait] ++ List.replicate (2 * k) (.terminal ())) ++
          .nonterminal .D :: (List.replicate (2 ^ n - k) (.terminal ()) ++ [.nonterminal .R]) := by
        simpa [List.append_assoc] using hpq.symm
      obtain ⟨rfl, hq⟩ := list_split_unique (by simp) (by simp) hpq'
      cases hm : 2 ^ n - k with
      | succ m => simp [hm, List.replicate_succ] at hq
      | zero =>
        simp only [hm, List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at hq
        subst hq
        have hkeq : 2 * k = 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        have h := Pow2Inv.ret n (2 ^ (n + 1)) le_rfl
        rw [← hkeq] at h
        simpa [List.append_assoc] using h
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .B) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .B) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .Lready) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .C) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .C) (by simp); simp at h1
  | ret n k hk =>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .S) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .Lready) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .D) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .D) (by simp); simp at h1
    · have hpq' : (p ++ [.terminal ()]) ++ .nonterminal .B :: q =
          ([.nonterminal .Lwait] ++ List.replicate k (.terminal ())) ++
          .nonterminal .B ::
            (List.replicate (2 ^ (n + 1) - k) (.terminal ()) ++ [.nonterminal .R]) := by
        simpa [List.append_assoc] using hpq.symm
      obtain ⟨hp', rfl⟩ := list_split_unique (by simp) (by simp) hpq'
      cases k with
      | zero =>
        have hlast := congrArg List.getLast? hp'
        simp at hlast
      | succ k' =>
        have hrep : ([.nonterminal .Lwait] ++ List.replicate (k' + 1) (.terminal ()) :
            List (Symbol Unit Pow2NT)) =
            ([.nonterminal .Lwait] ++ List.replicate k' (.terminal ())) ++
              [.terminal ()] := by
          rw [List.replicate_succ', List.append_assoc]
        rw [hrep] at hp'
        have hp_eq : p = [.nonterminal .Lwait] ++ List.replicate k' (.terminal ()) :=
          List.append_inj_left' hp' rfl
        subst hp_eq
        have hsub : 2 ^ (n + 1) - k' = (2 ^ (n + 1) - (k' + 1)) + 1 := by omega
        have hrep2 : (.terminal () : Symbol Unit Pow2NT) ::
            List.replicate (2 ^ (n + 1) - (k' + 1)) (.terminal ()) =
            List.replicate (2 ^ (n + 1) - k') (.terminal ()) := by
          rw [hsub, List.replicate_succ]
        have h := Pow2Inv.ret n k' (by omega)
        rw [← hrep2] at h
        simpa [List.append_assoc] using h
    · have hpq' : (p ++ [.nonterminal .Lwait]) ++ .nonterminal .B :: q =
          ([.nonterminal .Lwait] ++ List.replicate k (.terminal ())) ++
          .nonterminal .B ::
            (List.replicate (2 ^ (n + 1) - k) (.terminal ()) ++ [.nonterminal .R]) := by
        simpa [List.append_assoc] using hpq.symm
      obtain ⟨hp', rfl⟩ := list_split_unique (by simp) (by simp) hpq'
      cases k with
      | succ k' =>
        rw [List.replicate_succ', ← List.append_assoc] at hp'
        have hlast := List.append_inj_right' hp' rfl
        cases hlast
      | zero =>
        simp only [List.replicate_zero, List.append_nil] at hp'
        have hp_eq : p = [] := by simpa using hp'
        subst hp_eq
        simpa [List.append_assoc] using Pow2Inv.ready (n + 1)
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .Lready) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .C) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .C) (by simp); simp at h1
  | clean n k hk =>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .S) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .Lready) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .D) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .D) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .B) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .Lwait) (by simp); simp at h1
    · exfalso; have h1 := hmem_of_hpq (.nonterminal .Lready) (by simp); simp at h1
    · have hpq' : p ++ .nonterminal .C :: (.terminal () :: q) =
          List.replicate k (.terminal ()) ++
          .nonterminal .C ::
            (List.replicate (2 ^ n - k) (.terminal ()) ++ [.nonterminal .R]) := by
        simpa [List.append_assoc] using hpq.symm
      obtain ⟨rfl, hq⟩ := list_split_unique (notMem_nt_replicate_unit .C k) (by simp) hpq'
      cases hm : 2 ^ n - k with
      | zero =>
        simp only [hm, List.replicate_zero, List.nil_append] at hq
        cases hq
      | succ m =>
        rw [hm, List.replicate_succ, List.cons_append] at hq
        simp only [List.cons.injEq, true_and] at hq
        subst hq
        have hk1 : k + 1 ≤ 2 ^ n := by omega
        have hm' : 2 ^ n - (k + 1) = m := by omega
        have hrep : List.replicate k (Symbol.terminal (N := Pow2NT) ()) ++ [.terminal ()] =
            List.replicate (k + 1) (.terminal ()) := by
          rw [List.replicate_succ']
        have h := Pow2Inv.clean n (k + 1) hk1
        rw [← hrep, hm'] at h
        simpa [List.append_assoc] using h
    · have hpq' : p ++ .nonterminal .C :: (.nonterminal .R :: q) =
          List.replicate k (.terminal ()) ++
          .nonterminal .C ::
            (List.replicate (2 ^ n - k) (.terminal ()) ++ [.nonterminal .R]) := by
        simpa [List.append_assoc] using hpq.symm
      obtain ⟨rfl, hq⟩ := list_split_unique (notMem_nt_replicate_unit .C k) (by simp) hpq'
      cases hm : 2 ^ n - k with
      | succ m => simp [hm, List.replicate_succ] at hq
      | zero =>
        simp only [hm, List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at hq
        subst hq
        have hkeq : k = 2 ^ n := by omega
        have h := Pow2Inv.done n
        rw [← hkeq] at h
        simpa using h
  | done n =>
    obtain ⟨nt, hnt⟩ := r.hasNonterminal
    exact absurd (hmem_of_hpq (.nonterminal nt) hnt) (notMem_nt_replicate_unit nt (2 ^ n))

/-- `pow2Grammar` generates exactly `pow2Language`. -/
theorem pow2Grammar_language : pow2Grammar.language = pow2Language := by
  ext w
  rw [Type0Grammar.mem_language_iff]
  change pow2Grammar.Derives [.nonterminal .S] (w.map .terminal) ↔
    ∃ n : ℕ, w = List.replicate (2 ^ n) ()
  constructor
  · intro hder
    have hinv : Pow2Inv (w.map .terminal) :=
      Relation.ReflTransGen.head_induction_on hder
        (fun h ↦ h) (fun hstep _ ih ↦ fun h0 ↦ ih (pow2Inv_step h0 hstep)) Pow2Inv.init
    have hnoNT : ∀ (nt : Pow2NT),
        (Symbol.nonterminal nt : Symbol Unit Pow2NT) ∉ w.map .terminal :=
      fun nt h ↦ by
        obtain ⟨_, _, hEq⟩ := List.mem_map.mp h
        cases hEq
    have hinv_done : ∀ s, Pow2Inv s →
        (∀ nt : Pow2NT, (Symbol.nonterminal nt : Symbol Unit Pow2NT) ∉ s) →
        ∃ n : ℕ, s = List.replicate (2 ^ n) (.terminal ()) := by
      intro s hs hno
      cases hs with
      | init => exact absurd (by simp) (hno .S)
      | ready _ => exact absurd (by simp) (hno .Lready)
      | dbl _ _ _ => exact absurd (by simp) (hno .Lwait)
      | ret _ _ _ => exact absurd (by simp) (hno .Lwait)
      | clean _ _ _ => exact absurd (by simp) (hno .C)
      | done n => exact ⟨n, rfl⟩
    obtain ⟨n, hEq⟩ := hinv_done _ hinv hnoNT
    refine ⟨n, ?_⟩
    have hlen := congrArg List.length hEq
    simp only [List.length_map, List.length_replicate] at hlen
    exact List.eq_replicate_iff.mpr ⟨hlen, fun x _ ↦ by cases x; rfl⟩
  · rintro ⟨n, rfl⟩
    have hstep : ∀ {r : Type0Rule Unit Pow2NT} {p q : List (Symbol Unit Pow2NT)},
        r ∈ pow2Rules → pow2Grammar.Produces (p ++ r.lhs ++ q) (p ++ r.rhs ++ q) :=
      fun hr ↦ Type0Grammar.produces_iff.mpr
        ⟨_, (mem_pow2RulesFinset_iff _).mpr hr, Type0Rule.rewrites_iff.mpr ⟨_, _, rfl, rfl⟩⟩
    have hD_sweep : ∀ (m k : ℕ),
        pow2Grammar.Derives
          ([.nonterminal .Lwait] ++ List.replicate (2 * k) (.terminal ()) ++
            [.nonterminal .D] ++ List.replicate m (.terminal ()) ++ [.nonterminal .R])
          ([.nonterminal .Lwait] ++ List.replicate (2 * (k + m)) (.terminal ()) ++
            [.nonterminal .D, .nonterminal .R]) := by
      intro m
      induction m with
      | zero => intro k; simp [Relation.ReflTransGen.refl]
      | succ m ih =>
        intro k
        have h1 : pow2Grammar.Produces
            ([.nonterminal .Lwait] ++ List.replicate (2 * k) (.terminal ()) ++
              [.nonterminal .D] ++ List.replicate (m + 1) (.terminal ()) ++ [.nonterminal .R])
            ([.nonterminal .Lwait] ++ List.replicate (2 * (k + 1)) (.terminal ()) ++
              [.nonterminal .D] ++ List.replicate m (.terminal ()) ++ [.nonterminal .R]) := by
          have hp := hstep (r := ⟨[.nonterminal .D, .terminal ()],
            [.terminal (), .terminal (), .nonterminal .D], ⟨.D, by simp⟩⟩)
            (p := [.nonterminal .Lwait] ++ List.replicate (2 * k) (.terminal ()))
            (q := List.replicate m (.terminal ()) ++ [.nonterminal .R]) (by simp [pow2Rules])
          have hrep : List.replicate (2 * k) (Symbol.terminal (N := Pow2NT) ()) ++
              [.terminal (), .terminal ()] = List.replicate (2 * (k + 1)) (.terminal ()) := by
            have : 2 * (k + 1) = 2 * k + 2 := by omega
            rw [this, ← List.replicate_append_replicate]
            rfl
          rw [← hrep]
          simpa [List.replicate_succ, List.append_assoc] using hp
        have h2 := ih (k + 1)
        have hkm : k + 1 + m = k + (m + 1) := by omega
        rw [hkm] at h2
        exact Relation.ReflTransGen.head h1 h2
    have hB_sweep : ∀ (k m : ℕ),
        pow2Grammar.Derives
          ([.nonterminal .Lwait] ++ List.replicate k (.terminal ()) ++
            [.nonterminal .B] ++ List.replicate m (.terminal ()) ++ [.nonterminal .R])
          ([.nonterminal .Lwait, .nonterminal .B] ++
            List.replicate (k + m) (.terminal ()) ++ [.nonterminal .R]) := by
      intro k
      induction k with
      | zero => intro m; simp [Relation.ReflTransGen.refl]
      | succ k ih =>
        intro m
        have h1 : pow2Grammar.Produces
            ([.nonterminal .Lwait] ++ List.replicate (k + 1) (.terminal ()) ++
              [.nonterminal .B] ++ List.replicate m (.terminal ()) ++ [.nonterminal .R])
            ([.nonterminal .Lwait] ++ List.replicate k (.terminal ()) ++
              [.nonterminal .B] ++ List.replicate (m + 1) (.terminal ()) ++ [.nonterminal .R]) := by
          have hp := hstep (r := ⟨[.terminal (), .nonterminal .B],
            [.nonterminal .B, .terminal ()], ⟨.B, by simp⟩⟩)
            (p := [.nonterminal .Lwait] ++ List.replicate k (.terminal ()))
            (q := List.replicate m (.terminal ()) ++ [.nonterminal .R]) (by simp [pow2Rules])
          rw [List.replicate_succ' (n := k), List.replicate_succ (n := m)]
          simpa [List.append_assoc] using hp
        have h2 := ih (m + 1)
        have hkm : k + (m + 1) = (k + 1) + m := by omega
        rw [hkm] at h2
        exact Relation.ReflTransGen.head h1 h2
    have hReady : ∀ n : ℕ,
        pow2Grammar.Derives [.nonterminal .S]
          ([.nonterminal .Lready] ++ List.replicate (2 ^ n) (.terminal ()) ++
            [.nonterminal .R]) := by
      intro n
      induction n with
      | zero =>
        exact Relation.ReflTransGen.single (by
          simpa using hstep (r := ⟨[.nonterminal .S],
            [.nonterminal .Lready, .terminal (), .nonterminal .R], ⟨.S, by simp⟩⟩)
            (p := []) (q := []) (by simp [pow2Rules]))
      | succ n ih =>
        have hstart : pow2Grammar.Produces
            ([.nonterminal .Lready] ++ List.replicate (2 ^ n) (.terminal ()) ++ [.nonterminal .R])
            ([.nonterminal .Lwait] ++ List.replicate (2 * 0) (.terminal ()) ++
              [.nonterminal .D] ++ List.replicate (2 ^ n) (.terminal ()) ++ [.nonterminal .R]) := by
          simpa [List.append_assoc] using hstep
            (r := ⟨[.nonterminal .Lready], [.nonterminal .Lwait, .nonterminal .D],
              ⟨.Lready, by simp⟩⟩)
            (p := []) (q := List.replicate (2 ^ n) (.terminal ()) ++ [.nonterminal .R])
            (by simp [pow2Rules])
        have hd1 := hD_sweep (2 ^ n) 0
        have hpow : 2 * (0 + 2 ^ n) = 2 ^ (n + 1) := by
          rw [Nat.zero_add, Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hd1
        have hturn : pow2Grammar.Produces
            ([.nonterminal .Lwait] ++ List.replicate (2 ^ (n + 1)) (.terminal ()) ++
              [.nonterminal .D, .nonterminal .R])
            ([.nonterminal .Lwait] ++ List.replicate (2 ^ (n + 1)) (.terminal ()) ++
              [.nonterminal .B] ++ List.replicate 0 (.terminal ()) ++ [.nonterminal .R]) := by
          have hp := hstep
            (r := ⟨[.nonterminal .D, .nonterminal .R], [.nonterminal .B, .nonterminal .R],
              ⟨.D, by simp⟩⟩)
            (p := [.nonterminal .Lwait] ++ List.replicate (2 ^ (n + 1)) (.terminal ()))
            (q := []) (by simp [pow2Rules])
          simpa [List.append_assoc] using hp
        have hb1 := hB_sweep (2 ^ (n + 1)) 0
        simp only [Nat.add_zero] at hb1
        have hfin : pow2Grammar.Produces
            ([.nonterminal .Lwait, .nonterminal .B] ++
              List.replicate (2 ^ (n + 1)) (.terminal ()) ++ [.nonterminal .R])
            ([.nonterminal .Lready] ++ List.replicate (2 ^ (n + 1)) (.terminal ()) ++
              [.nonterminal .R]) := by
          simpa [List.append_assoc] using hstep
            (r := ⟨[.nonterminal .Lwait, .nonterminal .B], [.nonterminal .Lready],
              ⟨.Lwait, by simp⟩⟩)
            (p := []) (q := List.replicate (2 ^ (n + 1)) (.terminal ()) ++ [.nonterminal .R])
            (by simp [pow2Rules])
        exact (((ih.tail hstart).trans hd1).tail hturn).trans (hb1.tail hfin)
    have hC_sweep : ∀ (m k : ℕ),
        pow2Grammar.Derives
          (List.replicate k (.terminal ()) ++ [.nonterminal .C] ++
            List.replicate m (.terminal ()) ++ [.nonterminal .R])
          (List.replicate (k + m) (.terminal ())) := by
      intro m
      induction m with
      | zero =>
        intro k
        exact Relation.ReflTransGen.single (by
          simpa [List.append_assoc] using hstep
            (r := ⟨[.nonterminal .C, .nonterminal .R], [], ⟨.C, by simp⟩⟩)
            (p := List.replicate k (.terminal ())) (q := []) (by simp [pow2Rules]))
      | succ m ih =>
        intro k
        have h1 : pow2Grammar.Produces
            (List.replicate k (.terminal ()) ++ [.nonterminal .C] ++
              List.replicate (m + 1) (.terminal ()) ++ [.nonterminal .R])
            (List.replicate (k + 1) (.terminal ()) ++ [.nonterminal .C] ++
              List.replicate m (.terminal ()) ++ [.nonterminal .R]) := by
          rw [List.replicate_succ (n := m), List.replicate_succ' (n := k)]
          simpa [List.append_assoc] using hstep
            (r := ⟨[.nonterminal .C, .terminal ()], [.terminal (), .nonterminal .C],
              ⟨.C, by simp⟩⟩)
            (p := List.replicate k (.terminal ()))
            (q := List.replicate m (.terminal ()) ++ [.nonterminal .R])
            (by simp [pow2Rules])
        have h2 := ih (k + 1)
        have hkm : k + 1 + m = k + (m + 1) := by omega
        rw [hkm] at h2
        exact Relation.ReflTransGen.head h1 h2
    have htoC : pow2Grammar.Produces
        ([.nonterminal .Lready] ++ List.replicate (2 ^ n) (.terminal ()) ++ [.nonterminal .R])
        (List.replicate 0 (.terminal ()) ++ [.nonterminal .C] ++
          List.replicate (2 ^ n) (.terminal ()) ++ [.nonterminal .R]) := by
      have hp := hstep
        (r := ⟨[.nonterminal .Lready], [.nonterminal .C], ⟨.Lready, by simp⟩⟩)
        (p := []) (q := List.replicate (2 ^ n) (.terminal ()) ++ [.nonterminal .R])
        (by simp [pow2Rules])
      simpa [List.append_assoc] using hp
    have hfin := ((hReady n).tail htoC).trans (hC_sweep (2 ^ n) 0)
    rw [List.map_replicate]
    simpa [Nat.zero_add] using hfin

/-- `pow2Language` is recursively enumerable (`pow2Language ∈ RE`). -/
theorem pow2Language_isType0 : IsType0 pow2Language :=
  isType0_iff.mpr ⟨pow2Grammar, pow2Grammar_language⟩

/-- No bounded-gap language can equal `pow2Language`. -/
private theorem not_bounded_gap_pow2Language {L : Language Unit}
    (hpump : ∃ B : ℕ, 1 ≤ B ∧
      ∀ x ∈ L, B < x.length → ∃ y ∈ L, x.length < y.length ∧ y.length ≤ x.length + B) :
    L ≠ pow2Language := by
  rintro rfl
  obtain ⟨B, _, hP⟩ := hpump
  have hltB : B < 2 ^ B := Nat.lt_two_pow_self
  have hx : List.replicate (2 ^ B) () ∈ pow2Language := ⟨B, rfl⟩
  have hlenx : B < (List.replicate (2 ^ B) ()).length := by simpa using hltB
  obtain ⟨y, ⟨k, rfl⟩, hgt, hle⟩ := hP _ hx hlenx
  simp only [List.length_replicate] at hgt hle
  have hlt2 : 2 ^ k < 2 ^ (B + 1) := by
    rw [Nat.pow_succ]
    omega
  have hk1 : B < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
  have hk2 : k < B + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
  omega

/-- For *every* context-free grammar `G` and *every* control language `R` (not even assumed
regular), `_c L(G, R) ≠ pow2Language`. -/
theorem conclusiveLanguageOf_ne_pow2Language (G : ContextFreeGrammar Unit)
    (R : Language (Symbol Unit G.NT)) :
    conclusiveLanguageOf G R ≠ pow2Language :=
  not_bounded_gap_pow2Language (conclusiveLanguageOf_pumping G R)

/-- For *every* context-free grammar `G` and *every* control language `R`,
`_{sc} L(G, R) ≠ pow2Language`. -/
theorem shortConclusiveLanguageOf_ne_pow2Language (G : ContextFreeGrammar Unit)
    (R : Language (Symbol Unit G.NT)) :
    shortConclusiveLanguageOf G R ≠ pow2Language :=
  not_bounded_gap_pow2Language (shortConclusiveLanguageOf_pumping G R)

/-- `pow2Language ∉ CTC`. -/
theorem not_isCTC_pow2Language : ¬ IsCTC pow2Language := by
  rw [isCTC_iff]
  rintro ⟨H, hH⟩
  exact not_bounded_gap_pow2Language H.conclusiveLanguage_pumping hH

/-- `pow2Language ∉ sCTC`. -/
theorem not_isShortCTC_pow2Language : ¬ IsShortCTC pow2Language := by
  rw [isShortCTC_iff]
  rintro ⟨H, hH⟩
  exact not_bounded_gap_pow2Language H.shortConclusiveLanguage_pumping hH

/-! ### Disproofs of Theorem 3.2, Corollary 3.3, and Theorem 3.5 -/

/-- Disproof of Theorem 3.2 (`th:eq`, `main.tex:337-340`): not every recursively enumerable
language is generated as `_c L(H)` by a CTCG `H` with `R ∈ EUFREG` (in fact even without the
`EUFREG` restriction). -/
theorem not_theorem_eq :
    ¬ (∀ L : Language Unit, IsType0 L →
      ∃ H : TreeControlledGrammar Unit,
        IsExtendedUnionFreeRegular H.R ∧ H.conclusiveLanguage = L) := by
  intro hall
  obtain ⟨H, -, hH⟩ := hall pow2Language pow2Language_isType0
  exact not_isCTC_pow2Language (isCTC_iff.mpr ⟨H, hH⟩)

/-- Disproof of Corollary 3.3 (`cor:lcsc`, `main.tex:564-566`) for `CTC = RE`. -/
theorem not_corollary_lcsc_ctc :
    ¬ (∀ L : Language Unit, IsCTC L ↔ IsType0 L) := by
  intro hiff
  exact not_isCTC_pow2Language ((hiff pow2Language).mpr pow2Language_isType0)

/-- Disproof of Corollary 3.3 (`cor:lcsc`, `main.tex:564-566`) for `sCTC = RE`. -/
theorem not_corollary_lcsc_shortCTC :
    ¬ (∀ L : Language Unit, IsShortCTC L ↔ IsType0 L) := by
  intro hiff
  exact not_isShortCTC_pow2Language ((hiff pow2Language).mpr pow2Language_isType0)

/-- Disproof of Theorem 3.5 (`lemma:complexity`, `main.tex:586-589`): not every recursively
enumerable language is generated by a CTCG controlled by a union-free regular language with
total nonterminal complexity `≤ 7`. -/
theorem not_theorem_complexity :
    ¬ (∀ L : Language Unit, IsType0 L →
      ∃ (H : TreeControlledGrammar Unit)
        (GR : ContextFreeGrammar (Symbol Unit H.G.NT)),
        IsUnionFreeRegular H.R ∧
        ContextFreeGrammar.IsRightLinear GR ∧
        GR.language = H.R ∧
        H.conclusiveLanguage = L ∧
        ∃ (_ : Fintype H.G.NT) (_ : Fintype GR.NT),
          Fintype.card H.G.NT + Fintype.card GR.NT ≤ 7) := by
  intro hall
  obtain ⟨H, -, -, -, -, hH, -⟩ := hall pow2Language pow2Language_isType0
  exact not_isCTC_pow2Language (isCTC_iff.mpr ⟨H, hH⟩)

/-! ### Direct Counterexample to the Paper's Construction (`main.tex:348-368`) -/

/-- Minimal third-Geffert-normal-form type-0 grammar `Q` for `{[()]}` with rules
`S → A B S ()`, `S → S'`, `S' → B B A`, and `A B B B A → ε`. -/
noncomputable def singletonGeffertGrammar : Type0Grammar Unit :=
  mkGeffertGrammar [([false], ())] [] [([], [false])]

/-- `singletonGeffertGrammar` is in the third Geffert normal form. -/
theorem singletonGeffertGrammar_isThirdGeffertNormalForm :
    IsThirdGeffertNormalForm singletonGeffertGrammar :=
  mkGeffertGrammar_isThirdGeffertNormalForm _ _ _

/-- `singletonGeffertGrammar` generates exactly `{[()]}` (so `[(), ()] ∉ L(Q)`). -/
theorem singletonGeffertGrammar_language :
    singletonGeffertGrammar.language = {[()]} := by
  ext w
  rw [singletonGeffertGrammar, mem_mkGeffertGrammar_language_iff]
  change (∃ us ms e, _) ↔ w = [()]
  constructor
  · rintro ⟨us, ms, e, he, htw, hms, hbits⟩
    simp only [List.mem_singleton] at he
    subst he
    have hms_nil : ms = [] := by
      cases ms with
      | nil => rfl
      | cons m _ => exact absurd (hms m List.mem_cons_self) (by simp)
    subst hms_nil
    simp only [List.map_nil, List.flatten_nil, List.append_nil, List.nil_append] at hbits
    have hus_len : us.flatten.length = 1 := congrArg List.length hbits
    have hus_all : ∀ u ∈ us, u = [false] := by
      have hgen : ∀ {xs : List (List Bool)} {ys : List Unit},
          List.Forall₂ (fun u a ↦ (u, a) ∈ ([([false], ())] : List (List Bool × Unit))) xs ys →
          ∀ u ∈ xs, u = [false] := by
        intro xs ys hxy u hu
        induction hxy with
        | nil => cases hu
        | cons hab _ ih =>
          rcases List.mem_cons.mp hu with rfl | hu'
          · simp only [List.mem_singleton, Prod.mk.injEq] at hab
            exact hab.1
          · exact ih hu'
      exact hgen htw
    have hflat_len : us.flatten.length = us.length := by
      have hlen : ∀ (xs : List (List Bool)),
          (∀ u ∈ xs, u = [false]) → xs.flatten.length = xs.length := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons u us' ih =>
          have hu := hxs u List.mem_cons_self
          rw [List.flatten_cons, List.length_append, hu, List.length_singleton,
            ih (fun z hz ↦ hxs z (List.mem_cons_of_mem u hz))]
          simp only [List.length_cons]
          omega
      exact hlen us hus_all
    have hw_len : w.length = 1 := by
      have := htw.length_eq
      simp only [List.length_reverse] at this
      omega
    cases w with
    | nil => simp at hw_len
    | cons a tl =>
      cases tl with
      | cons _ _ => simp at hw_len
      | nil => cases a; rfl
  · rintro rfl
    exact ⟨[[false]], [], ([], [false]), by simp, .cons (by simp) .nil, by simp, by simp⟩

/-- Underlying CFG of the paper's Construction (`main.tex:348-355`, with the line-351 `P_Gen`
omission of `S → uSa` repaired) applied to `singletonGeffertGrammar`. -/
abbrev paperConstructionCFG : ContextFreeGrammar Unit where
  NT := PaperNG
  initial := .S
  rules :=
    { ⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .S, .terminal ()]⟩,
      ⟨.S, [.nonterminal .S']⟩,
      ⟨.S', [.nonterminal .Abar, .nonterminal .Bbar, .nonterminal .Bbar, .nonterminal .Bbar,
        .nonterminal .Abar, .nonterminal .B, .nonterminal .B, .nonterminal .A]⟩,
      ⟨.A, [.nonterminal .A]⟩,
      ⟨.B, [.nonterminal .B]⟩,
      ⟨.A, [.nonterminal .Abar]⟩,
      ⟨.B, [.nonterminal .Bbar]⟩,
      ⟨.Abar, []⟩,
      ⟨.Bbar, []⟩ }

/-- Symbol subset `N_Q = {S, S', A, B}` inside `Symbol Unit PaperNG`. -/
def paperNQSyms : Set (Symbol Unit PaperNG) :=
  {.nonterminal .S, .nonterminal .S', .nonterminal .A, .nonterminal .B}

/-- The marked word `ĀB̄B̄B̄Ā` embedded into `Symbol Unit PaperNG`. -/
abbrev abbbaSym : List (Symbol Unit PaperNG) :=
  [.nonterminal .Abar, .nonterminal .Bbar, .nonterminal .Bbar, .nonterminal .Bbar,
    .nonterminal .Abar]

/-- Control language `R = N_Q* R_2* R_3*` from Construction (`main.tex:358-364`). -/
def paperConstructionR : Language (Symbol Unit PaperNG) :=
  let nqStar : Language (Symbol Unit PaperNG) := (letterSet paperNQSyms)∗
  let r2 : Language (Symbol Unit PaperNG) := {[.nonterminal .S']} * nqStar
  let r3 : Language (Symbol Unit PaperNG) := {abbbaSym} * nqStar
  nqStar * (r2∗) * (r3∗)

/-- `paperConstructionR` is an extended union-free regular language (`EUFREG`). -/
theorem paperConstructionR_isExtendedUnionFreeRegular :
    IsExtendedUnionFreeRegular paperConstructionR := by
  have hnq : IsExtendedUnionFreeRegular ((letterSet paperNQSyms)∗) := .kstar (.subset _)
  have hs' : IsExtendedUnionFreeRegular ({[.nonterminal .S']} : Language (Symbol Unit PaperNG)) :=
    (IsUnionFreeRegular.char _).isExtendedUnionFreeRegular
  have hab : IsExtendedUnionFreeRegular ({abbbaSym} : Language (Symbol Unit PaperNG)) :=
    (IsUnionFreeRegular.singleton abbbaSym).isExtendedUnionFreeRegular
  exact .mul (.mul hnq (.kstar (.mul hs' hnq))) (.kstar (.mul hab hnq))

/-- Union-free control language `R̂` from `main.tex:571` embedded into `Symbol Unit PaperNG`. -/
def paperConstructionRHat : Language (Symbol Unit PaperNG) :=
  let base : Language (Symbol Unit PaperNG) :=
    ({[.nonterminal .A]}∗) * ({[.nonterminal .B]}∗) * ({[.nonterminal .S']}∗)
  (base∗) * (({abbbaSym}∗) * (base∗))∗

/-- `paperConstructionRHat` is a union-free regular language (`UFREG`). -/
theorem paperConstructionRHat_isUnionFreeRegular :
    IsUnionFreeRegular paperConstructionRHat := by
  have hbase : IsUnionFreeRegular
      (({[.nonterminal .A]} : Language (Symbol Unit PaperNG))∗ *
        ({[.nonterminal .B]}∗) * ({[.nonterminal .S']}∗)) :=
    .mul (.mul (.kstar (.char _)) (.kstar (.char _))) (.kstar (.char _))
  exact .mul (.kstar hbase) (.kstar (.mul (.kstar (.singleton abbbaSym)) (.kstar hbase)))

/-- The CTCG `H = (paperConstructionCFG, paperConstructionR)` produced by the paper's
Construction on `singletonGeffertGrammar`. -/
def paperConstructionCTCG : TreeControlledGrammar Unit where
  G := paperConstructionCFG
  R := paperConstructionR
  isRegular_R := paperConstructionR_isExtendedUnionFreeRegular.isRegular

/-- Explicit 6-level derivation tree in `paperConstructionCFG` with frontier `[(), ()]`,
`generativeDepth = 2`, `depth = 6` (`IsLongConclusion`), erasing the first `A B` during the
unregulated generative phase (`levels ≤ 2`) so every conclusive level `3, 4, 5, 6` lies in
both `paperConstructionR` and `paperConstructionRHat`. -/
def constructionCounterexampleTree :
    DerivationTree paperConstructionCFG (.nonterminal .S) :=
  let tA_erase : DerivationTree paperConstructionCFG (.nonterminal .A) :=
    .node (G := paperConstructionCFG) .A (by simp) (by simp [paperConstructionCFG])
      (.cons (.nodeEps (G := paperConstructionCFG) .Abar (by simp [paperConstructionCFG])) .nil)
  let tB_erase : DerivationTree paperConstructionCFG (.nonterminal .B) :=
    .node (G := paperConstructionCFG) .B (by simp) (by simp [paperConstructionCFG])
      (.cons (.nodeEps (G := paperConstructionCFG) .Bbar (by simp [paperConstructionCFG])) .nil)
  let tA_prop2 : DerivationTree paperConstructionCFG (.nonterminal .A) :=
    .node (G := paperConstructionCFG) .A (by simp) (by simp [paperConstructionCFG])
      (.cons (.node (G := paperConstructionCFG) .A (by simp) (by simp [paperConstructionCFG])
        (.cons tA_erase .nil)) .nil)
  let tB_prop2 : DerivationTree paperConstructionCFG (.nonterminal .B) :=
    .node (G := paperConstructionCFG) .B (by simp) (by simp [paperConstructionCFG])
      (.cons (.node (G := paperConstructionCFG) .B (by simp) (by simp [paperConstructionCFG])
        (.cons tB_erase .nil)) .nil)
  let tAbar : DerivationTree paperConstructionCFG (.nonterminal .Abar) :=
    .nodeEps (G := paperConstructionCFG) .Abar (by simp [paperConstructionCFG])
  let tBbar : DerivationTree paperConstructionCFG (.nonterminal .Bbar) :=
    .nodeEps (G := paperConstructionCFG) .Bbar (by simp [paperConstructionCFG])
  let tS' : DerivationTree paperConstructionCFG (.nonterminal .S') :=
    .node (G := paperConstructionCFG) .S' (by simp) (by simp [paperConstructionCFG])
      (.cons tAbar (.cons tBbar (.cons tBbar (.cons tBbar (.cons tAbar
        (.cons tB_erase (.cons tB_erase (.cons tA_erase .nil))))))))
  let tS_inner : DerivationTree paperConstructionCFG (.nonterminal .S) :=
    .node (G := paperConstructionCFG) .S (by simp) (by simp [paperConstructionCFG])
      (.cons tS' .nil)
  let tS_mid : DerivationTree paperConstructionCFG (.nonterminal .S) :=
    .node (G := paperConstructionCFG) .S (by simp) (by simp [paperConstructionCFG])
      (.cons tA_prop2 (.cons tB_prop2 (.cons tS_inner (.cons (.term ()) .nil))))
  .node (G := paperConstructionCFG) .S (by simp) (by simp [paperConstructionCFG])
    (.cons tA_erase (.cons tB_erase (.cons tS_mid (.cons (.term ()) .nil))))

/-- Helper: flattening singleton lists recovers the original list. -/
private theorem flatten_map_singleton' {α : Type*} (w : List α) :
    (w.map (fun s ↦ [s])).flatten = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Helper: words whose letters all belong to `paperNQSyms` lie in `(letterSet paperNQSyms)∗`. -/
private theorem mem_nqStar_of_forall {w : List (Symbol Unit PaperNG)}
    (hw : ∀ s ∈ w, s ∈ paperNQSyms) :
    w ∈ (letterSet paperNQSyms)∗ := by
  refine Language.mem_kstar.mpr
    ⟨w.map (fun s ↦ [s]), (flatten_map_singleton' w).symm, fun y hy ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
  exact mem_letterSet.mpr ⟨s, hw s hs, rfl⟩

/-- Helper: single symbol `x ∈ {A, B, S'}` lies in the `base` factor of `paperConstructionRHat`. -/
private theorem mem_rHatBase_single {x : Symbol Unit PaperNG}
    (hx : x = .nonterminal .A ∨ x = .nonterminal .B ∨ x = .nonterminal .S') :
    [x] ∈ (({[.nonterminal .A]} : Language (Symbol Unit PaperNG))∗ *
      ({[.nonterminal .B]}∗) * ({[.nonterminal .S']}∗)) := by
  rcases hx with rfl | rfl | rfl
  · refine Language.mem_mul.mpr ⟨[.nonterminal .A], ?_, [], Language.nil_mem_kstar _, by simp⟩
    refine Language.mem_mul.mpr ⟨[.nonterminal .A], ?_, [], Language.nil_mem_kstar _, by simp⟩
    exact Language.mem_kstar.mpr ⟨[[.nonterminal .A]], by simp, by simp⟩
  · refine Language.mem_mul.mpr ⟨[.nonterminal .B], ?_, [], Language.nil_mem_kstar _, by simp⟩
    refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [.nonterminal .B], ?_, by simp⟩
    exact Language.mem_kstar.mpr ⟨[[.nonterminal .B]], by simp, by simp⟩
  · refine Language.mem_mul.mpr ⟨[], ?_, [.nonterminal .S'], ?_, by simp⟩
    · exact Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [], Language.nil_mem_kstar _, rfl⟩
    · exact Language.mem_kstar.mpr ⟨[[.nonterminal .S']], by simp, by simp⟩

/-- Helper: any word over `{A, B, S'}` lies in `base∗`. -/
private theorem mem_rHatBaseStar_of_forall {w : List (Symbol Unit PaperNG)}
    (hw : ∀ s ∈ w, s = .nonterminal .A ∨ s = .nonterminal .B ∨ s = .nonterminal .S') :
    w ∈ (({[.nonterminal .A]} : Language (Symbol Unit PaperNG))∗ *
      ({[.nonterminal .B]}∗) * ({[.nonterminal .S']}∗))∗ := by
  refine Language.mem_kstar.mpr
    ⟨w.map (fun s ↦ [s]), (flatten_map_singleton' w).symm, fun y hy ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
  exact mem_rHatBase_single (hw s hs)

/-- Concrete counterexample to the paper's Construction (`main.tex:348-368`, Theorem 3.2 &
Theorem 3.5): on the third-Geffert-normal-form grammar `singletonGeffertGrammar` for `{[()]}`,
the spurious word `[(), ()]` is accepted by the constructed CTCG with a long conclusion under
both `R` (`EUFREG`) and `R̂` (`UFREG`). -/
theorem paperConstruction_counterexample :
    [(), ()] ∉ singletonGeffertGrammar.language ∧
    [(), ()] ∈ paperConstructionCTCG.longConclusiveLanguage ∧
    [(), ()] ∈ paperConstructionCTCG.conclusiveLanguage ∧
    [(), ()] ∈ conclusiveLanguageOf paperConstructionCFG paperConstructionRHat ∧
    paperConstructionCTCG.conclusiveLanguage ≠ singletonGeffertGrammar.language := by
  have hfront : constructionCounterexampleTree.frontier = [(), ()] := by
    simp only [constructionCounterexampleTree, DerivationTree.frontier_node,
      DerivationTree.frontier_nodeEps, DerivationTree.frontier_term,
      DerivationForest.frontier_cons, DerivationForest.frontier_nil,
      List.nil_append, List.append_nil, List.cons_append]
  have hgen : constructionCounterexampleTree.generativeDepth = 2 := by
    simp only [constructionCounterexampleTree, DerivationTree.generativeDepth_node,
      DerivationTree.generativeDepth_term,
      DerivationTree.hasTerminal_node, DerivationTree.hasTerminal_nodeEps,
      DerivationTree.hasTerminal_term, DerivationForest.hasTerminal_cons,
      DerivationForest.hasTerminal_nil, DerivationForest.generativeDepth_cons,
      Bool.or_false, Bool.or_true, ↓reduceIte]
    rfl
  have hdep : constructionCounterexampleTree.depth = 6 := by
    simp only [constructionCounterexampleTree, DerivationTree.depth_node,
      DerivationTree.depth_nodeEps, DerivationTree.depth_term, DerivationForest.depth_cons,
      DerivationForest.depth_nil, Nat.max_zero, max_self]
    rfl
  have hlong : constructionCounterexampleTree.IsLongConclusion := by
    rw [DerivationTree.isLongConclusion_iff, DerivationTree.conclusiveDepth_eq, hgen, hdep]
    omega
  have hl3 : constructionCounterexampleTree.level 3 =
      [.nonterminal .A, .nonterminal .B, .nonterminal .S'] := by
    simp only [constructionCounterexampleTree, DerivationTree.level_node_succ,
      DerivationTree.level_node_zero, DerivationTree.level_nodeEps_succ,
      DerivationTree.level_term_succ, DerivationForest.level_cons, DerivationForest.level_nil,
      List.nil_append, List.append_nil, List.cons_append]
  have hl4 : constructionCounterexampleTree.level 4 =
      [.nonterminal .A, .nonterminal .B] ++ abbbaSym ++
        [.nonterminal .B, .nonterminal .B, .nonterminal .A] := by
    simp only [constructionCounterexampleTree, abbbaSym, DerivationTree.level_node_succ,
      DerivationTree.level_node_zero, DerivationTree.level_nodeEps_succ,
      DerivationTree.level_nodeEps_zero, DerivationTree.level_term_succ,
      DerivationForest.level_cons, DerivationForest.level_nil,
      List.nil_append, List.append_nil, List.cons_append]
  have hl5 : constructionCounterexampleTree.level 5 = abbbaSym := by
    simp only [constructionCounterexampleTree, abbbaSym, DerivationTree.level_node_succ,
      DerivationTree.level_nodeEps_succ, DerivationTree.level_nodeEps_zero,
      DerivationTree.level_term_succ, DerivationForest.level_cons, DerivationForest.level_nil,
      List.nil_append, List.append_nil, List.cons_append]
  have hl6 : constructionCounterexampleTree.level 6 = [] := by
    simp only [constructionCounterexampleTree, DerivationTree.level_node_succ,
      DerivationTree.level_nodeEps_succ, DerivationTree.level_term_succ,
      DerivationForest.level_cons, DerivationForest.level_nil, List.append_nil]
  have hccR : ConclusiveCondition paperConstructionR constructionCounterexampleTree := by
    rw [conclusiveCondition_iff]
    intro i hi hd
    rw [hgen] at hi; rw [hdep] at hd
    have hcases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [hl3]
      refine Language.mem_mul.mpr ⟨[.nonterminal .A, .nonterminal .B, .nonterminal .S'],
        ?_, [], Language.nil_mem_kstar _, by simp⟩
      refine Language.mem_mul.mpr ⟨[.nonterminal .A, .nonterminal .B],
        mem_nqStar_of_forall (by simp [paperNQSyms]), [.nonterminal .S'], ?_, by simp⟩
      refine Language.mem_kstar.mpr ⟨[[.nonterminal .S']], by simp, fun y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      exact Language.mem_mul.mpr ⟨[.nonterminal .S'], rfl, [], Language.nil_mem_kstar _, by simp⟩
    · rw [hl4]
      refine Language.mem_mul.mpr ⟨[.nonterminal .A, .nonterminal .B], ?_,
        abbbaSym ++ [.nonterminal .B, .nonterminal .B, .nonterminal .A], ?_, by simp⟩
      · exact Language.mem_mul.mpr ⟨[.nonterminal .A, .nonterminal .B],
          mem_nqStar_of_forall (by simp [paperNQSyms]), [], Language.nil_mem_kstar _, by simp⟩
      · refine Language.mem_kstar.mpr
          ⟨[abbbaSym ++ [.nonterminal .B, .nonterminal .B, .nonterminal .A]], by simp,
            fun y hy ↦ ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        exact Language.mem_mul.mpr ⟨abbbaSym, rfl,
          [.nonterminal .B, .nonterminal .B, .nonterminal .A],
          mem_nqStar_of_forall (by simp [paperNQSyms]), rfl⟩
    · rw [hl5]
      refine Language.mem_mul.mpr ⟨[], ?_, abbbaSym, ?_, by simp⟩
      · exact Language.mem_mul.mpr
          ⟨[], Language.nil_mem_kstar _, [], Language.nil_mem_kstar _, rfl⟩
      · refine Language.mem_kstar.mpr ⟨[abbbaSym], by simp, fun y hy ↦ ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        exact Language.mem_mul.mpr ⟨abbbaSym, rfl, [], Language.nil_mem_kstar _, by simp⟩
    · rw [hl6]
      exact Language.mem_mul.mpr ⟨[],
        Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [], Language.nil_mem_kstar _, rfl⟩,
        [], Language.nil_mem_kstar _, rfl⟩
  have hccRHat : ConclusiveCondition paperConstructionRHat constructionCounterexampleTree := by
    rw [conclusiveCondition_iff]
    intro i hi hd
    rw [hgen] at hi; rw [hdep] at hd
    have hcases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [hl3]
      exact Language.mem_mul.mpr ⟨[.nonterminal .A, .nonterminal .B, .nonterminal .S'],
        mem_rHatBaseStar_of_forall (by simp), [], Language.nil_mem_kstar _, by simp⟩
    · rw [hl4]
      refine Language.mem_mul.mpr ⟨[.nonterminal .A, .nonterminal .B],
        mem_rHatBaseStar_of_forall (by simp),
        abbbaSym ++ [.nonterminal .B, .nonterminal .B, .nonterminal .A], ?_, by simp⟩
      refine Language.mem_kstar.mpr
        ⟨[abbbaSym ++ [.nonterminal .B, .nonterminal .B, .nonterminal .A]], by simp,
          fun y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      exact Language.mem_mul.mpr ⟨abbbaSym,
        Language.mem_kstar.mpr ⟨[abbbaSym], by simp, by simp⟩,
        [.nonterminal .B, .nonterminal .B, .nonterminal .A],
        mem_rHatBaseStar_of_forall (by simp), rfl⟩
    · rw [hl5]
      refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, abbbaSym, ?_, by simp⟩
      refine Language.mem_kstar.mpr ⟨[abbbaSym], by simp, fun y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      exact Language.mem_mul.mpr ⟨abbbaSym,
        Language.mem_kstar.mpr ⟨[abbbaSym], by simp, by simp⟩, [], Language.nil_mem_kstar _,
        by simp⟩
    · rw [hl6]
      exact Language.mem_mul.mpr
        ⟨[], Language.nil_mem_kstar _, [], Language.nil_mem_kstar _, rfl⟩
  have hnot : [(), ()] ∉ singletonGeffertGrammar.language := by
    rw [singletonGeffertGrammar_language]
    simp
  have hmem_lc : [(), ()] ∈ paperConstructionCTCG.longConclusiveLanguage :=
    mem_longConclusiveLanguage_iff.mpr ⟨constructionCounterexampleTree, hfront, hlong, hccR⟩
  have hmem_c : [(), ()] ∈ paperConstructionCTCG.conclusiveLanguage :=
    longConclusiveLanguage_le_conclusiveLanguage paperConstructionCTCG hmem_lc
  have hmem_rhat : [(), ()] ∈ conclusiveLanguageOf paperConstructionCFG paperConstructionRHat :=
    mem_conclusiveLanguageOf_iff.mpr ⟨constructionCounterexampleTree, hfront, hccRHat⟩
  refine ⟨hnot, hmem_lc, hmem_c, hmem_rhat, fun hEq ↦ hnot (hEq ▸ hmem_c)⟩

/-! ### Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness demonstrating that all core definitions and predicates of
`arXiv:2208.14728` (`IsUnionFreeRegular`, `IsExtendedUnionFreeRegular`, `IsType0`,
`IsThirdGeffertNormalForm`, `ContextFreeGrammar.IsRightLinear`, `TreeControlledGrammar`,
`IsCTC`, `IsShortCTC`, `IsLongCTC`) are jointly inhabited on non-degenerate intended-domain
objects. -/
theorem standing_hypotheses_nonvacuous :
    IsUnionFreeRegular rHat ∧
    IsExtendedUnionFreeRegular paperConstructionR ∧
    IsType0 pow2Language ∧
    IsThirdGeffertNormalForm singletonGeffertGrammar ∧
    ContextFreeGrammar.IsRightLinear rHatGrammar ∧
    IsCTC abcCTCG.conclusiveLanguage ∧
    IsShortCTC example29CTCG.shortConclusiveLanguage ∧
    IsLongCTC thm31CTCG.longConclusiveLanguage ∧
    [ABCTerm.a, .b, .c] ∈ abcCTCG.conclusiveLanguage ∧
    [ExampleTerm.a, .a, .b, .b] ∈ example26TCG.tcgLanguage := by
  refine ⟨rHat_isUnionFreeRegular, paperConstructionR_isExtendedUnionFreeRegular,
    pow2Language_isType0, singletonGeffertGrammar_isThirdGeffertNormalForm,
    rHatGrammar_isRightLinear,
    isCTC_iff.mpr ⟨abcCTCG, rfl⟩,
    isShortCTC_iff.mpr ⟨example29CTCG, rfl⟩,
    isLongCTC_iff.mpr ⟨thm31CTCG, rfl⟩,
    ?_, ?_⟩
  · rw [abcCTCG_conclusiveLanguage]
    exact ⟨1, le_rfl, rfl⟩
  · rw [example26_tcgLanguage]
    exact ⟨1, 2, rfl⟩

end

end Papers.arxiv_2208_14728

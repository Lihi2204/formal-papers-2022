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
import Mathlib.Data.Finset.Insert

/-!
# Worked Examples, Right-Linear Grammar Lemma (Lemma 3.4), and Non-CF CTCG Witness

This module formalizes all sound examples and the sound right-linear grammar lemma of Dominika
Klobučníková, Zbyněk Křivka, and Alexander Meduna, *"Conclusive Tree-Controlled Grammars"*
(`arXiv:2208.14728`), together with a non-context-free witness in `CTC`:

## Main results

* `example26_tcgLanguage` & `example26TreeAABB_spec` (Example 2.6, `ex:tcg`,
  `fig:derivation-tree-aabb`): the tree-controlled grammar `H = (G, R)` generates
  `{a^(2^i) b^j | i, j ≥ 0}`, and the explicit derivation tree `T` for `aabb` has `m_T = 3`,
  `n_T = 1` (short conclusion).
* `example29_conclusiveLanguage` (Example 2.9, lines 301–303): restricting control to the
  conclusion with `R' = {B}* {C}*` yields `_c L(H') = {a}+ {b}*`.
* `rHat_isUnionFreeRegular`, `rHatGrammar_isRightLinear`, `rHatGrammar_card_NT`, and
  `lemma_lin` (Lemma 3.4, `lemma:lin`): the union-free regular control language `R̂` is generated
  by a right-linear grammar `G_{R̂}` with nonterminal complexity `1`.
* `abcCTCG_conclusiveLanguage`: explicit CTCG with union-free regular control generating the
  non-context-free language `{a^n b^n c^n | n ≥ 1}`, providing a non-degenerate witness for
  `IsCTC`.
-/

public section

namespace Papers.arxiv_2208_14728

open scoped Computability

/-! ### Helper Lemmas for Replicated-Symbol Languages -/

private theorem forest_cons_cases {T : Type*} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} {ss : List (Symbol T G.NT)}
    (f : DerivationForest G (s :: ss)) :
    ∃ (t : DerivationTree G s) (tl : DerivationForest G ss), f = .cons t tl := by
  match f with
  | .cons t tl => exact ⟨t, tl, rfl⟩

private theorem forest_nil_eq {T : Type*} {G : ContextFreeGrammar T}
    (f : DerivationForest G []) : f = .nil := by
  match f with
  | .nil => rfl

private theorem tree_term_eq {T : Type*} {G : ContextFreeGrammar T} {a : T}
    (t : DerivationTree G (.terminal a)) : t = .term a := by
  match t with
  | .term _ => rfl

private theorem tree_level_zero {T : Type*} {G : ContextFreeGrammar T} {s : Symbol T G.NT}
    (t : DerivationTree G s) : t.level 0 = [s] := by
  match t with
  | .term _ => simp
  | .nodeEps _ _ => simp
  | .node _ _ _ _ => simp

private theorem tree_nonterminal_cases {T : Type*} {G : ContextFreeGrammar T} {A : G.NT}
    (t : DerivationTree G (.nonterminal A)) :
    (∃ h : ⟨A, []⟩ ∈ G.rules, t = .nodeEps A h) ∨
    (∃ (rhs : List (Symbol T G.NT)) (hne : rhs ≠ []) (h : ⟨A, rhs⟩ ∈ G.rules)
      (cs : DerivationForest G rhs), t = .node A hne h cs) := by
  match t with
  | .nodeEps _ h => exact Or.inl ⟨h, rfl⟩
  | .node _ hne h cs => exact Or.inr ⟨_, hne, h, cs, rfl⟩

private theorem mem_char_kstar_iff {α : Type*} (c : α) (w : List α) :
    w ∈ ({[c]} : Language α)∗ ↔ ∃ k : ℕ, w = List.replicate k c := by
  constructor
  · intro hw
    rcases Language.mem_kstar.mp hw with ⟨L, rfl, hL⟩
    clear hw
    induction L with
    | nil => exact ⟨0, rfl⟩
    | cons x L ih =>
      have hx : x = [c] := hL x List.mem_cons_self
      obtain ⟨k, hk⟩ := ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
      exact ⟨k + 1, by simp [hx, hk, List.replicate_succ]⟩
  · rintro ⟨k, rfl⟩
    refine Language.mem_kstar.mpr ⟨List.replicate k [c], ?_, ?_⟩
    · induction k with
      | zero => rfl
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.singleton_append, ih]
    · intro y hy
      simp only [List.mem_replicate] at hy
      exact hy.2

private theorem mem_mul_two_kstar_iff {α : Type*} (c₁ c₂ : α) (w : List α) :
    w ∈ (({[c₁]} : Language α)∗ * ({[c₂]} : Language α)∗) ↔
      ∃ n₁ n₂ : ℕ, w = List.replicate n₁ c₁ ++ List.replicate n₂ c₂ := by
  simp only [Language.mem_mul, mem_char_kstar_iff]
  constructor
  · rintro ⟨_, ⟨n₁, rfl⟩, _, ⟨n₂, rfl⟩, rfl⟩
    exact ⟨n₁, n₂, rfl⟩
  · rintro ⟨n₁, n₂, rfl⟩
    exact ⟨_, ⟨n₁, rfl⟩, _, ⟨n₂, rfl⟩, rfl⟩

private theorem mem_mul_four_kstar_iff {α : Type*} (c₁ c₂ c₃ c₄ : α) (w : List α) :
    w ∈ (({[c₁]} : Language α)∗ * ({[c₂]} : Language α)∗ *
        ({[c₃]} : Language α)∗ * ({[c₄]} : Language α)∗) ↔
      ∃ n₁ n₂ n₃ n₄ : ℕ,
        w = List.replicate n₁ c₁ ++ List.replicate n₂ c₂ ++
            List.replicate n₃ c₃ ++ List.replicate n₄ c₄ := by
  simp only [Language.mem_mul, mem_char_kstar_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨n₁, rfl⟩, _, ⟨n₂, rfl⟩, rfl⟩, _, ⟨n₃, rfl⟩, rfl⟩, _, ⟨n₄, rfl⟩, rfl⟩
    exact ⟨n₁, n₂, n₃, n₄, rfl⟩
  · rintro ⟨n₁, n₂, n₃, n₄, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨n₁, rfl⟩, _, ⟨n₂, rfl⟩, rfl⟩, _, ⟨n₃, rfl⟩, rfl⟩, _, ⟨n₄, rfl⟩, rfl⟩

/-! ### Examples 2.6 and 2.9 (`ex:tcg`, `fig:derivation-tree-aabb`) -/

/-- Terminal alphabet `{a, b}` of Examples 2.6 and 2.9. -/
inductive ExampleTerm : Type
  /-- Terminal `a`. -/
  | a
  /-- Terminal `b`. -/
  | b
deriving DecidableEq, Repr

instance : Fintype ExampleTerm where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- Nonterminal alphabet `{S, A, B, C}` of Examples 2.6 and 2.9. -/
inductive ExampleNT : Type
  /-- Start nonterminal `S`. -/
  | S
  /-- Nonterminal `A`. -/
  | A
  /-- Nonterminal `B`. -/
  | B
  /-- Nonterminal `C`. -/
  | C
deriving DecidableEq, Repr

instance : Fintype ExampleNT where
  elems := {.S, .A, .B, .C}
  complete x := by cases x <;> simp

/-- Context-free grammar `G` of Example 2.6 (`ex:tcg`, lines 228–232). -/
abbrev example26CFG : ContextFreeGrammar ExampleTerm where
  NT := ExampleNT
  initial := .S
  rules :=
    { ⟨.S, [.nonterminal .A, .nonterminal .B]⟩,
      ⟨.A, [.nonterminal .A, .nonterminal .A]⟩,
      ⟨.A, [.terminal .a]⟩,
      ⟨.B, [.terminal .b, .nonterminal .B]⟩,
      ⟨.B, [.nonterminal .B, .nonterminal .C]⟩,
      ⟨.B, []⟩,
      ⟨.C, []⟩ }

/-- Regular control language `R = {S} ∪ A* b* B* C* ∪ a* b* B* C*` of Example 2.6. -/
def example26R : Language (Symbol ExampleTerm ExampleNT) :=
  {[.nonterminal .S]} +
    (({[.nonterminal .A]}∗) * ({[.terminal .b]}∗) *
      ({[.nonterminal .B]}∗) * ({[.nonterminal .C]}∗)) +
    (({[.terminal .a]}∗) * ({[.terminal .b]}∗) *
      ({[.nonterminal .B]}∗) * ({[.nonterminal .C]}∗))

/-- `example26R` is regular. -/
theorem example26R_isRegular : example26R.IsRegular := by
  have h1 : ({[.nonterminal .S]} : Language (Symbol ExampleTerm ExampleNT)).IsRegular :=
    Cslib.Language.IsRegular.char _
  have h2 :
      (({[.nonterminal .A]} : Language (Symbol ExampleTerm ExampleNT))∗ *
        ({[.terminal .b]}∗) * ({[.nonterminal .B]}∗) * ({[.nonterminal .C]}∗)).IsRegular :=
    Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul
          (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _))
          (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _)))
        (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _)))
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _))
  have h3 :
      (({[.terminal .a]} : Language (Symbol ExampleTerm ExampleNT))∗ *
        ({[.terminal .b]}∗) * ({[.nonterminal .B]}∗) * ({[.nonterminal .C]}∗)).IsRegular :=
    Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul
          (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _))
          (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _)))
        (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _)))
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _))
  exact Cslib.Language.IsRegular.add (Cslib.Language.IsRegular.add h1 h2) h3

/-- Tree-controlled grammar `H = (G, R)` of Example 2.6 (`ex:tcg`). -/
abbrev example26TCG : TreeControlledGrammar ExampleTerm where
  G := example26CFG
  R := example26R
  isRegular_R := example26R_isRegular

private theorem mem_example26CFG_rules_iff (r : ContextFreeRule ExampleTerm ExampleNT) :
    r ∈ example26CFG.rules ↔
      r = ⟨.S, [.nonterminal .A, .nonterminal .B]⟩ ∨
      r = ⟨.A, [.nonterminal .A, .nonterminal .A]⟩ ∨
      r = ⟨.A, [.terminal .a]⟩ ∨
      r = ⟨.B, [.terminal .b, .nonterminal .B]⟩ ∨
      r = ⟨.B, [.nonterminal .B, .nonterminal .C]⟩ ∨
      r = ⟨.B, []⟩ ∨
      r = ⟨.C, []⟩ := by
  simp [example26CFG]

/-- Explicit derivation tree `T` for `aabb` from Figure 2 (`fig:derivation-tree-aabb`,
lines 237–268). -/
def example26TreeAABB : DerivationTree example26CFG (.nonterminal .S) :=
  let t_a : DerivationTree example26CFG (.nonterminal .A) :=
    .node (G := example26CFG) .A (by simp) (by simp [example26CFG]) (.cons (.term .a) .nil)
  let t_AA : DerivationTree example26CFG (.nonterminal .A) :=
    .node (G := example26CFG) .A (by simp) (by simp [example26CFG]) (.cons t_a (.cons t_a .nil))
  let t_Beps : DerivationTree example26CFG (.nonterminal .B) :=
    .nodeEps (G := example26CFG) .B (by simp [example26CFG])
  let t_Ceps : DerivationTree example26CFG (.nonterminal .C) :=
    .nodeEps (G := example26CFG) .C (by simp [example26CFG])
  let t_BC : DerivationTree example26CFG (.nonterminal .B) :=
    .node (G := example26CFG) .B (by simp) (by simp [example26CFG])
      (.cons t_Beps (.cons t_Ceps .nil))
  let t_bB2 : DerivationTree example26CFG (.nonterminal .B) :=
    .node (G := example26CFG) .B (by simp) (by simp [example26CFG])
      (.cons (.term .b) (.cons t_BC .nil))
  let t_bB1 : DerivationTree example26CFG (.nonterminal .B) :=
    .node (G := example26CFG) .B (by simp) (by simp [example26CFG])
      (.cons (.term .b) (.cons t_bB2 .nil))
  .node (G := example26CFG) .S (by simp) (by simp [example26CFG]) (.cons t_AA (.cons t_bB1 .nil))

/-- Verification of Example 2.6 (`fig:derivation-tree-aabb`, line 275): the explicit tree `T` for
`aabb` has frontier `aabb`, depth `5`, generative depth `m_T = 3`, conclusive depth `n_T = 1`
(short conclusion), and all levels `< 5` belong to `R`. -/
theorem example26TreeAABB_spec :
    example26TreeAABB.frontier = [.a, .a, .b, .b] ∧
    example26TreeAABB.depth = 5 ∧
    example26TreeAABB.generativeDepth = 3 ∧
    example26TreeAABB.conclusiveDepth = 1 ∧
    example26TreeAABB.IsShortConclusion ∧
    (∀ i < example26TreeAABB.depth, example26TreeAABB.level i ∈ example26TCG.R) := by
  have hfront : example26TreeAABB.frontier = [.a, .a, .b, .b] := by
    simp [example26TreeAABB]
  have hdep : example26TreeAABB.depth = 5 := by
    simp [example26TreeAABB]
  have hgen : example26TreeAABB.generativeDepth = 3 := by
    simp [example26TreeAABB]
  have hconc : example26TreeAABB.conclusiveDepth = 1 := by
    rw [DerivationTree.conclusiveDepth_eq, hdep, hgen]
  have hshort : example26TreeAABB.IsShortConclusion := by
    rw [DerivationTree.isShortConclusion_iff]
    omega
  refine ⟨hfront, hdep, hgen, hconc, hshort, fun i hi ↦ ?_⟩
  rw [hdep] at hi
  change example26TreeAABB.level i ∈ example26R
  rw [example26R, Language.mem_add, Language.mem_add]
  have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (by simp [example26TreeAABB]))
  · refine Or.inl (Or.inr ((mem_mul_four_kstar_iff _ _ _ _ _).mpr ?_))
    exact ⟨1, 0, 1, 0, by simp [example26TreeAABB]⟩
  · refine Or.inl (Or.inr ((mem_mul_four_kstar_iff _ _ _ _ _).mpr ?_))
    exact ⟨2, 1, 1, 0, by simp [example26TreeAABB]⟩
  · refine Or.inr ((mem_mul_four_kstar_iff _ _ _ _ _).mpr ?_)
    exact ⟨2, 1, 1, 0, by simp [example26TreeAABB]⟩
  · refine Or.inl (Or.inr ((mem_mul_four_kstar_iff _ _ _ _ _).mpr ?_))
    exact ⟨0, 0, 1, 1, by simp [example26TreeAABB]⟩

/-- Balanced binary tree of depth `k + 1` rooted at `A` generating `a^(2^k)`. -/
private def buildATree : ℕ → DerivationTree example26CFG (.nonterminal .A)
  | 0 => .node (G := example26CFG) .A (by simp) (by simp [example26CFG]) (.cons (.term .a) .nil)
  | k + 1 =>
    .node (G := example26CFG) .A (by simp) (by simp [example26CFG])
      (.cons (buildATree k) (.cons (buildATree k) .nil))

private theorem buildATree_frontier (k : ℕ) :
    (buildATree k).frontier = List.replicate (2 ^ k) .a := by
  induction k with
  | zero => simp [buildATree]
  | succ k ih =>
    simp [buildATree, ih, Nat.pow_succ, Nat.mul_two]

private theorem buildATree_level_le (k i : ℕ) (hi : i ≤ k) :
    (buildATree k).level i = List.replicate (2 ^ i) (.nonterminal .A) := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst this
    simp [buildATree]
  | succ k ih =>
    cases i with
    | zero => simp [buildATree]
    | succ i =>
      simp [buildATree, ih i (by omega), Nat.pow_succ, Nat.mul_two]

private theorem buildATree_level_eq (k : ℕ) :
    (buildATree k).level (k + 1) = List.replicate (2 ^ k) (.terminal .a) := by
  induction k with
  | zero => simp [buildATree]
  | succ k ih =>
    simp [buildATree, ih, Nat.pow_succ, Nat.mul_two]

private theorem buildATree_level_gt (k i : ℕ) (hi : k + 1 < i) :
    (buildATree k).level i = [] := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => omega
      | succ i => simp [buildATree]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i => simp [buildATree, ih i (by omega)]

/-- Linear tree rooted at `A` generating `a^(n + 1)` (used for Example 2.9). -/
private def buildALinearTree : ℕ → DerivationTree example26CFG (.nonterminal .A)
  | 0 => .node (G := example26CFG) .A (by simp) (by simp [example26CFG]) (.cons (.term .a) .nil)
  | n + 1 =>
    .node (G := example26CFG) .A (by simp) (by simp [example26CFG])
      (.cons (buildATree 0) (.cons (buildALinearTree n) .nil))

private theorem buildALinearTree_frontier (n : ℕ) :
    (buildALinearTree n).frontier = List.replicate (n + 1) .a := by
  induction n with
  | zero => simp [buildALinearTree]
  | succ n ih =>
    simp [buildALinearTree, buildATree, ih, List.replicate_succ]

/-- Right-branching tree rooted at `B` generating `b^j`. -/
private def buildBTree : ℕ → DerivationTree example26CFG (.nonterminal .B)
  | 0 => .nodeEps (G := example26CFG) .B (by simp [example26CFG])
  | j + 1 =>
    .node (G := example26CFG) .B (by simp) (by simp [example26CFG])
      (.cons (.term .b) (.cons (buildBTree j) .nil))

private theorem buildBTree_frontier (j : ℕ) :
    (buildBTree j).frontier = List.replicate j .b := by
  induction j with
  | zero => simp [buildBTree]
  | succ j ih => simp [buildBTree, ih, List.replicate_succ]

private theorem buildBTree_level (j i : ℕ) :
    (buildBTree j).level i =
      if i = 0 then [.nonterminal .B]
      else if i ≤ j then [.terminal .b, .nonterminal .B]
      else [] := by
  induction j generalizing i with
  | zero => cases i <;> simp [buildBTree]
  | succ j ih =>
    cases i with
    | zero => simp [buildBTree]
    | succ i =>
      cases i with
      | zero => simp [buildBTree, ih 0]
      | succ i =>
        simp only [buildBTree, DerivationTree.level_node_succ, DerivationForest.level_cons,
          DerivationForest.level_nil, DerivationTree.level_term_succ, List.nil_append,
          List.append_nil, ih (i + 1)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hiff : i + 1 ≤ j ↔ i + 2 ≤ j + 1 := by omega
        by_cases h : i + 1 ≤ j
        · simp [h, hiff.mp h]
        · have h' : ¬ (i + 2 ≤ j + 1) := fun hc ↦ h (hiff.mpr hc)
          simp [h, h']

/-- Strong-induction characterization of all `example26CFG` derivation trees rooted at `A`. -/
private theorem aTree_props :
    ∀ (n : ℕ) (t : DerivationTree example26CFG (.nonterminal .A)),
      t.depth ≤ n →
      1 ≤ t.depth ∧
      (∃ m ≥ 1, t.frontier = List.replicate m .a) ∧
      (∀ i < t.depth, Symbol.nonterminal .A ∈ t.level i) ∧
      (Symbol.terminal .a ∈ t.level t.depth) ∧
      (∀ i, ∀ x ∈ t.level i, x = .nonterminal .A ∨ x = .terminal .a) ∧
      ((∀ i < t.depth, ¬ (Symbol.nonterminal .A ∈ t.level i ∧ Symbol.terminal .a ∈ t.level i)) →
        t.frontier = List.replicate (2 ^ (t.depth - 1)) .a) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | nodeEps _ hr => simp [example26CFG] at hr
    | node _ _ _ _ => simp at ht
  | succ n ih =>
    intro t ht
    cases t with
    | nodeEps _ hr => simp [example26CFG] at hr
    | node nt hne hr cs =>
      rw [mem_example26CFG_rules_iff] at hr
      rcases hr with h | h | h | h | h | h | h
      · cases h
      · cases h
        obtain ⟨t₁, cs₁, rfl⟩ := forest_cons_cases cs
        obtain ⟨t₂, cs₂, rfl⟩ := forest_cons_cases cs₁
        obtain rfl := forest_nil_eq cs₂
        simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
          DerivationForest.depth_nil, Nat.max_zero] at ht ⊢
        have h1 := ih t₁ (by omega)
        have h2 := ih t₂ (by omega)
        obtain ⟨hd₁, ⟨m₁, hm₁, hf₁⟩, hA₁, ha₁, hmem₁, hbal₁⟩ := h1
        obtain ⟨hd₂, ⟨m₂, hm₂, hf₂⟩, hA₂, ha₂, hmem₂, hbal₂⟩ := h2
        refine ⟨by omega, ⟨m₁ + m₂, by omega, by simp [hf₁, hf₂]⟩,
          ?_, ?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simp
          | succ i =>
            simp only [DerivationTree.level_node_succ, DerivationForest.level_cons,
              DerivationForest.level_nil, List.append_nil, List.mem_append]
            by_cases hlt : i < t₁.depth
            · exact Or.inl (hA₁ i hlt)
            · exact Or.inr (hA₂ i (by omega))
        · rw [Nat.add_comm 1]
          simp only [DerivationTree.level_node_succ, DerivationForest.level_cons,
            DerivationForest.level_nil, List.append_nil, List.mem_append]
          by_cases hle : t₁.depth ≤ t₂.depth
          · rw [Nat.max_eq_right hle]
            exact Or.inr ha₂
          · rw [Nat.max_eq_left (by omega)]
            exact Or.inl ha₁
        · intro i x hx
          cases i with
          | zero =>
            simp only [DerivationTree.level_node_zero, List.mem_singleton] at hx
            exact Or.inl hx
          | succ i =>
            simp only [DerivationTree.level_node_succ, DerivationForest.level_cons,
              DerivationForest.level_nil, List.append_nil, List.mem_append] at hx
            rcases hx with hx | hx
            · exact hmem₁ i x hx
            · exact hmem₂ i x hx
        · intro hnomix
          have hdep_eq : t₁.depth = t₂.depth := by
            by_contra hne_d
            by_cases hlt : t₁.depth < t₂.depth
            · have hbad := hnomix (t₁.depth + 1) (by omega)
              apply hbad
              simp only [DerivationTree.level_node_succ, DerivationForest.level_cons,
                DerivationForest.level_nil, List.append_nil, List.mem_append]
              exact ⟨Or.inr (hA₂ t₁.depth hlt), Or.inl ha₁⟩
            · have hlt' : t₂.depth < t₁.depth := by omega
              have hbad := hnomix (t₂.depth + 1) (by omega)
              apply hbad
              simp only [DerivationTree.level_node_succ, DerivationForest.level_cons,
                DerivationForest.level_nil, List.append_nil, List.mem_append]
              exact ⟨Or.inl (hA₁ t₂.depth hlt'), Or.inr ha₂⟩
          have hno₁ : ∀ i < t₁.depth,
              ¬ (Symbol.nonterminal .A ∈ t₁.level i ∧ Symbol.terminal .a ∈ t₁.level i) := by
            intro i hi ⟨hA, ha⟩
            exact hnomix (i + 1) (by omega) ⟨by simp [hA], by simp [ha]⟩
          have hno₂ : ∀ i < t₂.depth,
              ¬ (Symbol.nonterminal .A ∈ t₂.level i ∧ Symbol.terminal .a ∈ t₂.level i) := by
            intro i hi ⟨hA, ha⟩
            exact hnomix (i + 1) (by omega) ⟨by simp [hA], by simp [ha]⟩
          have hf₁' := hbal₁ hno₁
          have hf₂' := hbal₂ hno₂
          simp only [DerivationTree.frontier_node, DerivationForest.frontier_cons,
            DerivationForest.frontier_nil, List.append_nil, hf₁', hf₂',
            List.replicate_append_replicate]
          rw [hdep_eq, max_self]
          have hpow : 2 ^ (t₂.depth - 1) + 2 ^ (t₂.depth - 1) = 2 ^ t₂.depth := by
            have h2d : t₂.depth = (t₂.depth - 1) + 1 := by omega
            conv_rhs => rw [h2d, Nat.pow_succ, Nat.mul_two]
          simp [hpow]
      · cases h
        obtain ⟨t₁, cs₁, rfl⟩ := forest_cons_cases cs
        obtain rfl := forest_nil_eq cs₁
        obtain rfl := tree_term_eq t₁
        refine ⟨by simp, ⟨1, le_rfl, by simp⟩, ?_, by simp, ?_, ?_⟩
        · intro i hi
          simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
            DerivationTree.depth_term, DerivationForest.depth_nil, Nat.max_zero] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          simp
        · intro i x hx
          cases i with
          | zero =>
            simp only [DerivationTree.level_node_zero, List.mem_singleton] at hx
            exact Or.inl hx
          | succ i =>
            cases i with
            | zero =>
              simp only [DerivationTree.level_node_succ, DerivationForest.level_cons,
                DerivationTree.level_term_zero, DerivationForest.level_nil, List.append_nil,
                List.mem_singleton] at hx
              exact Or.inr hx
            | succ i => simp at hx
        · intro _; simp
      · cases h
      · cases h
      · cases h
      · cases h

/-- Strong-induction characterization of all `example26CFG` derivation trees rooted at `B`. -/
private theorem bTree_props :
    ∀ (n : ℕ) (t : DerivationTree example26CFG (.nonterminal .B)),
      t.depth ≤ n →
      (∃ j : ℕ, t.frontier = List.replicate j .b) ∧
      (∀ i, ∃ k₁ k₂ k₃ : ℕ, t.level i =
        List.replicate k₁ (.terminal .b) ++
        List.replicate k₂ (.nonterminal .B) ++
        List.replicate k₃ (.nonterminal .C)) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | nodeEps _ _ => simp at ht
    | node _ _ _ _ => simp at ht
  | succ n ih =>
    intro t ht
    cases t with
    | nodeEps nt _ =>
      refine ⟨⟨0, by simp⟩, fun i ↦ ?_⟩
      cases i with
      | zero => exact ⟨0, 1, 0, by simp⟩
      | succ i => exact ⟨0, 0, 0, by simp⟩
    | node nt hne hr cs =>
      rw [mem_example26CFG_rules_iff] at hr
      rcases hr with h | h | h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h
        obtain ⟨tb, cs₁, rfl⟩ := forest_cons_cases cs
        obtain ⟨tB, cs₂, rfl⟩ := forest_cons_cases cs₁
        obtain rfl := forest_nil_eq cs₂
        obtain rfl := tree_term_eq tb
        simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
          DerivationTree.depth_term, DerivationForest.depth_nil, Nat.max_zero,
          Nat.zero_max] at ht
        obtain ⟨⟨j, hj⟩, hlev⟩ := ih tB (by omega)
        refine ⟨⟨j + 1, by simp [hj, List.replicate_succ]⟩, fun i ↦ ?_⟩
        cases i with
        | zero => exact ⟨0, 1, 0, by simp⟩
        | succ i =>
          cases i with
          | zero =>
            obtain ⟨k₁, k₂, k₃, hk⟩ := hlev 0
            have h0 : tB.level 0 = [.nonterminal .B] := tree_level_zero tB
            exact ⟨1, 1, 0, by simp [h0]⟩
          | succ i =>
            obtain ⟨k₁, k₂, k₃, hk⟩ := hlev (i + 1)
            exact ⟨k₁, k₂, k₃, by simp [hk]⟩
      · cases h
        obtain ⟨tB, cs₁, rfl⟩ := forest_cons_cases cs
        obtain ⟨tC, cs₂, rfl⟩ := forest_cons_cases cs₁
        obtain rfl := forest_nil_eq cs₂
        have htC : ∀ i, tC.level i = if i = 0 then [.nonterminal .C] else [] := by
          rcases tree_nonterminal_cases tC with ⟨-, rfl⟩ | ⟨rhs, hneC, hC, _, rfl⟩
          · intro i; cases i <;> simp
          · rw [mem_example26CFG_rules_iff] at hC
            rcases hC with hC | hC | hC | hC | hC | hC | hC <;> cases hC
            exact absurd rfl hneC
        have htC_front : tC.frontier = [] := by
          rcases tree_nonterminal_cases tC with ⟨-, rfl⟩ | ⟨rhs, hneC, hC, _, rfl⟩
          · simp
          · rw [mem_example26CFG_rules_iff] at hC
            rcases hC with hC | hC | hC | hC | hC | hC | hC <;> cases hC
            exact absurd rfl hneC
        simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
          DerivationForest.depth_nil, Nat.max_zero] at ht
        obtain ⟨⟨j, hj⟩, hlev⟩ := ih tB (by omega)
        refine ⟨⟨j, by simp [hj, htC_front]⟩, fun i ↦ ?_⟩
        cases i with
        | zero => exact ⟨0, 1, 0, by simp⟩
        | succ i =>
          obtain ⟨k₁, k₂, k₃, hk⟩ := hlev i
          cases i with
          | zero =>
            exact ⟨k₁, k₂, k₃ + 1,
              by simp [hk, htC 0, List.replicate_succ', List.append_assoc]⟩
          | succ i => exact ⟨k₁, k₂, k₃, by simp [hk, htC (i + 1)]⟩
      · cases h; contradiction
      · cases h

/-- Example 2.6 (`ex:tcg`, line 275): the classical TCG language of `H = (G, R)` is
`{a^(2^i) b^j | i, j ≥ 0}`. -/
theorem example26_tcgLanguage :
    example26TCG.tcgLanguage =
      { w : List ExampleTerm |
        ∃ i j : ℕ, w = List.replicate (2 ^ i) .a ++ List.replicate j .b } := by
  ext w
  rw [mem_tcgLanguage_iff]
  constructor
  · rintro ⟨t, rfl, hcc⟩
    cases t with
    | nodeEps _ hr => simp [example26CFG] at hr
    | node nt hne hr cs =>
      rw [mem_example26CFG_rules_iff] at hr
      rcases hr with h | h | h | h | h | h | h
      · cases h
        obtain ⟨tA, cs₁, rfl⟩ := forest_cons_cases cs
        obtain ⟨tB, cs₂, rfl⟩ := forest_cons_cases cs₁
        obtain rfl := forest_nil_eq cs₂
        have hA := aTree_props tA.depth tA le_rfl
        have hB := bTree_props tB.depth tB le_rfl
        have hnomix : ∀ i < tA.depth,
            ¬ (Symbol.nonterminal .A ∈ tA.level i ∧ Symbol.terminal .a ∈ tA.level i) := by
          intro i hi ⟨hAm, ham⟩
          have hlev := hcc (i + 1) (by
            simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
              DerivationForest.depth_nil, Nat.max_zero]
            omega)
          have hA_in : Symbol.nonterminal .A ∈
              (DerivationTree.node (G := example26CFG) .S hne (by simp [example26CFG])
                (.cons tA (.cons tB .nil))).level (i + 1) := by simp [hAm]
          have ha_in : Symbol.terminal .a ∈
              (DerivationTree.node (G := example26CFG) .S hne (by simp [example26CFG])
                (.cons tA (.cons tB .nil))).level (i + 1) := by simp [ham]
          change _ ∈ example26R at hlev
          rw [example26R, Language.mem_add, Language.mem_add] at hlev
          rcases hlev with (hS | hR1) | hR2
          · change _ = [Symbol.nonterminal ExampleNT.S] at hS
            rw [hS] at hA_in; simp at hA_in
          · rw [mem_mul_four_kstar_iff] at hR1
            obtain ⟨n₁, n₂, n₃, n₄, heq⟩ := hR1
            rw [heq] at ha_in
            simp at ha_in
          · rw [mem_mul_four_kstar_iff] at hR2
            obtain ⟨n₁, n₂, n₃, n₄, heq⟩ := hR2
            rw [heq] at hA_in
            simp at hA_in
        have hfA := hA.2.2.2.2.2 hnomix
        obtain ⟨⟨j, hfB⟩, -⟩ := hB
        exact ⟨tA.depth - 1, j, by simp [hfA, hfB]⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
  · rintro ⟨i, j, rfl⟩
    let t : DerivationTree example26CFG (.nonterminal .S) :=
      .node (G := example26CFG) .S (by simp) (by simp [example26CFG])
        (.cons (buildATree i) (.cons (buildBTree j) .nil))
    refine ⟨t, by simp [t, buildATree_frontier, buildBTree_frontier], fun k _ ↦ ?_⟩
    change t.level k ∈ example26R
    rw [example26R, Language.mem_add, Language.mem_add]
    cases k with
    | zero => exact Or.inl (Or.inl (by simp [t]))
    | succ k =>
      simp only [t, DerivationTree.level_node_succ, DerivationForest.level_cons,
        DerivationForest.level_nil, List.append_nil, buildBTree_level]
      by_cases h1 : k ≤ i
      · refine Or.inl (Or.inr ?_)
        rw [buildATree_level_le i k h1, mem_mul_four_kstar_iff]
        split_ifs
        · exact ⟨2 ^ k, 0, 1, 0, by simp⟩
        · exact ⟨2 ^ k, 1, 1, 0, by simp [List.append_assoc]⟩
        · exact ⟨2 ^ k, 0, 0, 0, by simp⟩
      · by_cases h2 : k = i + 1
        · refine Or.inr ?_
          rw [h2, buildATree_level_eq i, mem_mul_four_kstar_iff]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          split_ifs
          · exact ⟨2 ^ i, 1, 1, 0, by simp [List.append_assoc]⟩
          · exact ⟨2 ^ i, 0, 0, 0, by simp⟩
        · refine Or.inl (Or.inr ?_)
          rw [buildATree_level_gt i k (by omega), List.nil_append, mem_mul_four_kstar_iff]
          split_ifs
          · exact ⟨0, 0, 1, 0, by simp⟩
          · exact ⟨0, 1, 1, 0, by simp⟩
          · exact ⟨0, 0, 0, 0, by simp⟩

/-- Control language `R' = {B}* {C}*` of Example 2.9 (lines 301–303). -/
def example29R : Language (Symbol ExampleTerm ExampleNT) :=
  ({[.nonterminal .B]} : Language (Symbol ExampleTerm ExampleNT))∗ *
    ({[.nonterminal .C]}∗)

/-- `example29R` is union-free regular (hence regular). -/
theorem example29R_isUnionFreeRegular : IsUnionFreeRegular example29R :=
  .mul (.kstar (.char _)) (.kstar (.char _))

/-- Conclusive tree-controlled grammar `H' = (G, R')` of Example 2.9 (lines 301–303). -/
abbrev example29CTCG : TreeControlledGrammar ExampleTerm where
  G := example26CFG
  R := example29R
  isRegular_R := example29R_isUnionFreeRegular.isRegular

/-- Example 2.9 (lines 301–303): the conclusive language `_c L(H')` of `H' = (G, {B}* {C}*)`
is `{a}+ {b}*`. -/
theorem example29_conclusiveLanguage :
    example29CTCG.conclusiveLanguage =
      { w : List ExampleTerm | ∃ m j : ℕ, 1 ≤ m ∧
        w = List.replicate m .a ++ List.replicate j .b } := by
  ext w
  rw [mem_conclusiveLanguage_iff]
  constructor
  · rintro ⟨t, rfl, -⟩
    cases t with
    | nodeEps _ hr => simp [example26CFG] at hr
    | node nt hne hr cs =>
      rw [mem_example26CFG_rules_iff] at hr
      rcases hr with h | h | h | h | h | h | h
      · cases h
        obtain ⟨tA, cs₁, rfl⟩ := forest_cons_cases cs
        obtain ⟨tB, cs₂, rfl⟩ := forest_cons_cases cs₁
        obtain rfl := forest_nil_eq cs₂
        obtain ⟨-, ⟨m, hm, hfA⟩, -⟩ := aTree_props tA.depth tA le_rfl
        obtain ⟨⟨j, hfB⟩, -⟩ := bTree_props tB.depth tB le_rfl
        exact ⟨m, j, hm, by simp [hfA, hfB]⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
  · rintro ⟨m, j, hm, rfl⟩
    let tA := buildALinearTree (m - 1)
    let tB := buildBTree j
    let t : DerivationTree example26CFG (.nonterminal .S) :=
      .node (G := example26CFG) .S (by simp) (by simp [example26CFG]) (.cons tA (.cons tB .nil))
    have hfront : t.frontier = List.replicate m .a ++ List.replicate j .b := by
      have hm' : m - 1 + 1 = m := by omega
      simp [t, tA, tB, buildALinearTree_frontier, buildBTree_frontier, hm']
    refine ⟨t, hfront, conclusiveCondition_iff.mpr fun i hi _ ↦ ?_⟩
    -- Note `tA` has depth = generativeDepth (every leaf of `tA` is terminal `a`), and
    -- `tB` has `level k = []` for all `k > j` (with a terminal `b` at level `j` if `j ≥ 1`).
    have htA_no : ∀ k, tA.generativeDepth < k → tA.level k = [] := by
      -- For `buildALinearTree r`, `depth = generativeDepth = r + 1`.
      have hdg : ∀ r, (buildALinearTree r).depth = (buildALinearTree r).generativeDepth := by
        intro r
        induction r with
        | zero => simp [buildALinearTree]
        | succ r ih =>
          have hht : (buildALinearTree r).hasTerminal = true := by
            rw [DerivationTree.hasTerminal_eq_true_iff, buildALinearTree_frontier]
            simp
          simp [buildALinearTree, buildATree, hht, ih]
      have hgt : ∀ {s : Symbol ExampleTerm ExampleNT} (u : DerivationTree example26CFG s) k,
          u.depth < k → u.level k = [] := by
        intro s u
        have hrec : ∀ d {s} (u : DerivationTree example26CFG s), u.depth ≤ d →
            ∀ k, d < k → u.level k = [] := by
          intro d
          induction d with
          | zero =>
            intro s u hu k hk
            cases u with
            | term x => cases k with | zero => omega | succ k => simp
            | nodeEps _ _ => simp at hu
            | node _ _ _ _ => simp at hu
          | succ d ih =>
            intro s u hu k hk
            cases u with
            | term x => cases k with | zero => omega | succ k => simp
            | nodeEps _ _ =>
              cases k with | zero => omega | succ k => simp
            | node nt hne hr cs =>
              cases k with
              | zero => omega
              | succ k =>
                simp only [DerivationTree.level_node_succ]
                simp only [DerivationTree.depth_node] at hu
                have hf : ∀ {ss} (f : DerivationForest example26CFG ss),
                    f.depth ≤ d → f.level k = [] := by
                  let rec go {ss} : (f : DerivationForest example26CFG ss) →
                      f.depth ≤ d → f.level k = []
                    | .nil, _ => by simp
                    | .cons hd tl, hfd => by
                      simp only [DerivationForest.depth_cons, max_le_iff] at hfd
                      simp [ih hd hfd.1 k (by omega), go tl hfd.2]
                  exact fun {ss} f h ↦ go f h
                exact hf cs (by omega)
        exact fun k hk ↦ hrec u.depth u le_rfl k hk
      intro k hk
      exact hgt tA k (by rw [hdg (m - 1)]; exact hk)
    have htA_has : tA.hasTerminal = true := by
      rw [DerivationTree.hasTerminal_eq_true_iff, buildALinearTree_frontier]
      simp
    have ht_gen : t.generativeDepth =
        1 + if tB.hasTerminal then max tA.generativeDepth tB.generativeDepth
            else tA.generativeDepth := by
      cases hB : tB.hasTerminal <;> simp [t, htA_has, hB]
    cases i with
    | zero => omega
    | succ k =>
      have hkA : tA.generativeDepth < k := by
        rw [ht_gen] at hi
        split_ifs at hi <;> omega
      have hA_nil : tA.level k = [] := htA_no k hkA
      have htB_gen : j = 0 ∨ (tB.hasTerminal = true ∧ tB.generativeDepth = j) := by
        cases j with
        | zero => exact Or.inl rfl
        | succ j' =>
          right
          have hht : (buildBTree (j' + 1)).hasTerminal = true := by
            rw [DerivationTree.hasTerminal_eq_true_iff, buildBTree_frontier]
            simp
          have hg : ∀ r, (buildBTree (r + 1)).generativeDepth = r + 1 := by
            intro r
            induction r with
            | zero => simp [buildBTree]
            | succ r ih =>
              have hr : (buildBTree (r + 1)).hasTerminal = true := by
                rw [DerivationTree.hasTerminal_eq_true_iff, buildBTree_frontier]
                simp
              rw [show buildBTree (r + 1 + 1) =
                .node (G := example26CFG) .B (by simp) (by simp [example26CFG])
                  (.cons (.term .b) (.cons (buildBTree (r + 1)) .nil)) from rfl]
              simp only [DerivationTree.generativeDepth_node, DerivationForest.hasTerminal_cons,
                DerivationTree.hasTerminal_term, DerivationForest.hasTerminal_nil,
                DerivationForest.generativeDepth_cons, DerivationTree.generativeDepth_term,
                Bool.true_or, Bool.or_false, ↓reduceIte, hr, ih, Nat.zero_max]
              omega
          exact ⟨hht, hg j'⟩
      have hk_gt_j : j < k := by
        rcases htB_gen with rfl | ⟨hhtB, hgdB⟩
        · have hge1 : ∀ r, 1 ≤ (buildALinearTree r).generativeDepth := by
            intro r
            cases r <;> simp [buildALinearTree, buildATree]
          have := hge1 (m - 1)
          omega
        · rw [ht_gen, hhtB, hgdB] at hi
          simp only [↓reduceIte] at hi
          omega
      change t.level (k + 1) ∈ example29R
      rw [example29R, mem_mul_two_kstar_iff]
      have hB_nil : tB.level k = [] := by
        rw [show tB = buildBTree j from rfl, buildBTree_level]
        split_ifs
        · omega
        · omega
        · rfl
      exact ⟨0, 0, by simp [t, hA_nil, hB_nil]⟩

/-! ### Lemma 3.4 (`lemma:lin`): Right-Linear Grammar for `R̂` -/

/-- The six-nonterminal alphabet `N_G = {S, S', A, B, Ā, B̄}` from Theorem 3.2 and Lemma 3.4
(line 577). -/
inductive PaperNG : Type
  /-- Start symbol `S`. -/
  | S
  /-- Auxiliary start symbol `S'`. -/
  | S'
  /-- Nonterminal `A`. -/
  | A
  /-- Nonterminal `B`. -/
  | B
  /-- Marked nonterminal `Ā`. -/
  | Abar
  /-- Marked nonterminal `B̄`. -/
  | Bbar
deriving DecidableEq, Repr

instance : Fintype PaperNG where
  elems := {.S, .S', .A, .B, .Abar, .Bbar}
  complete x := by cases x <;> simp

/-- The marked substring `ĀB̄B̄B̄Ā` from line 17 (`\abbba`). -/
abbrev abbbaWord : List PaperNG := [.Abar, .Bbar, .Bbar, .Bbar, .Abar]

/-- The union-free regular control language
`R̂ = (A* B* S'*)* ({ĀB̄B̄B̄Ā}* (A* B* S'*)*)*` from line 571. -/
def rHat : Language PaperNG :=
  let base : Language PaperNG := ({[.A]}∗) * ({[.B]}∗) * ({[.S']}∗)
  (base∗) * (({abbbaWord}∗) * (base∗))∗

/-- `rHat` is a union-free regular language (`UFREG`). -/
theorem rHat_isUnionFreeRegular : IsUnionFreeRegular rHat := by
  have hbase : IsUnionFreeRegular (({[.A]} : Language PaperNG)∗ * ({[.B]}∗) * ({[.S']}∗)) :=
    .mul (.mul (.kstar (.char PaperNG.A)) (.kstar (.char PaperNG.B))) (.kstar (.char PaperNG.S'))
  exact .mul (.kstar hbase) (.kstar (.mul (.kstar (.singleton abbbaWord)) (.kstar hbase)))

/-- The 1-nonterminal right-linear grammar `G_{R̂}` of Lemma 3.4 (`lemma:lin`, lines 577–580). -/
abbrev rHatGrammar : ContextFreeGrammar PaperNG where
  NT := Unit
  initial := ()
  rules :=
    { ⟨(), [.terminal .A, .nonterminal ()]⟩,
      ⟨(), [.terminal .B, .nonterminal ()]⟩,
      ⟨(), [.terminal .S', .nonterminal ()]⟩,
      ⟨(), [.terminal .Abar, .terminal .Bbar, .terminal .Bbar, .terminal .Bbar,
        .terminal .Abar, .nonterminal ()]⟩,
      ⟨(), []⟩ }

/-- `rHatGrammar` is right-linear. -/
theorem rHatGrammar_isRightLinear : ContextFreeGrammar.IsRightLinear rHatGrammar := by
  rw [ContextFreeGrammar.isRightLinear_iff]
  intro r hr
  rw [ContextFreeRule.isRightLinear_iff]
  simp only [rHatGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[.A], Or.inr ⟨(), rfl⟩⟩
  · exact ⟨[.B], Or.inr ⟨(), rfl⟩⟩
  · exact ⟨[.S'], Or.inr ⟨(), rfl⟩⟩
  · exact ⟨abbbaWord, Or.inr ⟨(), rfl⟩⟩
  · exact ⟨[], Or.inl rfl⟩

/-- `rHatGrammar` has nonterminal complexity `1`. -/
theorem rHatGrammar_card_NT : Fintype.card rHatGrammar.NT = 1 :=
  Fintype.card_unit

/-- Atom language `{[A], [B], [S'], ĀB̄B̄B̄Ā}` whose Kleene star equals `R̂` and `L(G_{R̂})`. -/
private def rHatAtoms : Language PaperNG :=
  { w : List PaperNG | w = [.A] ∨ w = [.B] ∨ w = [.S'] ∨ w = abbbaWord }

private theorem rHat_eq_atoms_kstar : rHat = rHatAtoms∗ := by
  let base : Language PaperNG := ({[.A]}∗) * ({[.B]}∗) * ({[.S']}∗)
  have hchar_le : ∀ x ∈ ([.A, .B, .S'] : List PaperNG),
      ({[x]} : Language PaperNG)∗ ≤ rHatAtoms∗ := by
    intro x hx w hw
    obtain ⟨k, rfl⟩ := (mem_char_kstar_iff x w).mp hw
    clear hw
    refine Language.mem_kstar.mpr ⟨List.replicate k [x], ?_, ?_⟩
    · induction k with
      | zero => rfl
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.singleton_append, ih]
    · intro y hy
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hmul_kstar : ∀ {L : Language PaperNG} {u v : List PaperNG},
      u ∈ L∗ → v ∈ L∗ → u ++ v ∈ L∗ := by
    intro L u v hu hv
    obtain ⟨Lu, rfl, hLu⟩ := Language.mem_kstar.mp hu
    obtain ⟨Lv, rfl, hLv⟩ := Language.mem_kstar.mp hv
    refine Language.mem_kstar.mpr ⟨Lu ++ Lv, by simp, fun y hy ↦ ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact hLu y hy
    · exact hLv y hy
  have hkstar_idem : ∀ {L M : Language PaperNG}, L ≤ M∗ → L∗ ≤ M∗ := by
    intro L M hLM w hw
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    clear hw
    induction S with
    | nil => exact Language.nil_mem_kstar M
    | cons x S ih =>
      exact hmul_kstar (hLM (hS x List.mem_cons_self))
        (ih (fun y hy ↦ hS y (List.mem_cons_of_mem x hy)))
  have hbase_le : base ≤ rHatAtoms∗ := by
    rintro w ⟨_, ⟨_, hu, _, hv, rfl⟩, _, hw, rfl⟩
    exact hmul_kstar (hmul_kstar (hchar_le .A (by simp) hu) (hchar_le .B (by simp) hv))
      (hchar_le .S' (by simp) hw)
  have habb_le : ({abbbaWord} : Language PaperNG)∗ ≤ rHatAtoms∗ := by
    refine hkstar_idem ?_
    intro x hx
    change x = abbbaWord at hx
    subst hx
    exact Language.mem_kstar.mpr ⟨[abbbaWord], by simp, fun y hy ↦ by
      simp only [List.mem_singleton] at hy
      exact Or.inr (Or.inr (Or.inr hy))⟩
  apply le_antisymm
  · rintro w ⟨u, hu, v, hv, rfl⟩
    refine hmul_kstar (hkstar_idem hbase_le hu) (hkstar_idem ?_ hv)
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact hmul_kstar (habb_le hx) (hkstar_idem hbase_le hy)
  · intro w hw
    refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, w, ?_, rfl⟩
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    refine Language.mem_kstar.mpr ⟨S, rfl, fun y hy ↦ ?_⟩
    rcases hS y hy with rfl | rfl | rfl | rfl
    · refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [.A], ?_, rfl⟩
      refine Language.mem_kstar.mpr ⟨[[.A]], by simp, fun z hz ↦ ?_⟩
      simp only [List.mem_singleton] at hz
      subst hz
      refine Language.mem_mul.mpr ⟨[.A], ?_, [], Language.nil_mem_kstar _, by simp⟩
      refine Language.mem_mul.mpr ⟨[.A], ?_, [], Language.nil_mem_kstar _, by simp⟩
      exact (mem_char_kstar_iff PaperNG.A [.A]).mpr ⟨1, rfl⟩
    · refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [.B], ?_, rfl⟩
      refine Language.mem_kstar.mpr ⟨[[.B]], by simp, fun z hz ↦ ?_⟩
      simp only [List.mem_singleton] at hz
      subst hz
      refine Language.mem_mul.mpr ⟨[.B], ?_, [], Language.nil_mem_kstar _, by simp⟩
      refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [.B], ?_, by simp⟩
      exact (mem_char_kstar_iff PaperNG.B [.B]).mpr ⟨1, rfl⟩
    · refine Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [.S'], ?_, rfl⟩
      refine Language.mem_kstar.mpr ⟨[[.S']], by simp, fun z hz ↦ ?_⟩
      simp only [List.mem_singleton] at hz
      subst hz
      refine Language.mem_mul.mpr ⟨[], ?_, [.S'], ?_, by simp⟩
      · exact Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [], Language.nil_mem_kstar _, rfl⟩
      · exact (mem_char_kstar_iff PaperNG.S' [.S']).mpr ⟨1, rfl⟩
    · refine Language.mem_mul.mpr ⟨abbbaWord, ?_, [], Language.nil_mem_kstar _, by simp⟩
      exact Language.mem_kstar.mpr ⟨[abbbaWord], by simp, by simp⟩

/-- Lemma 3.4 (`lemma:lin`, lines 572–582): the right-linear grammar `G_{R̂}` generates `R̂`. -/
theorem lemma_lin : rHatGrammar.language = rHat := by
  rw [rHat_eq_atoms_kstar]
  ext w
  rw [mem_language_iff_exists_derivationTree]
  constructor
  · rintro ⟨t, rfl⟩
    have hrec : ∀ n (t : DerivationTree rHatGrammar (.nonterminal ())),
        t.depth ≤ n → t.frontier ∈ rHatAtoms∗ := by
      intro n
      induction n with
      | zero =>
        intro t ht
        cases t <;> simp at ht
      | succ n ih =>
        intro t ht
        cases t with
        | nodeEps _ _ => simpa using Language.nil_mem_kstar rHatAtoms
        | node _ hne hr cs =>
          simp only [rHatGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
          have hcons_atom : ∀ (a : List PaperNG)
              (t' : DerivationTree rHatGrammar (.nonterminal ())),
              a ∈ rHatAtoms → t'.depth ≤ n → a ++ t'.frontier ∈ rHatAtoms∗ := by
            intro a t' ha ht'
            obtain ⟨S, hS_eq, hS⟩ := Language.mem_kstar.mp (ih t' ht')
            refine Language.mem_kstar.mpr ⟨a :: S, by simp [hS_eq], fun y hy ↦ ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact ha
            · exact hS y hy
          rcases hr with hr | hr | hr | hr | hr
          · cases hr
            obtain ⟨t₁, cs₁, rfl⟩ := forest_cons_cases cs
            obtain ⟨t₂, cs₂, rfl⟩ := forest_cons_cases cs₁
            obtain rfl := forest_nil_eq cs₂
            obtain rfl := tree_term_eq t₁
            simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
              DerivationTree.depth_term, DerivationForest.depth_nil, Nat.max_zero,
              Nat.zero_max] at ht
            simpa using hcons_atom [.A] t₂ (Or.inl rfl) (by omega)
          · cases hr
            obtain ⟨t₁, cs₁, rfl⟩ := forest_cons_cases cs
            obtain ⟨t₂, cs₂, rfl⟩ := forest_cons_cases cs₁
            obtain rfl := forest_nil_eq cs₂
            obtain rfl := tree_term_eq t₁
            simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
              DerivationTree.depth_term, DerivationForest.depth_nil, Nat.max_zero,
              Nat.zero_max] at ht
            simpa using hcons_atom [.B] t₂ (Or.inr (Or.inl rfl)) (by omega)
          · cases hr
            obtain ⟨t₁, cs₁, rfl⟩ := forest_cons_cases cs
            obtain ⟨t₂, cs₂, rfl⟩ := forest_cons_cases cs₁
            obtain rfl := forest_nil_eq cs₂
            obtain rfl := tree_term_eq t₁
            simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
              DerivationTree.depth_term, DerivationForest.depth_nil, Nat.max_zero,
              Nat.zero_max] at ht
            simpa using hcons_atom [.S'] t₂ (Or.inr (Or.inr (Or.inl rfl))) (by omega)
          · cases hr
            obtain ⟨t₁, cs₁, rfl⟩ := forest_cons_cases cs
            obtain ⟨t₂, cs₂, rfl⟩ := forest_cons_cases cs₁
            obtain ⟨t₃, cs₃, rfl⟩ := forest_cons_cases cs₂
            obtain ⟨t₄, cs₄, rfl⟩ := forest_cons_cases cs₃
            obtain ⟨t₅, cs₅, rfl⟩ := forest_cons_cases cs₄
            obtain ⟨t₆, cs₆, rfl⟩ := forest_cons_cases cs₅
            obtain rfl := forest_nil_eq cs₆
            obtain rfl := tree_term_eq t₁
            obtain rfl := tree_term_eq t₂
            obtain rfl := tree_term_eq t₃
            obtain rfl := tree_term_eq t₄
            obtain rfl := tree_term_eq t₅
            simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
              DerivationTree.depth_term, DerivationForest.depth_nil,
              Nat.max_zero, Nat.zero_max] at ht
            simpa [abbbaWord] using
              hcons_atom abbbaWord t₆ (Or.inr (Or.inr (Or.inr rfl))) (by omega)
          · cases hr; contradiction
    exact hrec t.depth t le_rfl
  · intro hw
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    clear hw
    induction S with
    | nil =>
      exact ⟨.nodeEps (G := rHatGrammar) () (by simp [rHatGrammar]), by simp⟩
    | cons a S ih =>
      obtain ⟨t, ht⟩ := ih (fun y hy ↦ hS y (List.mem_cons_of_mem a hy))
      rcases hS a List.mem_cons_self with rfl | rfl | rfl | rfl
      · refine ⟨.node (G := rHatGrammar) () (by simp) (by simp [rHatGrammar])
          (.cons (.term .A) (.cons t .nil)), ?_⟩
        simp [ht]
      · refine ⟨.node (G := rHatGrammar) () (by simp) (by simp [rHatGrammar])
          (.cons (.term .B) (.cons t .nil)), ?_⟩
        simp [ht]
      · refine ⟨.node (G := rHatGrammar) () (by simp) (by simp [rHatGrammar])
          (.cons (.term .S') (.cons t .nil)), ?_⟩
        simp [ht]
      · refine ⟨.node (G := rHatGrammar) () (by simp) (by simp [rHatGrammar])
          (.cons (.term .Abar) (.cons (.term .Bbar) (.cons (.term .Bbar)
            (.cons (.term .Bbar) (.cons (.term .Abar) (.cons t .nil)))))), ?_⟩
        simp [ht]

/-! ### Non-Context-Free CTCG Witness (`{a^n b^n c^n | n ≥ 1} ∈ CTC`) -/

/-- Three-letter terminal alphabet `{a, b, c}`. -/
inductive ABCTerm : Type
  /-- Terminal `a`. -/
  | a
  /-- Terminal `b`. -/
  | b
  /-- Terminal `c`. -/
  | c
deriving DecidableEq, Repr

instance : Fintype ABCTerm where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- Nonterminals for the `{a^n b^n c^n | n ≥ 1}` conclusive tree-controlled grammar. -/
inductive ABCNT : Type
  /-- Start nonterminal `S`. -/
  | S
  /-- Branch nonterminals `A`, `B`, `C`. -/
  | A | B | C
  /-- Synchronization step-1 nonterminals `A₁`, `B₁`, `C₁`. -/
  | A1 | B1 | C1
  /-- Synchronization step-2 nonterminals `A₂`, `B₂`, `C₂`. -/
  | A2 | B2 | C2
deriving DecidableEq, Repr

instance : Fintype ABCNT where
  elems := {.S, .A, .B, .C, .A1, .B1, .C1, .A2, .B2, .C2}
  complete x := by cases x <;> simp

/-- Context-free grammar for `{a^n b^n c^n | n ≥ 1}` under conclusive tree control. -/
abbrev abcCFG : ContextFreeGrammar ABCTerm where
  NT := ABCNT
  initial := .S
  rules :=
    { ⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .C]⟩,
      ⟨.A, [.terminal .a, .nonterminal .A]⟩, ⟨.A, [.terminal .a, .nonterminal .A1]⟩,
      ⟨.B, [.terminal .b, .nonterminal .B]⟩, ⟨.B, [.terminal .b, .nonterminal .B1]⟩,
      ⟨.C, [.terminal .c, .nonterminal .C]⟩, ⟨.C, [.terminal .c, .nonterminal .C1]⟩,
      ⟨.A1, [.nonterminal .A2]⟩, ⟨.B1, [.nonterminal .B2]⟩, ⟨.C1, [.nonterminal .C2]⟩,
      ⟨.A2, []⟩, ⟨.B2, []⟩, ⟨.C2, []⟩ }

/-- Union-free regular control language `R_abc = {A₂ B₂ C₂}*`. -/
def abcR : Language (Symbol ABCTerm ABCNT) :=
  ({[.nonterminal .A2, .nonterminal .B2, .nonterminal .C2]} :
    Language (Symbol ABCTerm ABCNT))∗

/-- `abcR` is union-free regular. -/
theorem abcR_isUnionFreeRegular : IsUnionFreeRegular abcR :=
  .kstar (.singleton _)

/-- Conclusive tree-controlled grammar generating `{a^n b^n c^n | n ≥ 1}`. -/
abbrev abcCTCG : TreeControlledGrammar ABCTerm where
  G := abcCFG
  R := abcR
  isRegular_R := abcR_isUnionFreeRegular.isRegular

private theorem mem_abcCFG_rules_iff (r : ContextFreeRule ABCTerm ABCNT) :
    r ∈ abcCFG.rules ↔
      r = ⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .C]⟩ ∨
      r = ⟨.A, [.terminal .a, .nonterminal .A]⟩ ∨ r = ⟨.A, [.terminal .a, .nonterminal .A1]⟩ ∨
      r = ⟨.B, [.terminal .b, .nonterminal .B]⟩ ∨ r = ⟨.B, [.terminal .b, .nonterminal .B1]⟩ ∨
      r = ⟨.C, [.terminal .c, .nonterminal .C]⟩ ∨ r = ⟨.C, [.terminal .c, .nonterminal .C1]⟩ ∨
      r = ⟨.A1, [.nonterminal .A2]⟩ ∨ r = ⟨.B1, [.nonterminal .B2]⟩ ∨
      r = ⟨.C1, [.nonterminal .C2]⟩ ∨
      r = ⟨.A2, []⟩ ∨ r = ⟨.B2, []⟩ ∨ r = ⟨.C2, []⟩ := by
  simp [abcCFG]

/-- Helper builder for a branch of `abcCFG` generating `x^n` (`n ≥ 1`). -/
private def buildABCBranch (x : ABCTerm) (X X1 X2 : ABCNT)
    (hrec : ⟨X, [.terminal x, .nonterminal X]⟩ ∈ abcCFG.rules)
    (hstop : ⟨X, [.terminal x, .nonterminal X1]⟩ ∈ abcCFG.rules)
    (h12 : ⟨X1, [.nonterminal X2]⟩ ∈ abcCFG.rules)
    (heps : ⟨X2, []⟩ ∈ abcCFG.rules) :
    ℕ → DerivationTree abcCFG (.nonterminal X)
  | 0 =>
    .node (G := abcCFG) X (by simp) hstop
      (.cons (.term x) (.cons (.node (G := abcCFG) X1 (by simp) h12
        (.cons (.nodeEps (G := abcCFG) X2 heps) .nil)) .nil))
  | k + 1 =>
    .node (G := abcCFG) X (by simp) hrec
      (.cons (.term x) (.cons (buildABCBranch x X X1 X2 hrec hstop h12 heps k) .nil))

private theorem buildABCBranch_spec (x : ABCTerm) (X X1 X2 : ABCNT)
    (hrec : ⟨X, [.terminal x, .nonterminal X]⟩ ∈ abcCFG.rules)
    (hstop : ⟨X, [.terminal x, .nonterminal X1]⟩ ∈ abcCFG.rules)
    (h12 : ⟨X1, [.nonterminal X2]⟩ ∈ abcCFG.rules)
    (heps : ⟨X2, []⟩ ∈ abcCFG.rules) (k : ℕ) :
    let t := buildABCBranch x X X1 X2 hrec hstop h12 heps k
    t.frontier = List.replicate (k + 1) x ∧
    t.hasTerminal = true ∧
    t.generativeDepth = k + 1 ∧
    t.depth = k + 3 ∧
    t.level (k + 2) = [.nonterminal X2] ∧
    (∀ i, k + 2 < i → t.level i = []) := by
  induction k with
  | zero =>
    refine ⟨by simp [buildABCBranch], by simp [buildABCBranch], by simp [buildABCBranch],
      by simp [buildABCBranch], by simp [buildABCBranch], fun i hi ↦ ?_⟩
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => omega
        | succ i => simp [buildABCBranch]
  | succ k ih =>
    obtain ⟨hf, hht, hg, hd, hl, hgt⟩ := ih
    refine ⟨by simp [buildABCBranch, hf, List.replicate_succ],
      by simp [buildABCBranch, hht],
      by simp [buildABCBranch, hht, hg, Nat.add_comm],
      by
        simp only [buildABCBranch, DerivationTree.depth_node, DerivationForest.depth_cons,
          DerivationTree.depth_term, DerivationForest.depth_nil, Nat.max_zero,
          Nat.zero_max, hd]
        omega,
      by simp [buildABCBranch, hl],
      fun i hi ↦ ?_⟩
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => omega
      | succ i =>
        simp [buildABCBranch, hgt (i + 1) (by omega)]

/-- Every `abcCFG` tree rooted at `X ∈ {A, B, C}` is a linear chain of some length `m ≥ 1`. -/
private theorem abcBranch_classify (x : ABCTerm) (X X1 X2 : ABCNT)
    (hX : ∀ r ∈ abcCFG.rules, r.input = X →
      r.output = [.terminal x, .nonterminal X] ∨ r.output = [.terminal x, .nonterminal X1])
    (hX1 : ∀ r ∈ abcCFG.rules, r.input = X1 → r.output = [.nonterminal X2])
    (hX2 : ∀ r ∈ abcCFG.rules, r.input = X2 → r.output = []) :
    ∀ n (t : DerivationTree abcCFG (.nonterminal X)), t.depth ≤ n →
      ∃ m ≥ 1, t.frontier = List.replicate m x ∧
        t.hasTerminal = true ∧
        t.generativeDepth = m ∧
        t.depth = m + 2 ∧
        (∀ i, m < i → t.level i = if i = m + 1 then [.nonterminal X2] else []) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t <;> simp at ht
  | succ n ih =>
    intro t ht
    cases t with
    | nodeEps _ hr =>
      have := hX ⟨X, []⟩ hr rfl
      simp at this
    | node _ hne hr cs =>
      rcases hX ⟨X, _⟩ hr rfl with heq | heq
      · cases heq
        obtain ⟨tx, cs₁, rfl⟩ := forest_cons_cases cs
        obtain ⟨tX, cs₂, rfl⟩ := forest_cons_cases cs₁
        obtain rfl := forest_nil_eq cs₂
        obtain rfl := tree_term_eq tx
        simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
          DerivationTree.depth_term, DerivationForest.depth_nil, Nat.max_zero,
          Nat.zero_max] at ht
        obtain ⟨m, hm, hf, hht, hg, hd, hlev⟩ := ih tX (by omega)
        refine ⟨m + 1, by omega, by simp [hf, List.replicate_succ],
          by simp [hht], by simp [hht, hg, Nat.add_comm],
          by
            simp only [DerivationTree.depth_node, DerivationForest.depth_cons,
              DerivationTree.depth_term, DerivationForest.depth_nil, Nat.max_zero,
              Nat.zero_max, hd]
            omega,
          fun i hi ↦ ?_⟩
        cases i with
        | zero => omega
        | succ i =>
          cases i with
          | zero => omega
          | succ i =>
            have hsub := hlev (i + 1) (by omega)
            simp only [DerivationTree.level_node_succ, DerivationForest.level_cons,
              DerivationTree.level_term_succ, DerivationForest.level_nil, List.nil_append,
              List.append_nil, hsub]
            by_cases h : i = m <;> simp [h]
      · cases heq
        obtain ⟨tx, cs₁, rfl⟩ := forest_cons_cases cs
        obtain ⟨t1, cs₂, rfl⟩ := forest_cons_cases cs₁
        obtain rfl := forest_nil_eq cs₂
        obtain rfl := tree_term_eq tx
        cases t1 with
        | nodeEps _ hr1 =>
          have := hX1 ⟨X1, []⟩ hr1 rfl
          simp at this
        | node _ hne1 hr1 cs1 =>
          have heq1 := hX1 ⟨X1, _⟩ hr1 rfl
          cases heq1
          obtain ⟨t2, cs2, rfl⟩ := forest_cons_cases cs1
          obtain rfl := forest_nil_eq cs2
          cases t2 with
          | nodeEps _ hr2 =>
            refine ⟨1, le_rfl, by simp, by simp, by simp, by simp, fun i hi ↦ ?_⟩
            cases i with
            | zero => omega
            | succ i =>
              cases i with
              | zero => omega
              | succ i =>
                cases i with
                | zero => simp
                | succ i => simp
          | node _ hne2 hr2 _ =>
            exact absurd (hX2 ⟨X2, _⟩ hr2 rfl) hne2

/-- Non-context-free witness in `CTC`: `abcCTCG` (with union-free regular control language
`{A₂ B₂ C₂}*`) generates `{a^n b^n c^n | n ≥ 1}`. -/
theorem abcCTCG_conclusiveLanguage :
    abcCTCG.conclusiveLanguage =
      { w : List ABCTerm | ∃ n : ℕ, 1 ≤ n ∧
        w = List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c } := by
  ext w
  rw [mem_conclusiveLanguage_iff]
  constructor
  · rintro ⟨t, rfl, hcc⟩
    cases t with
    | nodeEps _ hr => simp [abcCFG] at hr
    | node nt hne hr cs =>
      rw [mem_abcCFG_rules_iff] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h
      · cases h
        obtain ⟨tA, cs₁, rfl⟩ := forest_cons_cases cs
        obtain ⟨tB, cs₂, rfl⟩ := forest_cons_cases cs₁
        obtain ⟨tC, cs₃, rfl⟩ := forest_cons_cases cs₂
        obtain rfl := forest_nil_eq cs₃
        obtain ⟨i, hi, hfA, hhtA, hgA, hdA, hlA⟩ :=
          abcBranch_classify .a .A .A1 .A2 (by decide) (by decide) (by decide) tA.depth tA le_rfl
        obtain ⟨j, hj, hfB, hhtB, hgB, hdB, hlB⟩ :=
          abcBranch_classify .b .B .B1 .B2 (by decide) (by decide) (by decide) tB.depth tB le_rfl
        obtain ⟨k, hk, hfC, hhtC, hgC, hdC, hlC⟩ :=
          abcBranch_classify .c .C .C1 .C2 (by decide) (by decide) (by decide) tC.depth tC le_rfl
        set m := max i (max j k)
        let t₀ : DerivationTree abcCTCG.G (.nonterminal abcCTCG.G.initial) :=
          .node abcCTCG.G.initial hne hr (.cons tA (.cons tB (.cons tC .nil)))
        have ht_gen : t₀.generativeDepth = m + 1 := by
          simp only [t₀, DerivationTree.generativeDepth_node, DerivationForest.hasTerminal_cons,
            DerivationForest.hasTerminal_nil, DerivationForest.generativeDepth_cons,
            hhtA, hhtB, hhtC, hgA, hgB, hgC, Bool.or_false, Bool.or_true, ↓reduceIte]
          omega
        have ht_dep : t₀.depth = m + 3 := by
          simp only [t₀, DerivationTree.depth_node, DerivationForest.depth_cons,
            DerivationForest.depth_nil, Nat.max_zero, hdA, hdB, hdC]
          omega
        have hlev : t₀.level (m + 2) ∈ abcR :=
          (conclusiveCondition_iff.mp hcc) (m + 2) (by rw [ht_gen]; omega) (by rw [ht_dep]; omega)
        have hl_eq :
            t₀.level (m + 2) =
            (if m + 1 = i + 1 then [.nonterminal .A2] else []) ++
            (if m + 1 = j + 1 then [.nonterminal .B2] else []) ++
            (if m + 1 = k + 1 then [.nonterminal .C2] else []) := by
          simp only [t₀, DerivationTree.level_node_succ, DerivationForest.level_cons,
            DerivationForest.level_nil, List.append_nil,
            hlA (m + 1) (by omega), hlB (m + 1) (by omega), hlC (m + 1) (by omega),
            List.append_assoc]
        rw [hl_eq] at hlev
        obtain ⟨Llist, hS_eq, hS⟩ := Language.mem_kstar.mp hlev
        have hlen_le : Llist.flatten.length ≤ 3 := by
          rw [← hS_eq]
          split_ifs <;> simp
        have hlen_pos : 0 < Llist.flatten.length := by
          rw [← hS_eq]
          have hmax : m = i ∨ m = j ∨ m = k := by omega
          rcases hmax with hm | hm | hm
          · have h1 : m + 1 = i + 1 := by omega
            simp [h1]
          · have h1 : m + 1 = j + 1 := by omega
            simp [h1]
          · have h1 : m + 1 = k + 1 := by omega
            simp [h1]
        have hS_len : Llist.length = 1 := by
          have h3 : ∀ L : List (List (Symbol ABCTerm ABCNT)),
              (∀ y ∈ L, y = [.nonterminal .A2, .nonterminal .B2, .nonterminal .C2]) →
              L.flatten.length = 3 * L.length := by
            intro L hL
            induction L with
            | nil => simp
            | cons y L ihL =>
              have hy := hL y List.mem_cons_self
              rw [List.flatten_cons, List.length_append, hy,
                ihL (fun z hz ↦ hL z (List.mem_cons_of_mem y hz))]
              simp only [List.length_cons, List.length_nil]
              omega
          have h3S := h3 Llist (fun y hy ↦ hS y hy)
          omega
        cases Llist with
        | nil => simp at hS_len
        | cons y Ltail =>
          cases Ltail with
          | cons _ _ => simp at hS_len
          | nil =>
            have hy : y = [.nonterminal .A2, .nonterminal .B2, .nonterminal .C2] :=
              hS y List.mem_cons_self
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hy] at hS_eq
            have hlen3 := congrArg List.length hS_eq
            have heq_ijk : i = m ∧ j = m ∧ k = m := by
              split_ifs at hlen3 <;>
                simp only [List.length_append, List.length_cons, List.length_nil] at hlen3 <;>
                omega
            obtain ⟨hi_m, hj_m, hk_m⟩ := heq_ijk
            exact ⟨m, by omega, by simp [hfA, hfB, hfC, hi_m, hj_m, hk_m, List.append_assoc]⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
  · rintro ⟨n, hn, rfl⟩
    let k := n - 1
    have hk : k + 1 = n := by omega
    let tA := buildABCBranch .a .A .A1 .A2
      (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) k
    let tB := buildABCBranch .b .B .B1 .B2
      (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) k
    let tC := buildABCBranch .c .C .C1 .C2
      (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) k
    have hA := buildABCBranch_spec .a .A .A1 .A2
      (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) k
    have hB := buildABCBranch_spec .b .B .B1 .B2
      (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) k
    have hC := buildABCBranch_spec .c .C .C1 .C2
      (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) (by simp [abcCFG]) k
    let t : DerivationTree abcCFG (.nonterminal .S) :=
      .node (G := abcCFG) .S (by simp) (by simp [abcCFG]) (.cons tA (.cons tB (.cons tC .nil)))
    refine ⟨t, by simp [t, tA, tB, tC, hA.1, hB.1, hC.1, hk, List.append_assoc],
      conclusiveCondition_iff.mpr fun i hi hd ↦ ?_⟩
    have ht_gen : t.generativeDepth = k + 2 := by
      simp only [t, tA, tB, tC, DerivationTree.generativeDepth_node,
        DerivationForest.hasTerminal_cons, DerivationForest.hasTerminal_nil,
        DerivationForest.generativeDepth_cons, hA.2.1, hB.2.1, hC.2.1,
        hA.2.2.1, hB.2.2.1, hC.2.2.1, Bool.or_false, Bool.or_true, ↓reduceIte, max_self]
      omega
    have ht_dep : t.depth = k + 4 := by
      simp only [t, tA, tB, tC, DerivationTree.depth_node, DerivationForest.depth_cons,
        DerivationForest.depth_nil, Nat.max_zero,
        hA.2.2.2.1, hB.2.2.2.1, hC.2.2.2.1, max_self]
      omega
    have hcases : i = k + 3 ∨ i = k + 4 := by omega
    change t.level i ∈ abcR
    rcases hcases with rfl | rfl
    · refine Language.mem_kstar.mpr
        ⟨[[.nonterminal .A2, .nonterminal .B2, .nonterminal .C2]], ?_, by simp⟩
      simp [t, tA, tB, tC, hA.2.2.2.2.1, hB.2.2.2.2.1, hC.2.2.2.2.1]
    · have hnil : t.level (k + 4) = [] := by
        simp [t, tA, tB, tC, hA.2.2.2.2.2 (k + 3) (by omega),
          hB.2.2.2.2.2 (k + 3) (by omega), hC.2.2.2.2.2 (k + 3) (by omega)]
      rw [hnil]
      exact Language.nil_mem_kstar _

end Papers.arxiv_2208_14728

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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Derivation-Tree Contexts, Frontier Bounds, and Belt Shortening

This module supplies the derivation-tree context infrastructure, frontier-depth bounds, and
short-tree / short-belt lemmas used by `Papers.arxiv_2208_14728.PumpingLemma` to prove the
conclusive tree-controlled grammar pumping lemma.

## Main definitions

* `activeNTs`, `cfgM`, `cfgK`, `cfgDelta`: structural size parameters of a context-free grammar
  `G` (`M = max 1 |activeNTs G|`, `K = max 2 (max |rhs|)`, `Δ = (2M)!`).
* `DerivationTree.size`, `DerivationForest.size`: node counts of derivation trees and forests.
* `DerivationContext`: one-hole context from a root nonterminal `A` to a hole nonterminal `B`,
  with operations `plug`, `comp`, `pow`, `spineDepth`, `sideFrontierLen`, `hasSideTerminal`,
  and `maxSideDepth`.

## Main results

* `DerivationTree.frontier_length_le_pow_depth`,
  `DerivationTree.frontier_length_le_pow_generativeDepth`: frontier-length bounds in terms of
  `cfgK G`, `depth`, and `generativeDepth`.
* `exists_short_tree`, `exists_short_nil_tree`, `exists_short_terminal_tree`: bounded-depth
  tree shortening (`≤ M` for arbitrary or empty-frontier trees; `≤ 2M` for nonempty-frontier
  trees).
* `exists_delta_nil_belt`, `exists_delta_any_belt`, `exists_delta_term_belt`: uniform
  `Δ`-depth belt contexts with bounded `maxSideDepth` and `sideFrontierLen`.
-/

namespace Papers.arxiv_2208_14728

public section

universe u

/-! ### Tree / Forest Size and Auxiliary Identities -/

mutual
/-- Node count of a derivation tree (always positive). -/
def DerivationTree.size {T : Type u} {G : ContextFreeGrammar T} {s : Symbol T G.NT} :
    DerivationTree G s → ℕ
  | .term _ => 1
  | .nodeEps _ _ => 1
  | .node _ _ _ cs => 1 + cs.size

/-- Total node count of a derivation forest. -/
def DerivationForest.size {T : Type u} {G : ContextFreeGrammar T}
    {ss : List (Symbol T G.NT)} : DerivationForest G ss → ℕ
  | .nil => 0
  | .cons h t => h.size + t.size
end

/-- `size` of a terminal leaf. -/
@[simp]
theorem DerivationTree.size_term {T : Type u} {G : ContextFreeGrammar T} (a : T) :
    (DerivationTree.term (G := G) a).size = 1 := by rfl

/-- `size` of an `ε`-production tree. -/
@[simp]
theorem DerivationTree.size_nodeEps {T : Type u} {G : ContextFreeGrammar T}
    (nt : G.NT) (h : ⟨nt, []⟩ ∈ G.rules) :
    (DerivationTree.nodeEps nt h).size = 1 := by rfl

/-- `size` of a nonempty production node. -/
@[simp]
theorem DerivationTree.size_node {T : Type u} {G : ContextFreeGrammar T}
    (nt : G.NT) {rhs : List (Symbol T G.NT)} (hne : rhs ≠ [])
    (h : ⟨nt, rhs⟩ ∈ G.rules) (cs : DerivationForest G rhs) :
    (DerivationTree.node nt hne h cs).size = 1 + cs.size := by rfl

/-- `size` of the empty forest. -/
@[simp]
theorem DerivationForest.size_nil {T : Type u} {G : ContextFreeGrammar T} :
    (DerivationForest.nil (G := G)).size = 0 := by rfl

/-- `size` of a cons forest. -/
@[simp]
theorem DerivationForest.size_cons {T : Type u} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} {ss : List (Symbol T G.NT)}
    (hd : DerivationTree G s) (tl : DerivationForest G ss) :
    (DerivationForest.cons hd tl).size = hd.size + tl.size := by rfl

/-- Every derivation tree has positive `size`. -/
theorem DerivationTree.size_pos {T : Type u} {G : ContextFreeGrammar T} {s : Symbol T G.NT} :
    (t : DerivationTree G s) → 1 ≤ t.size
  | .term _ => le_rfl
  | .nodeEps _ _ => le_rfl
  | .node _ _ _ _ => Nat.le_add_right 1 _

/-- `size` of an appended derivation forest. -/
theorem DerivationForest.size_append {T : Type u} {G : ContextFreeGrammar T}
    {u v : List (Symbol T G.NT)} :
    (f : DerivationForest G u) → (g : DerivationForest G v) →
      (f.append g).size = f.size + g.size
  | .nil, _ => by simp
  | .cons _ tl, g => by
    simp [DerivationForest.size_append tl g, Nat.add_assoc]

/-- `hasTerminal` of an appended derivation forest. -/
theorem DerivationForest.hasTerminal_append {T : Type u} {G : ContextFreeGrammar T}
    {u v : List (Symbol T G.NT)} :
    (f : DerivationForest G u) → (g : DerivationForest G v) →
      (f.append g).hasTerminal = (f.hasTerminal || g.hasTerminal)
  | .nil, _ => by simp
  | .cons _ tl, g => by
    simp [DerivationForest.hasTerminal_append tl g, Bool.or_assoc]

/-- `generativeDepth` of an appended derivation forest. -/
theorem DerivationForest.generativeDepth_append {T : Type u} {G : ContextFreeGrammar T}
    {u v : List (Symbol T G.NT)} :
    (f : DerivationForest G u) → (g : DerivationForest G v) →
      (f.append g).generativeDepth =
        match f.hasTerminal, g.hasTerminal with
        | true, true => max f.generativeDepth g.generativeDepth
        | true, false => f.generativeDepth
        | false, true => g.generativeDepth
        | false, false => 0
  | .nil, g => by
    simp only [DerivationForest.append_nil_left, DerivationForest.hasTerminal_nil]
    cases hg : g.hasTerminal
    · cases g with
      | nil => simp
      | cons hd tl =>
        simp only [DerivationForest.hasTerminal_cons, Bool.or_eq_false_iff] at hg
        simp [hg.1, hg.2]
    · simp
  | .cons hd tl, g => by
    simp only [DerivationForest.append_cons, DerivationForest.generativeDepth_cons,
      DerivationForest.hasTerminal_cons, DerivationForest.hasTerminal_append tl g,
      DerivationForest.generativeDepth_append tl g]
    cases hd.hasTerminal <;> cases tl.hasTerminal <;> cases g.hasTerminal <;>
      simp [max_assoc]

mutual
/-- Every level strictly deeper than `t.depth` is empty. -/
theorem DerivationTree.level_eq_nil_of_gt_depth {T : Type u} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} :
    (t : DerivationTree G s) → ∀ {i : ℕ}, t.depth < i → t.level i = []
  | .term _, i, hi => by
    cases i with
    | zero => simp at hi
    | succ _ => simp
  | .nodeEps _ _, i, hi => by
    cases i with
    | zero => simp at hi
    | succ _ => simp
  | .node _ _ _ cs, i, hi => by
    cases i with
    | zero => simp at hi
    | succ j =>
      simp only [DerivationTree.depth_node] at hi
      rw [DerivationTree.level_node_succ]
      exact cs.level_eq_nil_of_gt_depth (by omega)

/-- Every level strictly deeper than `f.depth` is empty. -/
theorem DerivationForest.level_eq_nil_of_gt_depth {T : Type u} {G : ContextFreeGrammar T}
    {ss : List (Symbol T G.NT)} :
    (f : DerivationForest G ss) → ∀ {i : ℕ}, f.depth < i → f.level i = []
  | .nil, _, _ => by simp
  | .cons hd tl, i, hi => by
    simp only [DerivationForest.depth_cons] at hi
    rw [DerivationForest.level_cons, hd.level_eq_nil_of_gt_depth (by omega),
      tl.level_eq_nil_of_gt_depth (by omega), List.nil_append]
end

/-- `hasTerminal = false` iff `frontier = []`. -/
theorem DerivationTree.hasTerminal_eq_false_iff {T : Type u} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} (t : DerivationTree G s) :
    t.hasTerminal = false ↔ t.frontier = [] := by
  have h := t.hasTerminal_eq_true_iff
  cases ht : t.hasTerminal
  · simp only [ht, Bool.false_eq_true, false_iff, not_not] at h
    simpa using h
  · simp only [ht, true_iff] at h
    simp [h]

/-- `hasTerminal = false` iff `frontier = []` for forests. -/
theorem DerivationForest.hasTerminal_eq_false_iff {T : Type u} {G : ContextFreeGrammar T}
    {ss : List (Symbol T G.NT)} (f : DerivationForest G ss) :
    f.hasTerminal = false ↔ f.frontier = [] := by
  have h := f.hasTerminal_eq_true_iff
  cases hf : f.hasTerminal
  · simp only [hf, Bool.false_eq_true, false_iff, not_not] at h
    simpa using h
  · simp only [hf, true_iff] at h
    simp [h]

/-! ### Grammar Parameters `M`, `K`, and `Δ` -/

/-- The finite set of nonterminals appearing on the left-hand side of at least one rule of `G`. -/
noncomputable def activeNTs {T : Type u} (G : ContextFreeGrammar T) : Finset G.NT := by
  classical exact G.rules.image (·.input)

/-- Any rule input belongs to `activeNTs G`. -/
theorem mem_activeNTs_of_rule {T : Type u} {G : ContextFreeGrammar T}
    {nt : G.NT} {rhs : List (Symbol T G.NT)} (hr : ⟨nt, rhs⟩ ∈ G.rules) :
    nt ∈ activeNTs G := by
  classical
  unfold activeNTs
  exact Finset.mem_image.mpr ⟨⟨nt, rhs⟩, hr, rfl⟩

/-- Bound `M = max 1 |activeNTs G|` on the number of active nonterminals of `G`. -/
noncomputable def cfgM {T : Type u} (G : ContextFreeGrammar T) : ℕ :=
  max 1 (activeNTs G).card

/-- Branching factor `K = max 2 (max_{r ∈ G.rules} |r.output|)` of `G`. -/
def cfgK {T : Type u} (G : ContextFreeGrammar T) : ℕ :=
  max 2 (G.rules.sup (fun r ↦ r.output.length))

/-- Uniform shift period `Δ = (2 * cfgM G)!`. -/
noncomputable def cfgDelta {T : Type u} (G : ContextFreeGrammar T) : ℕ :=
  Nat.factorial (2 * cfgM G)

/-- `1 ≤ cfgM G`. -/
theorem one_le_cfgM {T : Type u} (G : ContextFreeGrammar T) : 1 ≤ cfgM G :=
  le_max_left _ _

/-- `(activeNTs G).card ≤ cfgM G`. -/
theorem card_activeNTs_le_cfgM {T : Type u} (G : ContextFreeGrammar T) :
    (activeNTs G).card ≤ cfgM G :=
  le_max_right _ _

/-- `2 ≤ cfgK G`. -/
theorem two_le_cfgK {T : Type u} (G : ContextFreeGrammar T) : 2 ≤ cfgK G :=
  le_max_left _ _

/-- Every rule right-hand side has length at most `cfgK G`. -/
theorem rule_output_length_le_cfgK {T : Type u} {G : ContextFreeGrammar T}
    {nt : G.NT} {rhs : List (Symbol T G.NT)} (hr : ⟨nt, rhs⟩ ∈ G.rules) :
    rhs.length ≤ cfgK G :=
  le_trans (Finset.le_sup (f := fun r : ContextFreeRule T G.NT ↦ r.output.length) hr)
    (le_max_right _ _)

/-- `1 ≤ cfgDelta G`. -/
theorem one_le_cfgDelta {T : Type u} (G : ContextFreeGrammar T) : 1 ≤ cfgDelta G :=
  Nat.factorial_pos _

/-- `2 * cfgM G ≤ cfgDelta G`. -/
theorem two_mul_cfgM_le_cfgDelta {T : Type u} (G : ContextFreeGrammar T) :
    2 * cfgM G ≤ cfgDelta G :=
  Nat.self_le_factorial _

/-- Every positive integer `d ≤ 2 * cfgM G` divides `cfgDelta G`. -/
theorem dvd_cfgDelta {T : Type u} (G : ContextFreeGrammar T) {d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * cfgM G) : d ∣ cfgDelta G :=
  Nat.dvd_factorial hd1 hd2

/-! ### Frontier-Length Upper Bounds -/

mutual
/-- Frontier length is bounded by `(cfgK G) ^ t.depth`. -/
theorem DerivationTree.frontier_length_le_pow_depth {T : Type u} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} :
    (t : DerivationTree G s) → t.frontier.length ≤ (cfgK G) ^ t.depth
  | .term _ => by simp
  | .nodeEps _ _ => by simp
  | .node _ _ hr cs => by
    have hK := rule_output_length_le_cfgK hr
    have hcs := cs.frontier_length_le_mul_pow_depth
    have hstep : cs.frontier.length ≤ cfgK G * (cfgK G) ^ cs.depth :=
      le_trans hcs (Nat.mul_le_mul_right _ hK)
    rw [DerivationTree.frontier_node, DerivationTree.depth_node, Nat.add_comm 1, Nat.pow_succ,
      Nat.mul_comm]
    exact hstep

/-- Forest frontier length is bounded by `ss.length * (cfgK G) ^ f.depth`. -/
theorem DerivationForest.frontier_length_le_mul_pow_depth {T : Type u}
    {G : ContextFreeGrammar T} {ss : List (Symbol T G.NT)} :
    (f : DerivationForest G ss) → f.frontier.length ≤ ss.length * (cfgK G) ^ f.depth
  | .nil => by simp
  | .cons hd tl => by
    have h1 := hd.frontier_length_le_pow_depth
    have h2 := tl.frontier_length_le_mul_pow_depth
    have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
    have hp1 : (cfgK G) ^ hd.depth ≤ (cfgK G) ^ max hd.depth tl.depth :=
      Nat.pow_le_pow_right hK (le_max_left _ _)
    have hp2 : (cfgK G) ^ tl.depth ≤ (cfgK G) ^ max hd.depth tl.depth :=
      Nat.pow_le_pow_right hK (le_max_right _ _)
    have hsum : hd.frontier.length + tl.frontier.length ≤
        (cfgK G) ^ max hd.depth tl.depth + _ * (cfgK G) ^ max hd.depth tl.depth :=
      Nat.add_le_add (le_trans h1 hp1) (le_trans h2 (Nat.mul_le_mul_left _ hp2))
    simpa [Nat.add_mul, Nat.add_comm] using hsum
end

mutual
/-- Frontier length is bounded by `(cfgK G) ^ t.generativeDepth`. -/
theorem DerivationTree.frontier_length_le_pow_generativeDepth {T : Type u}
    {G : ContextFreeGrammar T} {s : Symbol T G.NT} :
    (t : DerivationTree G s) → t.frontier.length ≤ (cfgK G) ^ t.generativeDepth
  | .term _ => by simp
  | .nodeEps _ _ => by simp
  | .node _ _ hr cs => by
    by_cases ht : cs.hasTerminal = true
    · have hK := rule_output_length_le_cfgK hr
      have hcs := cs.frontier_length_le_mul_pow_generativeDepth
      have hstep : cs.frontier.length ≤ cfgK G * (cfgK G) ^ cs.generativeDepth :=
        le_trans hcs (Nat.mul_le_mul_right _ hK)
      rw [DerivationTree.frontier_node, DerivationTree.generativeDepth_node]
      simp only [ht, ↓reduceIte]
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
      exact hstep
    · have hfalse : cs.hasTerminal = false := Bool.eq_false_iff.mpr ht
      have hnil : cs.frontier = [] := cs.hasTerminal_eq_false_iff.mp hfalse
      simp [hnil]

/-- Forest frontier length is bounded by `ss.length * (cfgK G) ^ f.generativeDepth`. -/
theorem DerivationForest.frontier_length_le_mul_pow_generativeDepth {T : Type u}
    {G : ContextFreeGrammar T} {ss : List (Symbol T G.NT)} :
    (f : DerivationForest G ss) → f.frontier.length ≤ ss.length * (cfgK G) ^ f.generativeDepth
  | .nil => by simp
  | .cons hd tl => by
    have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
    cases h1 : hd.hasTerminal <;> cases h2 : tl.hasTerminal
    · have hn1 : hd.frontier = [] := hd.hasTerminal_eq_false_iff.mp h1
      have hn2 : tl.frontier = [] := tl.hasTerminal_eq_false_iff.mp h2
      simp [hn1, hn2]
    · have hn1 : hd.frontier = [] := hd.hasTerminal_eq_false_iff.mp h1
      have htl := tl.frontier_length_le_mul_pow_generativeDepth
      simp only [DerivationForest.frontier_cons, hn1, List.nil_append,
        DerivationForest.generativeDepth_cons, h1, h2, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega
    · have hn2 : tl.frontier = [] := tl.hasTerminal_eq_false_iff.mp h2
      have hhd := hd.frontier_length_le_pow_generativeDepth
      simp only [DerivationForest.frontier_cons, hn2, List.append_nil,
        DerivationForest.generativeDepth_cons, h1, h2, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega
    · have hhd := hd.frontier_length_le_pow_generativeDepth
      have htl := tl.frontier_length_le_mul_pow_generativeDepth
      have hp1 : (cfgK G) ^ hd.generativeDepth ≤
          (cfgK G) ^ max hd.generativeDepth tl.generativeDepth :=
        Nat.pow_le_pow_right hK (le_max_left _ _)
      have hp2 : (cfgK G) ^ tl.generativeDepth ≤
          (cfgK G) ^ max hd.generativeDepth tl.generativeDepth :=
        Nat.pow_le_pow_right hK (le_max_right _ _)
      simp only [DerivationForest.frontier_cons, List.length_append,
        DerivationForest.generativeDepth_cons, h1, h2, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      have hsum : hd.frontier.length + tl.frontier.length ≤
          (cfgK G) ^ max hd.generativeDepth tl.generativeDepth +
          _ * (cfgK G) ^ max hd.generativeDepth tl.generativeDepth :=
        Nat.add_le_add (le_trans hhd hp1) (le_trans htl (Nat.mul_le_mul_left _ hp2))
      omega
end

/-! ### One-Hole Derivation Contexts -/

/-- One-hole derivation context of `G` rooted at nonterminal `A` with a hole at nonterminal `B`. -/
inductive DerivationContext {T : Type u} (G : ContextFreeGrammar T) : G.NT → G.NT → Type u
  /-- Empty context (identity at nonterminal `A`). -/
  | hole (A : G.NT) : DerivationContext G A A
  /-- Single production step `A → pre ++ [B] ++ suf` with side forests and an inner context. -/
  | step {A B C : G.NT} {pre suf : List (Symbol T G.NT)}
      (hr : ⟨A, pre ++ [.nonterminal B] ++ suf⟩ ∈ G.rules)
      (fPre : DerivationForest G pre)
      (mid : DerivationContext G B C)
      (fSuf : DerivationForest G suf) :
      DerivationContext G A C

/-- Plug a derivation tree rooted at `B` into a context `DerivationContext G A B`. -/
def DerivationContext.plug {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    DerivationContext G A B → DerivationTree G (.nonterminal B) →
      DerivationTree G (.nonterminal A)
  | .hole _, t => t
  | .step (A := A) hr fPre mid fSuf, t =>
      .node A (by simp) hr ((fPre.append (.cons (mid.plug t) .nil)).append fSuf)

/-- Compose two derivation contexts. -/
def DerivationContext.comp {T : Type u} {G : ContextFreeGrammar T} {A B C : G.NT} :
    DerivationContext G A B → DerivationContext G B C → DerivationContext G A C
  | .hole _, c₂ => c₂
  | .step hr fPre mid fSuf, c₂ => .step hr fPre (mid.comp c₂) fSuf

/-- Iterate a loop context `DerivationContext G A A` `k` times. -/
def DerivationContext.pow {T : Type u} {G : ContextFreeGrammar T} {A : G.NT}
    (c : DerivationContext G A A) : ℕ → DerivationContext G A A
  | 0 => .hole A
  | k + 1 => c.comp (c.pow k)

/-- Spine length (number of production steps from root to hole) of a context. -/
def DerivationContext.spineDepth {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    DerivationContext G A B → ℕ
  | .hole _ => 0
  | .step _ _ mid _ => 1 + mid.spineDepth

/-- `spineDepth` of the empty context. -/
@[simp]
theorem DerivationContext.spineDepth_hole {T : Type u} {G : ContextFreeGrammar T} (A : G.NT) :
    (DerivationContext.hole (G := G) A).spineDepth = 0 := by rfl

/-- `spineDepth` of a single step context. -/
@[simp]
theorem DerivationContext.spineDepth_step {T : Type u} {G : ContextFreeGrammar T}
    {A B C : G.NT} {pre suf : List (Symbol T G.NT)}
    (hr : ⟨A, pre ++ [.nonterminal B] ++ suf⟩ ∈ G.rules)
    (fPre : DerivationForest G pre) (mid : DerivationContext G B C)
    (fSuf : DerivationForest G suf) :
    (DerivationContext.step hr fPre mid fSuf).spineDepth = 1 + mid.spineDepth := by rfl

/-- Total number of terminal leaves in all side forests of a context. -/
def DerivationContext.sideFrontierLen {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    DerivationContext G A B → ℕ
  | .hole _ => 0
  | .step _ fPre mid fSuf => fPre.frontier.length + mid.sideFrontierLen + fSuf.frontier.length

/-- Whether any side forest of a context contains a terminal leaf. -/
def DerivationContext.hasSideTerminal {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    DerivationContext G A B → Bool
  | .hole _ => false
  | .step _ fPre mid fSuf => fPre.hasTerminal || mid.hasSideTerminal || fSuf.hasTerminal

/-- `hasSideTerminal` of the empty context. -/
@[simp]
theorem DerivationContext.hasSideTerminal_hole {T : Type u} {G : ContextFreeGrammar T}
    (A : G.NT) : (DerivationContext.hole (G := G) A).hasSideTerminal = false := by rfl

/-- `hasSideTerminal` of a single step context. -/
@[simp]
theorem DerivationContext.hasSideTerminal_step {T : Type u} {G : ContextFreeGrammar T}
    {A B C : G.NT} {pre suf : List (Symbol T G.NT)}
    (hr : ⟨A, pre ++ [.nonterminal B] ++ suf⟩ ∈ G.rules)
    (fPre : DerivationForest G pre) (mid : DerivationContext G B C)
    (fSuf : DerivationForest G suf) :
    (DerivationContext.step hr fPre mid fSuf).hasSideTerminal =
      (fPre.hasTerminal || mid.hasSideTerminal || fSuf.hasTerminal) := by rfl

/-- Maximum depth reached by the spine or any side subtree of a context. -/
def DerivationContext.maxSideDepth {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    DerivationContext G A B → ℕ
  | .hole _ => 0
  | .step _ fPre mid fSuf => 1 + max (max fPre.depth fSuf.depth) mid.maxSideDepth

/-- List of root nonterminals of the production steps along the spine of a context. -/
def DerivationContext.stepNTs {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    DerivationContext G A B → List G.NT
  | .hole _ => []
  | .step (A := A) _ _ mid _ => A :: mid.stepNTs

/-- `plug` distributes over `comp`. -/
theorem DerivationContext.plug_comp {T : Type u} {G : ContextFreeGrammar T} {A B C : G.NT} :
    (c₁ : DerivationContext G A B) → (c₂ : DerivationContext G B C) →
    (t : DerivationTree G (.nonterminal C)) →
      (c₁.comp c₂).plug t = c₁.plug (c₂.plug t)
  | .hole _, _, _ => rfl
  | .step hr fPre mid fSuf, c₂, t => by
    simp only [DerivationContext.comp, DerivationContext.plug, mid.plug_comp c₂ t]

/-- `stepNTs.length = spineDepth`. -/
theorem DerivationContext.stepNTs_length {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    (c : DerivationContext G A B) → c.stepNTs.length = c.spineDepth
  | .hole _ => rfl
  | .step _ _ mid _ => by simp [DerivationContext.stepNTs, DerivationContext.spineDepth,
      mid.stepNTs_length, Nat.add_comm]

/-- Every nonterminal in `c.stepNTs` belongs to `activeNTs G`. -/
theorem DerivationContext.mem_activeNTs_of_mem_stepNTs {T : Type u} {G : ContextFreeGrammar T}
    {A B : G.NT} :
    (c : DerivationContext G A B) → ∀ {nt : G.NT}, nt ∈ c.stepNTs → nt ∈ activeNTs G
  | .hole _, _, h => by simp [DerivationContext.stepNTs] at h
  | .step hr _ mid _, nt, h => by
    simp only [DerivationContext.stepNTs, List.mem_cons] at h
    rcases h with rfl | h
    · exact mem_activeNTs_of_rule hr
    · exact mid.mem_activeNTs_of_mem_stepNTs h

/-- `spineDepth ≤ maxSideDepth`. -/
theorem DerivationContext.spineDepth_le_maxSideDepth {T : Type u} {G : ContextFreeGrammar T}
    {A B : G.NT} :
    (c : DerivationContext G A B) → c.spineDepth ≤ c.maxSideDepth
  | .hole _ => le_rfl
  | .step _ _ mid _ => by
    simp only [DerivationContext.spineDepth, DerivationContext.maxSideDepth]
    have ih := mid.spineDepth_le_maxSideDepth
    omega

/-- `hasSideTerminal = true` iff `0 < sideFrontierLen`. -/
theorem DerivationContext.hasSideTerminal_eq_true_iff {T : Type u} {G : ContextFreeGrammar T}
    {A B : G.NT} :
    (c : DerivationContext G A B) → (c.hasSideTerminal = true ↔ 0 < c.sideFrontierLen)
  | .hole _ => by simp [DerivationContext.hasSideTerminal, DerivationContext.sideFrontierLen]
  | .step _ fPre mid fSuf => by
    simp only [DerivationContext.hasSideTerminal, DerivationContext.sideFrontierLen,
      Bool.or_eq_true]
    have hPre := fPre.hasTerminal_eq_true_iff
    have hMid := mid.hasSideTerminal_eq_true_iff
    have hSuf := fSuf.hasTerminal_eq_true_iff
    rw [hPre, hMid, hSuf]
    simp only [ne_eq, ← List.length_pos_iff]
    omega

/-- Frontier length of `c.plug t`. -/
theorem DerivationContext.frontier_length_plug {T : Type u} {G : ContextFreeGrammar T}
    {A B : G.NT} :
    (c : DerivationContext G A B) → (t : DerivationTree G (.nonterminal B)) →
      (c.plug t).frontier.length = c.sideFrontierLen + t.frontier.length
  | .hole _, _ => by simp [DerivationContext.plug, DerivationContext.sideFrontierLen]
  | .step _ fPre mid fSuf, t => by
    simp only [DerivationContext.plug, DerivationContext.sideFrontierLen,
      DerivationTree.frontier_node, DerivationForest.frontier_append,
      DerivationForest.frontier_cons, DerivationForest.frontier_nil, List.append_nil,
      List.length_append, mid.frontier_length_plug t]
    omega

/-- `hasTerminal` of `c.plug t`. -/
theorem DerivationContext.hasTerminal_plug {T : Type u} {G : ContextFreeGrammar T}
    {A B : G.NT} :
    (c : DerivationContext G A B) → (t : DerivationTree G (.nonterminal B)) →
      (c.plug t).hasTerminal = (c.hasSideTerminal || t.hasTerminal)
  | .hole _, _ => by simp [DerivationContext.plug, DerivationContext.hasSideTerminal]
  | .step _ fPre mid fSuf, t => by
    simp only [DerivationContext.plug, DerivationContext.hasSideTerminal,
      DerivationTree.hasTerminal_node, DerivationForest.hasTerminal_append,
      DerivationForest.hasTerminal_cons, DerivationForest.hasTerminal_nil, Bool.or_false,
      mid.hasTerminal_plug t]
    cases fPre.hasTerminal <;> cases mid.hasSideTerminal <;> cases fSuf.hasTerminal <;>
      cases t.hasTerminal <;> rfl

/-- Exact depth formula for `c.plug t`. -/
theorem DerivationContext.depth_plug {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    (c : DerivationContext G A B) → (t : DerivationTree G (.nonterminal B)) →
      (c.plug t).depth = max c.maxSideDepth (c.spineDepth + t.depth)
  | .hole _, _ => by
    simp [DerivationContext.plug, DerivationContext.maxSideDepth, DerivationContext.spineDepth]
  | .step _ fPre mid fSuf, t => by
    simp only [DerivationContext.plug, DerivationContext.maxSideDepth,
      DerivationContext.spineDepth, DerivationTree.depth_node, DerivationForest.depth_append,
      DerivationForest.depth_cons, DerivationForest.depth_nil, Nat.max_zero, mid.depth_plug t]
    omega

/-- Upper bound on `generativeDepth` of `c.plug t`. -/
theorem DerivationContext.generativeDepth_plug_le {T : Type u} {G : ContextFreeGrammar T}
    {A B : G.NT} :
    (c : DerivationContext G A B) → (t : DerivationTree G (.nonterminal B)) →
      (c.plug t).generativeDepth ≤ max c.maxSideDepth (c.spineDepth + t.generativeDepth)
  | .hole _, _ => by
    simp [DerivationContext.plug, DerivationContext.maxSideDepth, DerivationContext.spineDepth]
  | .step _ fPre mid fSuf, t => by
    simp only [DerivationContext.plug, DerivationContext.maxSideDepth,
      DerivationContext.spineDepth, DerivationTree.generativeDepth_node]
    split_ifs
    · have ih := mid.generativeDepth_plug_le t
      have hPre := fPre.generativeDepth_le_depth
      have hSuf := fSuf.generativeDepth_le_depth
      have hfg :
          ((fPre.append (.cons (mid.plug t) .nil)).append fSuf).generativeDepth ≤
          max (max fPre.depth fSuf.depth) (mid.plug t).generativeDepth := by
        rw [DerivationForest.generativeDepth_append, DerivationForest.generativeDepth_append]
        simp only [DerivationForest.hasTerminal_append, DerivationForest.hasTerminal_cons,
          DerivationForest.hasTerminal_nil, Bool.or_false, DerivationForest.generativeDepth_cons,
          DerivationForest.generativeDepth_nil]
        cases fPre.hasTerminal <;> cases (mid.plug t).hasTerminal <;> cases fSuf.hasTerminal <;>
          simp only [Bool.false_or, Bool.true_or] <;> omega
      omega
    · exact Nat.zero_le _

/-- Lower bound on `generativeDepth` of `c.plug t` when `t` contains a terminal leaf. -/
theorem DerivationContext.le_generativeDepth_plug_of_hasTerminal {T : Type u}
    {G : ContextFreeGrammar T} {A B : G.NT} :
    (c : DerivationContext G A B) → {t : DerivationTree G (.nonterminal B)} →
      t.hasTerminal = true → c.spineDepth + t.generativeDepth ≤ (c.plug t).generativeDepth
  | .hole _, _, _ => by simp [DerivationContext.plug, DerivationContext.spineDepth]
  | .step _ fPre mid fSuf, t, ht => by
    have hmt : (mid.plug t).hasTerminal = true := by
      rw [mid.hasTerminal_plug t, ht, Bool.or_true]
    have ih := mid.le_generativeDepth_plug_of_hasTerminal ht
    simp only [DerivationContext.plug, DerivationContext.spineDepth,
      DerivationTree.generativeDepth_node, DerivationForest.hasTerminal_append,
      DerivationForest.hasTerminal_cons, DerivationForest.hasTerminal_nil, hmt,
      Bool.or_true, Bool.true_or, ↓reduceIte]
    have hge : (mid.plug t).generativeDepth ≤
        ((fPre.append (.cons (mid.plug t) .nil)).append fSuf).generativeDepth := by
      rw [DerivationForest.generativeDepth_append, DerivationForest.generativeDepth_append]
      simp only [DerivationForest.hasTerminal_append, DerivationForest.hasTerminal_cons,
        DerivationForest.hasTerminal_nil, hmt, Bool.or_true, Bool.true_or,
        DerivationForest.generativeDepth_cons]
      cases fPre.hasTerminal <;> cases fSuf.hasTerminal <;> dsimp only <;> omega
    omega

/-- Levels strictly deeper than `c.maxSideDepth` in `c.plug t` equal shifted levels of `t`. -/
theorem DerivationContext.level_plug {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT} :
    (c : DerivationContext G A B) → (t : DerivationTree G (.nonterminal B)) →
    ∀ {j : ℕ}, c.maxSideDepth < j → (c.plug t).level j = t.level (j - c.spineDepth)
  | .hole _, _, _, _ => by simp [DerivationContext.plug, DerivationContext.spineDepth]
  | .step _ fPre mid fSuf, t, j, hj => by
    simp only [DerivationContext.maxSideDepth, DerivationContext.spineDepth] at hj ⊢
    cases j with
    | zero => omega
    | succ j' =>
      simp only [DerivationContext.plug, DerivationTree.level_node_succ,
        DerivationForest.level_append, DerivationForest.level_cons, DerivationForest.level_nil,
        List.append_nil]
      rw [fPre.level_eq_nil_of_gt_depth (by omega), fSuf.level_eq_nil_of_gt_depth (by omega),
        List.nil_append, List.append_nil, mid.level_plug t (by omega)]
      congr 1
      omega

/-- `spineDepth` of `c₁.comp c₂`. -/
theorem DerivationContext.spineDepth_comp {T : Type u} {G : ContextFreeGrammar T}
    {A B C : G.NT} :
    (c₁ : DerivationContext G A B) → (c₂ : DerivationContext G B C) →
      (c₁.comp c₂).spineDepth = c₁.spineDepth + c₂.spineDepth
  | .hole _, _ => by simp [DerivationContext.comp, DerivationContext.spineDepth]
  | .step _ _ mid _, c₂ => by
    simp only [DerivationContext.comp, DerivationContext.spineDepth, mid.spineDepth_comp c₂]
    omega

/-- `sideFrontierLen` of `c₁.comp c₂`. -/
theorem DerivationContext.sideFrontierLen_comp {T : Type u} {G : ContextFreeGrammar T}
    {A B C : G.NT} :
    (c₁ : DerivationContext G A B) → (c₂ : DerivationContext G B C) →
      (c₁.comp c₂).sideFrontierLen = c₁.sideFrontierLen + c₂.sideFrontierLen
  | .hole _, _ => by simp [DerivationContext.comp, DerivationContext.sideFrontierLen]
  | .step _ _ mid _, c₂ => by
    simp only [DerivationContext.comp, DerivationContext.sideFrontierLen,
      mid.sideFrontierLen_comp c₂]
    omega

/-- `hasSideTerminal` of `c₁.comp c₂`. -/
theorem DerivationContext.hasSideTerminal_comp {T : Type u} {G : ContextFreeGrammar T}
    {A B C : G.NT} :
    (c₁ : DerivationContext G A B) → (c₂ : DerivationContext G B C) →
      (c₁.comp c₂).hasSideTerminal = (c₁.hasSideTerminal || c₂.hasSideTerminal)
  | .hole _, _ => by simp [DerivationContext.comp, DerivationContext.hasSideTerminal]
  | .step _ fPre mid fSuf, c₂ => by
    simp only [DerivationContext.comp, DerivationContext.hasSideTerminal,
      mid.hasSideTerminal_comp c₂]
    cases fPre.hasTerminal <;> cases mid.hasSideTerminal <;> cases fSuf.hasTerminal <;>
      cases c₂.hasSideTerminal <;> rfl

/-- `maxSideDepth` of `c₁.comp c₂`. -/
theorem DerivationContext.maxSideDepth_comp {T : Type u} {G : ContextFreeGrammar T}
    {A B C : G.NT} :
    (c₁ : DerivationContext G A B) → (c₂ : DerivationContext G B C) →
      (c₁.comp c₂).maxSideDepth = max c₁.maxSideDepth (c₁.spineDepth + c₂.maxSideDepth)
  | .hole _, _ => by
    simp [DerivationContext.comp, DerivationContext.maxSideDepth, DerivationContext.spineDepth]
  | .step _ _ mid _, c₂ => by
    simp only [DerivationContext.comp, DerivationContext.maxSideDepth,
      DerivationContext.spineDepth, mid.maxSideDepth_comp c₂]
    omega

/-- `spineDepth` of `c.pow k`. -/
theorem DerivationContext.spineDepth_pow {T : Type u} {G : ContextFreeGrammar T} {A : G.NT}
    (c : DerivationContext G A A) (k : ℕ) :
    (c.pow k).spineDepth = k * c.spineDepth := by
  induction k with
  | zero => simp [DerivationContext.pow]
  | succ k ih =>
    simp only [DerivationContext.pow, DerivationContext.spineDepth_comp, ih, Nat.succ_mul]
    omega

/-- `sideFrontierLen` of `c.pow k`. -/
theorem DerivationContext.sideFrontierLen_pow {T : Type u} {G : ContextFreeGrammar T} {A : G.NT}
    (c : DerivationContext G A A) (k : ℕ) :
    (c.pow k).sideFrontierLen = k * c.sideFrontierLen := by
  induction k with
  | zero => simp [DerivationContext.pow, DerivationContext.sideFrontierLen]
  | succ k ih =>
    simp only [DerivationContext.pow, DerivationContext.sideFrontierLen_comp, ih, Nat.succ_mul]
    omega

/-- `maxSideDepth` of `c.pow k` for `k ≥ 1`. -/
theorem DerivationContext.maxSideDepth_pow {T : Type u} {G : ContextFreeGrammar T} {A : G.NT}
    (c : DerivationContext G A A) {k : ℕ} (hk : 1 ≤ k) :
    (c.pow k).maxSideDepth = (k - 1) * c.spineDepth + c.maxSideDepth := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hsp := c.spineDepth_le_maxSideDepth
      simp only [DerivationContext.pow, DerivationContext.maxSideDepth_comp,
        DerivationContext.maxSideDepth]
      omega
    | succ k' =>
      have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      simp only [DerivationContext.pow, DerivationContext.maxSideDepth_comp] at ih' ⊢
      rw [ih']
      have hmul : (k' + 1) * c.spineDepth = c.spineDepth + k' * c.spineDepth := by
        rw [Nat.succ_mul, Nat.add_comm]
      omega

/-! ### Bounded-Depth Tree Shortening -/

mutual
private theorem exists_smaller_or_seen_tree {T : Type u} {G : ContextFreeGrammar T}
    (seen : Finset G.NT) (hsub : seen ⊆ activeNTs G) :
    ∀ {s : Symbol T G.NT} (t : DerivationTree G s),
      cfgM G - seen.card < t.depth →
      (∃ nt ∈ seen, ∃ u : DerivationTree G (.nonterminal nt), u.size ≤ t.size) ∨
      (∃ t' : DerivationTree G s, t'.size < t.size)
  | _, .term _, h => by simp at h
  | _, .nodeEps nt hr, h => by
    classical
    by_cases hmem : nt ∈ seen
    · exact Or.inl ⟨nt, hmem, .nodeEps nt hr, le_rfl⟩
    · have hins : insert nt seen ⊆ activeNTs G :=
        Finset.insert_subset_iff.mpr ⟨mem_activeNTs_of_rule hr, hsub⟩
      have hcard : (insert nt seen).card ≤ cfgM G :=
        le_trans (Finset.card_le_card hins) (card_activeNTs_le_cfgM G)
      rw [Finset.card_insert_of_notMem hmem] at hcard
      simp only [DerivationTree.depth_nodeEps] at h
      omega
  | _, .node nt hne hr cs, h => by
    classical
    by_cases hmem : nt ∈ seen
    · exact Or.inl ⟨nt, hmem, .node nt hne hr cs, le_rfl⟩
    · have hins : insert nt seen ⊆ activeNTs G :=
        Finset.insert_subset_iff.mpr ⟨mem_activeNTs_of_rule hr, hsub⟩
      have hcard : (insert nt seen).card ≤ cfgM G :=
        le_trans (Finset.card_le_card hins) (card_activeNTs_le_cfgM G)
      have hcard' : (insert nt seen).card = seen.card + 1 := Finset.card_insert_of_notMem hmem
      simp only [DerivationTree.depth_node] at h
      rcases exists_smaller_or_seen_forest (insert nt seen) hins cs (by omega) with
        ⟨B, hB, u, hu⟩ | ⟨cs', hcs'⟩
      · rcases Finset.mem_insert.mp hB with rfl | hB
        · exact Or.inr ⟨u, by simp only [DerivationTree.size_node]; omega⟩
        · exact Or.inl ⟨B, hB, u, by simp only [DerivationTree.size_node]; omega⟩
      · exact Or.inr ⟨.node nt hne hr cs', by simp only [DerivationTree.size_node]; omega⟩

private theorem exists_smaller_or_seen_forest {T : Type u} {G : ContextFreeGrammar T}
    (seen : Finset G.NT) (hsub : seen ⊆ activeNTs G) :
    ∀ {ss : List (Symbol T G.NT)} (f : DerivationForest G ss),
      cfgM G - seen.card < f.depth →
      (∃ nt ∈ seen, ∃ u : DerivationTree G (.nonterminal nt), u.size ≤ f.size) ∨
      (∃ f' : DerivationForest G ss, f'.size < f.size)
  | _, .nil, h => by simp at h
  | _, .cons hd tl, h => by
    simp only [DerivationForest.depth_cons] at h
    by_cases hhd : cfgM G - seen.card < hd.depth
    · rcases exists_smaller_or_seen_tree seen hsub hd hhd with ⟨B, hB, u, hu⟩ | ⟨hd', hhd'⟩
      · exact Or.inl ⟨B, hB, u, by simp only [DerivationForest.size_cons]; omega⟩
      · exact Or.inr ⟨.cons hd' tl, by simp only [DerivationForest.size_cons]; omega⟩
    · rcases exists_smaller_or_seen_forest seen hsub tl (by omega) with
        ⟨B, hB, u, hu⟩ | ⟨tl', htl'⟩
      · exact Or.inl ⟨B, hB, u, by simp only [DerivationForest.size_cons]; omega⟩
      · exact Or.inr ⟨.cons hd tl', by simp only [DerivationForest.size_cons]; omega⟩
end

/-- Every derivation tree can be replaced by a derivation tree with the same root and
`depth ≤ cfgM G`. -/
theorem exists_short_tree {T : Type u} {G : ContextFreeGrammar T} {s : Symbol T G.NT}
    (t : DerivationTree G s) :
    ∃ t' : DerivationTree G s, t'.depth ≤ cfgM G := by
  suffices h : ∀ n : ℕ, ∀ (t : DerivationTree G s), t.size ≤ n →
      ∃ t' : DerivationTree G s, t'.depth ≤ cfgM G from h t.size t le_rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    have := t.size_pos
    omega
  | succ n ih =>
    intro t ht
    by_cases hd : t.depth ≤ cfgM G
    · exact ⟨t, hd⟩
    · have hgt : cfgM G - (∅ : Finset G.NT).card < t.depth := by simp; omega
      rcases exists_smaller_or_seen_tree (∅ : Finset G.NT) (Finset.empty_subset _) t hgt with
        ⟨_, hmem, _, _⟩ | ⟨t₁, ht₁⟩
      · simp at hmem
      · exact ih t₁ (by omega)

/-- Every derivation forest can be replaced by a forest of the same root list with
`depth ≤ cfgM G`. -/
theorem exists_short_forest {T : Type u} {G : ContextFreeGrammar T}
    {ss : List (Symbol T G.NT)} :
    (f : DerivationForest G ss) → ∃ f' : DerivationForest G ss, f'.depth ≤ cfgM G
  | .nil => ⟨.nil, by simp⟩
  | .cons hd tl => by
    obtain ⟨hd', hhd'⟩ := exists_short_tree hd
    obtain ⟨tl', htl'⟩ := exists_short_forest tl
    exact ⟨.cons hd' tl', by simp [hhd', htl']⟩

mutual
private theorem exists_smaller_or_seen_nil_tree {T : Type u} {G : ContextFreeGrammar T}
    (seen : Finset G.NT) (hsub : seen ⊆ activeNTs G) :
    ∀ {s : Symbol T G.NT} (t : DerivationTree G s),
      t.frontier = [] → cfgM G - seen.card < t.depth →
      (∃ nt ∈ seen, ∃ u : DerivationTree G (.nonterminal nt),
        u.frontier = [] ∧ u.size ≤ t.size) ∨
      (∃ t' : DerivationTree G s, t'.frontier = [] ∧ t'.size < t.size)
  | _, .term _, hf, _ => by simp at hf
  | _, .nodeEps nt hr, _, h => by
    classical
    by_cases hmem : nt ∈ seen
    · exact Or.inl ⟨nt, hmem, .nodeEps nt hr, by simp, le_rfl⟩
    · have hins : insert nt seen ⊆ activeNTs G :=
        Finset.insert_subset_iff.mpr ⟨mem_activeNTs_of_rule hr, hsub⟩
      have hcard : (insert nt seen).card ≤ cfgM G :=
        le_trans (Finset.card_le_card hins) (card_activeNTs_le_cfgM G)
      rw [Finset.card_insert_of_notMem hmem] at hcard
      simp only [DerivationTree.depth_nodeEps] at h
      omega
  | _, .node nt hne hr cs, hf, h => by
    classical
    by_cases hmem : nt ∈ seen
    · exact Or.inl ⟨nt, hmem, .node nt hne hr cs, hf, le_rfl⟩
    · have hins : insert nt seen ⊆ activeNTs G :=
        Finset.insert_subset_iff.mpr ⟨mem_activeNTs_of_rule hr, hsub⟩
      have hcard : (insert nt seen).card ≤ cfgM G :=
        le_trans (Finset.card_le_card hins) (card_activeNTs_le_cfgM G)
      have hcard' : (insert nt seen).card = seen.card + 1 := Finset.card_insert_of_notMem hmem
      simp only [DerivationTree.depth_node] at h
      simp only [DerivationTree.frontier_node] at hf
      rcases exists_smaller_or_seen_nil_forest (insert nt seen) hins cs hf (by omega) with
        ⟨B, hB, u, huf, hu⟩ | ⟨cs', hcs'f, hcs'⟩
      · rcases Finset.mem_insert.mp hB with rfl | hB
        · exact Or.inr ⟨u, huf, by simp only [DerivationTree.size_node]; omega⟩
        · exact Or.inl ⟨B, hB, u, huf, by simp only [DerivationTree.size_node]; omega⟩
      · exact Or.inr ⟨.node nt hne hr cs', by simpa using hcs'f,
          by simp only [DerivationTree.size_node]; omega⟩

private theorem exists_smaller_or_seen_nil_forest {T : Type u} {G : ContextFreeGrammar T}
    (seen : Finset G.NT) (hsub : seen ⊆ activeNTs G) :
    ∀ {ss : List (Symbol T G.NT)} (f : DerivationForest G ss),
      f.frontier = [] → cfgM G - seen.card < f.depth →
      (∃ nt ∈ seen, ∃ u : DerivationTree G (.nonterminal nt),
        u.frontier = [] ∧ u.size ≤ f.size) ∨
      (∃ f' : DerivationForest G ss, f'.frontier = [] ∧ f'.size < f.size)
  | _, .nil, _, h => by simp at h
  | _, .cons hd tl, hf, h => by
    simp only [DerivationForest.frontier_cons, List.append_eq_nil_iff] at hf
    simp only [DerivationForest.depth_cons] at h
    by_cases hhd : cfgM G - seen.card < hd.depth
    · rcases exists_smaller_or_seen_nil_tree seen hsub hd hf.1 hhd with
        ⟨B, hB, u, huf, hu⟩ | ⟨hd', hhd'f, hhd'⟩
      · exact Or.inl ⟨B, hB, u, huf, by simp only [DerivationForest.size_cons]; omega⟩
      · exact Or.inr ⟨.cons hd' tl, by simp [hhd'f, hf.2],
          by simp only [DerivationForest.size_cons]; omega⟩
    · rcases exists_smaller_or_seen_nil_forest seen hsub tl hf.2 (by omega) with
        ⟨B, hB, u, huf, hu⟩ | ⟨tl', htl'f, htl'⟩
      · exact Or.inl ⟨B, hB, u, huf, by simp only [DerivationForest.size_cons]; omega⟩
      · exact Or.inr ⟨.cons hd tl', by simp [hf.1, htl'f],
          by simp only [DerivationForest.size_cons]; omega⟩
end

/-- Every empty-frontier derivation tree can be replaced by one with empty frontier and
`depth ≤ cfgM G`. -/
theorem exists_short_nil_tree {T : Type u} {G : ContextFreeGrammar T} {s : Symbol T G.NT}
    (t : DerivationTree G s) (hf : t.frontier = []) :
    ∃ t' : DerivationTree G s, t'.frontier = [] ∧ t'.depth ≤ cfgM G := by
  suffices h : ∀ n : ℕ, ∀ (t : DerivationTree G s), t.frontier = [] → t.size ≤ n →
      ∃ t' : DerivationTree G s, t'.frontier = [] ∧ t'.depth ≤ cfgM G from h t.size t hf le_rfl
  intro n
  induction n with
  | zero =>
    intro t _ ht
    have := t.size_pos
    omega
  | succ n ih =>
    intro t hf ht
    by_cases hd : t.depth ≤ cfgM G
    · exact ⟨t, hf, hd⟩
    · have hgt : cfgM G - (∅ : Finset G.NT).card < t.depth := by simp; omega
      rcases exists_smaller_or_seen_nil_tree (∅ : Finset G.NT) (Finset.empty_subset _) t hf hgt with
        ⟨_, hmem, _, _, _⟩ | ⟨t₁, hf₁, ht₁⟩
      · simp at hmem
      · exact ih t₁ hf₁ (by omega)

/-- Every empty-frontier forest can be replaced by an empty-frontier forest of `depth ≤ cfgM G`. -/
theorem exists_short_nil_forest {T : Type u} {G : ContextFreeGrammar T}
    {ss : List (Symbol T G.NT)} :
    (f : DerivationForest G ss) → f.frontier = [] →
      ∃ f' : DerivationForest G ss, f'.frontier = [] ∧ f'.depth ≤ cfgM G
  | .nil, _ => ⟨.nil, by simp, by simp⟩
  | .cons hd tl, hf => by
    simp only [DerivationForest.frontier_cons, List.append_eq_nil_iff] at hf
    obtain ⟨hd', hhd'f, hhd'd⟩ := exists_short_nil_tree hd hf.1
    obtain ⟨tl', htl'f, htl'd⟩ := exists_short_nil_forest tl hf.2
    exact ⟨.cons hd' tl', by simp [hhd'f, htl'f], by simp [hhd'd, htl'd]⟩

mutual
private theorem exists_short_or_seen_term_tree {T : Type u} {G : ContextFreeGrammar T}
    (seen : Finset G.NT) (hsub : seen ⊆ activeNTs G) :
    ∀ {s : Symbol T G.NT} (t : DerivationTree G s), t.hasTerminal = true →
      (∃ nt ∈ seen, ∃ u : DerivationTree G (.nonterminal nt),
        u.hasTerminal = true ∧ u.size ≤ t.size) ∨
      (∃ t' : DerivationTree G s, t'.hasTerminal = true ∧ t'.size < t.size) ∨
      (∃ t' : DerivationTree G s, t'.hasTerminal = true ∧
        t'.depth ≤ (cfgM G - seen.card) + cfgM G)
  | _, .term a, _ => Or.inr (Or.inr ⟨.term a, by simp, by simp⟩)
  | _, .nodeEps _ _, ht => by simp at ht
  | _, .node nt hne hr cs, ht => by
    classical
    by_cases hmem : nt ∈ seen
    · exact Or.inl ⟨nt, hmem, .node nt hne hr cs, ht, le_rfl⟩
    · have hins : insert nt seen ⊆ activeNTs G :=
        Finset.insert_subset_iff.mpr ⟨mem_activeNTs_of_rule hr, hsub⟩
      have hcard : (insert nt seen).card ≤ cfgM G :=
        le_trans (Finset.card_le_card hins) (card_activeNTs_le_cfgM G)
      have hcard' : (insert nt seen).card = seen.card + 1 := Finset.card_insert_of_notMem hmem
      simp only [DerivationTree.hasTerminal_node] at ht
      rcases exists_short_or_seen_term_forest (insert nt seen) hins cs ht with
        ⟨B, hB, u, hut, hu⟩ | ⟨cs', hcs't, hcs's⟩ | ⟨cs', hcs't, hcs'd⟩
      · rcases Finset.mem_insert.mp hB with rfl | hB
        · exact Or.inr (Or.inl ⟨u, hut, by simp only [DerivationTree.size_node]; omega⟩)
        · exact Or.inl ⟨B, hB, u, hut, by simp only [DerivationTree.size_node]; omega⟩
      · exact Or.inr (Or.inl ⟨.node nt hne hr cs', by simpa using hcs't,
          by simp only [DerivationTree.size_node]; omega⟩)
      · exact Or.inr (Or.inr ⟨.node nt hne hr cs', by simpa using hcs't, by
          simp only [DerivationTree.depth_node]
          omega⟩)

private theorem exists_short_or_seen_term_forest {T : Type u} {G : ContextFreeGrammar T}
    (seen : Finset G.NT) (hsub : seen ⊆ activeNTs G) :
    ∀ {ss : List (Symbol T G.NT)} (f : DerivationForest G ss), f.hasTerminal = true →
      (∃ nt ∈ seen, ∃ u : DerivationTree G (.nonterminal nt),
        u.hasTerminal = true ∧ u.size ≤ f.size) ∨
      (∃ f' : DerivationForest G ss, f'.hasTerminal = true ∧ f'.size < f.size) ∨
      (∃ f' : DerivationForest G ss, f'.hasTerminal = true ∧
        f'.depth ≤ (cfgM G - seen.card) + cfgM G)
  | _, .nil, ht => by simp at ht
  | _, .cons hd tl, ht => by
    by_cases hhd : hd.hasTerminal = true
    · rcases exists_short_or_seen_term_tree seen hsub hd hhd with
        ⟨B, hB, u, hut, hu⟩ | ⟨hd', hhd't, hhd's⟩ | ⟨hd', hhd't, hhd'd⟩
      · exact Or.inl ⟨B, hB, u, hut, by simp only [DerivationForest.size_cons]; omega⟩
      · exact Or.inr (Or.inl ⟨.cons hd' tl, by simp [hhd't],
          by simp only [DerivationForest.size_cons]; omega⟩)
      · obtain ⟨tl', htl'd⟩ := exists_short_forest tl
        exact Or.inr (Or.inr ⟨.cons hd' tl', by simp [hhd't], by
          simp only [DerivationForest.depth_cons]
          omega⟩)
    · have htl : tl.hasTerminal = true := by
        simp only [DerivationForest.hasTerminal_cons, Bool.or_eq_true] at ht
        exact ht.resolve_left hhd
      rcases exists_short_or_seen_term_forest seen hsub tl htl with
        ⟨B, hB, u, hut, hu⟩ | ⟨tl', htl't, htl's⟩ | ⟨tl', htl't, htl'd⟩
      · exact Or.inl ⟨B, hB, u, hut, by simp only [DerivationForest.size_cons]; omega⟩
      · exact Or.inr (Or.inl ⟨.cons hd tl', by simp [htl't],
          by simp only [DerivationForest.size_cons]; omega⟩)
      · obtain ⟨hd', hhd'd⟩ := exists_short_tree hd
        exact Or.inr (Or.inr ⟨.cons hd' tl', by simp [htl't], by
          simp only [DerivationForest.depth_cons]
          omega⟩)
end

/-- Every derivation tree with at least one terminal leaf can be replaced by one with at least one
terminal leaf and `depth ≤ 2 * cfgM G`. -/
theorem exists_short_terminal_tree {T : Type u} {G : ContextFreeGrammar T} {s : Symbol T G.NT}
    (t : DerivationTree G s) (ht : t.hasTerminal = true) :
    ∃ t' : DerivationTree G s, t'.hasTerminal = true ∧ t'.depth ≤ 2 * cfgM G := by
  suffices h : ∀ n : ℕ, ∀ (t : DerivationTree G s), t.hasTerminal = true → t.size ≤ n →
      ∃ t' : DerivationTree G s, t'.hasTerminal = true ∧ t'.depth ≤ 2 * cfgM G from
    h t.size t ht le_rfl
  intro n
  induction n with
  | zero =>
    intro t _ hs
    have := t.size_pos
    omega
  | succ n ih =>
    intro t ht hs
    rcases exists_short_or_seen_term_tree (∅ : Finset G.NT) (Finset.empty_subset _) t ht with
      ⟨_, hmem, _, _, _⟩ | ⟨t₁, ht₁, hs₁⟩ | ⟨t', ht', hd'⟩
    · simp at hmem
    · exact ih t₁ ht₁ (by omega)
    · exact ⟨t', ht', by simp only [Finset.card_empty, Nat.sub_zero] at hd'; omega⟩

/-- Every terminal-bearing forest can be replaced by a terminal-bearing forest of
`depth ≤ 2 * cfgM G`. -/
theorem exists_short_terminal_forest {T : Type u} {G : ContextFreeGrammar T}
    {ss : List (Symbol T G.NT)} :
    (f : DerivationForest G ss) → f.hasTerminal = true →
      ∃ f' : DerivationForest G ss, f'.hasTerminal = true ∧ f'.depth ≤ 2 * cfgM G
  | .nil, ht => by simp at ht
  | .cons hd tl, ht => by
    by_cases hhd : hd.hasTerminal = true
    · obtain ⟨hd', hhd't, hhd'd⟩ := exists_short_terminal_tree hd hhd
      obtain ⟨tl', htl'd⟩ := exists_short_forest tl
      exact ⟨.cons hd' tl', by simp [hhd't], by
        simp only [DerivationForest.depth_cons]
        omega⟩
    · have htl : tl.hasTerminal = true := by
        simp only [DerivationForest.hasTerminal_cons, Bool.or_eq_true] at ht
        exact ht.resolve_left hhd
      obtain ⟨hd', hhd'd⟩ := exists_short_tree hd
      obtain ⟨tl', htl't, htl'd⟩ := exists_short_terminal_forest tl htl
      exact ⟨.cons hd' tl', by simp [htl't], by
        simp only [DerivationForest.depth_cons]
        omega⟩

/-! ### Bounded-Spine Belt Shortening and `Δ`-Powered Belts -/

/-- Split a context at any occurrence of `X` in `c.stepNTs`. -/
private theorem split_context_at_mem {T : Type u} {G : ContextFreeGrammar T} :
    ∀ {A B X : G.NT} (c : DerivationContext G A B), X ∈ c.stepNTs →
      ∃ (c₁ : DerivationContext G A X) (c₂ : DerivationContext G X B),
        c = c₁.comp c₂ ∧ 1 ≤ c₂.spineDepth
  | _, _, _, .hole _, h => by simp [DerivationContext.stepNTs] at h
  | A, B, X, .step hr fPre mid fSuf, h => by
    simp only [DerivationContext.stepNTs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨.hole X, .step hr fPre mid fSuf, rfl, by
        simp only [DerivationContext.spineDepth]; omega⟩
    · obtain ⟨c₁, c₂, hcomp, hpos⟩ := split_context_at_mem mid h
      refine ⟨.step hr fPre c₁ fSuf, c₂, ?_, hpos⟩
      simp only [DerivationContext.comp, ← hcomp]

/-- Splice out a repeated nonterminal in `c.stepNTs`, strictly reducing `spineDepth` while
keeping `spineDepth ≥ 1` and preserving `hasSideTerminal = false`. -/
private theorem splice_context_of_not_nodup {T : Type u} {G : ContextFreeGrammar T} :
    ∀ {A B : G.NT} (c : DerivationContext G A B), ¬ c.stepNTs.Nodup →
      ∃ c' : DerivationContext G A B,
        1 ≤ c'.spineDepth ∧ c'.spineDepth < c.spineDepth ∧
        (c.hasSideTerminal = false → c'.hasSideTerminal = false)
  | _, _, .hole _, h => absurd List.nodup_nil h
  | A, B, .step hr fPre mid fSuf, h => by
    simp only [DerivationContext.stepNTs, List.nodup_cons, not_and] at h
    by_cases hA : A ∈ mid.stepNTs
    · obtain ⟨c₁, c₂, hcomp, hpos⟩ := split_context_at_mem mid hA
      have hsp : mid.spineDepth = c₁.spineDepth + c₂.spineDepth := by
        rw [hcomp, c₁.spineDepth_comp c₂]
      refine ⟨c₂, hpos, by simp only [DerivationContext.spineDepth]; omega, fun hnf ↦ ?_⟩
      simp only [DerivationContext.hasSideTerminal, Bool.or_eq_false_iff] at hnf
      have hmid := hnf.1.2
      rw [hcomp, c₁.hasSideTerminal_comp c₂, Bool.or_eq_false_iff] at hmid
      exact hmid.2
    · have hnot : ¬ mid.stepNTs.Nodup := h hA
      obtain ⟨mid', hpos, hlt, hnf⟩ := splice_context_of_not_nodup mid hnot
      refine ⟨.step hr fPre mid' fSuf, by simp only [DerivationContext.spineDepth]; omega,
        by simp only [DerivationContext.spineDepth]; omega, fun hfalse ↦ ?_⟩
      simp only [DerivationContext.hasSideTerminal, Bool.or_eq_false_iff] at hfalse ⊢
      exact ⟨⟨hfalse.1.1, hnf hfalse.1.2⟩, hfalse.2⟩

/-- Length of a `Nodup` list of active nonterminals is at most `cfgM G`. -/
private theorem nodup_activeNTs_length_le {T : Type u} {G : ContextFreeGrammar T}
    (L : List G.NT) (hnd : L.Nodup) (hsub : ∀ nt ∈ L, nt ∈ activeNTs G) :
    L.length ≤ cfgM G := by
  classical
  have h1 : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : L.toFinset ⊆ activeNTs G := fun x hx ↦ hsub x (List.mem_toFinset.mp hx)
  exact le_trans (h1 ▸ Finset.card_le_card h2) (card_activeNTs_le_cfgM G)

/-- Shorten any context `DerivationContext G A B` (with `B ∈ activeNTs G`) to have
`spineDepth ≤ cfgM G - 1`. -/
private theorem shorten_open_context {T : Type u} {G : ContextFreeGrammar T} {A B : G.NT}
    (hB : B ∈ activeNTs G) (c : DerivationContext G A B) :
    ∃ c' : DerivationContext G A B, c'.spineDepth ≤ cfgM G - 1 := by
  suffices h : ∀ n : ℕ, ∀ (c : DerivationContext G A B), c.spineDepth ≤ n →
      ∃ c' : DerivationContext G A B, c'.spineDepth ≤ cfgM G - 1 from h c.spineDepth c le_rfl
  intro n
  induction n with
  | zero =>
    intro c hc
    have hM := one_le_cfgM G
    exact ⟨c, by omega⟩
  | succ n ih =>
    intro c hc
    by_cases hmem : B ∈ c.stepNTs
    · obtain ⟨c₁, c₂, hcomp, hpos⟩ := split_context_at_mem c hmem
      have hsp : c.spineDepth = c₁.spineDepth + c₂.spineDepth := by
        rw [hcomp, c₁.spineDepth_comp c₂]
      exact ih c₁ (by omega)
    · by_cases hnd : c.stepNTs.Nodup
      · have hnd' : (B :: c.stepNTs).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
        have hlen := nodup_activeNTs_length_le (B :: c.stepNTs) hnd' (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hB
          · exact c.mem_activeNTs_of_mem_stepNTs hx)
        simp only [List.length_cons, c.stepNTs_length] at hlen
        exact ⟨c, by omega⟩
      · obtain ⟨c₁, _, hlt, _⟩ := splice_context_of_not_nodup c hnd
        exact ih c₁ (by omega)

/-- Shorten side forests of a context so every side forest has `depth ≤ cfgM G` and
`sideFrontierLen ≤ spineDepth * (cfgK G) ^ (cfgM G + 1)`. -/
private theorem shorten_context_sides_any {T : Type u} {G : ContextFreeGrammar T} :
    ∀ {A B : G.NT} (c : DerivationContext G A B),
      ∃ c' : DerivationContext G A B,
        c'.spineDepth = c.spineDepth ∧
        c'.maxSideDepth ≤ c'.spineDepth + cfgM G ∧
        c'.sideFrontierLen ≤ c'.spineDepth * (cfgK G) ^ (cfgM G + 1)
  | A, _, .hole _ => ⟨.hole A, rfl, by simp [DerivationContext.maxSideDepth],
      by simp [DerivationContext.sideFrontierLen]⟩
  | _, _, .step (pre := pre) (suf := suf) hr fPre mid fSuf => by
    obtain ⟨fPre', hPreD⟩ := exists_short_forest fPre
    obtain ⟨fSuf', hSufD⟩ := exists_short_forest fSuf
    obtain ⟨mid', hMidSp, hMidD, hMidF⟩ := shorten_context_sides_any mid
    have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
    have hlen : (fPre'.frontier.length + fSuf'.frontier.length) ≤ (cfgK G) ^ (cfgM G + 1) := by
      have h1 := fPre'.frontier_length_le_mul_pow_depth
      have h2 := fSuf'.frontier_length_le_mul_pow_depth
      have hp1 : (cfgK G) ^ fPre'.depth ≤ (cfgK G) ^ cfgM G := Nat.pow_le_pow_right hK hPreD
      have hp2 : (cfgK G) ^ fSuf'.depth ≤ (cfgK G) ^ cfgM G := Nat.pow_le_pow_right hK hSufD
      have hR := rule_output_length_le_cfgK hr
      simp only [List.length_append, List.length_singleton] at hR
      have hsum : fPre'.frontier.length + fSuf'.frontier.length ≤
          (pre.length + suf.length) * (cfgK G) ^ cfgM G := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (le_trans h1 (Nat.mul_le_mul_left _ hp1))
          (le_trans h2 (Nat.mul_le_mul_left _ hp2))
      have hstep : (pre.length + suf.length) * (cfgK G) ^ cfgM G ≤
          cfgK G * (cfgK G) ^ cfgM G :=
        Nat.mul_le_mul_right _ (by omega)
      have hpow : cfgK G * (cfgK G) ^ cfgM G = (cfgK G) ^ (cfgM G + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      exact le_trans (le_trans hsum hstep) (le_of_eq hpow)
    refine ⟨.step hr fPre' mid' fSuf', ?_, ?_, ?_⟩
    · simp [DerivationContext.spineDepth, hMidSp]
    · simp only [DerivationContext.maxSideDepth, DerivationContext.spineDepth]
      omega
    · simp only [DerivationContext.sideFrontierLen, DerivationContext.spineDepth]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Shorten side forests of an empty-side-frontier context so every side forest has empty
frontier and `depth ≤ cfgM G`. -/
private theorem shorten_context_sides_nil {T : Type u} {G : ContextFreeGrammar T} :
    ∀ {A B : G.NT} (c : DerivationContext G A B), c.hasSideTerminal = false →
      ∃ c' : DerivationContext G A B,
        c'.spineDepth = c.spineDepth ∧
        c'.maxSideDepth ≤ c'.spineDepth + cfgM G ∧
        c'.sideFrontierLen = 0
  | A, _, .hole _, _ => ⟨.hole A, rfl, by simp [DerivationContext.maxSideDepth], rfl⟩
  | _, _, .step hr fPre mid fSuf, hnf => by
    simp only [DerivationContext.hasSideTerminal, Bool.or_eq_false_iff] at hnf
    obtain ⟨fPre', hPreF, hPreD⟩ :=
      exists_short_nil_forest fPre (fPre.hasTerminal_eq_false_iff.mp hnf.1.1)
    obtain ⟨fSuf', hSufF, hSufD⟩ :=
      exists_short_nil_forest fSuf (fSuf.hasTerminal_eq_false_iff.mp hnf.2)
    obtain ⟨mid', hMidSp, hMidD, hMidF⟩ := shorten_context_sides_nil mid hnf.1.2
    refine ⟨.step hr fPre' mid' fSuf', ?_, ?_, ?_⟩
    · simp [DerivationContext.spineDepth, hMidSp]
    · simp only [DerivationContext.maxSideDepth, DerivationContext.spineDepth]
      omega
    · simp [DerivationContext.sideFrontierLen, hPreF, hSufF, hMidF]

/-- Split a terminal-bearing context at a single step whose side forests contain a terminal. -/
private theorem split_context_at_terminal {T : Type u} {G : ContextFreeGrammar T} :
    ∀ {A B : G.NT} (c : DerivationContext G A B), c.hasSideTerminal = true →
      ∃ (X Y : G.NT) (_ : DerivationContext G A X) (cStep : DerivationContext G X Y)
        (_ : DerivationContext G Y B),
        X ∈ activeNTs G ∧ cStep.spineDepth = 1 ∧ cStep.hasSideTerminal = true ∧
        cStep.maxSideDepth ≤ 1 + 2 * cfgM G ∧
        cStep.sideFrontierLen ≤ (cfgK G) ^ (2 * cfgM G + 1)
  | _, _, .hole _, ht => by simp [DerivationContext.hasSideTerminal] at ht
  | A, B, .step (B := B₀) (pre := pre) (suf := suf) hr fPre mid fSuf, ht => by
    have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
    by_cases hside : fPre.hasTerminal = true ∨ fSuf.hasTerminal = true
    · have hpair : ∃ (fPre' : DerivationForest G pre) (fSuf' : DerivationForest G suf),
          (fPre'.hasTerminal || fSuf'.hasTerminal) = true ∧
          fPre'.depth ≤ 2 * cfgM G ∧ fSuf'.depth ≤ 2 * cfgM G := by
        rcases hside with hP | hS
        · obtain ⟨fP', hPt, hPd⟩ := exists_short_terminal_forest fPre hP
          obtain ⟨fS', hSd⟩ := exists_short_forest fSuf
          exact ⟨fP', fS', by simp [hPt], hPd, by omega⟩
        · obtain ⟨fP', hPd⟩ := exists_short_forest fPre
          obtain ⟨fS', hSt, hSd⟩ := exists_short_terminal_forest fSuf hS
          exact ⟨fP', fS', by simp [hSt], by omega, hSd⟩
      obtain ⟨fPre', fSuf', hht', hPd, hSd⟩ := hpair
      have hlen : fPre'.frontier.length + fSuf'.frontier.length ≤ (cfgK G) ^ (2 * cfgM G + 1) := by
        have h1 := fPre'.frontier_length_le_mul_pow_depth
        have h2 := fSuf'.frontier_length_le_mul_pow_depth
        have hp1 : (cfgK G) ^ fPre'.depth ≤ (cfgK G) ^ (2 * cfgM G) :=
          Nat.pow_le_pow_right hK hPd
        have hp2 : (cfgK G) ^ fSuf'.depth ≤ (cfgK G) ^ (2 * cfgM G) :=
          Nat.pow_le_pow_right hK hSd
        have hR := rule_output_length_le_cfgK hr
        simp only [List.length_append, List.length_singleton] at hR
        have hsum : fPre'.frontier.length + fSuf'.frontier.length ≤
            (pre.length + suf.length) * (cfgK G) ^ (2 * cfgM G) := by
          rw [Nat.add_mul]
          exact Nat.add_le_add (le_trans h1 (Nat.mul_le_mul_left _ hp1))
            (le_trans h2 (Nat.mul_le_mul_left _ hp2))
        have hstep : (pre.length + suf.length) * (cfgK G) ^ (2 * cfgM G) ≤
            cfgK G * (cfgK G) ^ (2 * cfgM G) :=
          Nat.mul_le_mul_right _ (by omega)
        have hpow : cfgK G * (cfgK G) ^ (2 * cfgM G) = (cfgK G) ^ (2 * cfgM G + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        exact le_trans (le_trans hsum hstep) (le_of_eq hpow)
      refine ⟨A, B₀, .hole A, .step hr fPre' (.hole B₀) fSuf', mid,
        mem_activeNTs_of_rule hr, rfl, ?_, ?_, ?_⟩
      · simp only [DerivationContext.hasSideTerminal, Bool.or_false]
        simpa using hht'
      · simp only [DerivationContext.maxSideDepth]
        omega
      · simp only [DerivationContext.sideFrontierLen, Nat.add_zero]
        exact hlen
    · have hmid : mid.hasSideTerminal = true := by
        simp only [DerivationContext.hasSideTerminal, Bool.or_eq_true] at ht
        rcases ht with (hP | hM) | hS
        · exact absurd (Or.inl hP) hside
        · exact hM
        · exact absurd (Or.inr hS) hside
      obtain ⟨X, Y, cTop, cStep, cBot, hX, hSp, hSt, hD, hF⟩ := split_context_at_terminal mid hmid
      exact ⟨X, Y, .step hr fPre cTop fSuf, cStep, cBot, hX, hSp, hSt, hD, hF⟩

/-- Every empty-side-frontier loop `DerivationContext G A A` of positive spine length yields a
uniform `cfgDelta G`-depth empty-side-frontier loop with `maxSideDepth ≤ cfgDelta G + cfgM G`. -/
theorem exists_delta_nil_belt {T : Type u} {G : ContextFreeGrammar T} {A : G.NT}
    (c : DerivationContext G A A) (hpos : 1 ≤ c.spineDepth) (hnf : c.hasSideTerminal = false) :
    ∃ c' : DerivationContext G A A,
      c'.spineDepth = cfgDelta G ∧
      c'.sideFrontierLen = 0 ∧
      c'.maxSideDepth ≤ cfgDelta G + cfgM G := by
  have hshort : ∃ c₁ : DerivationContext G A A,
      1 ≤ c₁.spineDepth ∧ c₁.spineDepth ≤ cfgM G ∧ c₁.hasSideTerminal = false := by
    suffices h : ∀ n : ℕ, ∀ (c : DerivationContext G A A),
        1 ≤ c.spineDepth → c.hasSideTerminal = false → c.spineDepth ≤ n →
        ∃ c₁ : DerivationContext G A A,
          1 ≤ c₁.spineDepth ∧ c₁.spineDepth ≤ cfgM G ∧ c₁.hasSideTerminal = false from
      h c.spineDepth c hpos hnf le_rfl
    intro n
    induction n with
    | zero => intro c hp _ hle; omega
    | succ n ih =>
      intro c hp hnf hle
      by_cases hnd : c.stepNTs.Nodup
      · have hlen := nodup_activeNTs_length_le c.stepNTs hnd
          (fun _ hx ↦ c.mem_activeNTs_of_mem_stepNTs hx)
        rw [c.stepNTs_length] at hlen
        exact ⟨c, hp, hlen, hnf⟩
      · obtain ⟨c', hp', hlt', hnf'⟩ := splice_context_of_not_nodup c hnd
        exact ih c' hp' (hnf' hnf) (by omega)
  obtain ⟨c₁, hpos1, hle1, hnf1⟩ := hshort
  obtain ⟨c₂, hsp2, hmd2, hsf2⟩ := shorten_context_sides_nil c₁ hnf1
  have hdvd : c₂.spineDepth ∣ cfgDelta G :=
    dvd_cfgDelta G (by omega) (by omega)
  let k := cfgDelta G / c₂.spineDepth
  have hk_mul : k * c₂.spineDepth = cfgDelta G := Nat.div_mul_cancel hdvd
  have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (one_le_cfgDelta G) hdvd) (by omega)
  refine ⟨c₂.pow k, ?_, ?_, ?_⟩
  · rw [c₂.spineDepth_pow k, hk_mul]
  · rw [c₂.sideFrontierLen_pow k, hsf2, Nat.mul_zero]
  · rw [c₂.maxSideDepth_pow hk_pos]
    have hmul : (k - 1) * c₂.spineDepth + c₂.spineDepth = cfgDelta G := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc (k - 1) * c₂.spineDepth + c₂.spineDepth
          = ((k - 1) + 1) * c₂.spineDepth := by rw [Nat.add_mul, Nat.one_mul]
        _ = k * c₂.spineDepth := by rw [hk1]
        _ = cfgDelta G := hk_mul
    omega

/-- Every loop `DerivationContext G A A` of positive spine length yields a uniform
`cfgDelta G`-depth loop with `maxSideDepth ≤ cfgDelta G + cfgM G` and bounded
`sideFrontierLen`. -/
theorem exists_delta_any_belt {T : Type u} {G : ContextFreeGrammar T} {A : G.NT}
    (c : DerivationContext G A A) (hpos : 1 ≤ c.spineDepth) :
    ∃ c' : DerivationContext G A A,
      c'.spineDepth = cfgDelta G ∧
      c'.maxSideDepth ≤ cfgDelta G + cfgM G ∧
      c'.sideFrontierLen ≤ cfgDelta G * (2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1)) := by
  have hshort : ∃ c₁ : DerivationContext G A A,
      1 ≤ c₁.spineDepth ∧ c₁.spineDepth ≤ cfgM G := by
    suffices h : ∀ n : ℕ, ∀ (c : DerivationContext G A A),
        1 ≤ c.spineDepth → c.spineDepth ≤ n →
        ∃ c₁ : DerivationContext G A A, 1 ≤ c₁.spineDepth ∧ c₁.spineDepth ≤ cfgM G from
      h c.spineDepth c hpos le_rfl
    intro n
    induction n with
    | zero => intro c hp hle; omega
    | succ n ih =>
      intro c hp hle
      by_cases hnd : c.stepNTs.Nodup
      · have hlen := nodup_activeNTs_length_le c.stepNTs hnd
          (fun _ hx ↦ c.mem_activeNTs_of_mem_stepNTs hx)
        rw [c.stepNTs_length] at hlen
        exact ⟨c, hp, hlen⟩
      · obtain ⟨c', hp', hlt', _⟩ := splice_context_of_not_nodup c hnd
        exact ih c' hp' (by omega)
  obtain ⟨c₁, hpos1, hle1⟩ := hshort
  obtain ⟨c₂, hsp2, hmd2, hsf2⟩ := shorten_context_sides_any c₁
  have hdvd : c₂.spineDepth ∣ cfgDelta G := dvd_cfgDelta G (by omega) (by omega)
  let k := cfgDelta G / c₂.spineDepth
  have hk_mul : k * c₂.spineDepth = cfgDelta G := Nat.div_mul_cancel hdvd
  have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (one_le_cfgDelta G) hdvd) (by omega)
  have hk_le : k ≤ cfgDelta G := Nat.div_le_self _ _
  have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
  have hpow_le : (cfgK G) ^ (cfgM G + 1) ≤ (cfgK G) ^ (2 * cfgM G + 1) :=
    Nat.pow_le_pow_right hK (by omega)
  have hsf_bound : c₂.sideFrontierLen ≤ 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) := by
    calc c₂.sideFrontierLen
        ≤ c₂.spineDepth * (cfgK G) ^ (cfgM G + 1) := hsf2
      _ ≤ (2 * cfgM G) * (cfgK G) ^ (2 * cfgM G + 1) := Nat.mul_le_mul (by omega) hpow_le
  refine ⟨c₂.pow k, ?_, ?_, ?_⟩
  · rw [c₂.spineDepth_pow k, hk_mul]
  · rw [c₂.maxSideDepth_pow hk_pos]
    have hmul : (k - 1) * c₂.spineDepth + c₂.spineDepth = cfgDelta G := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc (k - 1) * c₂.spineDepth + c₂.spineDepth
          = ((k - 1) + 1) * c₂.spineDepth := by rw [Nat.add_mul, Nat.one_mul]
        _ = k * c₂.spineDepth := by rw [hk1]
        _ = cfgDelta G := hk_mul
    omega
  · rw [c₂.sideFrontierLen_pow k]
    exact Nat.mul_le_mul hk_le hsf_bound

/-- Every terminal-bearing loop `DerivationContext G A A` yields a short terminal-bearing loop
with `1 ≤ spineDepth ≤ 2 * cfgM G`, `maxSideDepth ≤ spineDepth + 2 * cfgM G`, and
`1 ≤ sideFrontierLen ≤ 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1)`. -/
theorem exists_short_term_belt {T : Type u} {G : ContextFreeGrammar T} {A : G.NT}
    (c : DerivationContext G A A) (ht : c.hasSideTerminal = true) :
    ∃ c' : DerivationContext G A A,
      1 ≤ c'.spineDepth ∧
      c'.spineDepth ≤ 2 * cfgM G ∧
      c'.maxSideDepth ≤ c'.spineDepth + 2 * cfgM G ∧
      1 ≤ c'.sideFrontierLen ∧
      c'.sideFrontierLen ≤ 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) := by
  have hA : A ∈ activeNTs G := by
    cases c with
    | hole _ => simp [DerivationContext.hasSideTerminal] at ht
    | step hr _ _ _ => exact mem_activeNTs_of_rule hr
  obtain ⟨X, Y, cTop, cStep, cBot, hX, hSpStep, hStStep, hDStep, hFStep⟩ :=
    split_context_at_terminal c ht
  obtain ⟨cTop₁, hTopSp₁⟩ := shorten_open_context hX cTop
  obtain ⟨cBot₁, hBotSp₁⟩ := shorten_open_context hA cBot
  obtain ⟨cTop₂, hTopSp₂, hTopD₂, hTopF₂⟩ := shorten_context_sides_any cTop₁
  obtain ⟨cBot₂, hBotSp₂, hBotD₂, hBotF₂⟩ := shorten_context_sides_any cBot₁
  let c' : DerivationContext G A A := cTop₂.comp (cStep.comp cBot₂)
  have hK : 1 ≤ cfgK G := le_trans (by decide) (two_le_cfgK G)
  have hpow_le : (cfgK G) ^ (cfgM G + 1) ≤ (cfgK G) ^ (2 * cfgM G + 1) :=
    Nat.pow_le_pow_right hK (by omega)
  have hsp : c'.spineDepth = cTop₂.spineDepth + 1 + cBot₂.spineDepth := by
    simp only [c', DerivationContext.spineDepth_comp, hSpStep]
    omega
  have hht' : c'.hasSideTerminal = true := by
    simp only [c', DerivationContext.hasSideTerminal_comp, hStStep, Bool.true_or, Bool.or_true]
  have hposF : 1 ≤ c'.sideFrontierLen := c'.hasSideTerminal_eq_true_iff.mp hht'
  have hF_le : c'.sideFrontierLen ≤ 2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1) := by
    have hTopF' : cTop₂.sideFrontierLen ≤ cTop₂.spineDepth * (cfgK G) ^ (2 * cfgM G + 1) :=
      le_trans hTopF₂ (Nat.mul_le_mul_left _ hpow_le)
    have hBotF' : cBot₂.sideFrontierLen ≤ cBot₂.spineDepth * (cfgK G) ^ (2 * cfgM G + 1) :=
      le_trans hBotF₂ (Nat.mul_le_mul_left _ hpow_le)
    have hsum : c'.sideFrontierLen ≤
        (cTop₂.spineDepth + 1 + cBot₂.spineDepth) * (cfgK G) ^ (2 * cfgM G + 1) := by
      simp only [c', DerivationContext.sideFrontierLen_comp]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have hM := one_le_cfgM G
    exact le_trans hsum (Nat.mul_le_mul_right _ (by omega))
  have hD_le : c'.maxSideDepth ≤ c'.spineDepth + 2 * cfgM G := by
    simp only [c', DerivationContext.maxSideDepth_comp, DerivationContext.spineDepth_comp, hSpStep]
    omega
  have hM := one_le_cfgM G
  exact ⟨c', by omega, by omega, hD_le, hposF, hF_le⟩

/-- Every terminal-bearing loop `DerivationContext G A A` yields a uniform `cfgDelta G`-depth
terminal-bearing loop with `maxSideDepth ≤ cfgDelta G + 2 * cfgM G` and
`1 ≤ sideFrontierLen ≤ cfgDelta G * (2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1))`. -/
theorem exists_delta_term_belt {T : Type u} {G : ContextFreeGrammar T} {A : G.NT}
    (c : DerivationContext G A A) (ht : c.hasSideTerminal = true) :
    ∃ c' : DerivationContext G A A,
      c'.spineDepth = cfgDelta G ∧
      c'.maxSideDepth ≤ cfgDelta G + 2 * cfgM G ∧
      1 ≤ c'.sideFrontierLen ∧
      c'.sideFrontierLen ≤ cfgDelta G * (2 * cfgM G * (cfgK G) ^ (2 * cfgM G + 1)) := by
  obtain ⟨c₁, hpos1, hle1, hmd1, hfp1, hfl1⟩ := exists_short_term_belt c ht
  have hdvd : c₁.spineDepth ∣ cfgDelta G := dvd_cfgDelta G hpos1 hle1
  let k := cfgDelta G / c₁.spineDepth
  have hk_mul : k * c₁.spineDepth = cfgDelta G := Nat.div_mul_cancel hdvd
  have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (one_le_cfgDelta G) hdvd) (by omega)
  have hk_le : k ≤ cfgDelta G := Nat.div_le_self _ _
  refine ⟨c₁.pow k, ?_, ?_, ?_, ?_⟩
  · rw [c₁.spineDepth_pow k, hk_mul]
  · rw [c₁.maxSideDepth_pow hk_pos]
    have hmul : (k - 1) * c₁.spineDepth + c₁.spineDepth = cfgDelta G := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc (k - 1) * c₁.spineDepth + c₁.spineDepth
          = ((k - 1) + 1) * c₁.spineDepth := by rw [Nat.add_mul, Nat.one_mul]
        _ = k * c₁.spineDepth := by rw [hk1]
        _ = cfgDelta G := hk_mul
    omega
  · rw [c₁.sideFrontierLen_pow k]
    exact Nat.mul_pos hk_pos hfp1
  · rw [c₁.sideFrontierLen_pow k]
    exact Nat.mul_le_mul hk_le hfl1

end

end Papers.arxiv_2208_14728

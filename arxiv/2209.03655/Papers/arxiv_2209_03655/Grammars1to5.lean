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

public import Papers.arxiv_2209_03655.Pruning
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Tactic.Linarith

/-!
# Appendix B Test Grammars 1–5 and Structural Derivation Toolkit

Formalization of Grammars 1–5 from Appendix B (`main.tex:490-545`), together with the
Section 6.3 regular-expression pruning theorems for Grammars 3 and 4 (`main.tex:336-338`) and
the verified discrepancy note for Grammar 5 (`main.tex:542`, where the outer Kleene star in
`({a,t,c,g}*{ctg}{a,t,c,g}*)*` would include the empty string `λ`, whereas `[] ∉ L(G₅)`).

## Main definitions

* `WordRel`, `derivesDS_induction`: reusable structural induction principle for proving sound
  invariants of `WKCFG.DerivesDS` across all 20 Appendix B grammars.
* `grammar1` through `grammar10`: exact Lean encodings of Appendix B Grammars 1–10.
* `optBlock`, `dnaRho`, `encodeRegex10`: auxiliary language predicates and Mathlib
  `RegularExpression Bool` encoder for Grammars 4, 5, and 10.

## Main results

* `grammar1_language`: `L(G₁) = { a^{2k+1} | k ≥ 0 }`.
* `grammar2_language`, `grammar3_language`: `L(G₂) = L(G₃) = {a,b,c}*{abc}`.
* `grammar3_re_prunes_non_abc_suffix`: Section 6.3 immediate RE pruning for Grammar 3
  (`main.tex:336`).
* `grammar4_language`, `grammar4_re_prunes_non_a_suffix`: `L(G₄) = optBlock ∪ optBlock* {a}`
  and Section 6.3 immediate RE pruning for Grammar 4 (`main.tex:338, 529`).
* `grammar5_not_mem_nil`, `grammar5_language`: disproof of `[] ∈ L(G₅)` and exact proof of
  `L(G₅) = {a,t,c,g}*{ctg}{a,t,c,g}*` (`main.tex:534-545`).
* `grammar6_language`: `L(G₆) = { aⁿ bⁿ | n ≥ 1 }` (`main.tex:547-556`).
* `grammar7_language`: `L(G₇) = { w c w^R | w ∈ {a,b}* }` (`main.tex:558-562`).
* `grammar8_language`: `L(G₈) = { w w^R | w ∈ {a,b}* }` (`main.tex:564-568`).
* `grammar9_language`: `L(G₉) = { x 2 y | x, y ∈ {0,1}* ∧ |x| ≠ |y| }` (`main.tex:570-581`).
* `grammar10_balanced_parens`, `encodeRegex10_mem_grammar10`: balanced-parentheses soundness
  and embedding of all `RegularExpression Bool` into `L(G₁₀)` (`main.tex:583-596`).
-/

public section

namespace Papers.arxiv_2209_03655

open scoped Computability

/-! ### 0. Reusable structural induction and derivation helpers -/

/-- Lift a non-terminal invariant `P : N → DSString T → Prop` to arbitrary WK-words by
concatenating DS-strings left-to-right. -/
@[expose] def WordRel {T : Type*} {N : Type*} (P : N → DSString T → Prop) :
    WKWord T N → DSString T → Prop
  | [], p => p = ([], [])
  | .terminal q :: rest, p => ∃ p₂, WordRel P rest p₂ ∧ p = concatDS q p₂
  | .nonterminal B :: rest, p => ∃ p₁ p₂, P B p₁ ∧ WordRel P rest p₂ ∧ p = concatDS p₁ p₂

private theorem wordRel_of_derivesIn {T : Type*} {G : WKCFG T}
    (P : G.NT → DSString T → Prop) (bound : ℕ)
    (hIH : ∀ m < bound, ∀ (B : G.NT) (ds : List (DSString T)),
      G.DerivesIn m [.nonterminal B] (ds.map .terminal) → P B (flattenDS ds)) :
    ∀ (u : WKWord T G.NT) (m : ℕ) (ds : List (DSString T)),
      m < bound → G.DerivesIn m u (ds.map .terminal) → WordRel P u (flattenDS ds) := by
  intro u
  induction u with
  | nil =>
    intro m ds _ h
    have hder := WKCFG.derivesIn_iff_derives.mp ⟨m, h⟩
    have hnil := (ContextFreeGrammar.derives_map_terminal_iff (g := G.cfg) (w := [])).mp hder
    have hds : ds = [] := by simpa using hnil
    subst hds
    rfl
  | cons x rest ih =>
    intro m ds hm h
    cases x with
    | terminal q =>
      obtain ⟨m₁, m₂, x', y', hsum, hx', hy', hxy⟩ :=
        h.append_split (u := [.terminal q]) (v := rest)
      have hx_eq : x' = [.terminal q] :=
        (ContextFreeGrammar.derives_map_terminal_iff (g := G.cfg) (w := [q])).mp
          (WKCFG.derivesIn_iff_derives.mp ⟨m₁, hx'⟩)
      subst hx_eq
      cases ds with
      | nil => simp at hxy
      | cons q' ds' =>
        simp only [List.map_cons, List.singleton_append, List.cons.injEq,
          Symbol.terminal.injEq] at hxy
        obtain ⟨rfl, hrest_eq⟩ := hxy
        rw [← hrest_eq] at hy'
        exact ⟨flattenDS ds', ih m₂ ds' (by omega) hy', rfl⟩
    | nonterminal B =>
      obtain ⟨m₁, m₂, x', y', hsum, hx', hy', hxy⟩ :=
        h.append_split (u := [.nonterminal B]) (v := rest)
      obtain ⟨ds₁, ds₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      exact ⟨flattenDS ds₁, flattenDS ds₂, hIH m₁ (by omega) B ds₁ hx',
        ih m₂ ds₂ (by omega) hy', flattenDS_append ds₁ ds₂⟩

/-- **Structural induction for `WKCFG.DerivesDS`**: if `P : G.NT → DSString T → Prop` is closed
under every rule `r ∈ G.rules`, then every DS-string derived from `A` satisfies `P A`. -/
theorem derivesDS_induction {T : Type*} {G : WKCFG T}
    (P : G.NT → DSString T → Prop)
    (hrule : ∀ r ∈ G.rules, ∀ p, WordRel P r.output p → P r.input p)
    {A : G.NT} {p : DSString T} (h : G.DerivesDS [.nonterminal A] p) : P A p := by
  obtain ⟨ds, hder, rfl⟩ := WKCFG.derivesDS_iff.mp h
  obtain ⟨k, hk⟩ := WKCFG.derivesIn_iff_derives.mpr hder
  clear hder h
  induction k using Nat.strongRecOn generalizing A ds with
  | ind k ihk =>
    generalize ht : ds.map Symbol.terminal = t at hk
    cases hk with
    | refl =>
      obtain ⟨q, -, hq⟩ := List.map_eq_singleton_iff.mp ht
      cases hq
    | @head k' _ v _ hp hrest =>
      subst ht
      obtain ⟨r, hr, hrw⟩ := hp
      obtain ⟨u, v', h1, rfl⟩ := hrw.exists_parts
      have hparts : u = [] ∧ v' = [] ∧ r.input = A := by
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
          exact ⟨rfl, h1.2.symm, (Symbol.nonterminal.inj h1.1).symm⟩
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at h1
          have := congrArg List.length h1.2
          simp at this
      obtain ⟨rfl, rfl, rfl⟩ := hparts
      simp only [List.nil_append, List.append_nil] at hrest
      have hword := wordRel_of_derivesIn P (k' + 1) ihk r.output k' ds (by omega) hrest
      exact hrule r hr (flattenDS ds) hword

/-- Helper: equal concatenations of identical replicated characters with disjoint head
characters uniquely determine repetition counts. -/
theorem replicate_append_eq_replicate_append {α : Type*} {a : α}
    {m₁ m₂ : ℕ} {u₁ u₂ : List α}
    (hu₁ : ∀ x, u₁.head? = some x → x ≠ a) (hu₂ : ∀ x, u₂.head? = some x → x ≠ a)
    (heq : List.replicate m₁ a ++ u₁ = List.replicate m₂ a ++ u₂) :
    m₁ = m₂ ∧ u₁ = u₂ := by
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero => exact ⟨rfl, by simpa using heq⟩
    | succ m₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      have hhead : u₁.head? = some a := by simp [heq]
      exact absurd rfl (hu₁ a hhead)
  | succ m₁ ih =>
    cases m₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      have hhead : u₂.head? = some a := by simp [← heq]
      exact absurd rfl (hu₂ a hhead)
    | succ m₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨hm, hu⟩ := ih heq
      exact ⟨by omega, hu⟩

/-- Helper: if `a ≠ b`, then `a^m₁ ++ b^n₁ = a^m₂ ++ b^n₂` implies `m₁ = m₂ ∧ n₁ = n₂`. -/
theorem replicate_two_inj {α : Type*} {a b : α} (hab : a ≠ b) {m₁ n₁ m₂ n₂ : ℕ}
    (h : List.replicate m₁ a ++ List.replicate n₁ b =
      List.replicate m₂ a ++ List.replicate n₂ b) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hhead : ∀ n x, (List.replicate n b).head? = some x → x ≠ a := by
    intro n x hx
    cases n with
    | zero => simp at hx
    | succ n =>
      simp only [List.replicate_succ, List.head?_cons, Option.some.injEq] at hx
      exact hx ▸ hab.symm
  obtain ⟨hm, hrep⟩ := replicate_append_eq_replicate_append (hhead n₁) (hhead n₂) h
  have hn : n₁ = n₂ := by
    have := congrArg List.length hrep
    simpa using this
  exact ⟨hm, hn⟩

/-! ### 1. Grammar 1: `{a}{aa}*` (`main.tex:495-499`) -/

/-- Appendix B Grammar 1 (`main.tex:495-499`): `S → (a, a) | S S S` with `ρ = id`. -/
abbrev grammar1 : WKCFG Char where
  cfg :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), [.terminal (['a'], ['a'])]⟩,
          ⟨(), [.nonterminal (), .nonterminal (), .nonterminal ()]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Exact language of Grammar 1 (`main.tex:498`): `{a}{aa}*` (odd-length strings of `a`'s). -/
theorem grammar1_language (w : List Char) :
    w ∈ grammar1.language ↔ ∃ k : ℕ, w = List.replicate (2 * k + 1) 'a' := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar1) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar1)
      (fun _ p => p.1 = p.2 ∧ ∃ k : ℕ, p.1 = List.replicate (2 * k + 1) 'a')
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, 0, rfl⟩
        · obtain ⟨p₁, _, ⟨h1, k₁, hk₁⟩, ⟨p₂, _, ⟨h2, k₂, hk₂⟩,
            ⟨p₃, _, ⟨h3, k₃, hk₃⟩, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          refine ⟨by simp [h1, h2, h3], k₁ + k₂ + k₃ + 1, ?_⟩
          simp only [concatDS_fst, List.append_nil, hk₁, hk₂, hk₃, ← List.replicate_add]
          congr 1
          omega)
      hder
    exact hP.2
  · rintro ⟨k, rfl⟩
    induction k with
    | zero =>
      exact WKCFG.derivesDS_of_rule (G := grammar1) (r := ⟨(), [.terminal (['a'], ['a'])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    | succ k ih =>
      have h1 : grammar1.DerivesDS [.nonterminal ()] (['a'], ['a']) :=
        WKCFG.derivesDS_of_rule (G := grammar1) (r := ⟨(), [.terminal (['a'], ['a'])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      have h3 := WKCFG.derivesDS_of_rule (G := grammar1)
        (r := ⟨(), [.nonterminal (), .nonterminal (), .nonterminal ()]⟩)
        (by simp [WKCFG.rules_mk])
        (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, h1,
          WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, h1,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩, rfl⟩)
      have hrep : 'a' :: 'a' :: List.replicate (2 * k + 1) 'a' =
          List.replicate (2 * (k + 1) + 1) 'a' := by
        have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        rw [h2]
        rfl
      simpa [concatDS_mk, hrep] using h3

/-! ### 2. Grammar 2 and Grammar 3: `{a, b, c}*{abc}` (`main.tex:501-516, 336`) -/

/-- Appendix B Grammar 2 (`main.tex:501-507`):
`S → (a,a) S | (b,b) S | (c,c) S | (abc,abc)` with `ρ = id`. -/
abbrev grammar2 : WKCFG Char where
  cfg :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), [.terminal (['a'], ['a']), .nonterminal ()]⟩,
          ⟨(), [.terminal (['b'], ['b']), .nonterminal ()]⟩,
          ⟨(), [.terminal (['c'], ['c']), .nonterminal ()]⟩,
          ⟨(), [.terminal (['a', 'b', 'c'], ['a', 'b', 'c'])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Exact language of Grammar 2 (`main.tex:504`): `{a, b, c}*{abc}`. -/
theorem grammar2_language (w : List Char) :
    w ∈ grammar2.language ↔
      ∃ u : List Char, (∀ x ∈ u, x ∈ ['a', 'b', 'c']) ∧ w = u ++ ['a', 'b', 'c'] := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar2) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar2)
      (fun _ p => p.1 = p.2 ∧
        ∃ u : List Char, (∀ x ∈ u, x ∈ ['a', 'b', 'c']) ∧ p.1 = u ++ ['a', 'b', 'c'])
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨heq, u, hu, h1⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], 'a' :: u,
            fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ by simp) (hu x),
            by simp [h1]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨heq, u, hu, h1⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], 'b' :: u,
            fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ by simp) (hu x),
            by simp [h1]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨heq, u, hu, h1⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], 'c' :: u,
            fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ by simp) (hu x),
            by simp [h1]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, [], by simp, by simp⟩)
      hder
    exact hP.2
  · rintro ⟨u, hu, rfl⟩
    induction u with
    | nil =>
      exact WKCFG.derivesDS_of_rule (G := grammar2)
        (r := ⟨(), [.terminal (['a', 'b', 'c'], ['a', 'b', 'c'])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    | cons x u ih =>
      have hx := hu x List.mem_cons_self
      have hrest := ih fun y hy => hu y (List.mem_cons_of_mem x hy)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar2)
          (r := ⟨(), [.terminal (['a'], ['a']), .nonterminal ()]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar2)
          (r := ⟨(), [.terminal (['b'], ['b']), .nonterminal ()]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar2)
          (r := ⟨(), [.terminal (['c'], ['c']), .nonterminal ()]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)

/-- Appendix B Grammar 3 (`main.tex:509-516`): left-recursive grammar
`S → A (abc, abc)`, `A → A (a,a) | A (b,b) | A (c,c) | (λ,λ)` (`true = S`, `false = A`). -/
abbrev grammar3 : WKCFG Char where
  cfg :=
    { NT := Bool
      initial := true
      rules :=
        { ⟨true, [.nonterminal false, .terminal (['a', 'b', 'c'], ['a', 'b', 'c'])]⟩,
          ⟨false, [.nonterminal false, .terminal (['a'], ['a'])]⟩,
          ⟨false, [.nonterminal false, .terminal (['b'], ['b'])]⟩,
          ⟨false, [.nonterminal false, .terminal (['c'], ['c'])]⟩,
          ⟨false, [.terminal ([], [])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Exact language of Grammar 3 (`main.tex:513`): `{a, b, c}*{abc}` (identical to Grammar 2). -/
theorem grammar3_language (w : List Char) :
    w ∈ grammar3.language ↔
      ∃ u : List Char, (∀ x ∈ u, x ∈ ['a', 'b', 'c']) ∧ w = u ++ ['a', 'b', 'c'] := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar3) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar3)
      (fun nt p => p.1 = p.2 ∧
        if nt then
          ∃ u : List Char, (∀ x ∈ u, x ∈ ['a', 'b', 'c']) ∧ p.1 = u ++ ['a', 'b', 'c']
        else
          ∀ x ∈ p.1, x ∈ ['a', 'b', 'c'])
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · obtain ⟨p₁, _, ⟨heq, hu⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], p₁.1, hu, by simp⟩
        · obtain ⟨p₁, _, ⟨heq, hu⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hw
          refine ⟨by simp [heq], fun x hx => ?_⟩
          simp only [concatDS_fst, List.append_nil, List.mem_append, List.mem_singleton] at hx
          rcases hx with h1 | rfl
          · exact hu x h1
          · simp
        · obtain ⟨p₁, _, ⟨heq, hu⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hw
          refine ⟨by simp [heq], fun x hx => ?_⟩
          simp only [concatDS_fst, List.append_nil, List.mem_append, List.mem_singleton] at hx
          rcases hx with h1 | rfl
          · exact hu x h1
          · simp
        · obtain ⟨p₁, _, ⟨heq, hu⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hw
          refine ⟨by simp [heq], fun x hx => ?_⟩
          simp only [concatDS_fst, List.append_nil, List.mem_append, List.mem_singleton] at hx
          rcases hx with h1 | rfl
          · exact hu x h1
          · simp
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, by simp⟩)
      hder
    exact hP.2
  · rintro ⟨u, hu, rfl⟩
    have hA : ∀ v : List Char, (∀ x ∈ v, x ∈ ['a', 'b', 'c']) →
        grammar3.DerivesDS [.nonterminal false] (v, v) := by
      intro v hv
      induction v using List.reverseRecOn with
      | nil =>
        exact WKCFG.derivesDS_of_rule (G := grammar3) (r := ⟨false, [.terminal ([], [])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      | append_singleton v x ih =>
        have hx := hv x (List.mem_append_right _ List.mem_cons_self)
        have hv' := ih fun y hy => hv y (List.mem_append_left _ hy)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar3)
            (r := ⟨false, [.nonterminal false, .terminal (['a'], ['a'])]⟩)
            (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hv',
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩)
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar3)
            (r := ⟨false, [.nonterminal false, .terminal (['b'], ['b'])]⟩)
            (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hv',
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩)
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar3)
            (r := ⟨false, [.nonterminal false, .terminal (['c'], ['c'])]⟩)
            (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hv',
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩)
    simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar3)
      (r := ⟨true, [.nonterminal false, .terminal (['a', 'b', 'c'], ['a', 'b', 'c'])]⟩)
      (by simp [WKCFG.rules_mk])
      (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA u hu,
        WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)

/-- **Section 6.3 immediate RE pruning for Grammar 3 (`main.tex:336`)**: the unique first-step
successor `A (abc, abc)` of `[S]` fails the RE pruning check whenever `w` does not end with
`"abc"`. -/
theorem grammar3_re_prunes_non_abc_suffix (α w : List Char)
    (hsuf : ¬ ['a', 'b', 'c'] <:+ w) :
    ¬ passesRE α w
      ([.nonterminal false, .terminal (['a', 'b', 'c'], ['a', 'b', 'c'])] :
        WKWord Char grammar3.NT) := by
  intro hre
  rw [passesRE_iff] at hre
  simp only [wkWordToRegex_cons_nonterminal, wkWordToRegex_cons_terminal, wkWordToRegex_nil,
    RegularExpression.matches'_mul, Language.mem_mul, mem_matches'_ofListRegex] at hre
  obtain ⟨u, -, v, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩ := hre
  exact hsuf ⟨u, by simp⟩

/-! ### 3. Grammar 4: `(a?b?c?d?e?f?g?) ∪ (a?b?c?d?e?f?g?)*{a}` (`main.tex:518-532, 338`) -/

/-- The optional-character block `a?b?c?d?e?f?g?` of Grammar 4 (`main.tex:529`). -/
@[expose] def optBlock : Language Char :=
  { w | ∃ a b c d e f g : Bool,
      w = (if a then ['a'] else []) ++ (if b then ['b'] else []) ++
          (if c then ['c'] else []) ++ (if d then ['d'] else []) ++
          (if e then ['e'] else []) ++ (if f then ['f'] else []) ++
          (if g then ['g'] else []) }

/-- Every string in `optBlock` has length at most `7` (`main.tex:338`). -/
theorem length_le_seven_of_mem_optBlock {w : List Char} (hw : w ∈ optBlock) : w.length ≤ 7 := by
  obtain ⟨a, b, c, d, e, f, g, rfl⟩ := hw
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

/-- Appendix B Grammar 4 (`main.tex:518-532`): `0=S, 1=Q, 2=A, 3=B, 4=C, 5=D, 6=E, 7=F, 8=G`. -/
abbrev grammar4 : WKCFG Char where
  cfg :=
    { NT := Fin 9
      initial := 0
      rules :=
        { ⟨0, [.nonterminal 1, .terminal (['a'], ['a'])]⟩,
          ⟨0, [.nonterminal 2, .nonterminal 3, .nonterminal 4, .nonterminal 5,
               .nonterminal 6, .nonterminal 7, .nonterminal 8]⟩,
          ⟨1, [.nonterminal 1, .nonterminal 1]⟩,
          ⟨1, [.nonterminal 2, .nonterminal 3, .nonterminal 4, .nonterminal 5,
               .nonterminal 6, .nonterminal 7, .nonterminal 8]⟩,
          ⟨2, [.terminal (['a'], ['a'])]⟩, ⟨2, [.terminal ([], [])]⟩,
          ⟨3, [.terminal (['b'], ['b'])]⟩, ⟨3, [.terminal ([], [])]⟩,
          ⟨4, [.terminal (['c'], ['c'])]⟩, ⟨4, [.terminal ([], [])]⟩,
          ⟨5, [.terminal (['d'], ['d'])]⟩, ⟨5, [.terminal ([], [])]⟩,
          ⟨6, [.terminal (['e'], ['e'])]⟩, ⟨6, [.terminal ([], [])]⟩,
          ⟨7, [.terminal (['f'], ['f'])]⟩, ⟨7, [.terminal ([], [])]⟩,
          ⟨8, [.terminal (['g'], ['g'])]⟩, ⟨8, [.terminal ([], [])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def optCharPred (c : Char) (u : List Char) : Prop :=
  ∃ b : Bool, u = if b then [c] else []

private def g4Inv : Fin 9 → DSString Char → Prop
  | ⟨0, _⟩, p => p.1 = p.2 ∧ (p.1 ∈ optBlock ∨ ∃ u ∈ optBlock∗, p.1 = u ++ ['a'])
  | ⟨1, _⟩, p => p.1 = p.2 ∧ p.1 ∈ optBlock∗
  | ⟨2, _⟩, p => p.1 = p.2 ∧ optCharPred 'a' p.1
  | ⟨3, _⟩, p => p.1 = p.2 ∧ optCharPred 'b' p.1
  | ⟨4, _⟩, p => p.1 = p.2 ∧ optCharPred 'c' p.1
  | ⟨5, _⟩, p => p.1 = p.2 ∧ optCharPred 'd' p.1
  | ⟨6, _⟩, p => p.1 = p.2 ∧ optCharPred 'e' p.1
  | ⟨7, _⟩, p => p.1 = p.2 ∧ optCharPred 'f' p.1
  | ⟨8, _⟩, p => p.1 = p.2 ∧ optCharPred 'g' p.1

private theorem mem_kstar_of_mem {α : Type*} {L : Language α} {w : List α} (hw : w ∈ L) :
    w ∈ L∗ :=
  Language.mem_kstar.mpr ⟨[w], by simp, by simpa using hw⟩

private theorem kstar_mul_mem {α : Type*} {L : Language α} {u v : List α}
    (hu : u ∈ L∗) (hv : v ∈ L∗) : u ++ v ∈ L∗ := by
  obtain ⟨L₁, rfl, hL₁⟩ := Language.mem_kstar.mp hu
  obtain ⟨L₂, rfl, hL₂⟩ := Language.mem_kstar.mp hv
  exact Language.mem_kstar.mpr ⟨L₁ ++ L₂, List.flatten_append.symm,
    fun x hx => (List.mem_append.mp hx).elim (hL₁ x) (hL₂ x)⟩

/-- Exact language of Grammar 4 (`main.tex:529`):
`(a?b?c?d?e?f?g?) ∪ (a?b?c?d?e?f?g?)* {a}`. -/
theorem grammar4_language (w : List Char) :
    w ∈ grammar4.language ↔ w ∈ optBlock ∨ ∃ u ∈ optBlock∗, w = u ++ ['a'] := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar4) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar4) g4Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨p₁, _, ⟨heq, hu⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], Or.inr ⟨p₁.1, hu, by simp⟩⟩
        · obtain ⟨p₂, _, ⟨e₂, b₂, h₂⟩, ⟨p₃, _, ⟨e₃, b₃, h₃⟩, ⟨p₄, _, ⟨e₄, b₄, h₄⟩,
            ⟨p₅, _, ⟨e₅, b₅, h₅⟩, ⟨p₆, _, ⟨e₆, b₆, h₆⟩, ⟨p₇, _, ⟨e₇, b₇, h₇⟩,
            ⟨p₈, _, ⟨e₈, b₈, h₈⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hw
          refine ⟨by simp [e₂, e₃, e₄, e₅, e₆, e₇, e₈], Or.inl ?_⟩
          exact ⟨b₂, b₃, b₄, b₅, b₆, b₇, b₈, by simp [h₂, h₃, h₄, h₅, h₆, h₇, h₈]⟩
        · obtain ⟨p₁, _, ⟨e₁, h₁⟩, ⟨p₂, _, ⟨e₂, h₂⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁, e₂], by simpa using kstar_mul_mem h₁ h₂⟩
        · obtain ⟨p₂, _, ⟨e₂, b₂, h₂⟩, ⟨p₃, _, ⟨e₃, b₃, h₃⟩, ⟨p₄, _, ⟨e₄, b₄, h₄⟩,
            ⟨p₅, _, ⟨e₅, b₅, h₅⟩, ⟨p₆, _, ⟨e₆, b₆, h₆⟩, ⟨p₇, _, ⟨e₇, b₇, h₇⟩,
            ⟨p₈, _, ⟨e₈, b₈, h₈⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hw
          refine ⟨by simp [e₂, e₃, e₄, e₅, e₆, e₇, e₈], mem_kstar_of_mem ?_⟩
          exact ⟨b₂, b₃, b₄, b₅, b₆, b₇, b₈, by simp [h₂, h₃, h₄, h₅, h₆, h₇, h₈]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, true, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, false, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, true, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, false, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, true, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, false, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, true, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, false, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, true, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, false, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, true, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, false, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, true, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, false, rfl⟩)
      hder
    exact hP.2
  · have hletter : ∀ (i : Fin 9) (c : Char),
        ⟨i, [.terminal ([c], [c])]⟩ ∈ grammar4.rules →
        ⟨i, [.terminal ([], [])]⟩ ∈ grammar4.rules →
        ∀ b : Bool, grammar4.DerivesDS [.nonterminal i]
          (if b then [c] else [], if b then [c] else []) := by
      intro i c h1 h0 b
      cases b
      · exact WKCFG.derivesDS_of_rule h0 (WKCFG.derivesDS_terminal_iff.mpr rfl)
      · exact WKCFG.derivesDS_of_rule h1 (WKCFG.derivesDS_terminal_iff.mpr rfl)
    have hblock : ∀ v ∈ optBlock,
        grammar4.DerivesDS
          [.nonterminal 2, .nonterminal 3, .nonterminal 4, .nonterminal 5,
           .nonterminal 6, .nonterminal 7, .nonterminal 8] (v, v) := by
      rintro v ⟨a, b, c, d, e, f, g, rfl⟩
      have ha := hletter 2 'a' (by simp [WKCFG.rules_mk]) (by simp [WKCFG.rules_mk]) a
      have hb := hletter 3 'b' (by simp [WKCFG.rules_mk]) (by simp [WKCFG.rules_mk]) b
      have hc := hletter 4 'c' (by simp [WKCFG.rules_mk]) (by simp [WKCFG.rules_mk]) c
      have hd := hletter 5 'd' (by simp [WKCFG.rules_mk]) (by simp [WKCFG.rules_mk]) d
      have he := hletter 6 'e' (by simp [WKCFG.rules_mk]) (by simp [WKCFG.rules_mk]) e
      have hf := hletter 7 'f' (by simp [WKCFG.rules_mk]) (by simp [WKCFG.rules_mk]) f
      have hg := hletter 8 'g' (by simp [WKCFG.rules_mk]) (by simp [WKCFG.rules_mk]) g
      have h7 := WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ha,
        WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hb,
          WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hd,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, he,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hf,
                  WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hg,
                    WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      simpa [concatDS_mk, List.append_assoc] using h7
    have hQ : ∀ u ∈ optBlock∗, grammar4.DerivesDS [.nonterminal 1] (u, u) := by
      intro u hu
      obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hu
      clear hu
      induction L with
      | nil =>
        have hnil : ([] : List Char) ∈ optBlock :=
          ⟨false, false, false, false, false, false, false, rfl⟩
        exact WKCFG.derivesDS_of_rule (G := grammar4)
          (r := ⟨1, [.nonterminal 2, .nonterminal 3, .nonterminal 4, .nonterminal 5,
                     .nonterminal 6, .nonterminal 7, .nonterminal 8]⟩)
          (by simp [WKCFG.rules_mk]) (hblock [] hnil)
      | cons x xs ih =>
        have hx := hL x List.mem_cons_self
        have h1 : grammar4.DerivesDS [.nonterminal 1] (x, x) :=
          WKCFG.derivesDS_of_rule (G := grammar4)
            (r := ⟨1, [.nonterminal 2, .nonterminal 3, .nonterminal 4, .nonterminal 5,
                       .nonterminal 6, .nonterminal 7, .nonterminal 8]⟩)
            (by simp [WKCFG.rules_mk]) (hblock x hx)
        have h2 := ih fun y hy => hL y (List.mem_cons_of_mem x hy)
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar4)
          (r := ⟨1, [.nonterminal 1, .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, h1,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, h2,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    rintro (hw | ⟨u, hu, rfl⟩)
    · exact WKCFG.derivesDS_of_rule (G := grammar4)
        (r := ⟨0, [.nonterminal 2, .nonterminal 3, .nonterminal 4, .nonterminal 5,
                   .nonterminal 6, .nonterminal 7, .nonterminal 8]⟩)
        (by simp [WKCFG.rules_mk]) (hblock w hw)
    · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar4)
        (r := ⟨0, [.nonterminal 1, .terminal (['a'], ['a'])]⟩) (by simp [WKCFG.rules_mk])
        (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hQ u hu,
          WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)

/-- **Section 6.3 immediate RE pruning for Grammar 4 (`main.tex:338`)**: any string in `L(G₄)` of
length strictly greater than `7` ends with `'a'`, and the `S → Q (a, a)` branch fails RE pruning
whenever `w` does not end with `'a'`. -/
theorem grammar4_re_prunes_non_a_suffix (α w : List Char) :
    (w ∈ grammar4.language → 7 < w.length → ['a'] <:+ w) ∧
    (¬ ['a'] <:+ w →
      ¬ passesRE α w ([.nonterminal 1, .terminal (['a'], ['a'])] : WKWord Char grammar4.NT)) := by
  refine ⟨?_, ?_⟩
  · intro hw hlen
    rcases (grammar4_language w).mp hw with hblk | ⟨u, -, rfl⟩
    · have := length_le_seven_of_mem_optBlock hblk; omega
    · exact ⟨u, rfl⟩
  · intro hsuf hre
    rw [passesRE_iff] at hre
    simp only [wkWordToRegex_cons_nonterminal, wkWordToRegex_cons_terminal, wkWordToRegex_nil,
      RegularExpression.matches'_mul, Language.mem_mul, mem_matches'_ofListRegex] at hre
    obtain ⟨u, -, v, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩ := hre
    exact hsuf ⟨u, by simp⟩

/-! ### 4. Grammar 5: DNA substring `ctg` (`main.tex:534-545`) -/

/-- DNA nucleobase complementarity relation `ρ = {(a,t), (t,a), (c,g), (g,c)}` (`main.tex:540`). -/
@[expose] def dnaRho (x y : Char) : Prop :=
  (x = 'a' ∧ y = 't') ∨ (x = 't' ∧ y = 'a') ∨ (x = 'c' ∧ y = 'g') ∨ (x = 'g' ∧ y = 'c')

/-- Watson-Crick complement map on DNA nucleobases. -/
@[expose] def dnaComp : Char → Char
  | 'a' => 't'
  | 't' => 'a'
  | 'c' => 'g'
  | 'g' => 'c'
  | x => x

/-- Appendix B Grammar 5 (`main.tex:534-545`): `0=S, 1=A, 2=B, 3=C`, `ρ = dnaRho`. -/
abbrev grammar5 : WKCFG Char where
  cfg :=
    { NT := Fin 4
      initial := 0
      rules :=
        { ⟨0, [.terminal (['a'], ['t']), .nonterminal 0]⟩,
          ⟨0, [.terminal (['t'], ['a']), .nonterminal 0]⟩,
          ⟨0, [.terminal (['g'], ['c']), .nonterminal 0]⟩,
          ⟨0, [.terminal (['c'], ['g']), .nonterminal 1]⟩,
          ⟨1, [.terminal (['c'], ['g']), .nonterminal 1]⟩,
          ⟨1, [.terminal (['a'], ['t']), .nonterminal 0]⟩,
          ⟨1, [.terminal (['g'], ['c']), .nonterminal 0]⟩,
          ⟨1, [.terminal (['t'], ['a']), .nonterminal 2]⟩,
          ⟨2, [.terminal (['c'], ['g']), .nonterminal 1]⟩,
          ⟨2, [.terminal (['a'], ['t']), .nonterminal 0]⟩,
          ⟨2, [.terminal (['t'], ['a']), .nonterminal 0]⟩,
          ⟨2, [.terminal (['g'], ['c']), .nonterminal 3]⟩,
          ⟨3, [.terminal (['a'], ['t']), .nonterminal 3]⟩,
          ⟨3, [.terminal (['t'], ['a']), .nonterminal 3]⟩,
          ⟨3, [.terminal (['g'], ['c']), .nonterminal 3]⟩,
          ⟨3, [.terminal (['c'], ['g']), .nonterminal 3]⟩,
          ⟨3, [.terminal ([], [])]⟩ } }
  rho := dnaRho
  rho_symm := fun a b h => by
    unfold dnaRho at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private def isDNA (w : List Char) : Prop :=
  ∀ x ∈ w, x ∈ ['a', 't', 'c', 'g']

private def g5Inv : Fin 4 → DSString Char → Prop
  | ⟨0, _⟩, p => p.2 = p.1.map dnaComp ∧ isDNA p.1 ∧ ['c', 't', 'g'] <:+: p.1
  | ⟨1, _⟩, p => p.2 = p.1.map dnaComp ∧ isDNA p.1 ∧ ['c', 't', 'g'] <:+: ('c' :: p.1)
  | ⟨2, _⟩, p => p.2 = p.1.map dnaComp ∧ isDNA p.1 ∧ ['c', 't', 'g'] <:+: ('c' :: 't' :: p.1)
  | ⟨3, _⟩, p => p.2 = p.1.map dnaComp ∧ isDNA p.1

private theorem ctg_infix_cons {c : Char} {u : List Char}
    (h : ['c', 't', 'g'] <:+: u) : ['c', 't', 'g'] <:+: (c :: u) := by
  obtain ⟨s, t, hst⟩ := h
  exact ⟨c :: s, t, by simp [← hst]⟩

private theorem ctg_infix_step_c_non_t {x : Char} (hx : x ≠ 't') {u : List Char}
    (h : ['c', 't', 'g'] <:+: ('c' :: x :: u)) : ['c', 't', 'g'] <:+: (x :: u) := by
  obtain ⟨s, t, hst⟩ := h
  cases s with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
    exact absurd hst.2.1.symm hx
  | cons s₀ s' =>
    simp only [List.cons_append, List.cons.injEq] at hst
    exact ⟨s', t, hst.2⟩

private theorem ctg_infix_step_ct_non_g {x : Char} (hx : x ≠ 'g') {u : List Char}
    (h : ['c', 't', 'g'] <:+: ('c' :: 't' :: x :: u)) : ['c', 't', 'g'] <:+: (x :: u) := by
  obtain ⟨s, t, hst⟩ := h
  cases s with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
    exact absurd hst.2.2.1.symm hx
  | cons s₀ s' =>
    cases s' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst
      exact absurd hst.2.1 (by decide)
    | cons s₁ s'' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      exact ⟨s'', t, hst.2.2⟩

private theorem inWKDomain_dnaComp {u : List Char} (hu : isDNA u) :
    inWKDomain dnaRho (u, u.map dnaComp) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have hx := hu x List.mem_cons_self
    have hrest := ih fun y hy => hu y (List.mem_cons_of_mem x hy)
    rw [List.map_cons, inWKDomain_cons]
    refine ⟨?_, hrest⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [dnaRho, dnaComp]

/-- **Exact language of Grammar 5 (`main.tex:534-545`)**: strings over `{a, t, c, g}` containing
the contiguous substring `ctg`. -/
theorem grammar5_language (w : List Char) :
    w ∈ grammar5.language ↔ (∀ x ∈ w, x ∈ ['a', 't', 'c', 'g']) ∧ ['c', 't', 'g'] <:+: w := by
  rw [WKCFG.mem_language_iff]
  constructor
  · rintro ⟨w₂, hder, -⟩
    have hP := derivesDS_induction (G := grammar5) g5Inv
      (fun r hr p hw => by
        have hdnacons : ∀ {c : Char} {u : List Char}, c ∈ ['a', 't', 'c', 'g'] → isDNA u →
            isDNA (c :: u) := fun hc hu x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (hu x)
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, ctg_infix_cons hi⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, ctg_infix_cons hi⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, ctg_infix_cons hi⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, hi⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, ctg_infix_cons hi⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, ctg_infix_cons (ctg_infix_cons hi)⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, ctg_infix_cons (ctg_infix_cons hi)⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, hi⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, ctg_infix_cons (ctg_infix_cons hi)⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd,
            ctg_infix_cons (ctg_infix_cons (ctg_infix_cons hi))⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd, hi⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd,
            ctg_infix_cons (ctg_infix_cons (ctg_infix_cons hi))⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd, ⟨[], p₁.1, rfl⟩⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd⟩
        · obtain ⟨_, ⟨p₁, _, ⟨hc, hd⟩, rfl, rfl⟩, rfl⟩ := hw
          simp only [g5Inv, concatDS_fst, concatDS_snd, concatDS_nil_right, List.singleton_append]
          exact ⟨by simp [dnaComp, hc], hdnacons (by simp) hd⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, by simp [isDNA]⟩)
      hder
    exact ⟨hP.2.1, hP.2.2⟩
  · rintro ⟨hdna, hctg⟩
    have hcomp : ∀ u : List Char, isDNA u →
        (['c', 't', 'g'] <:+: u → grammar5.DerivesDS [.nonterminal 0] (u, u.map dnaComp)) ∧
        (['c', 't', 'g'] <:+: ('c' :: u) → grammar5.DerivesDS [.nonterminal 1] (u, u.map dnaComp)) ∧
        (['c', 't', 'g'] <:+: ('c' :: 't' :: u) →
          grammar5.DerivesDS [.nonterminal 2] (u, u.map dnaComp)) ∧
        grammar5.DerivesDS [.nonterminal 3] (u, u.map dnaComp) := by
      intro u
      induction u with
      | nil =>
        intro _
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨s, t, hst⟩; have := congrArg List.length hst; simp at this
        · rintro ⟨s, t, hst⟩; have := congrArg List.length hst; simp at this; omega
        · rintro ⟨s, t, hst⟩; have := congrArg List.length hst; simp at this; omega
        · exact WKCFG.derivesDS_of_rule (G := grammar5) (r := ⟨3, [.terminal ([], [])]⟩)
            (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      | cons x u ih =>
        intro hxu
        have hx := hxu x List.mem_cons_self
        obtain ⟨ihS, ihA, ihB, ihC⟩ := ih fun y hy => hxu y (List.mem_cons_of_mem x hy)
        have step : ∀ (src dst : Fin 4) (c d : Char),
            ⟨src, [.terminal ([c], [d]), .nonterminal dst]⟩ ∈ grammar5.rules →
            grammar5.DerivesDS [.nonterminal dst] (u, u.map dnaComp) →
            d = dnaComp c →
            grammar5.DerivesDS [.nonterminal src] (c :: u, (c :: u).map dnaComp) := by
          intro src dst c d hr hdst hd
          simpa [concatDS_mk, hd] using WKCFG.derivesDS_of_rule (G := grammar5) hr
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hdst,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · refine ⟨fun h => step 0 0 'a' 't' (by simp [WKCFG.rules_mk]) (ihS ?_) rfl,
                  fun h => step 1 0 'a' 't' (by simp [WKCFG.rules_mk]) (ihS ?_) rfl,
                  fun h => step 2 0 'a' 't' (by simp [WKCFG.rules_mk]) (ihS ?_) rfl,
                  step 3 3 'a' 't' (by simp [WKCFG.rules_mk]) ihC rfl⟩
          · obtain ⟨s, t, hst⟩ := h
            cases s with
            | nil => simp at hst
            | cons s₀ s' =>
              simp only [List.cons_append, List.cons.injEq] at hst
              exact ⟨s', t, hst.2⟩
          · have h' := ctg_infix_step_c_non_t (by decide) h
            obtain ⟨s, t, hst⟩ := h'
            cases s with
            | nil => simp at hst
            | cons s₀ s' =>
              simp only [List.cons_append, List.cons.injEq] at hst
              exact ⟨s', t, hst.2⟩
          · have h' := ctg_infix_step_ct_non_g (by decide) h
            obtain ⟨s, t, hst⟩ := h'
            cases s with
            | nil => simp at hst
            | cons s₀ s' =>
              simp only [List.cons_append, List.cons.injEq] at hst
              exact ⟨s', t, hst.2⟩
        · refine ⟨fun h => step 0 0 't' 'a' (by simp [WKCFG.rules_mk]) (ihS ?_) rfl,
                  fun h => step 1 2 't' 'a' (by simp [WKCFG.rules_mk]) (ihB h) rfl,
                  fun h => step 2 0 't' 'a' (by simp [WKCFG.rules_mk]) (ihS ?_) rfl,
                  step 3 3 't' 'a' (by simp [WKCFG.rules_mk]) ihC rfl⟩
          · obtain ⟨s, t, hst⟩ := h
            cases s with
            | nil => simp at hst
            | cons s₀ s' =>
              simp only [List.cons_append, List.cons.injEq] at hst
              exact ⟨s', t, hst.2⟩
          · have h' := ctg_infix_step_ct_non_g (by decide) h
            obtain ⟨s, t, hst⟩ := h'
            cases s with
            | nil => simp at hst
            | cons s₀ s' =>
              simp only [List.cons_append, List.cons.injEq] at hst
              exact ⟨s', t, hst.2⟩
        · refine ⟨fun h => step 0 1 'c' 'g' (by simp [WKCFG.rules_mk]) (ihA h) rfl,
                  fun h => step 1 1 'c' 'g' (by simp [WKCFG.rules_mk])
                    (ihA (ctg_infix_step_c_non_t (by decide) h)) rfl,
                  fun h => step 2 1 'c' 'g' (by simp [WKCFG.rules_mk])
                    (ihA (ctg_infix_step_ct_non_g (by decide) h)) rfl,
                  step 3 3 'c' 'g' (by simp [WKCFG.rules_mk]) ihC rfl⟩
        · refine ⟨fun h => step 0 0 'g' 'c' (by simp [WKCFG.rules_mk]) (ihS ?_) rfl,
                  fun h => step 1 0 'g' 'c' (by simp [WKCFG.rules_mk]) (ihS ?_) rfl,
                  fun _ => step 2 3 'g' 'c' (by simp [WKCFG.rules_mk]) ihC rfl,
                  step 3 3 'g' 'c' (by simp [WKCFG.rules_mk]) ihC rfl⟩
          · obtain ⟨s, t, hst⟩ := h
            cases s with
            | nil => simp at hst
            | cons s₀ s' =>
              simp only [List.cons_append, List.cons.injEq] at hst
              exact ⟨s', t, hst.2⟩
          · have h' := ctg_infix_step_c_non_t (by decide) h
            obtain ⟨s, t, hst⟩ := h'
            cases s with
            | nil => simp at hst
            | cons s₀ s' =>
              simp only [List.cons_append, List.cons.injEq] at hst
              exact ⟨s', t, hst.2⟩
    exact ⟨w.map dnaComp, (hcomp w hdna).1 hctg, inWKDomain_dnaComp hdna⟩

/-- **Formalization note witness for Grammar 5 (`main.tex:542`)**: the empty string `λ` is NOT
accepted by `grammar5`, whereas the outer Kleene star in `({a,t,c,g}*{ctg}{a,t,c,g}*)*` includes
`λ`. The exact language is `{a,t,c,g}*{ctg}{a,t,c,g}*` (`grammar5_language`). -/
theorem grammar5_not_mem_nil : ([] : List Char) ∉ grammar5.language := by
  intro h
  obtain ⟨-, s, t, hst⟩ := (grammar5_language []).mp h
  have := congrArg List.length hst
  simp at this

end Papers.arxiv_2209_03655

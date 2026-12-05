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

public import Papers.arxiv_2209_03655.Grammars1to5
import Mathlib.Tactic.Linarith

/-!
# Appendix B Test Grammars 6–10

Formalization of Grammars 6–10 from Appendix B (`main.tex:547-596`) of Hammer and Křivka
(`arXiv:2209.03655`).

## Main definitions

* `grammar6` through `grammar10`: exact Lean encodings of Appendix B Grammars 6–10.
* `isBalancedRegex10`, `encodeRegex10`: balanced-parentheses predicate and canonical encoding
  of Mathlib `RegularExpression Bool` into Grammar 10.

## Main results

* `grammar6_language`: `L(G₆) = { aⁿ bⁿ | n ≥ 1 }` (`main.tex:547-556`).
* `grammar7_language`: `L(G₇) = { w c w^R | w ∈ {a,b}* }` (`main.tex:558-562`).
* `grammar8_language`: `L(G₈) = { w w^R | w ∈ {a,b}* }` (`main.tex:564-568`).
* `grammar9_language`: `L(G₉) = { x 2 y | x, y ∈ {0,1}* ∧ |x| ≠ |y| }` (`main.tex:570-581`).
* `grammar10_balanced_parens`, `encodeRegex10_mem_grammar10`: balanced-parentheses soundness
  and embedding of all `RegularExpression Bool` into `L(G₁₀)` (`main.tex:583-596`).
-/

public section

namespace Papers.arxiv_2209_03655

/-! ### 5. Grammar 6: `aⁿ bⁿ` (`n ≥ 1`, `main.tex:547-556`) -/

/-- Appendix B Grammar 6 (`main.tex:547-556`): `0=S, 1=A, 2=B`, `ρ = id`. -/
abbrev grammar6 : WKCFG Char where
  cfg :=
    { NT := Fin 3
      initial := 0
      rules :=
        { ⟨0, [.terminal (['a'], []), .nonterminal 0]⟩,
          ⟨0, [.terminal (['a'], []), .nonterminal 1]⟩,
          ⟨1, [.terminal (['b'], ['a']), .nonterminal 1]⟩,
          ⟨1, [.terminal (['b'], ['a']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], ['b']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], ['b'])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def g6Inv : Fin 3 → DSString Char → Prop
  | ⟨2, _⟩, p => ∃ k ≥ 1, p = ([], List.replicate k 'b')
  | ⟨1, _⟩, p => ∃ j k, j ≥ 1 ∧ k ≥ 1 ∧
      p = (List.replicate j 'b', List.replicate j 'a' ++ List.replicate k 'b')
  | ⟨0, _⟩, p => ∃ i j k, i ≥ 1 ∧ j ≥ 1 ∧ k ≥ 1 ∧
      p = (List.replicate i 'a' ++ List.replicate j 'b',
           List.replicate j 'a' ++ List.replicate k 'b')

/-- Exact language of Grammar 6 (`main.tex:553`): `{ aⁿ bⁿ | n ≥ 1 }`. -/
theorem grammar6_language (w : List Char) :
    w ∈ grammar6.language ↔ ∃ n ≥ 1, w = List.replicate n 'a' ++ List.replicate n 'b' := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar6) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar6) g6Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨i, j, k, hi, hj, hk, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨i + 1, j, k, by omega, hj, hk, by
            simp [concatDS_mk, hp₁, List.replicate_succ]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨j, k, hj, hk, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨1, j, k, le_rfl, hj, hk, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨j, k, hj, hk, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨j + 1, k, by omega, hk, by
            simp [concatDS_mk, hp₁, List.replicate_succ]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨k, hk, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨1, k, le_rfl, hk, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨k, hk, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨k + 1, by omega, by simp [concatDS_mk, hp₁, List.replicate_succ]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨1, le_rfl, by simp⟩)
      hder
    obtain ⟨i, j, k, hi, hj, hk, heq⟩ := hP
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj heq
    have hij := replicate_two_inj (by decide : ('a' : Char) ≠ 'b') (hw1.symm.trans hw2)
    exact ⟨i, hi, by rw [hw1, hij.1]⟩
  · rintro ⟨n, hn, rfl⟩
    have hB : ∀ k ≥ 1, grammar6.DerivesDS [.nonterminal 2] ([], List.replicate k 'b') := by
      intro k hk
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      clear hk
      induction k with
      | zero =>
        exact WKCFG.derivesDS_of_rule (G := grammar6) (r := ⟨2, [.terminal ([], ['b'])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      | succ k ih =>
        simpa [concatDS_mk, List.replicate_succ] using
          WKCFG.derivesDS_of_rule (G := grammar6)
            (r := ⟨2, [.terminal ([], ['b']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hA : ∀ j ≥ 1, grammar6.DerivesDS [.nonterminal 1]
        (List.replicate j 'b', List.replicate j 'a' ++ List.replicate n 'b') := by
      intro j hj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
      clear hj
      induction j with
      | zero =>
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar6)
          (r := ⟨1, [.terminal (['b'], ['a']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB n hn,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | succ j ih =>
        simpa [concatDS_mk, List.replicate_succ] using
          WKCFG.derivesDS_of_rule (G := grammar6)
            (r := ⟨1, [.terminal (['b'], ['a']), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hS : ∀ i ≥ 1, grammar6.DerivesDS [.nonterminal 0]
        (List.replicate i 'a' ++ List.replicate n 'b',
         List.replicate n 'a' ++ List.replicate n 'b') := by
      intro i hi
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      clear hi
      induction i with
      | zero =>
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar6)
          (r := ⟨0, [.terminal (['a'], []), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA n hn,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | succ i ih =>
        simpa [concatDS_mk, List.replicate_succ] using
          WKCFG.derivesDS_of_rule (G := grammar6)
            (r := ⟨0, [.terminal (['a'], []), .nonterminal 0]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    exact hS n hn

/-! ### 6. Grammar 7 (`w c w^R`) and Grammar 8 (`w w^R`) (`main.tex:558-568`) -/

/-- Appendix B Grammar 7 (`main.tex:558-562`):
`S → (a,a) S (a,a) | (b,b) S (b,b) | (c,c)` with `ρ = id`. -/
abbrev grammar7 : WKCFG Char where
  cfg :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), [.terminal (['a'], ['a']), .nonterminal (), .terminal (['a'], ['a'])]⟩,
          ⟨(), [.terminal (['b'], ['b']), .nonterminal (), .terminal (['b'], ['b'])]⟩,
          ⟨(), [.terminal (['c'], ['c'])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Exact language of Grammar 7 (`main.tex:561`): `{ w c w^R | w ∈ {a, b}* }`. -/
theorem grammar7_language (w : List Char) :
    w ∈ grammar7.language ↔
      ∃ u : List Char, (∀ x ∈ u, x = 'a' ∨ x = 'b') ∧ w = u ++ ['c'] ++ u.reverse := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar7) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar7)
      (fun _ p => p.1 = p.2 ∧
        ∃ u : List Char, (∀ x ∈ u, x = 'a' ∨ x = 'b') ∧ p.1 = u ++ ['c'] ++ u.reverse)
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨heq, u, hu, h1⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], 'a' :: u,
            fun x hx => (List.mem_cons.mp hx).elim (fun h => Or.inl h) (hu x),
            by simp [h1, List.append_assoc]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨heq, u, hu, h1⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], 'b' :: u,
            fun x hx => (List.mem_cons.mp hx).elim (fun h => Or.inr h) (hu x),
            by simp [h1, List.append_assoc]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, [], by simp, by simp⟩)
      hder
    exact hP.2
  · rintro ⟨u, hu, rfl⟩
    induction u with
    | nil =>
      exact WKCFG.derivesDS_of_rule (G := grammar7) (r := ⟨(), [.terminal (['c'], ['c'])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    | cons x u ih =>
      have hx := hu x List.mem_cons_self
      have hrest := ih fun y hy => hu y (List.mem_cons_of_mem x hy)
      rcases hx with rfl | rfl
      · simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar7)
          (r := ⟨(), [.terminal (['a'], ['a']), .nonterminal (), .terminal (['a'], ['a'])]⟩)
          (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩, rfl⟩)
      · simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar7)
          (r := ⟨(), [.terminal (['b'], ['b']), .nonterminal (), .terminal (['b'], ['b'])]⟩)
          (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩, rfl⟩)

/-- Appendix B Grammar 8 (`main.tex:564-568`):
`S → (a,a) S (a,a) | (b,b) S (b,b) | (λ,λ)` with `ρ = id`. -/
abbrev grammar8 : WKCFG Char where
  cfg :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), [.terminal (['a'], ['a']), .nonterminal (), .terminal (['a'], ['a'])]⟩,
          ⟨(), [.terminal (['b'], ['b']), .nonterminal (), .terminal (['b'], ['b'])]⟩,
          ⟨(), [.terminal ([], [])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Exact language of Grammar 8 (`main.tex:567`): `{ w w^R | w ∈ {a, b}* }`. -/
theorem grammar8_language (w : List Char) :
    w ∈ grammar8.language ↔
      ∃ u : List Char, (∀ x ∈ u, x = 'a' ∨ x = 'b') ∧ w = u ++ u.reverse := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar8) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar8)
      (fun _ p => p.1 = p.2 ∧
        ∃ u : List Char, (∀ x ∈ u, x = 'a' ∨ x = 'b') ∧ p.1 = u ++ u.reverse)
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨heq, u, hu, h1⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], 'a' :: u,
            fun x hx => (List.mem_cons.mp hx).elim (fun h => Or.inl h) (hu x),
            by simp [h1, List.append_assoc]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨heq, u, hu, h1⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [heq], 'b' :: u,
            fun x hx => (List.mem_cons.mp hx).elim (fun h => Or.inr h) (hu x),
            by simp [h1, List.append_assoc]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, [], by simp, by simp⟩)
      hder
    exact hP.2
  · rintro ⟨u, hu, rfl⟩
    induction u with
    | nil =>
      exact WKCFG.derivesDS_of_rule (G := grammar8) (r := ⟨(), [.terminal ([], [])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    | cons x u ih =>
      have hx := hu x List.mem_cons_self
      have hrest := ih fun y hy => hu y (List.mem_cons_of_mem x hy)
      rcases hx with rfl | rfl
      · simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar8)
          (r := ⟨(), [.terminal (['a'], ['a']), .nonterminal (), .terminal (['a'], ['a'])]⟩)
          (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩, rfl⟩)
      · simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar8)
          (r := ⟨(), [.terminal (['b'], ['b']), .nonterminal (), .terminal (['b'], ['b'])]⟩)
          (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩, rfl⟩)

/-! ### 7. Grammar 9: `{ x 2 y | x, y ∈ {0,1}* ∧ |x| ≠ |y| }` (`main.tex:570-581`) -/

/-- Appendix B Grammar 9 (`main.tex:570-581`): `0=S, 1=L, 2=R, 3=A, 4=B`, `ρ = id`. -/
abbrev grammar9 : WKCFG Char where
  cfg :=
    { NT := Fin 5
      initial := 0
      rules :=
        { ⟨0, [.nonterminal 4, .nonterminal 1]⟩,
          ⟨0, [.nonterminal 2, .nonterminal 4]⟩,
          ⟨1, [.nonterminal 4, .nonterminal 1]⟩,
          ⟨1, [.nonterminal 3]⟩,
          ⟨2, [.nonterminal 2, .nonterminal 4]⟩,
          ⟨2, [.nonterminal 3]⟩,
          ⟨3, [.nonterminal 4, .nonterminal 3, .nonterminal 4]⟩,
          ⟨3, [.terminal (['2'], ['2'])]⟩,
          ⟨4, [.terminal (['0'], ['0'])]⟩,
          ⟨4, [.terminal (['1'], ['1'])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def isBits (w : List Char) : Prop :=
  ∀ c ∈ w, c = '0' ∨ c = '1'

private def g9Inv : Fin 5 → DSString Char → Prop
  | ⟨4, _⟩, p => p.1 = p.2 ∧ ∃ c : Char, (c = '0' ∨ c = '1') ∧ p.1 = [c]
  | ⟨3, _⟩, p => p.1 = p.2 ∧
      ∃ x y, isBits x ∧ isBits y ∧ x.length = y.length ∧ p.1 = x ++ ['2'] ++ y
  | ⟨1, _⟩, p => p.1 = p.2 ∧
      ∃ x y, isBits x ∧ isBits y ∧ y.length ≤ x.length ∧ p.1 = x ++ ['2'] ++ y
  | ⟨2, _⟩, p => p.1 = p.2 ∧
      ∃ x y, isBits x ∧ isBits y ∧ x.length ≤ y.length ∧ p.1 = x ++ ['2'] ++ y
  | ⟨0, _⟩, p => p.1 = p.2 ∧
      ∃ x y, isBits x ∧ isBits y ∧ x.length ≠ y.length ∧ p.1 = x ++ ['2'] ++ y

/-- Exact language of Grammar 9 (`main.tex:577`):
`{ x 2 y | x, y ∈ {0, 1}* ∧ |x| ≠ |y| }`. -/
theorem grammar9_language (w : List Char) :
    w ∈ grammar9.language ↔
      ∃ x y : List Char,
        (∀ c ∈ x, c = '0' ∨ c = '1') ∧ (∀ c ∈ y, c = '0' ∨ c = '1') ∧
        x.length ≠ y.length ∧ w = x ++ ['2'] ++ y := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar9) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar9) g9Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨p₁, _, ⟨e₁, c, hc, h1⟩, ⟨p₂, _, ⟨e₂, x, y, hx, hy, hle, h2⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁, e₂], c :: x, y,
            fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hc) (hx z),
            hy, by simp; omega, by simp [h1, h2]⟩
        · obtain ⟨p₁, _, ⟨e₁, x, y, hx, hy, hle, h1⟩, ⟨p₂, _, ⟨e₂, c, hc, h2⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁, e₂], x, y ++ [c], hx,
            fun z hz => by
              rcases List.mem_append.mp hz with h' | h'
              · exact hy z h'
              · simp only [List.mem_singleton] at h'; exact h' ▸ hc,
            by simp; omega, by simp [h1, h2, List.append_assoc]⟩
        · obtain ⟨p₁, _, ⟨e₁, c, hc, h1⟩, ⟨p₂, _, ⟨e₂, x, y, hx, hy, hle, h2⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁, e₂], c :: x, y,
            fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hc) (hx z),
            hy, by simp; omega, by simp [h1, h2]⟩
        · obtain ⟨p₁, _, ⟨e₁, x, y, hx, hy, heq, h1⟩, rfl, rfl⟩ := hw
          exact ⟨by simp [e₁], x, y, hx, hy, by omega, by simp [h1]⟩
        · obtain ⟨p₁, _, ⟨e₁, x, y, hx, hy, hle, h1⟩, ⟨p₂, _, ⟨e₂, c, hc, h2⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁, e₂], x, y ++ [c], hx,
            fun z hz => by
              rcases List.mem_append.mp hz with h' | h'
              · exact hy z h'
              · simp only [List.mem_singleton] at h'; exact h' ▸ hc,
            by simp; omega, by simp [h1, h2, List.append_assoc]⟩
        · obtain ⟨p₁, _, ⟨e₁, x, y, hx, hy, heq, h1⟩, rfl, rfl⟩ := hw
          exact ⟨by simp [e₁], x, y, hx, hy, by omega, by simp [h1]⟩
        · obtain ⟨p₁, _, ⟨e₁, c₁, hc₁, h1⟩, ⟨p₂, _, ⟨e₂, x, y, hx, hy, heq, h2⟩,
            ⟨p₃, _, ⟨e₃, c₂, hc₂, h3⟩, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁, e₂, e₃], c₁ :: x, y ++ [c₂],
            fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hc₁) (hx z),
            fun z hz => by
              rcases List.mem_append.mp hz with h' | h'
              · exact hy z h'
              · simp only [List.mem_singleton] at h'; exact h' ▸ hc₂,
            by simp; omega, by simp [h1, h2, h3, List.append_assoc]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, [], [], by simp [isBits], by simp [isBits], rfl, by simp⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, '0', Or.inl rfl, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := hw; exact ⟨rfl, '1', Or.inr rfl, rfl⟩)
      hder
    exact hP.2
  · rintro ⟨x, y, hx, hy, hne, rfl⟩
    have hB : ∀ c : Char, (c = '0' ∨ c = '1') → grammar9.DerivesDS [.nonterminal 4] ([c], [c]) := by
      rintro c (rfl | rfl)
      · exact WKCFG.derivesDS_of_rule (G := grammar9) (r := ⟨4, [.terminal (['0'], ['0'])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      · exact WKCFG.derivesDS_of_rule (G := grammar9) (r := ⟨4, [.terminal (['1'], ['1'])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    have hA : ∀ u v : List Char, isBits u → isBits v → u.length = v.length →
        grammar9.DerivesDS [.nonterminal 3] (u ++ ['2'] ++ v, u ++ ['2'] ++ v) := by
      intro u
      induction u with
      | nil =>
        intro v _ _ hlen
        have hv : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
        subst hv
        exact WKCFG.derivesDS_of_rule (G := grammar9) (r := ⟨3, [.terminal (['2'], ['2'])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      | cons c₁ u ih =>
        intro v hu hv hlen
        cases v using List.reverseRecOn with
        | nil => simp at hlen
        | append_singleton v' c₂ =>
          simp only [List.length_cons, List.length_append, List.length_nil] at hlen
          have hc₁ := hB c₁ (hu c₁ List.mem_cons_self)
          have hc₂ := hB c₂ (hv c₂ (List.mem_append_right _ List.mem_cons_self))
          have hmid := ih v' (fun z hz => hu z (List.mem_cons_of_mem c₁ hz))
            (fun z hz => hv z (List.mem_append_left _ hz)) (by omega)
          simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar9)
            (r := ⟨3, [.nonterminal 4, .nonterminal 3, .nonterminal 4]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc₁,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hmid,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc₂,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩, rfl⟩)
    have hL : ∀ u v : List Char, isBits u → isBits v → v.length ≤ u.length →
        grammar9.DerivesDS [.nonterminal 1] (u ++ ['2'] ++ v, u ++ ['2'] ++ v) := by
      intro u v hu hv hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      induction d generalizing u with
      | zero =>
        exact WKCFG.derivesDS_of_rule (G := grammar9) (r := ⟨1, [.nonterminal 3]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _,
            hA u v hu hv (by omega), WKCFG.derivesDS_nil_iff.mpr rfl, by simp⟩)
      | succ d ih =>
        cases u with
        | nil => simp at hd
        | cons c u' =>
          have hc := hB c (hu c List.mem_cons_self)
          have hrest := ih u' (fun z hz => hu z (List.mem_cons_of_mem c hz)) (by simp at hd; omega)
            (by simp at hd; omega)
          simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar9)
            (r := ⟨1, [.nonterminal 4, .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hR : ∀ u v : List Char, isBits u → isBits v → u.length ≤ v.length →
        grammar9.DerivesDS [.nonterminal 2] (u ++ ['2'] ++ v, u ++ ['2'] ++ v) := by
      intro u v hu hv hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      induction d generalizing v with
      | zero =>
        exact WKCFG.derivesDS_of_rule (G := grammar9) (r := ⟨2, [.nonterminal 3]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _,
            hA u v hu hv (by omega), WKCFG.derivesDS_nil_iff.mpr rfl, by simp⟩)
      | succ d ih =>
        cases v using List.reverseRecOn with
        | nil => simp at hd
        | append_singleton v' c =>
          have hc := hB c (hv c (List.mem_append_right _ List.mem_cons_self))
          have hrest := ih v' (fun z hz => hv z (List.mem_append_left _ hz))
            (by simp at hd; omega) (by simp at hd; omega)
          simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar9)
            (r := ⟨2, [.nonterminal 2, .nonterminal 4]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · cases y using List.reverseRecOn with
      | nil => simp at hlt
      | append_singleton y' c =>
        have hc := hB c (hy c (List.mem_append_right _ List.mem_cons_self))
        have hrest := hR x y' hx (fun z hz => hy z (List.mem_append_left _ hz))
          (by simp at hlt; omega)
        simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar9)
          (r := ⟨0, [.nonterminal 2, .nonterminal 4]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    · cases x with
      | nil => simp at hgt
      | cons c x' =>
        have hc := hB c (hx c List.mem_cons_self)
        have hrest := hL x' y (fun z hz => hx z (List.mem_cons_of_mem c hz)) hy
          (by simp at hgt; omega)
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar9)
          (r := ⟨0, [.nonterminal 4, .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)

/-! ### 8. Grammar 10: Regular expressions over `{0, 1}` (`main.tex:583-596`) -/

/-- Appendix B Grammar 10 (`main.tex:583-596`, Erickson's regular-expression grammar):
`0=S, 1=T, 2=F, 3=X, 4=Y, 5=W, 6=Z`, `ρ = id`. -/
abbrev grammar10 : WKCFG Char where
  cfg :=
    { NT := Fin 7
      initial := 0
      rules :=
        { ⟨0, [.nonterminal 1]⟩,
          ⟨0, [.nonterminal 1, .terminal (['p'], ['p']), .nonterminal 0]⟩,
          ⟨1, [.nonterminal 2]⟩,
          ⟨1, [.nonterminal 2, .nonterminal 1]⟩,
          ⟨2, [.terminal (['e'], ['e'])]⟩,
          ⟨2, [.nonterminal 5]⟩,
          ⟨2, [.terminal (['o'], ['o']), .nonterminal 1, .terminal (['p'], ['p']),
               .nonterminal 0, .terminal (['c'], ['c'])]⟩,
          ⟨2, [.nonterminal 3, .terminal (['s'], ['s'])]⟩,
          ⟨2, [.terminal (['o'], ['o']), .nonterminal 4,
               .terminal (['c'], ['c']), .terminal (['s'], ['s'])]⟩,
          ⟨3, [.terminal (['e'], ['e'])]⟩,
          ⟨3, [.terminal (['l'], ['l'])]⟩,
          ⟨3, [.terminal (['0'], ['0'])]⟩,
          ⟨3, [.terminal (['1'], ['1'])]⟩,
          ⟨4, [.nonterminal 1, .terminal (['p'], ['p']), .nonterminal 0]⟩,
          ⟨4, [.nonterminal 2, .terminal (['d'], ['d']), .nonterminal 1]⟩,
          ⟨4, [.nonterminal 3, .terminal (['s'], ['s'])]⟩,
          ⟨4, [.terminal (['o'], ['o']), .nonterminal 4,
               .terminal (['c'], ['c']), .terminal (['s'], ['s'])]⟩,
          ⟨4, [.nonterminal 6, .nonterminal 6]⟩,
          ⟨5, [.terminal (['l'], ['l'])]⟩,
          ⟨5, [.nonterminal 6]⟩,
          ⟨6, [.terminal (['0'], ['0'])]⟩,
          ⟨6, [.terminal (['1'], ['1'])]⟩,
          ⟨6, [.nonterminal 6, .nonterminal 6]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Predicate asserting that `w` is non-empty, uses only the Grammar 10 alphabet
`{0, 1, e, l, o, c, p, s, d}`, and has balanced parentheses `o`/`c`. -/
@[expose] def isBalancedRegex10 (w : List Char) : Prop :=
  w ≠ [] ∧
  (∀ x ∈ w, x ∈ ['0', '1', 'e', 'l', 'o', 'c', 'p', 's', 'd']) ∧
  w.count 'o' = w.count 'c' ∧
  ∀ v, v <+: w → v.count 'c' ≤ v.count 'o'

private theorem isBalancedRegex10_atom (x : Char)
    (hx : x ∈ ['0', '1', 'e', 'l', 'p', 's', 'd']) : isBalancedRegex10 [x] := by
  have ho : x ≠ 'o' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc : x ≠ 'c' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨by simp, fun y hy => ?_, by simp [ho, hc], fun v hv => ?_⟩
  · simp only [List.mem_singleton] at hy; subst hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨t, ht⟩ := hv
    cases v with
    | nil => simp
    | cons a v' =>
      cases v' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, -⟩ := ht
        simp [ho, hc]
      | cons b v'' =>
        have := congrArg List.length ht
        simp at this

private theorem isBalancedRegex10_append {u v : List Char}
    (hu : isBalancedRegex10 u) (hv : isBalancedRegex10 v) : isBalancedRegex10 (u ++ v) := by
  refine ⟨by simp [hu.1], fun x hx => ?_, by simp [List.count_append, hu.2.2.1, hv.2.2.1], ?_⟩
  · rcases List.mem_append.mp hx with h1 | h2
    · exact hu.2.1 x h1
    · exact hv.2.1 x h2
  · intro p hp
    obtain ⟨t, ht⟩ := hp
    rw [List.append_eq_append_iff] at ht
    rcases ht with ⟨r, hpu, -⟩ | ⟨r, hpr, hrt⟩
    · exact hu.2.2.2 p ⟨r, hpu.symm⟩
    · have hr' : r <+: v := ⟨t, hrt.symm⟩
      have h1 := hu.2.2.1
      have h2 := hv.2.2.2 r hr'
      rw [hpr]
      simp only [List.count_append]
      omega

private theorem isBalancedRegex10_parens {u : List Char} (hu : isBalancedRegex10 u) :
    isBalancedRegex10 ('o' :: u ++ ['c']) := by
  have hoc : ('o' == 'c') = false := rfl
  have hco : ('c' == 'o') = false := rfl
  refine ⟨by simp, fun x hx => ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · rcases List.mem_append.mp hx' with h1 | h2
      · exact hu.2.1 x h1
      · simp only [List.mem_singleton] at h2; subst h2; simp
  · simp [List.count_append, hu.2.2.1]
  · intro p hp
    cases p with
    | nil => simp
    | cons a p' =>
      obtain ⟨t, ht⟩ := hp
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, hrest⟩ := ht
      have hp' : p' <+: u ++ ['c'] := ⟨t, hrest⟩
      obtain ⟨r, hr⟩ := hp'
      rw [List.append_eq_append_iff] at hr
      rcases hr with ⟨s, hpu, -⟩ | ⟨s, hps, hs⟩
      · have hle := hu.2.2.2 p' ⟨s, hpu.symm⟩
        simp only [List.count_cons, beq_self_eq_true, hoc, ↓reduceIte, Bool.false_eq_true]
        omega
      · cases s with
        | nil =>
          rw [hps]
          simp only [List.append_nil, List.count_cons, beq_self_eq_true, hoc, ↓reduceIte,
            Bool.false_eq_true]
          have h1 := hu.2.2.1
          omega
        | cons b s' =>
          cases s' with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            rw [hps]
            simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true,
              hoc, hco, ↓reduceIte, Bool.false_eq_true]
            have h1 := hu.2.2.1
            omega
          | cons d s'' =>
            have := congrArg List.length hs
            simp at this

/-- **Soundness of Grammar 10 (`main.tex:583-596`)**: every string accepted by Grammar 10 is
non-empty, uses only the regular-expression alphabet `{0,1,e,l,o,c,p,s,d}`, and has balanced
parentheses `o`/`c`. -/
theorem grammar10_balanced_parens {w : List Char} (hw : w ∈ grammar10.language) :
    isBalancedRegex10 w := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar10) rfl] at hw
  have hP := derivesDS_induction (G := grammar10)
    (fun _ p => p.1 = p.2 ∧ isBalancedRegex10 p.1)
    (fun r hr p hword => by
      simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, rfl, rfl⟩ := hword
        exact ⟨by simp [e₁], by simpa [concatDS_mk] using b₁⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, ⟨_, ⟨p₂, _, ⟨e₂, b₂⟩, rfl, rfl⟩, rfl⟩, rfl⟩ := hword
        exact ⟨by simp [e₁, e₂], by
          simpa [concatDS_mk, List.append_assoc] using
            isBalancedRegex10_append b₁
              (isBalancedRegex10_append (isBalancedRegex10_atom 'p' (by simp)) b₂)⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, rfl, rfl⟩ := hword
        exact ⟨by simp [e₁], by simpa [concatDS_mk] using b₁⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, ⟨p₂, _, ⟨e₂, b₂⟩, rfl, rfl⟩, rfl⟩ := hword
        exact ⟨by simp [e₁, e₂],
          by simpa [concatDS_mk] using isBalancedRegex10_append b₁ b₂⟩
      · obtain ⟨_, rfl, rfl⟩ := hword
        exact ⟨rfl, isBalancedRegex10_atom 'e' (by simp)⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, rfl, rfl⟩ := hword
        exact ⟨by simp [e₁], by simpa [concatDS_mk] using b₁⟩
      · obtain ⟨_, ⟨p₁, _, ⟨e₁, b₁⟩, ⟨_, ⟨p₂, _, ⟨e₂, b₂⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ :=
          hword
        have hmid := isBalancedRegex10_append b₁
          (isBalancedRegex10_append (isBalancedRegex10_atom 'p' (by simp)) b₂)
        exact ⟨by simp [e₁, e₂], by
          simpa [concatDS_mk, List.append_assoc] using isBalancedRegex10_parens hmid⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hword
        exact ⟨by simp [e₁], by
          simpa [concatDS_mk] using
            isBalancedRegex10_append b₁ (isBalancedRegex10_atom 's' (by simp))⟩
      · obtain ⟨_, ⟨p₁, _, ⟨e₁, b₁⟩, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hword
        have hpar := isBalancedRegex10_parens b₁
        exact ⟨by simp [concatDS_mk, e₁], by
          simpa [concatDS_mk, List.append_assoc] using
            isBalancedRegex10_append hpar (isBalancedRegex10_atom 's' (by simp))⟩
      · obtain ⟨_, rfl, rfl⟩ := hword; exact ⟨rfl, isBalancedRegex10_atom 'e' (by simp)⟩
      · obtain ⟨_, rfl, rfl⟩ := hword; exact ⟨rfl, isBalancedRegex10_atom 'l' (by simp)⟩
      · obtain ⟨_, rfl, rfl⟩ := hword; exact ⟨rfl, isBalancedRegex10_atom '0' (by simp)⟩
      · obtain ⟨_, rfl, rfl⟩ := hword; exact ⟨rfl, isBalancedRegex10_atom '1' (by simp)⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, ⟨_, ⟨p₂, _, ⟨e₂, b₂⟩, rfl, rfl⟩, rfl⟩, rfl⟩ := hword
        exact ⟨by simp [e₁, e₂], by
          simpa [concatDS_mk, List.append_assoc] using
            isBalancedRegex10_append b₁
              (isBalancedRegex10_append (isBalancedRegex10_atom 'p' (by simp)) b₂)⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, ⟨_, ⟨p₂, _, ⟨e₂, b₂⟩, rfl, rfl⟩, rfl⟩, rfl⟩ := hword
        exact ⟨by simp [e₁, e₂], by
          simpa [concatDS_mk, List.append_assoc] using
            isBalancedRegex10_append b₁
              (isBalancedRegex10_append (isBalancedRegex10_atom 'd' (by simp)) b₂)⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hword
        exact ⟨by simp [e₁], by
          simpa [concatDS_mk] using
            isBalancedRegex10_append b₁ (isBalancedRegex10_atom 's' (by simp))⟩
      · obtain ⟨_, ⟨p₁, _, ⟨e₁, b₁⟩, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hword
        have hpar := isBalancedRegex10_parens b₁
        exact ⟨by simp [concatDS_mk, e₁], by
          simpa [concatDS_mk, List.append_assoc] using
            isBalancedRegex10_append hpar (isBalancedRegex10_atom 's' (by simp))⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, ⟨p₂, _, ⟨e₂, b₂⟩, rfl, rfl⟩, rfl⟩ := hword
        exact ⟨by simp [e₁, e₂],
          by simpa [concatDS_mk] using isBalancedRegex10_append b₁ b₂⟩
      · obtain ⟨_, rfl, rfl⟩ := hword; exact ⟨rfl, isBalancedRegex10_atom 'l' (by simp)⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, rfl, rfl⟩ := hword
        exact ⟨by simp [e₁], by simpa [concatDS_mk] using b₁⟩
      · obtain ⟨_, rfl, rfl⟩ := hword; exact ⟨rfl, isBalancedRegex10_atom '0' (by simp)⟩
      · obtain ⟨_, rfl, rfl⟩ := hword; exact ⟨rfl, isBalancedRegex10_atom '1' (by simp)⟩
      · obtain ⟨p₁, _, ⟨e₁, b₁⟩, ⟨p₂, _, ⟨e₂, b₂⟩, rfl, rfl⟩, rfl⟩ := hword
        exact ⟨by simp [e₁, e₂],
          by simpa [concatDS_mk] using isBalancedRegex10_append b₁ b₂⟩)
    hw
  exact hP.2

/-- Structurally recursive four-component encoding of a Mathlib `RegularExpression Bool` into
Grammar 10 (`main.tex:592`), producing `(encS, encT, encStar, encDot)`:
* `encS`: encoding derivable from `S`,
* `encT`: encoding derivable from `T`,
* `encStar`: encoding of `r*` derivable from both `F` and `Y`,
* `encDot ty`: encoding of `r · y` derivable from `Y` given any `T`-encoding `ty`. -/
@[expose] def encodeRegex10Bundle :
    RegularExpression Bool →
      List Char × List Char × List Char × (List Char → List Char)
  | .zero => (['e'], ['e'], ['e', 's'], fun ty => ['e', 'd'] ++ ty)
  | .epsilon => (['l'], ['l'], ['l', 's'], fun ty => ['l', 'd'] ++ ty)
  | .char false => (['0'], ['0'], ['0', 's'], fun ty => ['0', 'd'] ++ ty)
  | .char true => (['1'], ['1'], ['1', 's'], fun ty => ['1', 'd'] ++ ty)
  | .plus a b =>
    let ea := encodeRegex10Bundle a
    let eb := encodeRegex10Bundle b
    let s := ea.2.1 ++ ['p'] ++ eb.1
    let f := ['o'] ++ s ++ ['c']
    (s, f, ['o'] ++ s ++ ['c', 's'], fun ty => f ++ ['d'] ++ ty)
  | .comp a b =>
    let ea := encodeRegex10Bundle a
    let eb := encodeRegex10Bundle b
    let t := ea.2.1 ++ eb.2.1
    (t, t, ['o'] ++ ea.2.2.2 eb.2.1 ++ ['c', 's'], fun ty => ea.2.2.2 (eb.2.1 ++ ty))
  | .star a =>
    let ea := encodeRegex10Bundle a
    let st := ea.2.2.1
    (st, st, ['o'] ++ st ++ ['c', 's'], fun ty => st ++ ['d'] ++ ty)

/-- Canonical encoding of any Mathlib `RegularExpression Bool` as a Grammar 10 string over
`{0, 1, e, l, o, c, p, s, d}` (`main.tex:592`). -/
@[expose] def encodeRegex10 (r : RegularExpression Bool) : List Char :=
  (encodeRegex10Bundle r).1

private theorem g10_T_of_F {w : List Char}
    (h : grammar10.DerivesDS [.nonterminal 2] (w, w)) :
    grammar10.DerivesDS [.nonterminal 1] (w, w) := by
  simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar10)
    (r := ⟨1, [.nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
    (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, h, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩)

private theorem g10_S_of_T {w : List Char}
    (h : grammar10.DerivesDS [.nonterminal 1] (w, w)) :
    grammar10.DerivesDS [.nonterminal 0] (w, w) := by
  simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar10)
    (r := ⟨0, [.nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
    (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, h, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩)

private theorem g10_F_T {u v : List Char}
    (hu : grammar10.DerivesDS [.nonterminal 2] (u, u))
    (hv : grammar10.DerivesDS [.nonterminal 1] (v, v)) :
    grammar10.DerivesDS [.nonterminal 1] (u ++ v, u ++ v) := by
  simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar10)
    (r := ⟨1, [.nonterminal 2, .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
    (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hu,
      WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hv,
        WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)

private theorem g10_star_of_X {c : Char}
    (hc : grammar10.DerivesDS [.nonterminal 3] ([c], [c])) :
    grammar10.DerivesDS [.nonterminal 2] ([c, 's'], [c, 's']) ∧
    grammar10.DerivesDS [.nonterminal 4] ([c, 's'], [c, 's']) := by
  constructor
  · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar10)
      (r := ⟨2, [.nonterminal 3, .terminal (['s'], ['s'])]⟩) (by simp [WKCFG.rules_mk])
      (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc,
        WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
  · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar10)
      (r := ⟨4, [.nonterminal 3, .terminal (['s'], ['s'])]⟩) (by simp [WKCFG.rules_mk])
      (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hc,
        WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)

private theorem g10_star_of_Y {u : List Char}
    (hu : grammar10.DerivesDS [.nonterminal 4] (u, u)) :
    grammar10.DerivesDS [.nonterminal 2] (['o'] ++ u ++ ['c', 's'], ['o'] ++ u ++ ['c', 's']) ∧
    grammar10.DerivesDS [.nonterminal 4] (['o'] ++ u ++ ['c', 's'], ['o'] ++ u ++ ['c', 's']) := by
  have hbody : grammar10.DerivesDS
      [.terminal (['o'], ['o']), .nonterminal 4, .terminal (['c'], ['c']),
       .terminal (['s'], ['s'])]
      (['o'] ++ u ++ ['c', 's'], ['o'] ++ u ++ ['c', 's']) := by
    rw [WKCFG.derivesDS_cons_terminal_iff]
    refine ⟨(u ++ ['c', 's'], u ++ ['c', 's']), ?_, by simp [concatDS_mk]⟩
    rw [WKCFG.derivesDS_cons_nonterminal_iff]
    refine ⟨(u, u), (['c', 's'], ['c', 's']), hu, ?_, rfl⟩
    rw [WKCFG.derivesDS_cons_terminal_iff]
    refine ⟨(['s'], ['s']), ?_, rfl⟩
    rw [WKCFG.derivesDS_cons_terminal_iff]
    exact ⟨([], []), WKCFG.derivesDS_nil_iff.mpr rfl, by simp⟩
  exact ⟨WKCFG.derivesDS_of_rule (G := grammar10)
      (r := ⟨2, [.terminal (['o'], ['o']), .nonterminal 4,
                 .terminal (['c'], ['c']), .terminal (['s'], ['s'])]⟩)
      (by simp [WKCFG.rules_mk]) hbody,
    WKCFG.derivesDS_of_rule (G := grammar10)
      (r := ⟨4, [.terminal (['o'], ['o']), .nonterminal 4,
                 .terminal (['c'], ['c']), .terminal (['s'], ['s'])]⟩)
      (by simp [WKCFG.rules_mk]) hbody⟩

private theorem g10_Y_of_F_d_T {u v : List Char}
    (hu : grammar10.DerivesDS [.nonterminal 2] (u, u))
    (hv : grammar10.DerivesDS [.nonterminal 1] (v, v)) :
    grammar10.DerivesDS [.nonterminal 4] (u ++ ['d'] ++ v, u ++ ['d'] ++ v) := by
  simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar10)
    (r := ⟨4, [.nonterminal 2, .terminal (['d'], ['d']), .nonterminal 1]⟩)
    (by simp [WKCFG.rules_mk])
    (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hu,
      WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
        WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hv,
          WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩, rfl⟩)

private theorem encodeRegex10Bundle_derives (r : RegularExpression Bool) :
    let e := encodeRegex10Bundle r
    grammar10.DerivesDS [.nonterminal 0] (e.1, e.1) ∧
    grammar10.DerivesDS [.nonterminal 1] (e.2.1, e.2.1) ∧
    (∀ u, grammar10.DerivesDS [.nonterminal 1] (u, u) →
      grammar10.DerivesDS [.nonterminal 1] (e.2.1 ++ u, e.2.1 ++ u)) ∧
    grammar10.DerivesDS [.nonterminal 2] (e.2.2.1, e.2.2.1) ∧
    grammar10.DerivesDS [.nonterminal 4] (e.2.2.1, e.2.2.1) ∧
    (∀ ty, grammar10.DerivesDS [.nonterminal 1] (ty, ty) →
      grammar10.DerivesDS [.nonterminal 4] (e.2.2.2 ty, e.2.2.2 ty)) := by
  have hF_of_W : ∀ w, grammar10.DerivesDS [.nonterminal 5] (w, w) →
      grammar10.DerivesDS [.nonterminal 2] (w, w) := fun w h => by
    simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar10)
      (r := ⟨2, [.nonterminal 5]⟩) (by simp [WKCFG.rules_mk])
      (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, h, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩)
  have hW_of_Z : ∀ w, grammar10.DerivesDS [.nonterminal 6] (w, w) →
      grammar10.DerivesDS [.nonterminal 5] (w, w) := fun w h => by
    simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar10)
      (r := ⟨5, [.nonterminal 6]⟩) (by simp [WKCFG.rules_mk])
      (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, h, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩)
  induction r with
  | zero =>
    have hF : grammar10.DerivesDS [.nonterminal 2] (['e'], ['e']) :=
      WKCFG.derivesDS_of_rule (G := grammar10) (r := ⟨2, [.terminal (['e'], ['e'])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    have hX : grammar10.DerivesDS [.nonterminal 3] (['e'], ['e']) :=
      WKCFG.derivesDS_of_rule (G := grammar10) (r := ⟨3, [.terminal (['e'], ['e'])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    have hS := g10_star_of_X hX
    exact ⟨g10_S_of_T (g10_T_of_F hF), g10_T_of_F hF, fun _ hu => g10_F_T hF hu,
      hS.1, hS.2, fun _ hy => g10_Y_of_F_d_T hF hy⟩
  | epsilon =>
    have hF : grammar10.DerivesDS [.nonterminal 2] (['l'], ['l']) :=
      hF_of_W _ (WKCFG.derivesDS_of_rule (G := grammar10) (r := ⟨5, [.terminal (['l'], ['l'])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl))
    have hX : grammar10.DerivesDS [.nonterminal 3] (['l'], ['l']) :=
      WKCFG.derivesDS_of_rule (G := grammar10) (r := ⟨3, [.terminal (['l'], ['l'])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    have hS := g10_star_of_X hX
    exact ⟨g10_S_of_T (g10_T_of_F hF), g10_T_of_F hF, fun _ hu => g10_F_T hF hu,
      hS.1, hS.2, fun _ hy => g10_Y_of_F_d_T hF hy⟩
  | char b =>
    cases b with
    | false =>
      have hF : grammar10.DerivesDS [.nonterminal 2] (['0'], ['0']) :=
        hF_of_W _ (hW_of_Z _ (WKCFG.derivesDS_of_rule (G := grammar10)
          (r := ⟨6, [.terminal (['0'], ['0'])]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_terminal_iff.mpr rfl)))
      have hX : grammar10.DerivesDS [.nonterminal 3] (['0'], ['0']) :=
        WKCFG.derivesDS_of_rule (G := grammar10) (r := ⟨3, [.terminal (['0'], ['0'])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      have hS := g10_star_of_X hX
      exact ⟨g10_S_of_T (g10_T_of_F hF), g10_T_of_F hF, fun _ hu => g10_F_T hF hu,
        hS.1, hS.2, fun _ hy => g10_Y_of_F_d_T hF hy⟩
    | true =>
      have hF : grammar10.DerivesDS [.nonterminal 2] (['1'], ['1']) :=
        hF_of_W _ (hW_of_Z _ (WKCFG.derivesDS_of_rule (G := grammar10)
          (r := ⟨6, [.terminal (['1'], ['1'])]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_terminal_iff.mpr rfl)))
      have hX : grammar10.DerivesDS [.nonterminal 3] (['1'], ['1']) :=
        WKCFG.derivesDS_of_rule (G := grammar10) (r := ⟨3, [.terminal (['1'], ['1'])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      have hS := g10_star_of_X hX
      exact ⟨g10_S_of_T (g10_T_of_F hF), g10_T_of_F hF, fun _ hu => g10_F_T hF hu,
        hS.1, hS.2, fun _ hy => g10_Y_of_F_d_T hF hy⟩
  | plus a b iha ihb =>
    dsimp only [encodeRegex10Bundle] at iha ihb ⊢
    set ea := encodeRegex10Bundle a
    set eb := encodeRegex10Bundle b
    have hSp : grammar10.DerivesDS [.nonterminal 0]
        (ea.2.1 ++ ['p'] ++ eb.1, ea.2.1 ++ ['p'] ++ eb.1) := by
      simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar10)
        (r := ⟨0, [.nonterminal 1, .terminal (['p'], ['p']), .nonterminal 0]⟩)
        (by simp [WKCFG.rules_mk])
        (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, iha.2.1,
          WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ihb.1,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩, rfl⟩)
    have hYp : grammar10.DerivesDS [.nonterminal 4]
        (ea.2.1 ++ ['p'] ++ eb.1, ea.2.1 ++ ['p'] ++ eb.1) := by
      simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar10)
        (r := ⟨4, [.nonterminal 1, .terminal (['p'], ['p']), .nonterminal 0]⟩)
        (by simp [WKCFG.rules_mk])
        (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, iha.2.1,
          WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ihb.1,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩, rfl⟩)
    have hF : grammar10.DerivesDS [.nonterminal 2]
        (['o'] ++ (ea.2.1 ++ ['p'] ++ eb.1) ++ ['c'],
         ['o'] ++ (ea.2.1 ++ ['p'] ++ eb.1) ++ ['c']) := by
      simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar10)
        (r := ⟨2, [.terminal (['o'], ['o']), .nonterminal 1, .terminal (['p'], ['p']),
                   .nonterminal 0, .terminal (['c'], ['c'])]⟩) (by simp [WKCFG.rules_mk])
        (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
          WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, iha.2.1,
            WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ihb.1,
                WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
                rfl⟩, rfl⟩, rfl⟩, rfl⟩)
    have hStar := g10_star_of_Y hYp
    exact ⟨hSp, g10_T_of_F hF, fun _ hu => g10_F_T hF hu, hStar.1, hStar.2,
      fun _ hy => g10_Y_of_F_d_T hF hy⟩
  | comp a b iha ihb =>
    dsimp only [encodeRegex10Bundle] at iha ihb ⊢
    set ea := encodeRegex10Bundle a
    set eb := encodeRegex10Bundle b
    have hT : grammar10.DerivesDS [.nonterminal 1] (ea.2.1 ++ eb.2.1, ea.2.1 ++ eb.2.1) :=
      iha.2.2.1 _ ihb.2.1
    have hStarY : grammar10.DerivesDS [.nonterminal 4]
        (ea.2.2.2 eb.2.1, ea.2.2.2 eb.2.1) :=
      iha.2.2.2.2.2 _ ihb.2.1
    have hStar := g10_star_of_Y hStarY
    refine ⟨g10_S_of_T hT, hT, fun u hu => ?_, hStar.1, hStar.2, fun ty hty => ?_⟩
    · simpa [List.append_assoc] using iha.2.2.1 _ (ihb.2.2.1 u hu)
    · exact iha.2.2.2.2.2 _ (ihb.2.2.1 ty hty)
  | star a iha =>
    dsimp only [encodeRegex10Bundle] at iha ⊢
    have hF := iha.2.2.2.1
    have hY := iha.2.2.2.2.1
    have hStar := g10_star_of_Y hY
    exact ⟨g10_S_of_T (g10_T_of_F hF), g10_T_of_F hF, fun _ hu => g10_F_T hF hu,
      hStar.1, hStar.2, fun _ hy => g10_Y_of_F_d_T hF hy⟩

/-- **Completeness of regular-expression encoding in Grammar 10 (`main.tex:592`)**:
every Mathlib `RegularExpression Bool` encodes into a string accepted by `grammar10`. -/
theorem encodeRegex10_mem_grammar10 (r : RegularExpression Bool) :
    encodeRegex10 r ∈ grammar10.language := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar10) rfl]
  exact (encodeRegex10Bundle_derives r).1

end Papers.arxiv_2209_03655

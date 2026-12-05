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
import Papers.arxiv_2209_03655.Grammars1to5

/-!
# Appendix B Test Grammars 16–17 and Formalization-Note Witnesses

Formalization of Grammars 16 and 17 from Appendix B (`main.tex:651-669`) of Hammer and Křivka
(`arXiv:2209.03655`), including exact language characterizations and compiling counterexamples
for the two Appendix B empty-string discrepancies in Grammars 16 and 17.

## Main definitions

* `grammar16`, `grammar17`: exact Lean encodings of Appendix B Grammars 16 and 17.
* `isNonEmptyDyck`: non-empty Dyck language over `{'a', 'b'}` (`main.tex:666`).

## Main results

* `grammar16_language`, `grammar16_not_mem_nil`: `L(G₁₆) = { aⁿ bᵐ aⁿ | n ≥ 1 ∧ 2n ≤ m ≤ 3n }`
  and disproof of `[] ∈ L(G₁₆)` (`main.tex:656`).
* `grammar17_language`, `grammar17_not_mem_nil`: `L(G₁₇)` is the non-empty Dyck language over
  `{'a', 'b'}` and disproof of `[] ∈ L(G₁₇)` (`main.tex:666`).
-/

public section

namespace Papers.arxiv_2209_03655

/-! ### 1. Grammar 16: `aⁿ bᵐ aⁿ` (`n ≥ 1 ∧ 2n ≤ m ≤ 3n`, `main.tex:651-659`) -/

/-- Appendix B Grammar 16 (`main.tex:651-659`): `0=S, 1=A, 2=B`, `ρ = id`. -/
abbrev grammar16 : WKCFG Char where
  cfg :=
    { NT := Fin 3
      initial := 0
      rules :=
        { ⟨0, [.terminal (['a'], []), .nonterminal 0, .terminal (['a'], ['a'])]⟩,
          ⟨0, [.terminal (['a'], []), .nonterminal 1, .terminal (['a'], ['a'])]⟩,
          ⟨1, [.terminal (['b', 'b'], ['a']), .nonterminal 1]⟩,
          ⟨1, [.terminal (['b', 'b', 'b'], ['a']), .nonterminal 1]⟩,
          ⟨1, [.terminal ([], ['b']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], ['b']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], [])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def g16Inv : Fin 3 → DSString Char → Prop
  | ⟨2, _⟩, p => ∃ q : ℕ, p = ([], List.replicate q 'b')
  | ⟨1, _⟩, p => ∃ j m q : ℕ, 2 * j ≤ m ∧ m ≤ 3 * j ∧ q ≥ 1 ∧
      p = (List.replicate m 'b', List.replicate j 'a' ++ List.replicate q 'b')
  | ⟨0, _⟩, p => ∃ n j m q : ℕ, n ≥ 1 ∧ 2 * j ≤ m ∧ m ≤ 3 * j ∧ q ≥ 1 ∧
      p = (List.replicate n 'a' ++ List.replicate m 'b' ++ List.replicate n 'a',
           List.replicate j 'a' ++ List.replicate q 'b' ++ List.replicate n 'a')

private theorem head_ne_a_of_b_pos {k : ℕ} (hk : 1 ≤ k) (rest : List Char) :
    ∀ x, (List.replicate k 'b' ++ rest).head? = some x → x ≠ 'a' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  intro x hx
  simp only [List.replicate_succ, List.cons_append, List.head?_cons,
    Option.some.injEq] at hx
  exact hx ▸ (by decide)

/-- **Exact language of Grammar 16 (`main.tex:651-659`)**:
`{ aⁿ bᵐ aⁿ | n ≥ 1 ∧ 2n ≤ m ≤ 3n }`. -/
theorem grammar16_language (w : List Char) :
    w ∈ grammar16.language ↔
      ∃ n m : ℕ, n ≥ 1 ∧ 2 * n ≤ m ∧ m ≤ 3 * n ∧
        w = List.replicate n 'a' ++ List.replicate m 'b' ++ List.replicate n 'a' := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar16) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar16) g16Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨n, j, m, q, hn, h2, h3, hq, hp₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          refine ⟨n + 1, j, m, q, by omega, h2, h3, hq, ?_⟩
          have hre : List.replicate n 'a' ++ ['a'] = 'a' :: List.replicate n 'a' :=
            List.replicate_succ'.symm.trans List.replicate_succ
          simp [concatDS_mk, hp₁, List.replicate_succ, hre, List.append_assoc]
        · obtain ⟨_, ⟨p₁, _, ⟨j, m, q, h2, h3, hq, hp₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨1, j, m, q, le_rfl, h2, h3, hq, by simp [concatDS_mk, hp₁, List.append_assoc]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨j, m, q, h2, h3, hq, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          refine ⟨j + 1, m + 2, q, by omega, by omega, hq, ?_⟩
          have hb : ['b', 'b'] ++ List.replicate m 'b' = List.replicate (m + 2) 'b' := rfl
          simp [concatDS_mk, hp₁, hb, List.replicate_succ]
        · obtain ⟨_, ⟨p₁, _, ⟨j, m, q, h2, h3, hq, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          refine ⟨j + 1, m + 3, q, by omega, by omega, hq, ?_⟩
          have hb : ['b', 'b', 'b'] ++ List.replicate m 'b' = List.replicate (m + 3) 'b' := rfl
          simp [concatDS_mk, hp₁, hb, List.replicate_succ]
        · obtain ⟨_, ⟨p₁, _, ⟨q, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨0, 0, q + 1, le_rfl, le_rfl, by omega,
            by simp [concatDS_mk, hp₁, List.replicate_succ]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨q, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨q + 1, by simp [concatDS_mk, hp₁, List.replicate_succ]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨0, by simp⟩)
      hder
    obtain ⟨n, j, m, q, hn, h2, h3, hq, heq⟩ := hP
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj heq
    have hEq := hw1.symm.trans hw2
    have hcnt := congrArg (List.count 'b') hEq
    simp only [List.count_append, List.count_replicate] at hcnt
    have hmq : m = q := by simpa using hcnt
    have hmpos : 1 ≤ m := by omega
    simp only [List.append_assoc] at hEq
    obtain ⟨enj, _⟩ := replicate_append_eq_replicate_append
      (head_ne_a_of_b_pos hmpos _) (head_ne_a_of_b_pos hq _) hEq
    exact ⟨n, m, hn, by omega, by omega, hw1⟩
  · rintro ⟨n, m, hn, h2, h3, rfl⟩
    have hB : ∀ q : ℕ, grammar16.DerivesDS [.nonterminal 2] ([], List.replicate q 'b') := by
      intro q
      induction q with
      | zero =>
        exact WKCFG.derivesDS_of_rule (G := grammar16) (r := ⟨2, [.terminal ([], [])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      | succ q ih =>
        simpa [concatDS_mk, List.replicate_succ] using WKCFG.derivesDS_of_rule (G := grammar16)
          (r := ⟨2, [.terminal ([], ['b']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hA0 : grammar16.DerivesDS [.nonterminal 1] ([], List.replicate m 'b') := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      simpa [concatDS_mk, List.replicate_succ] using
        WKCFG.derivesDS_of_rule (G := grammar16)
          (r := ⟨1, [.terminal ([], ['b']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB m',
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hA_step : ∀ k₂ k₃ : ℕ, grammar16.DerivesDS [.nonterminal 1]
        (List.replicate (2 * k₂ + 3 * k₃) 'b',
         List.replicate (k₂ + k₃) 'a' ++ List.replicate m 'b') := by
      intro k₂ k₃
      induction k₂ with
      | zero =>
        induction k₃ with
        | zero => simpa using hA0
        | succ k₃ ih =>
          have hstep := WKCFG.derivesDS_of_rule (G := grammar16)
            (r := ⟨1, [.terminal (['b', 'b', 'b'], ['a']), .nonterminal 1]⟩)
            (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
          have h1 : 'b' :: 'b' :: 'b' :: List.replicate (3 * k₃) 'b' =
              List.replicate (3 * (k₃ + 1)) 'b' := by
            have : 3 * (k₃ + 1) = (3 * k₃) + 1 + 1 + 1 := by omega
            rw [this]; rfl
          simpa [concatDS_mk, h1, List.replicate_succ, List.append_assoc] using hstep
      | succ k₂ ih =>
        have hstep := WKCFG.derivesDS_of_rule (G := grammar16)
          (r := ⟨1, [.terminal (['b', 'b'], ['a']), .nonterminal 1]⟩)
          (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        have h1 : ['b', 'b'] ++ List.replicate (2 * k₂ + 3 * k₃) 'b' =
            List.replicate (2 * (k₂ + 1) + 3 * k₃) 'b' := by
          have : 2 * (k₂ + 1) + 3 * k₃ = (2 * k₂ + 3 * k₃) + 1 + 1 := by omega
          rw [this]; rfl
        have h2 : 'a' :: (List.replicate (k₂ + k₃) 'a' ++ List.replicate m 'b') =
            List.replicate (k₂ + 1 + k₃) 'a' ++ List.replicate m 'b' := by
          rw [show k₂ + 1 + k₃ = (k₂ + k₃) + 1 by omega, List.replicate_succ, List.cons_append]
        simpa [concatDS_mk, h1, h2] using hstep
    have hA : grammar16.DerivesDS [.nonterminal 1]
        (List.replicate m 'b', List.replicate n 'a' ++ List.replicate m 'b') := by
      have h := hA_step (3 * n - m) (m - 2 * n)
      have hm_eq : 2 * (3 * n - m) + 3 * (m - 2 * n) = m := by omega
      have hn_eq : (3 * n - m) + (m - 2 * n) = n := by omega
      rwa [hm_eq, hn_eq] at h
    have hS : ∀ k ≥ 1, grammar16.DerivesDS [.nonterminal 0]
        (List.replicate k 'a' ++ List.replicate m 'b' ++ List.replicate k 'a',
         List.replicate n 'a' ++ List.replicate m 'b' ++ List.replicate k 'a') := by
      intro k hk
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      clear hk
      induction k with
      | zero =>
        simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar16)
          (r := ⟨0, [.terminal (['a'], []), .nonterminal 1, .terminal (['a'], ['a'])]⟩)
          (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA,
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩, rfl⟩)
      | succ k ih =>
        have hstep := WKCFG.derivesDS_of_rule (G := grammar16)
          (r := ⟨0, [.terminal (['a'], []), .nonterminal 0, .terminal (['a'], ['a'])]⟩)
          (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
              WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
              rfl⟩, rfl⟩)
        have h1 : 'a' :: (List.replicate (k + 1) 'a' ++
            (List.replicate m 'b' ++ (List.replicate (k + 1) 'a' ++ ['a']))) =
            List.replicate (k + 1 + 1) 'a' ++ List.replicate m 'b' ++
              List.replicate (k + 1 + 1) 'a' := by
          have hre : List.replicate (k + 1) 'a' ++ ['a'] = 'a' :: List.replicate (k + 1) 'a' :=
            List.replicate_succ'.symm.trans List.replicate_succ
          rw [List.replicate_succ (n := k + 1) (a := 'a'), hre]
          simp [List.append_assoc]
        have h2 : List.replicate n 'a' ++ (List.replicate m 'b' ++
            (List.replicate (k + 1) 'a' ++ ['a'])) =
            List.replicate n 'a' ++ List.replicate m 'b' ++ List.replicate (k + 1 + 1) 'a' := by
          rw [List.replicate_succ' (n := k + 1) (a := 'a')]
          simp [List.append_assoc]
        simpa [concatDS_mk, List.append_assoc, h1, h2] using hstep
    exact hS n hn

/-- **Formalization note witness for Grammar 16 (`main.tex:656`)**: the empty string `λ`
(`n = m = 0`) is NOT accepted by `grammar16`; the exact condition requires `n ≥ 1`
(`grammar16_language`). -/
theorem grammar16_not_mem_nil : ([] : List Char) ∉ grammar16.language := by
  intro h
  obtain ⟨n, m, hn, -, -, heq⟩ := (grammar16_language []).mp h
  have := congrArg List.length heq
  simp at this
  omega

/-! ### 2. Grammar 17: Non-empty Dyck language (`main.tex:661-669`) -/

/-- Appendix B Grammar 17 (`main.tex:661-669`, Dyck language WK-CFG):
`0=S, 1=A, 2=B`, `ρ = id`. -/
abbrev grammar17 : WKCFG Char where
  cfg :=
    { NT := Fin 3
      initial := 0
      rules :=
        { ⟨0, [.nonterminal 0, .nonterminal 0]⟩,
          ⟨0, [.terminal (['a'], ['a']), .nonterminal 0, .terminal (['b'], ['b'])]⟩,
          ⟨0, [.terminal (['a'], []), .nonterminal 0]⟩,
          ⟨0, [.terminal (['a'], []), .nonterminal 1]⟩,
          ⟨1, [.terminal (['b'], ['a']), .nonterminal 1]⟩,
          ⟨1, [.terminal (['b'], ['a']), .nonterminal 2]⟩,
          ⟨1, [.terminal (['b'], ['a'])]⟩,
          ⟨2, [.terminal ([], ['b']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], ['b'])]⟩,
          ⟨2, [.nonterminal 2, .nonterminal 2]⟩,
          ⟨2, [.terminal (['a'], ['a']), .nonterminal 0, .terminal (['b'], ['b'])]⟩,
          ⟨2, [.terminal (['a'], []), .nonterminal 0]⟩,
          ⟨2, [.terminal (['a'], []), .nonterminal 1]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Non-empty Dyck language over `{'a', 'b'}` (`main.tex:666`): non-empty strings over `{'a', 'b'}`
with `|w|_a = |w|_b` and `|v|_b ≤ |v|_a` for every prefix `v` of `w`. -/
@[expose] def isNonEmptyDyck (w : List Char) : Prop :=
  w ≠ [] ∧
  (∀ c ∈ w, c = 'a' ∨ c = 'b') ∧
  w.count 'a' = w.count 'b' ∧
  ∀ v, v <+: w → v.count 'b' ≤ v.count 'a'

private inductive G17Tok : Type
  | al | ba | lb | aa | bb
  deriving DecidableEq

private def evalG17Tok : G17Tok → DSString Char
  | .al => (['a'], [])
  | .ba => (['b'], ['a'])
  | .lb => ([], ['b'])
  | .aa => (['a'], ['a'])
  | .bb => (['b'], ['b'])

private def evalG17Toks : List G17Tok → DSString Char
  | [] => ([], [])
  | t :: ts => concatDS (evalG17Tok t) (evalG17Toks ts)

private theorem evalG17Toks_append (l₁ l₂ : List G17Tok) :
    evalG17Toks (l₁ ++ l₂) = concatDS (evalG17Toks l₁) (evalG17Toks l₂) := by
  induction l₁ with
  | nil => simp [evalG17Toks]
  | cons t l₁ ih => simp [evalG17Toks, ih, concatDS_assoc]

private theorem evalG17Toks_isAB (l : List G17Tok) :
    (∀ c ∈ (evalG17Toks l).1, c = 'a' ∨ c = 'b') ∧
    (∀ c ∈ (evalG17Toks l).2, c = 'a' ∨ c = 'b') := by
  induction l with
  | nil => simp [evalG17Toks]
  | cons t l ih =>
    cases t with
    | al =>
      exact ⟨fun c hc => (List.mem_cons.mp hc).elim Or.inl (ih.1 c), ih.2⟩
    | ba =>
      exact ⟨fun c hc => (List.mem_cons.mp hc).elim Or.inr (ih.1 c),
        fun c hc => (List.mem_cons.mp hc).elim Or.inl (ih.2 c)⟩
    | lb =>
      exact ⟨ih.1, fun c hc => (List.mem_cons.mp hc).elim Or.inr (ih.2 c)⟩
    | aa =>
      exact ⟨fun c hc => (List.mem_cons.mp hc).elim Or.inl (ih.1 c),
        fun c hc => (List.mem_cons.mp hc).elim Or.inl (ih.2 c)⟩
    | bb =>
      exact ⟨fun c hc => (List.mem_cons.mp hc).elim Or.inr (ih.1 c),
        fun c hc => (List.mem_cons.mp hc).elim Or.inr (ih.2 c)⟩

private def balG17 (l : List G17Tok) : Prop :=
  (evalG17Toks l).1.count 'b' = (evalG17Toks l).2.count 'a' ∧
  ∀ p, p <+: l → (evalG17Toks p).1.count 'b' ≤ (evalG17Toks p).2.count 'a'

private theorem balG17_single_neutral {t : G17Tok} (ht : t = .al ∨ t = .ba ∨ t = .lb) :
    balG17 [t] := by
  have aux : ∀ (x : G17Tok),
      ((evalG17Toks [x]).1.count 'b' = (evalG17Toks [x]).2.count 'a') → balG17 [x] := by
    intro x hx
    refine ⟨hx, fun p hp => ?_⟩
    obtain ⟨s, hs⟩ := hp
    cases p with
    | nil => simp [evalG17Toks]
    | cons a p' =>
      cases p' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
        obtain ⟨rfl, -⟩ := hs
        exact le_of_eq hx
      | cons b p'' =>
        have := congrArg List.length hs
        simp at this
  rcases ht with rfl | rfl | rfl <;> exact aux _ (by decide)

private theorem balG17_append {l₁ l₂ : List G17Tok} (h₁ : balG17 l₁) (h₂ : balG17 l₂) :
    balG17 (l₁ ++ l₂) := by
  refine ⟨?_, ?_⟩
  · simp [evalG17Toks_append, List.count_append, h₁.1, h₂.1]
  · intro p hp
    obtain ⟨t, ht⟩ := hp
    rw [List.append_eq_append_iff] at ht
    rcases ht with ⟨r, hpl, -⟩ | ⟨r, hpr, hrt⟩
    · exact h₁.2 p ⟨r, hpl.symm⟩
    · have h2 := h₂.2 r ⟨t, hrt.symm⟩
      rw [hpr]
      simp only [evalG17Toks_append, concatDS_fst, concatDS_snd, List.count_append]
      have h1 := h₁.1
      omega

private theorem balG17_wrap {l : List G17Tok} (hl : balG17 l) :
    balG17 (.aa :: l ++ [.bb]) := by
  have hab : ('a' == 'b') = false := rfl
  have hba : ('b' == 'a') = false := rfl
  refine ⟨?_, ?_⟩
  · simp [evalG17Toks_append, evalG17Toks, evalG17Tok, List.count_append, hl.1]
  · intro p hp
    cases p with
    | nil => simp [evalG17Toks]
    | cons x p' =>
      obtain ⟨t, ht⟩ := hp
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, hrest⟩ := ht
      have hp' : p' <+: l ++ [.bb] := ⟨t, hrest⟩
      obtain ⟨r, hr⟩ := hp'
      rw [List.append_eq_append_iff] at hr
      rcases hr with ⟨s, hpl, -⟩ | ⟨s, hps, hs⟩
      · have hle := hl.2 p' ⟨s, hpl.symm⟩
        simp only [evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd, List.singleton_append,
          List.count_cons, beq_self_eq_true, hab, ↓reduceIte, Bool.false_eq_true]
        omega
      · cases s with
        | nil =>
          rw [hps]
          simp only [List.append_nil, evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd,
            List.singleton_append, List.count_cons, beq_self_eq_true, hab, ↓reduceIte,
            Bool.false_eq_true]
          have h1 := hl.1
          omega
        | cons y s' =>
          cases s' with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            rw [hps]
            simp only [evalG17Toks, evalG17Toks_append, evalG17Tok, concatDS_fst, concatDS_snd,
              List.singleton_append, List.count_cons, List.count_append, List.count_nil,
              beq_self_eq_true, hab, hba, ↓reduceIte, Bool.false_eq_true]
            have h1 := hl.1
            omega
          | cons z s'' =>
            have := congrArg List.length hs
            simp at this

private def noBareBa (l : List G17Tok) : Prop :=
  ∀ p rest, l = p ++ .ba :: rest → ∃ p', p = p' ++ [.al] ∨ p = p' ++ [.ba]

private def noBareBaFromA (l : List G17Tok) : Prop :=
  ∀ p rest, l = p ++ .ba :: rest → p = [] ∨ ∃ p', p = p' ++ [.al] ∨ p = p' ++ [.ba]

private theorem noBareBa_append {l₁ l₂ : List G17Tok} (h₁ : noBareBa l₁) (h₂ : noBareBa l₂) :
    noBareBa (l₁ ++ l₂) := by
  intro p rest heq
  rw [List.append_eq_append_iff] at heq
  rcases heq with ⟨c, hpl, hc⟩ | ⟨c, hpc, hc⟩
  · obtain ⟨p', hp'⟩ := h₂ c rest hc
    rcases hp' with rfl | rfl
    · exact ⟨l₁ ++ p', Or.inl (by rw [hpl, List.append_assoc])⟩
    · exact ⟨l₁ ++ p', Or.inr (by rw [hpl, List.append_assoc])⟩
  · cases c with
    | nil =>
      simp only [List.nil_append] at hc
      obtain ⟨p', hp'⟩ := h₂ [] rest hc.symm
      rcases hp' with h | h <;> (have := congrArg List.length h; simp at this)
    | cons x c' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      exact h₁ p c' hpc

private theorem noBareBa_cons_al_of_A {l : List G17Tok} (hl : noBareBaFromA l) :
    noBareBa (.al :: l) := by
  intro p rest heq
  cases p with
  | nil => simp at heq
  | cons x p' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, hrest⟩ := heq
    rcases hl p' rest hrest with rfl | ⟨q, hq | hq⟩
    · exact ⟨[], Or.inl rfl⟩
    · exact ⟨.al :: q, Or.inl (by simp [hq])⟩
    · exact ⟨.al :: q, Or.inr (by simp [hq])⟩

private theorem noBareBa_cons_nonBa {t : G17Tok} (ht : t ≠ .ba) {l : List G17Tok}
    (hl : noBareBa l) : noBareBa (t :: l) := by
  intro p rest heq
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    exact absurd heq.1 ht
  | cons x p' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, hrest⟩ := heq
    obtain ⟨q, hq | hq⟩ := hl p' rest hrest
    · exact ⟨t :: q, Or.inl (by simp [hq])⟩
    · exact ⟨t :: q, Or.inr (by simp [hq])⟩

private theorem noBareBa_append_nonBa {t : G17Tok} (ht : t ≠ .ba) {l : List G17Tok}
    (hl : noBareBa l) : noBareBa (l ++ [t]) := by
  apply noBareBa_append hl
  intro p rest heq
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    exact absurd heq.1 ht
  | cons x p' =>
    have := congrArg List.length heq
    simp at this

private theorem noBareBaFromA_cons_ba {l : List G17Tok} (hl : noBareBaFromA l) :
    noBareBaFromA (.ba :: l) := by
  intro p rest heq
  cases p with
  | nil => exact Or.inl rfl
  | cons x p' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, hrest⟩ := heq
    rcases hl p' rest hrest with rfl | ⟨q, hq | hq⟩
    · exact Or.inr ⟨[], Or.inr rfl⟩
    · exact Or.inr ⟨.ba :: q, Or.inl (by simp [hq])⟩
    · exact Or.inr ⟨.ba :: q, Or.inr (by simp [hq])⟩

private theorem noBareBaFromA_of_noBareBa {l : List G17Tok} (hl : noBareBa l) :
    noBareBaFromA l := fun p rest heq => Or.inr (hl p rest heq)

private def g17Inv : Fin 3 → DSString Char → Prop
  | ⟨0, _⟩, p => ∃ l : List G17Tok, evalG17Toks l = p ∧ balG17 l ∧ noBareBa l ∧ p.1 ≠ []
  | ⟨1, _⟩, p => ∃ l : List G17Tok, evalG17Toks l = p ∧ balG17 l ∧ noBareBaFromA l
  | ⟨2, _⟩, p => ∃ l : List G17Tok, evalG17Toks l = p ∧ balG17 l ∧ noBareBa l

private theorem g17_overhang_trap :
    ∀ (q p : List G17Tok),
      noBareBa (p ++ q) →
      (evalG17Toks (p ++ q)).1 = (evalG17Toks (p ++ q)).2 →
      (evalG17Toks p).1.length < (evalG17Toks p).2.length →
      (∀ c ∈ (evalG17Toks p).2.drop (evalG17Toks p).1.length, c = 'b') →
      (∀ p', p ≠ p' ++ [.al] ∧ p ≠ p' ++ [.ba]) →
      False := by
  intro q
  induction q with
  | nil =>
    intro p _ heq hlt _ _
    simp only [List.append_nil] at heq
    have := congrArg List.length heq
    omega
  | cons t q ih =>
    intro p hno heq hlt hover hlast
    set x := (evalG17Toks p).1
    set y := (evalG17Toks p).2
    have hxl : x.length = (evalG17Toks p).1.length := rfl
    have hyl : y.length = (evalG17Toks p).2.length := rfl
    have hget_y : (evalG17Toks (p ++ t :: q)).2[x.length]? = some 'b' := by
      rw [evalG17Toks_append, concatDS_snd, List.getElem?_append_left hlt]
      have hdrop_ne : y.drop x.length ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hhead_b : (y.drop x.length)[0]'(List.length_pos_of_ne_nil hdrop_ne) = 'b' :=
        hover _ (List.getElem_mem _)
      simp only [List.getElem_drop, Nat.add_zero] at hhead_b
      rw [List.getElem?_eq_getElem hlt, hhead_b]
    cases t with
    | ba =>
      obtain ⟨p', h1 | h2⟩ := hno p q rfl
      · exact (hlast p').1 h1
      · exact (hlast p').2 h2
    | al =>
      have hget_x : (evalG17Toks (p ++ .al :: q)).1[x.length]? = some 'a' := by
        rw [evalG17Toks_append, concatDS_fst, List.getElem?_append_right le_rfl]
        simp [evalG17Toks, evalG17Tok]
      rw [heq] at hget_x
      have : some 'a' = some 'b' := hget_x.symm.trans hget_y
      cases this
    | aa =>
      have hget_x : (evalG17Toks (p ++ .aa :: q)).1[x.length]? = some 'a' := by
        rw [evalG17Toks_append, concatDS_fst, List.getElem?_append_right le_rfl]
        simp [evalG17Toks, evalG17Tok]
      rw [heq] at hget_x
      have : some 'a' = some 'b' := hget_x.symm.trans hget_y
      cases this
    | lb =>
      apply ih (p ++ [.lb]) (by simpa [List.append_assoc] using hno)
        (by simpa [List.append_assoc] using heq)
      · simp only [evalG17Toks_append, evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd,
          List.append_nil, List.length_append, List.length_singleton]
        omega
      · intro c hc
        simp only [evalG17Toks_append, evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd,
          List.append_nil] at hc
        rw [List.drop_append_of_le_length (le_of_lt hlt)] at hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hover c h1
        · simp only [List.mem_singleton] at h2; exact h2
      · intro p'
        constructor <;> intro h <;>
          (have := congrArg List.getLast? h; simp at this)
    | bb =>
      apply ih (p ++ [.bb]) (by simpa [List.append_assoc] using hno)
        (by simpa [List.append_assoc] using heq)
      · simp only [evalG17Toks_append, evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd,
          List.append_nil, List.length_append, List.length_singleton]
        omega
      · intro c hc
        simp only [evalG17Toks_append, evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd,
          List.append_nil, List.length_append, List.length_singleton] at hc
        rw [List.drop_append_of_le_length (by omega)] at hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hover c (by
            have hsub : y.drop (x.length + 1) = (y.drop x.length).tail := by
              rw [← List.drop_one, List.drop_drop, Nat.add_comm]
            rw [hsub] at h1
            exact List.mem_of_mem_tail h1)
        · simp only [List.mem_singleton] at h2; exact h2
      · intro p'
        constructor <;> intro h <;>
          (have := congrArg List.getLast? h; simp at this)

private theorem g17_lower_le_upper_prefix {l : List G17Tok} (hno : noBareBa l)
    (heq : (evalG17Toks l).1 = (evalG17Toks l).2) :
    ∀ p, p <+: l → (evalG17Toks p).2.length ≤ (evalG17Toks p).1.length := by
  intro p hp
  induction p using List.reverseRecOn with
  | nil => simp [evalG17Toks]
  | append_singleton p t ih =>
    have hp' : p <+: l := (List.prefix_append p [t]).trans hp
    have hle := ih hp'
    by_contra hgt
    push Not at hgt
    obtain ⟨q, hq⟩ := hp
    have hsplit : (p ++ [t]) ++ q = l := hq
    cases t with
    | al | ba | aa | bb =>
      simp only [evalG17Toks_append, evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd,
        List.append_nil, List.length_append, List.length_singleton] at hgt
      omega
    | lb =>
      have hlen_eq : (evalG17Toks p).2.length = (evalG17Toks p).1.length := by
        simp only [evalG17Toks_append, evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd,
          List.append_nil, List.length_append, List.length_singleton] at hgt
        omega
      apply g17_overhang_trap q (p ++ [.lb]) (hsplit.symm ▸ hno) (hsplit.symm ▸ heq) hgt
      · intro c hc
        simp only [evalG17Toks_append, evalG17Toks, evalG17Tok, concatDS_fst, concatDS_snd,
          List.append_nil] at hc
        rw [← hlen_eq, List.drop_left] at hc
        simp only [List.mem_singleton] at hc
        exact hc
      · intro p'
        constructor <;> intro h <;>
          (have := congrArg List.getLast? h; simp at this)

private theorem g17_exists_prefix_upper_eq :
    ∀ (l : List G17Tok) (v : List Char),
      v <+: (evalG17Toks l).1 → ∃ p, p <+: l ∧ (evalG17Toks p).1 = v := by
  intro l
  induction l with
  | nil =>
    intro v hv
    obtain rfl := List.prefix_nil.mp hv
    exact ⟨[], List.nil_prefix, rfl⟩
  | cons t l ih =>
    intro v hv
    cases t with
    | lb =>
      obtain ⟨p, hp, hpeq⟩ := ih v (by simpa [evalG17Toks, evalG17Tok, concatDS_mk] using hv)
      exact ⟨.lb :: p, List.cons_prefix_cons.mpr ⟨rfl, hp⟩,
        by simpa [evalG17Toks, evalG17Tok, concatDS_mk] using hpeq⟩
    | al | ba | aa | bb =>
      cases v with
      | nil => exact ⟨[], List.nil_prefix, rfl⟩
      | cons c v' =>
        simp only [evalG17Toks, evalG17Tok, concatDS_fst, List.singleton_append,
          List.cons_prefix_cons] at hv
        obtain ⟨rfl, hv'⟩ := hv
        obtain ⟨p, hp, hpeq⟩ := ih v' hv'
        exact ⟨_ :: p, List.cons_prefix_cons.mpr ⟨rfl, hp⟩,
          by simp [evalG17Toks, evalG17Tok, hpeq]⟩

private theorem count_le_of_prefix {α : Type*} [DecidableEq α] (c : α) {u v : List α}
    (h : u <+: v) : u.count c ≤ v.count c := by
  obtain ⟨t, rfl⟩ := h
  simp [List.count_append]

private theorem prefix_of_prefix_and_le {α : Type*} {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hlen : u.length ≤ v.length) : u <+: v := by
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, ht⟩ := hv
  rw [List.append_eq_append_iff] at ht
  rcases ht with ⟨r, hvr, -⟩ | ⟨r, hvr, -⟩
  · have hlenr : r.length = 0 := by
      have := congrArg List.length hvr
      simp only [List.length_append] at this
      omega
    have hr : r = [] := List.eq_nil_of_length_eq_zero hlenr
    subst hr
    exact ⟨[], by simpa using hvr⟩
  · exact ⟨r, hvr.symm⟩

private theorem g17_derives_ab :
    grammar17.DerivesDS [.nonterminal 0] (['a', 'b'], ['a', 'b']) := by
  have hB : grammar17.DerivesDS [.nonterminal 2] ([], ['b']) :=
    WKCFG.derivesDS_of_rule (G := grammar17) (r := ⟨2, [.terminal ([], ['b'])]⟩)
      (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
  have hA : grammar17.DerivesDS [.nonterminal 1] (['b'], ['a', 'b']) := by
    simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar17)
      (r := ⟨1, [.terminal (['b'], ['a']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
      (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
        WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB,
          WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
  simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar17)
    (r := ⟨0, [.terminal (['a'], []), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
    (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
      WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA,
        WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)

/-- **Exact language of Grammar 17 (`main.tex:661-669`)**: the non-empty Dyck language over
`{'a', 'b'}`. -/
theorem grammar17_language (w : List Char) :
    w ∈ grammar17.language ↔ isNonEmptyDyck w := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar17) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar17) g17Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
        · obtain ⟨p₁, _, ⟨l₁, rfl, b₁, n₁, hne₁⟩,
            ⟨p₂, _, ⟨l₂, rfl, b₂, n₂, _⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨l₁ ++ l₂, by simp [evalG17Toks_append],
            balG17_append b₁ b₂, noBareBa_append n₁ n₂, by simp [hne₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n, _⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨.aa :: l ++ [.bb],
            by simp [evalG17Toks, evalG17Toks_append, evalG17Tok],
            balG17_wrap b, noBareBa_append_nonBa (by decide) (noBareBa_cons_nonBa (by decide) n),
            by simp⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n, _⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨.al :: l, by simp [evalG17Toks, evalG17Tok],
            by simpa using balG17_append (balG17_single_neutral (Or.inl rfl)) b,
            noBareBa_cons_nonBa (by decide) n, by simp⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨.al :: l, by simp [evalG17Toks, evalG17Tok],
            by simpa using balG17_append (balG17_single_neutral (Or.inl rfl)) b,
            noBareBa_cons_al_of_A n, by simp⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨.ba :: l, by simp [evalG17Toks, evalG17Tok],
            by simpa using balG17_append (balG17_single_neutral (Or.inr (Or.inl rfl))) b,
            noBareBaFromA_cons_ba n⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨.ba :: l, by simp [evalG17Toks, evalG17Tok],
            by simpa using balG17_append (balG17_single_neutral (Or.inr (Or.inl rfl))) b,
            noBareBaFromA_cons_ba (noBareBaFromA_of_noBareBa n)⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨[.ba], by simp [evalG17Toks, evalG17Tok],
            balG17_single_neutral (Or.inr (Or.inl rfl)),
            noBareBaFromA_cons_ba (fun p rest h => by cases p <;> simp at h)⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨.lb :: l, by simp [evalG17Toks, evalG17Tok],
            by simpa using balG17_append (balG17_single_neutral (Or.inr (Or.inr rfl))) b,
            noBareBa_cons_nonBa (by decide) n⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨[.lb], by simp [evalG17Toks, evalG17Tok],
            balG17_single_neutral (Or.inr (Or.inr rfl)),
            noBareBa_cons_nonBa (by decide) (fun p rest h => by cases p <;> simp at h)⟩
        · obtain ⟨p₁, _, ⟨l₁, rfl, b₁, n₁⟩, ⟨p₂, _, ⟨l₂, rfl, b₂, n₂⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨l₁ ++ l₂, by simp [evalG17Toks_append],
            balG17_append b₁ b₂, noBareBa_append n₁ n₂⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n, _⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨.aa :: l ++ [.bb],
            by simp [evalG17Toks, evalG17Toks_append, evalG17Tok],
            balG17_wrap b, noBareBa_append_nonBa (by decide) (noBareBa_cons_nonBa (by decide) n)⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n, _⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨.al :: l, by simp [evalG17Toks, evalG17Tok],
            by simpa using balG17_append (balG17_single_neutral (Or.inl rfl)) b,
            noBareBa_cons_nonBa (by decide) n⟩
        · obtain ⟨_, ⟨p₁, _, ⟨l, rfl, b, n⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨.al :: l, by simp [evalG17Toks, evalG17Tok],
            by simpa using balG17_append (balG17_single_neutral (Or.inl rfl)) b,
            noBareBa_cons_al_of_A n⟩)
      hder
    obtain ⟨l, hl, hbal, hno, hne⟩ := hP
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj hl
    refine ⟨hne, fun c hc => (evalG17Toks_isAB l).1 c (hw1.symm ▸ hc), ?_, ?_⟩
    · have := hbal.1
      rw [hw1, hw2] at this
      exact this.symm
    · intro v hv
      obtain ⟨p, hp, hp1⟩ := g17_exists_prefix_upper_eq l v (hw1.symm ▸ hv)
      have hlen_le : (evalG17Toks p).2.length ≤ v.length := by
        rw [← hp1]
        exact g17_lower_le_upper_prefix hno (hw1.trans hw2.symm) p hp
      have hp2_pref_w : (evalG17Toks p).2 <+: w := by
        obtain ⟨q, rfl⟩ := hp
        rw [← hw2, evalG17Toks_append, concatDS_snd]
        exact List.prefix_append _ _
      have hp2_pref_v : (evalG17Toks p).2 <+: v := prefix_of_prefix_and_le hp2_pref_w hv hlen_le
      calc
        v.count 'b' = (evalG17Toks p).1.count 'b' := by rw [hp1]
        _ ≤ (evalG17Toks p).2.count 'a' := hbal.2 p hp
        _ ≤ v.count 'a' := count_le_of_prefix 'a' hp2_pref_v
  · intro hdyck
    -- Strong induction on `w.length`!
    suffices h : ∀ n (w : List Char), w.length = n → isNonEmptyDyck w →
        grammar17.DerivesDS [.nonterminal 0] (w, w) by
      exact h w.length w rfl hdyck
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hlen ⟨hne, hab, hcnt, hpref⟩
      -- Case 1: there is a proper non-empty balanced prefix `u = w.take k` (`0 < k < w.length`).
      by_cases hsplit : ∃ k : ℕ, 0 < k ∧ k < w.length ∧
          (w.take k).count 'a' = (w.take k).count 'b'
      · obtain ⟨k, hk0, hkn, hkbal⟩ := hsplit
        set u := w.take k
        set v := w.drop k
        have huv : u ++ v = w := List.take_append_drop k w
        have hu_dyck : isNonEmptyDyck u := by
          refine ⟨fun h => by
              have hlen0 := congrArg List.length h
              simp only [u, List.length_take, List.length_nil] at hlen0
              omega,
            fun c hc => hab c (List.mem_of_mem_take hc), hkbal, fun p hp =>
              hpref p (hp.trans (List.take_prefix k w))⟩
        have hv_dyck : isNonEmptyDyck v := by
          refine ⟨fun h => by
              have hlen0 := congrArg List.length h
              simp only [v, List.length_drop, List.length_nil] at hlen0
              omega,
            fun c hc => hab c (List.mem_of_mem_drop hc), ?_, ?_⟩
          · have ha := congrArg (List.count 'a') huv
            have hb := congrArg (List.count 'b') huv
            simp only [List.count_append] at ha hb
            omega
          · intro p hp
            have hup : u ++ p <+: w := by
              obtain ⟨t, ht⟩ := hp
              exact ⟨t, by rw [List.append_assoc, ht, huv]⟩
            have hle := hpref (u ++ p) hup
            simp only [List.count_append] at hle
            omega
        have hu_der := ih u.length (by simp [u, ← hlen]; omega) u rfl hu_dyck
        have hv_der := ih v.length (by simp [v, ← hlen]; omega) v rfl hv_dyck
        rw [← huv]
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar17)
          (r := ⟨0, [.nonterminal 0, .nonterminal 0]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hu_der,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hv_der,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      · -- Case 2: irreducible Dyck word: `w = 'a' :: mid ++ ['b']`.
        push Not at hsplit
        have hab' : ('a' == 'b') = false := rfl
        have hba' : ('b' == 'a') = false := rfl
        cases w with
        | nil => exact absurd rfl hne
        | cons x w₁ =>
          have hx : x = 'a' := by
            rcases hab x List.mem_cons_self with rfl | rfl
            · rfl
            · have h1 := hpref ['b'] ⟨w₁, rfl⟩
              simp at h1
          subst hx
          cases w₁ using List.reverseRecOn with
          | nil => simp at hcnt
          | append_singleton mid y =>
            have hy : y = 'b' := by
              rcases hab y (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
                with rfl | rfl
              · have h1 := hpref ('a' :: mid) ⟨['a'], by simp⟩
                simp only [List.count_cons, List.count_append, List.count_nil,
                  beq_self_eq_true, hab', ↓reduceIte, Bool.false_eq_true] at hcnt h1
                omega
              · rfl
            subst hy
            cases mid with
            | nil => simpa using g17_derives_ab
            | cons c mid' =>
              set m := c :: mid'
              have hm_dyck : isNonEmptyDyck m := by
                refine ⟨by simp [m],
                  fun z hz => hab z (List.mem_cons_of_mem _ (List.mem_append_left _ hz)), ?_, ?_⟩
                · simp only [List.count_cons, List.count_append, List.count_nil,
                    beq_self_eq_true, hab', hba', ↓reduceIte, Bool.false_eq_true] at hcnt
                  omega
                · intro p hp
                  have hlt : p.length + 1 < ('a' :: (m ++ ['b'])).length := by
                    have := hp.length_le
                    simp only [List.length_cons, List.length_append] at *
                    omega
                  have htake : ('a' :: (m ++ ['b'])).take (p.length + 1) = 'a' :: p := by
                    obtain ⟨t, ht⟩ := hp
                    rw [show 'a' :: (m ++ ['b']) = ('a' :: p) ++ (t ++ ['b']) by
                      simp [← ht, List.append_assoc]]
                    rw [List.take_append_of_le_length (by simp)]
                    simp
                  have hne_bal := hsplit (p.length + 1) (by omega) hlt
                  rw [htake] at hne_bal
                  have hle := hpref ('a' :: p) (by
                    obtain ⟨t, ht⟩ := hp
                    exact ⟨t ++ ['b'], by simp [← ht, List.append_assoc]⟩)
                  simp only [List.count_cons, beq_self_eq_true, hab', ↓reduceIte,
                    Bool.false_eq_true] at hle hne_bal
                  omega
              have hm_der := ih m.length (by simp [← hlen, m]) m rfl hm_dyck
              simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar17)
                (r := ⟨0, [.terminal (['a'], ['a']), .nonterminal 0, .terminal (['b'], ['b'])]⟩)
                (by simp [WKCFG.rules_mk])
                (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                  WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hm_der,
                    WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
                    rfl⟩, rfl⟩)

/-- **Formalization note witness for Grammar 17 (`main.tex:666`)**: the empty string `λ` is NOT
accepted by `grammar17`; the exact language is the non-empty Dyck language
(`grammar17_language`). -/
theorem grammar17_not_mem_nil : ([] : List Char) ∉ grammar17.language := by
  intro h
  exact ((grammar17_language []).mp h).1 rfl


end Papers.arxiv_2209_03655

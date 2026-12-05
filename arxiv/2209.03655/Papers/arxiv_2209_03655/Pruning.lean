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
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Pruning Heuristics (SL, TL, WS, RL, RE) and State-Space Finiteness

Formalization of all five dead-end pruning heuristics from Section 4.2 (`main.tex:160-208`),
the pre-calculated rule-length increment identity from Section 5 (`main.tex:252-254`), the
subsumption/backup relationships noted in Section 6.2 (`main.tex:318`), and the termination
finiteness theorem for `λ`-free grammars together with the non-finiteness counterexample for
grammars with `λ`-rules (`main.tex:184-186`) of Hammer and Křivka (`arXiv:2209.03655`).

## Main definitions

* `passesSL`, `passesTL`, `passesWS`, `passesRL`, `passesRE`, `passesAllPruning`: the five
  pruning heuristics (SL, TL, WS, RL, RE) and their conjunction (`main.tex:163-202`).
* `minTermLen`, `ntMinLenSum`, `tlBound`: exact `ℕ∞`-valued minimum terminal lengths of
  non-terminals and total-length lower bound `|upper| + |lower| + |nts|` (`main.tex:176-182`).
* `wkWordToRegex`: translation of a WK-word into a Mathlib `RegularExpression T` replacing
  non-terminals by wildcards and ignoring lower strands (`main.tex:197-202`).

## Main results

* `passesSL_of_derives_accepting`, `passesTL_of_derives_accepting`,
  `passesWS_of_derives_accepting`, `passesRL_of_derives_accepting`,
  `passesRE_of_derives_accepting`, `passesAllPruning_of_derives_accepting`: soundness of every
  pruning heuristic (no branch leading to an accepting solution is ever pruned).
* `tlBound_produces_eq_add_ruleDelta`: Section 5 incremental rule-length identity
  (`main.tex:253`).
* `passesWS_of_passesRE`, `not_passesTL_of_not_passesSL_and_ge`,
  `exists_passesTL_and_not_passesSL`: subsumption of WS by RE and partial backup of SL by TL
  (`main.tex:318`).
* `one_le_minTermLen_of_isLambdaFree`, `finite_normalized_passesTL_of_isLambdaFree`: finiteness
  of the TL-surviving normalized state space for `λ`-free grammars (`main.tex:184`).
* `infinite_reachable_passesTL_with_lambda_rule`: infinite TL-surviving reachable state space in
  the presence of a `λ`-rule (`main.tex:186`).
-/

public section

namespace Papers.arxiv_2209_03655

open WKCFG
open scoped Computability

universe u v

/-! ### 1. Strand-length pruning (SL, `main.tex:172-174`) -/

/-- Pruning heuristic **SL**: neither the upper nor the lower strand of `ω` exceeds `|w|`
(`main.tex:172-174`). -/
@[expose] def passesSL {T : Type u} {N : Type v} (w : List T) (ω : WKWord T N) : Prop :=
  upperLen ω ≤ w.length ∧ lowerLen ω ≤ w.length

/-- Computable Boolean version of pruning heuristic SL. -/
@[expose] def passesSLBool {T : Type u} {N : Type v} (w : List T) (ω : WKWord T N) : Bool :=
  decide (upperLen ω ≤ w.length ∧ lowerLen ω ≤ w.length)

theorem passesSLBool_eq_true_iff {T : Type u} {N : Type v} (w : List T) (ω : WKWord T N) :
    passesSLBool w ω = true ↔ passesSL w ω := by
  simp [passesSLBool, passesSL]

/-- Upper-strand terminal count is non-decreasing along any derivation to a DS-string. -/
theorem upperLen_le_of_derivesDS {T : Type*} {G : WKCFG T} {ω : WKWord T G.NT} {p : DSString T}
    (h : G.DerivesDS ω p) : upperLen ω ≤ p.1.length := by
  induction ω generalizing p with
  | nil => simp
  | cons x rest ih =>
    cases x with
    | terminal q =>
      obtain ⟨p₂, h₂, rfl⟩ := WKCFG.derivesDS_cons_terminal_iff.mp h
      have := ih h₂
      simp only [upperLen_cons_terminal, concatDS_fst, List.length_append]
      omega
    | nonterminal A =>
      obtain ⟨p₁, p₂, -, h₂, rfl⟩ := WKCFG.derivesDS_cons_nonterminal_iff.mp h
      have := ih h₂
      simp only [upperLen_cons_nonterminal, concatDS_fst, List.length_append]
      omega

/-- Lower-strand terminal count is non-decreasing along any derivation to a DS-string. -/
theorem lowerLen_le_of_derivesDS {T : Type*} {G : WKCFG T} {ω : WKWord T G.NT} {p : DSString T}
    (h : G.DerivesDS ω p) : lowerLen ω ≤ p.2.length := by
  induction ω generalizing p with
  | nil => simp
  | cons x rest ih =>
    cases x with
    | terminal q =>
      obtain ⟨p₂, h₂, rfl⟩ := WKCFG.derivesDS_cons_terminal_iff.mp h
      have := ih h₂
      simp only [lowerLen_cons_terminal, concatDS_snd, List.length_append]
      omega
    | nonterminal A =>
      obtain ⟨p₁, p₂, -, h₂, rfl⟩ := WKCFG.derivesDS_cons_nonterminal_iff.mp h
      have := ih h₂
      simp only [lowerLen_cons_nonterminal, concatDS_snd, List.length_append]
      omega

/-- **Soundness of SL (`main.tex:172-174`)**: any WK-word deriving a valid DS-string `(w, w₂)` in
the Watson-Crick domain satisfies `passesSL w ω`. -/
theorem passesSL_of_derives_accepting {T : Type*} {G : WKCFG T} {ω : WKWord T G.NT}
    {w w₂ : List T} (hder : G.DerivesDS ω (w, w₂)) (hdom : inWKDomain G.rho (w, w₂)) :
    passesSL w ω := by
  have hu := upperLen_le_of_derivesDS hder
  have hl := lowerLen_le_of_derivesDS hder
  have heq : w.length = w₂.length := inWKDomain_length_eq hdom
  exact ⟨hu, heq ▸ hl⟩

/-! ### 2. Total-length pruning including non-terminals (TL, `main.tex:175-187, 252-254`) -/

/-- Minimum number of terminal symbols (upper + lower) derivable from non-terminal `A` in `G`,
taking value `⊤` in `ℕ∞` if `A` derives no terminal DS-string (`main.tex:176`). -/
noncomputable def minTermLen {T : Type*} (G : WKCFG T) (A : G.NT) : ℕ∞ :=
  ⨅ (p : DSString T) (_ : G.DerivesDS [.nonterminal A] p), ((p.1.length + p.2.length : ℕ) : ℕ∞)

/-- Sum of minimum terminal lengths of all non-terminals in a WK-word (`|nts|`, `main.tex:182`). -/
@[expose] noncomputable def ntMinLenSum {T : Type*} (G : WKCFG T) : WKWord T G.NT → ℕ∞
  | [] => 0
  | .terminal _ :: rest => ntMinLenSum G rest
  | .nonterminal A :: rest => minTermLen G A + ntMinLenSum G rest

/-- Total-length lower bound `|upper| + |lower| + |nts|` of a WK-word (`main.tex:180`). -/
@[expose] noncomputable def tlBound {T : Type*} (G : WKCFG T) (ω : WKWord T G.NT) : ℕ∞ :=
  ((upperLen ω + lowerLen ω : ℕ) : ℕ∞) + ntMinLenSum G ω

/-- Pruning heuristic **TL** (`main.tex:180`): `|upper| + |lower| + |nts| ≤ 2 * |input|`. -/
@[expose] def passesTL {T : Type*} (G : WKCFG T) (w : List T) (ω : WKWord T G.NT) : Prop :=
  tlBound G ω ≤ ((2 * w.length : ℕ) : ℕ∞)

@[simp] theorem ntMinLenSum_nil {T : Type*} (G : WKCFG T) : ntMinLenSum G [] = 0 := rfl

@[simp] theorem ntMinLenSum_cons_terminal {T : Type*} (G : WKCFG T) (p : DSString T)
    (ω : WKWord T G.NT) : ntMinLenSum G (.terminal p :: ω) = ntMinLenSum G ω := rfl

@[simp] theorem ntMinLenSum_cons_nonterminal {T : Type*} (G : WKCFG T) (A : G.NT)
    (ω : WKWord T G.NT) :
    ntMinLenSum G (.nonterminal A :: ω) = minTermLen G A + ntMinLenSum G ω := rfl

@[simp] theorem ntMinLenSum_append {T : Type*} (G : WKCFG T) (u v : WKWord T G.NT) :
    ntMinLenSum G (u ++ v) = ntMinLenSum G u + ntMinLenSum G v := by
  induction u with
  | nil => simp
  | cons x u ih => cases x <;> simp [ih, add_assoc]

@[simp] theorem tlBound_append {T : Type*} (G : WKCFG T) (u v : WKWord T G.NT) :
    tlBound G (u ++ v) = tlBound G u + tlBound G v := by
  simp only [tlBound, upperLen_append, lowerLen_append, ntMinLenSum_append]
  have hnat : upperLen u + upperLen v + (lowerLen u + lowerLen v) =
      (upperLen u + lowerLen u) + (upperLen v + lowerLen v) := by omega
  rw [hnat, Nat.cast_add]
  ac_rfl

theorem ntMinLenSum_consDS {T : Type*} (G : WKCFG T) (p : DSString T) (ω : WKWord T G.NT) :
    ntMinLenSum G (consDS p ω) = ntMinLenSum G ω := by
  unfold consDS
  split_ifs
  · rfl
  · cases ω with
    | nil => rfl
    | cons x rest => cases x <;> rfl

@[simp] theorem ntMinLenSum_normalizeWK {T : Type*} (G : WKCFG T) (ω : WKWord T G.NT) :
    ntMinLenSum G (normalizeWK ω) = ntMinLenSum G ω := by
  induction ω with
  | nil => rfl
  | cons x ω ih =>
    cases x with
    | terminal p => simp [normalizeWK, ntMinLenSum_consDS, ih]
    | nonterminal A => simp [normalizeWK, ih]

@[simp] theorem tlBound_normalizeWK {T : Type*} (G : WKCFG T) (ω : WKWord T G.NT) :
    tlBound G (normalizeWK ω) = tlBound G ω := by
  simp [tlBound]

theorem minTermLen_le_of_derivesDS {T : Type*} {G : WKCFG T} {A : G.NT} {p : DSString T}
    (h : G.DerivesDS [.nonterminal A] p) :
    minTermLen G A ≤ ((p.1.length + p.2.length : ℕ) : ℕ∞) := by
  unfold minTermLen
  exact iInf₂_le p h

/-- `tlBound G ω` is a lower bound on the total terminal count of any DS-string derived from `ω`. -/
theorem tlBound_le_of_derivesDS {T : Type*} {G : WKCFG T} {ω : WKWord T G.NT} {p : DSString T}
    (h : G.DerivesDS ω p) :
    tlBound G ω ≤ ((p.1.length + p.2.length : ℕ) : ℕ∞) := by
  induction ω generalizing p with
  | nil =>
    obtain rfl := WKCFG.derivesDS_nil_iff.mp h
    simp [tlBound]
  | cons x rest ih =>
    cases x with
    | terminal q =>
      obtain ⟨p₂, h₂, rfl⟩ := WKCFG.derivesDS_cons_terminal_iff.mp h
      have hrest := ih h₂
      simp only [tlBound, upperLen_cons_terminal, lowerLen_cons_terminal,
        ntMinLenSum_cons_terminal, concatDS_fst, concatDS_snd, List.length_append] at hrest ⊢
      have h1 : q.1.length + upperLen rest + (q.2.length + lowerLen rest) =
          (q.1.length + q.2.length) + (upperLen rest + lowerLen rest) := by omega
      have h2 : q.1.length + p₂.1.length + (q.2.length + p₂.2.length) =
          (q.1.length + q.2.length) + (p₂.1.length + p₂.2.length) := by omega
      rw [h1, h2, Nat.cast_add, Nat.cast_add, add_assoc]
      exact add_le_add le_rfl hrest
    | nonterminal A =>
      obtain ⟨p₁, p₂, h₁, h₂, rfl⟩ := WKCFG.derivesDS_cons_nonterminal_iff.mp h
      have hA := minTermLen_le_of_derivesDS h₁
      have hrest := ih h₂
      simp only [tlBound, upperLen_cons_nonterminal, lowerLen_cons_nonterminal,
        ntMinLenSum_cons_nonterminal, concatDS_fst, concatDS_snd, List.length_append] at hrest ⊢
      have h2 : p₁.1.length + p₂.1.length + (p₁.2.length + p₂.2.length) =
          (p₁.1.length + p₁.2.length) + (p₂.1.length + p₂.2.length) := by omega
      rw [h2, Nat.cast_add]
      calc
        ((upperLen rest + lowerLen rest : ℕ) : ℕ∞) + (minTermLen G A + ntMinLenSum G rest)
            = minTermLen G A +
                (((upperLen rest + lowerLen rest : ℕ) : ℕ∞) + ntMinLenSum G rest) := by ac_rfl
        _ ≤ ((p₁.1.length + p₁.2.length : ℕ) : ℕ∞) +
              ((p₂.1.length + p₂.2.length : ℕ) : ℕ∞) := add_le_add hA hrest

/-- **Soundness of TL (`main.tex:180-182`)**: any WK-word deriving an accepting DS-string
`(w, w₂)` satisfies `|upper| + |lower| + |nts| ≤ 2 * |w|`. -/
theorem passesTL_of_derives_accepting {T : Type*} {G : WKCFG T} {ω : WKWord T G.NT}
    {w w₂ : List T} (hder : G.DerivesDS ω (w, w₂)) (hdom : inWKDomain G.rho (w, w₂)) :
    passesTL G w ω := by
  have htl := tlBound_le_of_derivesDS hder
  have heq : w.length = w₂.length := inWKDomain_length_eq hdom
  unfold passesTL
  have h2 : w.length + w₂.length = 2 * w.length := by omega
  simpa [h2] using htl

/-- Every rule `A → α` satisfies `minTermLen G A ≤ tlBound G α` (non-negativity of rule length,
`main.tex:253`). -/
theorem minTermLen_le_tlBound_rule {T : Type*} {G : WKCFG T}
    {r : ContextFreeRule (DSString T) G.NT} (hr : r ∈ G.rules) :
    minTermLen G r.input ≤ tlBound G r.output := by
  -- Prove `minTermLen G r.input ≤ upperLen α + lowerLen α + ntMinLenSum G α` by peeling off
  -- `iInf` over all derivations of each non-terminal in `r.output`.
  suffices h : ∀ (u : WKWord T G.NT) (base : ℕ),
      (∀ p, G.DerivesDS u p →
        minTermLen G r.input ≤ ((base + p.1.length + p.2.length : ℕ) : ℕ∞)) →
      minTermLen G r.input ≤ ((base + upperLen u + lowerLen u : ℕ) : ℕ∞) + ntMinLenSum G u by
    have := h r.output 0 fun p hp => by
      simpa using minTermLen_le_of_derivesDS (WKCFG.derivesDS_of_rule hr hp)
    simpa [tlBound] using this
  intro u
  induction u with
  | nil =>
    intro base h
    simpa using h ([], []) (WKCFG.derivesDS_nil_iff.mpr rfl)
  | cons x rest ih =>
    intro base h
    cases x with
    | terminal q =>
      have hrest := ih (base + q.1.length + q.2.length) fun p₂ hp₂ => by
        have hq := h (concatDS q p₂) (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨p₂, hp₂, rfl⟩)
        have hnat : base + q.1.length + q.2.length + p₂.1.length + p₂.2.length =
            base + (q.1.length + p₂.1.length) + (q.2.length + p₂.2.length) := by omega
        simpa [hnat] using hq
      have hnat : base + q.1.length + q.2.length + upperLen rest + lowerLen rest =
          base + (q.1.length + upperLen rest) + (q.2.length + lowerLen rest) := by omega
      simpa [hnat] using hrest
    | nonterminal B =>
      simp only [upperLen_cons_nonterminal, lowerLen_cons_nonterminal,
        ntMinLenSum_cons_nonterminal]
      rw [← add_assoc, add_comm (((base + upperLen rest + lowerLen rest : ℕ) : ℕ∞))
        (minTermLen G B), add_assoc]
      have hstep : ∀ (p₁ : DSString T), G.DerivesDS [.nonterminal B] p₁ →
          minTermLen G r.input ≤
            ((p₁.1.length + p₁.2.length : ℕ) : ℕ∞) +
              (((base + upperLen rest + lowerLen rest : ℕ) : ℕ∞) + ntMinLenSum G rest) := by
        intro p₁ hp₁
        have hrest := ih (base + p₁.1.length + p₁.2.length) fun p₂ hp₂ => by
          have hp := h (concatDS p₁ p₂)
            (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨p₁, p₂, hp₁, hp₂, rfl⟩)
          have hnat : base + p₁.1.length + p₁.2.length + p₂.1.length + p₂.2.length =
              base + (p₁.1.length + p₂.1.length) + (p₁.2.length + p₂.2.length) := by omega
          simpa [hnat] using hp
        have hnat : base + p₁.1.length + p₁.2.length + upperLen rest + lowerLen rest =
            (p₁.1.length + p₁.2.length) + (base + upperLen rest + lowerLen rest) := by omega
        rw [hnat, Nat.cast_add, add_assoc] at hrest
        exact hrest
      by_cases hex : ∃ p₁, G.DerivesDS [.nonterminal B] p₁
      · let S : Set ℕ :=
          { k | ∃ p₁, G.DerivesDS [.nonterminal B] p₁ ∧ p₁.1.length + p₁.2.length = k }
        have hne : S.Nonempty := by
          obtain ⟨p₁, hp₁⟩ := hex
          exact ⟨p₁.1.length + p₁.2.length, p₁, hp₁, rfl⟩
        classical
        set m := Nat.find hne
        obtain ⟨p₁, hp₁, hm⟩ := Nat.find_spec hne
        change p₁.1.length + p₁.2.length = m at hm
        have hmin_eq : minTermLen G B = (m : ℕ∞) := by
          unfold minTermLen
          apply le_antisymm
          · rw [← hm]
            exact iInf₂_le p₁ hp₁
          · apply le_iInf₂
            intro q hq
            exact Nat.cast_le.mpr (Nat.find_min' hne ⟨q, hq, rfl⟩)
        rw [hmin_eq, ← hm]
        exact hstep p₁ hp₁
      · have htop : minTermLen G B = ⊤ := by
          unfold minTermLen
          simp only [iInf_eq_top]
          intro p hp
          exact absurd ⟨p, hp⟩ hex
        rw [htop, top_add]
        exact le_top

/-- `tlBound` is monotone along direct derivations (`u ⇒ v → tlBound u ≤ tlBound v`). -/
theorem tlBound_mono_of_produces {T : Type*} {G : WKCFG T} {u v : WKWord T G.NT}
    (h : G.Produces u v) : tlBound G u ≤ tlBound G v := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨β, γ, rfl, rfl⟩ := hrw.exists_parts
  simp only [tlBound_append]
  have hsingle : tlBound G [.nonterminal r.input] = minTermLen G r.input := by
    simp [tlBound]
  rw [hsingle]
  exact add_le_add (add_le_add le_rfl (minTermLen_le_tlBound_rule hr)) le_rfl

/-- **Section 5 rule-length increment identity (`main.tex:253`)**: if `minTermLen G r.input = m`
and `tlBound G r.output = k` are finite, then `m ≤ k` and applying rule `r` increases `tlBound`
by exactly the pre-calculated rule length `k - m`. -/
theorem tlBound_produces_eq_add_ruleDelta {T : Type*} {G : WKCFG T}
    {r : ContextFreeRule (DSString T) G.NT} (hr : r ∈ G.rules) {m k : ℕ}
    (hm : minTermLen G r.input = (m : ℕ∞)) (hk : tlBound G r.output = (k : ℕ∞))
    (β γ : WKWord T G.NT) :
    m ≤ k ∧
    tlBound G (β ++ r.output ++ γ) =
      tlBound G (β ++ [.nonterminal r.input] ++ γ) + ((k - m : ℕ) : ℕ∞) := by
  have hle : m ≤ k := by
    have := minTermLen_le_tlBound_rule hr
    rw [hm, hk] at this
    exact Nat.cast_le.mp this
  refine ⟨hle, ?_⟩
  simp only [tlBound_append]
  have hsingle : tlBound G [.nonterminal r.input] = (m : ℕ∞) := by
    simp [tlBound, hm]
  rw [hk, hsingle]
  have hkm : (k : ℕ∞) = (m : ℕ∞) + ((k - m : ℕ) : ℕ∞) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hle]
  rw [hkm]
  ac_rfl

/-! ### 3. Word-start matching (WS) and Complementarity (RL) (`main.tex:188-196`) -/

/-- Concatenation of all leading terminal DS-strings occurring before the first non-terminal of
`ω` (`main.tex:189, 195`). -/
@[expose] def leadingDS {T : Type u} {N : Type v} : WKWord T N → DSString T
  | [] => ([], [])
  | .terminal p :: rest => concatDS p (leadingDS rest)
  | .nonterminal _ :: _ => ([], [])

/-- Pruning heuristic **WS** (`main.tex:188-193`): the leading upper-strand terminals of `ω` must
be a prefix of the input string `w`. -/
@[expose] def passesWS {T : Type u} {N : Type v} (w : List T) (ω : WKWord T N) : Prop :=
  (leadingDS ω).1 <+: w

/-- Computable Boolean version of pruning heuristic WS. -/
@[expose] def passesWSBool {T : Type u} {N : Type v} [DecidableEq T] (w : List T)
    (ω : WKWord T N) : Bool :=
  (leadingDS ω).1.isPrefixOf w

theorem passesWSBool_eq_true_iff {T : Type u} {N : Type v} [DecidableEq T] (w : List T)
    (ω : WKWord T N) : passesWSBool w ω = true ↔ passesWS w ω := by
  simp [passesWSBool, passesWS, List.isPrefixOf_iff_prefix]

/-- Pruning heuristic **RL** (`main.tex:194-196`): the leading upper and lower terminals of `ω`
must satisfy the complementarity relation `ρ` up to the length of the shorter strand. -/
@[expose] def passesRL {T : Type*} (G : WKCFG T) (ω : WKWord T G.NT) : Prop :=
  let p := leadingDS ω
  let m := min p.1.length p.2.length
  inWKDomain G.rho (p.1.take m, p.2.take m)

/-- Computable Boolean version of pruning heuristic RL. -/
@[expose] def passesRLBool {T : Type*} (G : WKCFG T) [DecidableRel G.rho]
    (ω : WKWord T G.NT) : Bool :=
  let p := leadingDS ω
  let m := if p.1.length ≤ p.2.length then p.1.length else p.2.length
  inWKDomainBool G.rho (p.1.take m, p.2.take m)

theorem passesRLBool_eq_true_iff {T : Type*} (G : WKCFG T) [DecidableRel G.rho]
    (ω : WKWord T G.NT) : passesRLBool G ω = true ↔ passesRL G ω := by
  unfold passesRLBool passesRL
  rw [inWKDomainBool_eq_true_iff]
  simp [Nat.min_def]

theorem leadingDS_consDS {T : Type u} {N : Type v} (p : DSString T) (ω : WKWord T N) :
    leadingDS (consDS p ω) = concatDS p (leadingDS ω) := by
  unfold consDS
  split_ifs with hp
  · rcases p with ⟨u, v⟩
    cases u <;> cases v <;> simp at hp ⊢
  · cases ω with
    | nil => simp [leadingDS]
    | cons x rest =>
      cases x with
      | terminal q => simp [leadingDS, concatDS_assoc]
      | nonterminal A => simp [leadingDS]

@[simp] theorem leadingDS_normalizeWK {T : Type u} {N : Type v} (ω : WKWord T N) :
    leadingDS (normalizeWK ω) = leadingDS ω := by
  induction ω with
  | nil => rfl
  | cons x ω ih =>
    cases x with
    | terminal p => simp [normalizeWK, leadingDS, leadingDS_consDS, ih]
    | nonterminal A => rfl

/-- The leading terminal DS-strings of `ω` remain prefixes of both strands of every DS-string
derived from `ω`. -/
theorem leadingDS_prefix_of_derivesDS {T : Type*} {G : WKCFG T} {ω : WKWord T G.NT}
    {p : DSString T} (h : G.DerivesDS ω p) :
    (leadingDS ω).1 <+: p.1 ∧ (leadingDS ω).2 <+: p.2 := by
  induction ω generalizing p with
  | nil =>
    obtain rfl := WKCFG.derivesDS_nil_iff.mp h
    exact ⟨List.nil_prefix, List.nil_prefix⟩
  | cons x rest ih =>
    cases x with
    | terminal q =>
      obtain ⟨p₂, h₂, rfl⟩ := WKCFG.derivesDS_cons_terminal_iff.mp h
      obtain ⟨h1, h2⟩ := ih h₂
      simp only [leadingDS, concatDS_fst, concatDS_snd]
      obtain ⟨t₁, ht₁⟩ := h1
      obtain ⟨t₂, ht₂⟩ := h2
      exact ⟨⟨t₁, by rw [← ht₁, List.append_assoc]⟩, ⟨t₂, by rw [← ht₂, List.append_assoc]⟩⟩
    | nonterminal A =>
      exact ⟨List.nil_prefix, List.nil_prefix⟩

/-- **Soundness of WS (`main.tex:188-193`)**: any WK-word deriving `(w, w₂)` satisfies WS. -/
theorem passesWS_of_derives_accepting {T : Type*} {G : WKCFG T} {ω : WKWord T G.NT}
    {w w₂ : List T} (hder : G.DerivesDS ω (w, w₂)) : passesWS w ω :=
  (leadingDS_prefix_of_derivesDS hder).1

private theorem inWKDomain_take {T : Type*} {ρ : T → T → Prop} {w₁ w₂ : List T}
    (h : inWKDomain ρ (w₁, w₂)) (m : ℕ) : inWKDomain ρ (w₁.take m, w₂.take m) := by
  change List.Forall₂ ρ w₁ w₂ at h
  change List.Forall₂ ρ (w₁.take m) (w₂.take m)
  induction h generalizing m with
  | nil => simp
  | cons hab _ ih =>
    cases m with
    | zero => simp
    | succ m => exact List.Forall₂.cons hab (ih m)

private theorem take_eq_of_prefix {α : Type*} {u w : List α} (h : u <+: w) {m : ℕ}
    (hm : m ≤ u.length) : w.take m = u.take m := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hm]

/-- **Soundness of RL (`main.tex:194-196`)**: any WK-word deriving a DS-string `(w₁, w₂)` in the
Watson-Crick domain satisfies `passesRL G ω`. -/
theorem passesRL_of_derives_accepting {T : Type*} {G : WKCFG T} {ω : WKWord T G.NT}
    {w₁ w₂ : List T} (hder : G.DerivesDS ω (w₁, w₂)) (hdom : inWKDomain G.rho (w₁, w₂)) :
    passesRL G ω := by
  obtain ⟨h1, h2⟩ := leadingDS_prefix_of_derivesDS hder
  set p := leadingDS ω
  set m := min p.1.length p.2.length
  have htake := inWKDomain_take hdom m
  have ht1 : w₁.take m = p.1.take m := take_eq_of_prefix h1 (Nat.min_le_left _ _)
  have ht2 : w₂.take m = p.2.take m := take_eq_of_prefix h2 (Nat.min_le_right _ _)
  unfold passesRL
  simpa only [p, m, ht1, ht2] using htake

/-! ### 4. Regular-expression matching pruning (RE, `main.tex:197-202`) -/

/-- Regular expression matching the exact literal string `u`. -/
@[expose] def ofListRegex {T : Type u} : List T → RegularExpression T
  | [] => 1
  | a :: as => .char a * ofListRegex as

/-- Wildcard regular expression `.*` matching any string over the alphabet list `α`. -/
@[expose] def anyCharRegex {T : Type u} (α : List T) : RegularExpression T :=
  (α.foldr (fun a r => RegularExpression.char a + r) 0).star

/-- Regular expression generated from a WK-word `ω` (`main.tex:197-202`): each terminal DS-string
contributes its upper strand verbatim (ignoring the lower strand) and each non-terminal becomes
the wildcard `.*` over alphabet `α`. -/
@[expose] def wkWordToRegex {T : Type u} {N : Type v} (α : List T) :
    WKWord T N → RegularExpression T
  | [] => 1
  | .terminal p :: rest => ofListRegex p.1 * wkWordToRegex α rest
  | .nonterminal _ :: rest => anyCharRegex α * wkWordToRegex α rest

@[simp] theorem wkWordToRegex_nil {T : Type u} {N : Type v} (α : List T) :
    wkWordToRegex α ([] : WKWord T N) = 1 := rfl

@[simp] theorem wkWordToRegex_cons_terminal {T : Type u} {N : Type v} (α : List T)
    (p : DSString T) (rest : WKWord T N) :
    wkWordToRegex α (.terminal p :: rest) = ofListRegex p.1 * wkWordToRegex α rest := rfl

@[simp] theorem wkWordToRegex_cons_nonterminal {T : Type u} {N : Type v} (α : List T)
    (A : N) (rest : WKWord T N) :
    wkWordToRegex α (.nonterminal A :: rest) = anyCharRegex α * wkWordToRegex α rest := rfl

/-- Pruning heuristic **RE** (`main.tex:197-202`): the input `w` matches `wkWordToRegex α ω`. -/
@[expose] def passesRE {T : Type u} {N : Type v} (α : List T) (w : List T) (ω : WKWord T N) :
    Prop :=
  w ∈ (wkWordToRegex α ω).matches'

/-- Characterization of `passesRE`. -/
theorem passesRE_iff {T : Type u} {N : Type v} {α w : List T} {ω : WKWord T N} :
    passesRE α w ω ↔ w ∈ (wkWordToRegex α ω).matches' := Iff.rfl

/-- Computable Boolean version of pruning heuristic RE via Mathlib's `RegularExpression.rmatch`. -/
@[expose] def passesREBool {T : Type u} {N : Type v} [DecidableEq T] (α : List T) (w : List T)
    (ω : WKWord T N) : Bool :=
  (wkWordToRegex α ω).rmatch w

theorem passesREBool_eq_true_iff {T : Type u} {N : Type v} [DecidableEq T] (α : List T)
    (w : List T) (ω : WKWord T N) : passesREBool α w ω = true ↔ passesRE α w ω := by
  simp [passesREBool, passesRE]

theorem mem_matches'_ofListRegex {T : Type u} (u w : List T) :
    w ∈ (ofListRegex u).matches' ↔ w = u := by
  induction u generalizing w with
  | nil =>
    simp [ofListRegex, Language.mem_one]
  | cons a u ih =>
    simp only [ofListRegex, RegularExpression.matches'_mul, RegularExpression.matches'_char,
      Language.mem_mul, ih]
    constructor
    · rintro ⟨x, hx, y, rfl, rfl⟩
      rw [Set.mem_singleton_iff.mp hx]
      rfl
    · rintro rfl
      exact ⟨[a], Set.mem_singleton _, u, rfl, rfl⟩

private theorem mem_matches'_foldr_char {T : Type u} {α : List T} {a : T} (ha : a ∈ α) :
    [a] ∈ (α.foldr (fun c r => RegularExpression.char c + r) 0).matches' := by
  induction α with
  | nil => simp at ha
  | cons c α ih =>
    simp only [List.foldr_cons, RegularExpression.matches'_add, RegularExpression.matches'_char,
      Language.mem_add]
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (ih hrest)

theorem mem_matches'_anyCharRegex {T : Type u} {α w : List T} (hw : ∀ a ∈ w, a ∈ α) :
    w ∈ (anyCharRegex α).matches' := by
  unfold anyCharRegex
  rw [RegularExpression.matches'_star]
  set L : Language T := (α.foldr (fun c r => RegularExpression.char c + r) 0).matches'
  induction w with
  | nil =>
    rw [← Language.one_add_self_mul_kstar_eq_kstar L]
    exact Or.inl (Set.mem_singleton [])
  | cons a w ih =>
    have ha : [a] ∈ L := mem_matches'_foldr_char (hw a List.mem_cons_self)
    have hrest : w ∈ L∗ := ih fun b hb => hw b (List.mem_cons_of_mem a hb)
    have hmul : [a] ++ w ∈ L * L∗ := Language.mem_mul.mpr ⟨[a], ha, w, hrest, rfl⟩
    rw [← Language.one_add_self_mul_kstar_eq_kstar L]
    exact Or.inr hmul

/-- **Soundness of RE (`main.tex:197-202`)**: if every symbol of `w` lies in `α` and `ω` derives
`(w, w₂)`, then `w` matches the regular expression `wkWordToRegex α ω`. -/
theorem passesRE_of_derives_accepting {T : Type*} {G : WKCFG T} {α w w₂ : List T}
    {ω : WKWord T G.NT} (hα : ∀ a ∈ w, a ∈ α) (hder : G.DerivesDS ω (w, w₂)) :
    passesRE α w ω := by
  unfold passesRE
  induction ω generalizing w w₂ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WKCFG.derivesDS_nil_iff.mp hder)
    simp [wkWordToRegex, Language.mem_one]
  | cons x rest ih =>
    cases x with
    | terminal q =>
      obtain ⟨⟨u₂, v₂⟩, h₂, hcat⟩ := WKCFG.derivesDS_cons_terminal_iff.mp hder
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcat
      simp only [wkWordToRegex, RegularExpression.matches'_mul, Language.mem_mul]
      exact ⟨q.1, (mem_matches'_ofListRegex q.1 q.1).mpr rfl, u₂,
        ih (fun a ha => hα a (List.mem_append_right _ ha)) h₂, rfl⟩
    | nonterminal A =>
      obtain ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, -, h₂, hcat⟩ := WKCFG.derivesDS_cons_nonterminal_iff.mp hder
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcat
      simp only [wkWordToRegex, RegularExpression.matches'_mul, Language.mem_mul]
      exact ⟨u₁, mem_matches'_anyCharRegex (fun a ha => hα a (List.mem_append_left _ ha)), u₂,
        ih (fun a ha => hα a (List.mem_append_right _ ha)) h₂, rfl⟩

/-- Concrete RE example from `main.tex:199-201`:
for `(abc, f) N₁ (d, gh) N₂ (e, i) N₃`, the generated regular expression matches `"abcxyzde"` and
`"abcde"`, while rejecting `"abde"` and `"xabcde"`. -/
theorem paper_re_example :
    let α := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'x', 'y', 'z']
    let ω : WKWord Char (Fin 3) :=
      [ .terminal (['a', 'b', 'c'], ['f']), .nonterminal 0,
        .terminal (['d'], ['g', 'h']), .nonterminal 1,
        .terminal (['e'], ['i']), .nonterminal 2 ]
    passesRE α ['a', 'b', 'c', 'x', 'y', 'z', 'd', 'e'] ω ∧
    passesRE α ['a', 'b', 'c', 'd', 'e'] ω ∧
    ¬ passesRE α ['a', 'b', 'd', 'e'] ω ∧
    ¬ passesRE α ['x', 'a', 'b', 'c', 'd', 'e'] ω := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [passesRE, wkWordToRegex, RegularExpression.matches'_mul, Language.mem_mul,
      mem_matches'_ofListRegex]
    refine ⟨['a', 'b', 'c'], rfl, ['x', 'y', 'z', 'd', 'e'], ?_, rfl⟩
    refine ⟨['x', 'y', 'z'], mem_matches'_anyCharRegex (by simp), ['d', 'e'], ?_, rfl⟩
    refine ⟨['d'], rfl, ['e'], ?_, rfl⟩
    refine ⟨[], mem_matches'_anyCharRegex (by simp), ['e'], ?_, rfl⟩
    refine ⟨['e'], rfl, [], ?_, rfl⟩
    refine ⟨[], mem_matches'_anyCharRegex (by simp), [], Set.mem_singleton [], rfl⟩
  · simp only [passesRE, wkWordToRegex, RegularExpression.matches'_mul, Language.mem_mul,
      mem_matches'_ofListRegex]
    refine ⟨['a', 'b', 'c'], rfl, ['d', 'e'], ?_, rfl⟩
    refine ⟨[], mem_matches'_anyCharRegex (by simp), ['d', 'e'], ?_, rfl⟩
    refine ⟨['d'], rfl, ['e'], ?_, rfl⟩
    refine ⟨[], mem_matches'_anyCharRegex (by simp), ['e'], ?_, rfl⟩
    refine ⟨['e'], rfl, [], ?_, rfl⟩
    refine ⟨[], mem_matches'_anyCharRegex (by simp), [], Set.mem_singleton [], rfl⟩
  · intro h
    unfold passesRE wkWordToRegex at h
    simp only [RegularExpression.matches'_mul, Language.mem_mul, mem_matches'_ofListRegex] at h
    obtain ⟨_, rfl, t, -, ht⟩ := h
    have := congrArg (fun l => l[2]?) ht
    simp at this
  · intro h
    unfold passesRE wkWordToRegex at h
    simp only [RegularExpression.matches'_mul, Language.mem_mul, mem_matches'_ofListRegex] at h
    obtain ⟨_, rfl, t, -, ht⟩ := h
    have := congrArg (fun l => l[0]?) ht
    simp at this

/-! ### 5. Combined pruning soundness and subsumption relationships (`main.tex:318`) -/

/-- Conjunction of all five pruning heuristics SL, TL, WS, RL, and RE (`main.tex:163-169`). -/
@[expose] def passesAllPruning {T : Type*} (G : WKCFG T) (α w : List T) (ω : WKWord T G.NT) :
    Prop :=
  passesSL w ω ∧ passesTL G w ω ∧ passesWS w ω ∧ passesRL G ω ∧ passesRE α w ω

/-- **Combined pruning soundness**: any WK-word `ω` from which an accepting DS-string `(w, w₂)`
can be derived passes all five pruning heuristics simultaneously. -/
theorem passesAllPruning_of_derives_accepting {T : Type*} {G : WKCFG T} {α w w₂ : List T}
    {ω : WKWord T G.NT} (hα : ∀ a ∈ w, a ∈ α) (hder : G.DerivesDS ω (w, w₂))
    (hdom : inWKDomain G.rho (w, w₂)) :
    passesAllPruning G α w ω :=
  ⟨passesSL_of_derives_accepting hder hdom,
   passesTL_of_derives_accepting hder hdom,
   passesWS_of_derives_accepting hder,
   passesRL_of_derives_accepting hder hdom,
   passesRE_of_derives_accepting hα hder⟩

/-- **Section 6.2 subsumption (`main.tex:318`)**: the RE pruning check logically implies the WS
(leading upper-strand prefix) pruning check. -/
theorem passesWS_of_passesRE {T : Type u} {N : Type v} {α w : List T} {ω : WKWord T N}
    (h : passesRE α w ω) : passesWS w ω := by
  unfold passesWS
  unfold passesRE at h
  induction ω generalizing w with
  | nil => exact List.nil_prefix
  | cons x rest ih =>
    cases x with
    | terminal q =>
      simp only [wkWordToRegex, RegularExpression.matches'_mul, Language.mem_mul] at h
      obtain ⟨u, hu, v, hv, rfl⟩ := h
      obtain rfl := (mem_matches'_ofListRegex q.1 u).mp hu
      have hrest := ih hv
      obtain ⟨t, ht⟩ := hrest
      simp only [leadingDS, concatDS_fst]
      exact ⟨t, by rw [← ht, List.append_assoc]⟩
    | nonterminal A =>
      exact List.nil_prefix

/-- **Section 6.2 partial backup of SL by TL (`main.tex:318`)**: if one strand strictly exceeds
`|w|` while the other strand has length at least `|w|`, then TL also prunes the node. -/
theorem not_passesTL_of_not_passesSL_and_ge {T : Type*} {G : WKCFG T} {w : List T}
    {ω : WKWord T G.NT}
    (h : (upperLen ω > w.length ∧ lowerLen ω ≥ w.length) ∨
      (lowerLen ω > w.length ∧ upperLen ω ≥ w.length)) :
    ¬ passesTL G w ω := by
  intro htl
  unfold passesTL tlBound at htl
  have h1 : ((upperLen ω + lowerLen ω : ℕ) : ℕ∞) ≤ ((2 * w.length : ℕ) : ℕ∞) :=
    le_trans le_self_add htl
  have h2 : upperLen ω + lowerLen ω ≤ 2 * w.length := Nat.cast_le.mp h1
  omega

/-- **Strict separation between SL and TL (`main.tex:318`)**: TL does not always subsume SL; a
terminal WK-word with `|upper| = 4 > 3 = |w|` and `|lower| = 0` passes TL (`4 ≤ 6`) yet is
pruned by SL. -/
theorem exists_passesTL_and_not_passesSL {T : Type*} (G : WKCFG T) (a : T) :
    let w : List T := [a, a, a]
    let ω : WKWord T G.NT := [.terminal ([a, a, a, a], [])]
    passesTL G w ω ∧ ¬ passesSL w ω := by
  refine ⟨?_, ?_⟩
  · simp only [passesTL, tlBound, upperLen_cons_terminal, upperLen_nil, lowerLen_cons_terminal,
      lowerLen_nil, ntMinLenSum_cons_terminal, ntMinLenSum_nil, add_zero, List.length_cons,
      List.length_nil]
    decide
  · simp [passesSL]

/-! ### 6. Termination finiteness for `λ`-free grammars (`main.tex:184-186`) -/

private theorem totalLen_pos_of_derivesIn_of_isLambdaFree {T : Type*} {G : WKCFG T}
    (hlf : G.IsLambdaFree) :
    ∀ k (A : G.NT) (ds : List (DSString T)),
      G.DerivesIn k [.nonterminal A] (ds.map .terminal) →
      1 ≤ (flattenDS ds).1.length + (flattenDS ds).2.length := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro A ds h
    generalize ht : ds.map Symbol.terminal = t at h
    cases h with
    | refl =>
      obtain ⟨p, -, hp⟩ := List.map_eq_singleton_iff.mp ht
      cases hp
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
      obtain ⟨rfl, rfl, hA⟩ := hparts
      simp only [List.nil_append, List.append_nil] at hrest
      have hnotlam := WKCFG.isLambdaFree_iff.mp hlf r hr
      rw [WKCFG.isLambdaRule_iff] at hnotlam
      have hder : G.DerivesDS r.output (flattenDS ds) :=
        WKCFG.derivesDS_iff.mpr ⟨ds, WKCFG.derivesIn_iff_derives.mp ⟨k', hrest⟩, rfl⟩
      by_cases hu : upperLen r.output ≠ 0
      · have := upperLen_le_of_derivesDS hder; omega
      · by_cases hl : lowerLen r.output ≠ 0
        · have := lowerLen_le_of_derivesDS hder; omega
        · have hnt : ntCount r.output ≠ 0 := by
            intro h0; exact hnotlam ⟨by omega, by omega, h0⟩
          have hmem : ∃ B : G.NT, Symbol.nonterminal B ∈ r.output := by
            have hne : ntList r.output ≠ [] := by
              intro hnil; exact hnt (ntCount_eq_zero_iff.mpr hnil)
            obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil (ntList r.output) hne
            have hmem' : ∀ (u : WKWord T G.NT), B ∈ ntList u → Symbol.nonterminal B ∈ u := by
              intro u
              induction u with
              | nil => simp
              | cons x xs ihu =>
                cases x with
                | terminal p => intro hm; exact List.mem_cons_of_mem _ (ihu hm)
                | nonterminal C =>
                  simp only [ntList_cons_nonterminal, List.mem_cons]
                  rintro (rfl | hm)
                  · exact Or.inl rfl
                  · exact Or.inr (ihu hm)
            exact ⟨B, hmem' r.output hB⟩
          obtain ⟨B, hB⟩ := hmem
          obtain ⟨u₁, u₂, hu_eq⟩ := List.append_of_mem hB
          rw [hu_eq] at hrest
          have hrest' : G.DerivesIn k' (u₁ ++ ([.nonterminal B] ++ u₂)) (ds.map .terminal) := by
            simpa [List.append_assoc] using hrest
          obtain ⟨k₁, k₂, x₁, y₁, hk12, -, hy₁, hxy₁⟩ := hrest'.append_split
          obtain ⟨ds₁, ds₂₃, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy₁
          obtain ⟨k₂', k₃, x₂, y₂, hk23, hx₂, -, hxy₂⟩ := hy₁.append_split
          obtain ⟨ds₂, ds₃, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy₂
          have hBpos := ihk k₂' (by omega) B ds₂ hx₂
          simp only [flattenDS_append, concatDS_fst, concatDS_snd, List.length_append]
          omega

/-- **Positive minimum terminal length (`main.tex:184`)**: in any `λ`-free WK-CFG, every
non-terminal has minimum terminal length at least `1` (or `⊤` if unproductive). -/
theorem one_le_minTermLen_of_isLambdaFree {T : Type*} {G : WKCFG T} (hlf : G.IsLambdaFree)
    (A : G.NT) : (1 : ℕ∞) ≤ minTermLen G A := by
  unfold minTermLen
  apply le_iInf₂
  intro p hp
  obtain ⟨ds, hder, rfl⟩ := WKCFG.derivesDS_iff.mp hp
  obtain ⟨k, hk⟩ := WKCFG.derivesIn_iff_derives.mpr hder
  exact Nat.cast_le.mpr (totalLen_pos_of_derivesIn_of_isLambdaFree hlf k A ds hk)

private theorem length_le_two_mul_ntCount_aux {T : Type u} {N : Type v} {ω : WKWord T N}
    (hnorm : IsNormalized ω) :
    ω.length ≤ 2 * ntCount ω + 1 ∧
      ∀ A rest, ω = .nonterminal A :: rest → ω.length ≤ 2 * ntCount ω := by
  induction hnorm with
  | nil => exact ⟨by simp, fun _ _ h => nomatch h⟩
  | nonterminal A _ ih =>
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, ntCount_cons_nonterminal]
      omega
    · intro A' rest h
      simp only [List.length_cons, ntCount_cons_nonterminal]
      omega
  | terminal_nil p _ => exact ⟨by simp, fun _ _ h => nomatch h⟩
  | terminal_nonterminal p A _ _ ih =>
    have hnt := ih.2 A _ rfl
    refine ⟨?_, fun _ _ h => nomatch h⟩
    simp only [List.length_cons, ntCount_cons_terminal, ntCount_cons_nonterminal] at hnt ⊢
    omega

private theorem length_le_two_mul_ntCount_add_one {T : Type u} {N : Type v} {ω : WKWord T N}
    (hnorm : IsNormalized ω) : ω.length ≤ 2 * ntCount ω + 1 :=
  (length_le_two_mul_ntCount_aux hnorm).1

private theorem le_ntMinLenSum_of_one_le {T : Type*} {G : WKCFG T}
    (h1 : ∀ A : G.NT, (1 : ℕ∞) ≤ minTermLen G A) (ω : WKWord T G.NT) :
    (ntCount ω : ℕ∞) ≤ ntMinLenSum G ω := by
  induction ω with
  | nil => simp
  | cons x rest ih =>
    cases x with
    | terminal p => simpa using ih
    | nonterminal A =>
      simp only [ntCount_cons_nonterminal, Nat.cast_add, Nat.cast_one,
        ntMinLenSum_cons_nonterminal]
      rw [add_comm]
      exact add_le_add (h1 A) ih

private theorem mem_terminal_len_le {T : Type u} {N : Type v} {ω : WKWord T N} {p : DSString T}
    (hmem : Symbol.terminal p ∈ ω) : p.1.length ≤ upperLen ω ∧ p.2.length ≤ lowerLen ω := by
  induction ω with
  | nil => simp at hmem
  | cons x rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp
    · obtain ⟨h1, h2⟩ := ih hrest
      cases x <;> simp <;> omega

private theorem finite_list_length_le {α : Type*} {S : Set α} (hS : S.Finite) (M : ℕ) :
    { l : List α | l.length ≤ M ∧ ∀ a ∈ l, a ∈ S }.Finite := by
  induction M with
  | zero =>
    refine (Set.finite_singleton ([] : List α)).subset ?_
    rintro l ⟨hlen, -⟩
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
  | succ M ih =>
    have hcons : (Set.image2 List.cons S { l : List α | l.length ≤ M ∧ ∀ a ∈ l, a ∈ S }).Finite :=
      Set.Finite.image2 List.cons hS ih
    refine ((Set.finite_singleton ([] : List α)).union hcons).subset ?_
    rintro (_ | ⟨a, l⟩) ⟨hlen, hmem⟩
    · exact Or.inl rfl
    · right
      refine ⟨a, hmem a List.mem_cons_self, l, ⟨?_, fun b hb => hmem b (List.mem_cons_of_mem a hb)⟩,
        rfl⟩
      simp only [List.length_cons] at hlen
      omega

/-- **Termination finiteness theorem (`main.tex:184`)**: when `T` and `G.NT` are finite and `G` is
`λ`-free, the set of all normalized WK-words passing the TL pruning constraint is finite. Hence
any visited-set state-space search with TL pruning terminates on all inputs. -/
theorem finite_normalized_passesTL_of_isLambdaFree {T : Type*} (G : WKCFG T)
    [Finite T] [Finite G.NT] (hlf : G.IsLambdaFree) (w : List T) :
    { ω : WKWord T G.NT | IsNormalized ω ∧ passesTL G w ω }.Finite := by
  let M := 2 * w.length
  have h1 : ∀ A : G.NT, (1 : ℕ∞) ≤ minTermLen G A := one_le_minTermLen_of_isLambdaFree hlf
  -- The finite alphabet of bounded WK-letters: either a non-terminal or a DS-string of length ≤ M.
  have hlistT : { u : List T | u.length ≤ M }.Finite := by
    have := finite_list_length_le (S := (Set.univ : Set T)) Set.finite_univ M
    exact this.subset fun u hu => ⟨hu, fun _ _ => trivial⟩
  have hds : { p : DSString T | p.1.length ≤ M ∧ p.2.length ≤ M }.Finite :=
    (hlistT.prod hlistT).subset fun p hp => ⟨hp.1, hp.2⟩
  let Letters : Set (WKLetter T G.NT) :=
    (Symbol.nonterminal '' (Set.univ : Set G.NT)) ∪
    (Symbol.terminal '' { p : DSString T | p.1.length ≤ M ∧ p.2.length ≤ M })
  have hLetters : Letters.Finite :=
    (Set.finite_univ.image Symbol.nonterminal).union (hds.image Symbol.terminal)
  have hWords := finite_list_length_le hLetters (2 * M + 1)
  refine hWords.subset ?_
  rintro ω ⟨hnorm, htl⟩
  unfold passesTL tlBound at htl
  have hsum_le : upperLen ω + lowerLen ω + ntCount ω ≤ M := by
    have hle : ((upperLen ω + lowerLen ω + ntCount ω : ℕ) : ℕ∞) ≤ (M : ℕ∞) := by
      rw [Nat.cast_add]
      exact le_trans (add_le_add le_rfl (le_ntMinLenSum_of_one_le h1 ω)) htl
    exact Nat.cast_le.mp hle
  have hlen : ω.length ≤ 2 * M + 1 :=
    le_trans (length_le_two_mul_ntCount_add_one hnorm) (by omega)
  refine ⟨hlen, ?_⟩
  intro x hx
  cases x with
  | nonterminal A => exact Or.inl ⟨A, trivial, rfl⟩
  | terminal p =>
    obtain ⟨hu, hl⟩ := mem_terminal_len_le hx
    exact Or.inr ⟨p, ⟨by omega, by omega⟩, rfl⟩

/-- Concrete grammar with a `λ`-rule (`S → S A | (a, a)`, `A → (λ, λ)`) illustrating why TL does
not guarantee termination when `λ`-rules are present (`main.tex:186`). -/
abbrev lambdaLoopGrammar : WKCFG Char where
  cfg :=
    { NT := Bool
      initial := true
      rules :=
        { ⟨true, [.nonterminal true, .nonterminal false]⟩,
          ⟨true, [.terminal (['a'], ['a'])]⟩,
          ⟨false, [.terminal ([], [])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- **Non-finiteness with `λ`-rules (`main.tex:186`)**: for `lambdaLoopGrammar` (which contains
the `λ`-rule `A → (λ, λ)`), infinitely many distinct normalized WK-words are reachable from `[S]`
via leftmost merged derivations and satisfy the TL bound for input `"a"`. -/
theorem infinite_reachable_passesTL_with_lambda_rule :
    { ω : WKWord Char lambdaLoopGrammar.NT |
      lambdaLoopGrammar.DerivesLeftmostMerged [.nonterminal lambdaLoopGrammar.initial] ω ∧
      IsNormalized ω ∧ passesTL lambdaLoopGrammar ['a'] ω }.Infinite := by
  let f : ℕ → WKWord Char lambdaLoopGrammar.NT :=
    fun k => .nonterminal true :: List.replicate k (.nonterminal false)
  have hinj : Function.Injective f := by
    intro k₁ k₂ h
    have := congrArg List.length h
    simp only [f, List.length_cons, List.length_replicate, Nat.add_right_cancel_iff] at this
    exact this
  have hminF : minTermLen lambdaLoopGrammar false = 0 := by
    apply le_antisymm _ (OrderBot.bot_le _)
    have hder : lambdaLoopGrammar.DerivesDS [.nonterminal false] ([], []) :=
      WKCFG.derivesDS_of_rule (G := lambdaLoopGrammar) (r := ⟨false, [.terminal ([], [])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    simpa using minTermLen_le_of_derivesDS hder
  have hminT : minTermLen lambdaLoopGrammar true ≤ 2 := by
    have hder : lambdaLoopGrammar.DerivesDS [.nonterminal true] (['a'], ['a']) :=
      WKCFG.derivesDS_of_rule (G := lambdaLoopGrammar) (r := ⟨true, [.terminal (['a'], ['a'])]⟩)
        (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
    simpa using minTermLen_le_of_derivesDS hder
  have hmem : ∀ k, f k ∈ { ω |
      lambdaLoopGrammar.DerivesLeftmostMerged [.nonterminal lambdaLoopGrammar.initial] ω ∧
      IsNormalized ω ∧ passesTL lambdaLoopGrammar ['a'] ω } := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · induction k with
      | zero => exact .refl
      | succ k ih =>
        apply ih.tail
        rw [producesLeftmostMerged_iff]
        refine ⟨f (k + 1), ?_, ?_⟩
        · rw [producesLeftmost_iff]
          refine ⟨[], ⟨true, [.nonterminal true, .nonterminal false]⟩,
            List.replicate k (.nonterminal false), by simp [WKCFG.rules_mk, lambdaLoopGrammar], rfl,
            ?_⟩
          simp [f, List.replicate_succ]
        · have hnorm : IsNormalized (f (k + 1)) := by
            have aux : ∀ m, IsNormalized (List.replicate m (.nonterminal false) :
                WKWord Char lambdaLoopGrammar.NT) := by
              intro m; induction m with
              | zero => exact .nil
              | succ m ihm => exact .nonterminal _ ihm
            exact .nonterminal _ (aux (k + 1))
          exact (normalizeWK_eq_self_of_isNormalized hnorm).symm
    · have aux : ∀ m, IsNormalized (List.replicate m (.nonterminal false) :
          WKWord Char lambdaLoopGrammar.NT) := by
        intro m; induction m with
        | zero => exact .nil
        | succ m ihm => exact .nonterminal _ ihm
      exact .nonterminal _ (aux k)
    · have hzero_rep : ∀ m,
          upperLen (List.replicate m (.nonterminal false) : WKWord Char lambdaLoopGrammar.NT) = 0 ∧
          lowerLen (List.replicate m (.nonterminal false) : WKWord Char lambdaLoopGrammar.NT) = 0 ∧
          ntMinLenSum lambdaLoopGrammar (List.replicate m (.nonterminal false)) = 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          simp only [List.replicate_succ, upperLen_cons_nonterminal, lowerLen_cons_nonterminal,
            ntMinLenSum_cons_nonterminal, ihm.1, ihm.2.1, ihm.2.2, hminF, add_zero, and_self]
      obtain ⟨hu, hl, hnt⟩ := hzero_rep k
      simp only [passesTL, tlBound, f, upperLen_cons_nonterminal, lowerLen_cons_nonterminal,
        ntMinLenSum_cons_nonterminal, hu, hl, hnt, add_zero, Nat.cast_zero, zero_add,
        List.length_singleton, Nat.mul_one]
      exact hminT
  exact Set.infinite_of_injective_forall_mem hinj hmem

end Papers.arxiv_2209_03655

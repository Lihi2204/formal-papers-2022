module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.OBDD
import Mathlib.Tactic.Linarith

/-!
# Generic OBDD Proof Lifting and Lemma 22 (Dual-Rail Encoding)

This module formalizes:
- `RefutableInSize`: existence of a resolution refutation of length at most `s`.
- `obddRefutation_map_of_transform`: generic size-preserving lifting of `OBDD(∧, weakening)`
  refutations across semantic diagram transformations.
- **Lemma 22** (`dualRail`, `lemma22_dualRail_resolution`, `collapseDual`,
  `lemma22_dualRail_obdd`): dual-rail encoding reducing negative width to `≤ 2` (with resolution
  size `≤ 3 * s`) while preserving `π`-OBDD refutation size via edge-shortcutting.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms

/-- Existence of a resolution refutation of `φ` of size (number of clauses) at most `s`. -/
@[expose] def RefutableInSize {V : Type*} [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls : List (Clause V), φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s

/-! ### Part 1: Generic OBDD Proof Transformation Lemma -/

section OBDDTransform

/-- If a diagram transformation `F` preserves `IsOBDD`, does not increase diagram size, respects
semantic conjunction and implication via a pullback `g : (V → Bool) → (V' → Bool)`, and maps
every axiom of `φ'` either to a tautology or to a clause of `φ`, then any `rank'`-OBDD
refutation of `φ'` transforms into a `rank`-OBDD refutation of `φ` of no greater size. -/
theorem obddRefutation_map_of_transform {V V' : Type*}
    {rank' : V' → ℕ} {rank : V → ℕ} {φ' : CNF V'} {φ : CNF V}
    (F : BranchingProgram V' Bool → BranchingProgram V Bool)
    (g : (V → Bool) → (V' → Bool))
    (hord : ∀ D, IsOBDD rank' D → IsOBDD rank (F D))
    (hsize : ∀ D, (F D).size ≤ D.size)
    (heval : ∀ D x, (F D).eval x = D.eval (g x))
    (hax : ∀ c' ∈ φ', (∀ x, c'.eval (g x) = true) ∨ ∃ c ∈ φ, ∀ x, c'.eval (g x) = c.eval x)
    {ds' : List (BranchingProgram V' Bool)}
    (href : IsOBDDRefutation rank' φ' ds') :
    ∃ ds : List (BranchingProgram V Bool),
      IsOBDDRefutation rank φ ds ∧ obddProofSize ds ≤ obddProofSize ds' := by
  classical
  have hproof : ∀ ls' : List (BranchingProgram V' Bool),
      IsOBDDProof rank' φ' ls' →
      ∃ ls : List (BranchingProgram V Bool),
        IsOBDDProof rank φ ls ∧
        obddProofSize ls ≤ obddProofSize ls' ∧
        ∀ D ∈ ls', (∃ x, (F D).eval x = false) → F D ∈ ls := by
    intro ls' hp'
    induction hp' with
    | nil => exact ⟨[], .nil, le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | @axiomClause rest D c' _ hD hc' hDeval ih =>
      obtain ⟨ls, hls, hsz, hmem⟩ := ih
      by_cases htaut : ∀ x, (F D).eval x = true
      · refine ⟨ls, hls, hsz.trans (by simp), fun E hE hnf => ?_⟩
        rcases List.mem_cons.1 hE with rfl | hEr
        · obtain ⟨x, hx⟩ := hnf
          rw [htaut x] at hx; exact Bool.noConfusion hx
        · exact hmem E hEr hnf
      · have hc_nontaut : ¬ ∀ x, c'.eval (g x) = true := fun h =>
          htaut fun x => by rw [heval D x, hDeval (g x), h x]
        rcases hax c' hc' with ht | ⟨c, hc, hceq⟩
        · exact (hc_nontaut ht).elim
        · refine ⟨F D :: ls, hls.axiomClause (hord D hD) hc
            (fun x => by rw [heval D x, hDeval (g x), hceq x]), ?_, fun E hE hnf => ?_⟩
          · simp only [obddProofSize_cons]
            exact Nat.add_le_add (hsize D) hsz
          · rcases List.mem_cons.1 hE with rfl | hEr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hmem E hEr hnf)
    | @conj rest D D₁ D₂ _ hD h₁ h₂ hDeval ih =>
      obtain ⟨ls, hls, hsz, hmem⟩ := ih
      by_cases htaut : ∀ x, (F D).eval x = true
      · refine ⟨ls, hls, hsz.trans (by simp), fun E hE hnf => ?_⟩
        rcases List.mem_cons.1 hE with rfl | hEr
        · obtain ⟨x, hx⟩ := hnf
          rw [htaut x] at hx; exact Bool.noConfusion hx
        · exact hmem E hEr hnf
      · have hFD_eq : ∀ x, (F D).eval x = ((F D₁).eval x && (F D₂).eval x) := fun x => by
          rw [heval D x, heval D₁ x, heval D₂ x, hDeval (g x)]
        by_cases h1t : ∀ x, (F D₁).eval x = true
        · have h2nf : ∃ x, (F D₂).eval x = false := by
            by_contra hall
            push Not at hall
            exact htaut fun x => by
              rw [hFD_eq x, h1t x, Bool.true_and]
              cases h2 : (F D₂).eval x with
              | true => rfl
              | false => exact (hall x h2).elim
          refine ⟨F D :: ls, hls.weaken (hord D hD) (hmem D₂ h₂ h2nf)
            (fun x hx => by rw [hFD_eq x, h1t x, hx]; rfl), ?_, fun E hE hnf => ?_⟩
          · simp only [obddProofSize_cons]
            exact Nat.add_le_add (hsize D) hsz
          · rcases List.mem_cons.1 hE with rfl | hEr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hmem E hEr hnf)
        · by_cases h2t : ∀ x, (F D₂).eval x = true
          · have h1nf : ∃ x, (F D₁).eval x = false := by
              by_contra hall; push Not at hall
              exact h1t fun x => by
                cases h1 : (F D₁).eval x with
                | true => rfl
                | false => exact (hall x h1).elim
            refine ⟨F D :: ls, hls.weaken (hord D hD) (hmem D₁ h₁ h1nf)
              (fun x hx => by rw [hFD_eq x, h2t x, hx]; rfl), ?_, fun E hE hnf => ?_⟩
            · simp only [obddProofSize_cons]
              exact Nat.add_le_add (hsize D) hsz
            · rcases List.mem_cons.1 hE with rfl | hEr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hmem E hEr hnf)
          · have h1nf : ∃ x, (F D₁).eval x = false := by
              by_contra hall; push Not at hall
              exact h1t fun x => by
                cases h1 : (F D₁).eval x with
                | true => rfl
                | false => exact (hall x h1).elim
            have h2nf : ∃ x, (F D₂).eval x = false := by
              by_contra hall; push Not at hall
              exact h2t fun x => by
                cases h2 : (F D₂).eval x with
                | true => rfl
                | false => exact (hall x h2).elim
            refine ⟨F D :: ls, hls.conj (hord D hD) (hmem D₁ h₁ h1nf) (hmem D₂ h₂ h2nf) hFD_eq,
              ?_, fun E hE hnf => ?_⟩
            · simp only [obddProofSize_cons]
              exact Nat.add_le_add (hsize D) hsz
            · rcases List.mem_cons.1 hE with rfl | hEr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hmem E hEr hnf)
    | @weaken rest D D₁ _ hD h₁ himp ih =>
      obtain ⟨ls, hls, hsz, hmem⟩ := ih
      by_cases htaut : ∀ x, (F D).eval x = true
      · refine ⟨ls, hls, hsz.trans (by simp), fun E hE hnf => ?_⟩
        rcases List.mem_cons.1 hE with rfl | hEr
        · obtain ⟨x, hx⟩ := hnf
          rw [htaut x] at hx; exact Bool.noConfusion hx
        · exact hmem E hEr hnf
      · have h1nf : ∃ x, (F D₁).eval x = false := by
          by_contra hall; push Not at hall
          exact htaut fun x => by
            rw [heval D x]
            apply himp (g x)
            rw [← heval D₁ x]
            cases h1 : (F D₁).eval x with
            | true => rfl
            | false => exact (hall x h1).elim
        refine ⟨F D :: ls, hls.weaken (hord D hD) (hmem D₁ h₁ h1nf)
          (fun x hx => by rw [heval D x]; exact himp (g x) (by rwa [← heval D₁ x])),
          ?_, fun E hE hnf => ?_⟩
        · simp only [obddProofSize_cons]
          exact Nat.add_le_add (hsize D) hsz
        · rcases List.mem_cons.1 hE with rfl | hEr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem E hEr hnf)
  obtain ⟨ls, hls, hsz, hmem⟩ := hproof ds' href.1
  obtain ⟨Dbot, hDbot_mem, hDbot_eval⟩ := href.2
  have hbot_eval : ∀ x, (F Dbot).eval x = false := fun x => by
    rw [heval Dbot x, hDbot_eval (g x)]
  refine ⟨ls, ⟨hls, F Dbot, hmem Dbot hDbot_mem ⟨fun _ => false, hbot_eval _⟩, hbot_eval⟩, hsz⟩

end OBDDTransform

/-! ### Part 2: Lemma 22 (Dual-Rail Encoding and Edge-Shortcutting) -/

section DualRail

/-- Map a single literal `(v, b)` to its positive dual-rail literal: `(2 * v, true)` for positive
literals and `(2 * v + 1, true)` for negative literals. -/
@[expose] def dualLit (l : Literal ℕ) : Literal ℕ :=
  (if l.2 then 2 * l.1 else 2 * l.1 + 1, true)

/-- Convert a clause `c` into a purely positive dual-rail clause (0 negative literals). -/
@[expose] def dualClause (c : Clause ℕ) : Clause ℕ :=
  c.map dualLit

theorem dualClause_eq (c : Clause ℕ) : dualClause c = c.map dualLit := rfl

/-- Dual-rail axioms for variable `v`: `x_{2v} ∨ x_{2v+1}` and `¬x_{2v} ∨ ¬x_{2v+1}`. -/
@[expose] def dualAxioms (N : ℕ) : CNF ℕ :=
  (List.range N).flatMap fun v =>
    [[(2 * v, true), (2 * v + 1, true)], [(2 * v, false), (2 * v + 1, false)]]

theorem dualAxioms_eq (N : ℕ) :
    dualAxioms N = (List.range N).flatMap fun v =>
      [[(2 * v, true), (2 * v + 1, true)], [(2 * v, false), (2 * v + 1, false)]] := rfl

/-- **Lemma 22 transformation**: `dualRail N φ` replaces every clause `c ∈ φ` with `dualClause c`
and appends the dual-rail axioms for all `v < N`. Every clause has negative width `≤ 2`. -/
@[expose] def dualRail (N : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ.map dualClause ++ dualAxioms N

theorem dualRail_eq (N : ℕ) (φ : CNF ℕ) : dualRail N φ = φ.map dualClause ++ dualAxioms N := rfl

/-- Pullback assignment `subDual α`: `x_{2v} = α v` and `x_{2v+1} = ¬ α v`. -/
@[expose] def subDual (α : ℕ → Bool) (w : ℕ) : Bool :=
  if w % 2 = 0 then α (w / 2) else !(α (w / 2))

/-- Lifted variable ordering `dualRank π`: places `2 * v` immediately before `2 * v + 1` in the
order induced by `π`. -/
@[expose] def dualRank (π : ℕ → ℕ) (w : ℕ) : ℕ :=
  2 * π (w / 2) + w % 2

theorem dualRank_eq (π : ℕ → ℕ) (w : ℕ) : dualRank π w = 2 * π (w / 2) + w % 2 := rfl

theorem dualClause_negWidth (c : Clause ℕ) : clauseNegWidth (dualClause c) = 0 := by
  rw [clauseNegWidth_eq]
  unfold dualClause dualLit
  simp

theorem dualRail_negWidth_le (N : ℕ) (φ : CNF ℕ) :
    ∀ c ∈ dualRail N φ, clauseNegWidth c ≤ 2 := by
  intro c hc
  rcases List.mem_append.1 hc with h1 | h2
  · obtain ⟨c₀, _, rfl⟩ := List.mem_map.1 h1
    rw [dualClause_negWidth]; omega
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [clauseNegWidth_eq]

theorem dualRail_vars_lt {N : ℕ} {φ : CNF ℕ} (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < N) :
    ∀ c ∈ dualRail N φ, ∀ l ∈ c, l.1 < 2 * N := by
  intro c hc l hl
  rcases List.mem_append.1 hc with h1 | h2
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h1
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    have hlt := hvars c₀ hc₀ l₀ hl₀
    unfold dualLit; cases l₀.2 <;> simp <;> omega
  · obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.1 h2
    have hvlt : v < N := List.mem_range.1 hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcv
    rcases hcv with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl <;> omega

theorem dualClause_eval_subDual (c : Clause ℕ) (α : ℕ → Bool) :
    (dualClause c).eval (subDual α) = c.eval α := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    have hl : (dualLit l).eval (subDual α) = l.eval α := by
      cases l with
      | mk v b =>
        cases b with
        | true => simp [dualLit, Literal.eval, subDual]
        | false =>
          have hdiv : (2 * v + 1) / 2 = v := by omega
          have hmod : (2 * v + 1) % 2 = 1 := by omega
          simp [dualLit, Literal.eval, subDual, hdiv, hmod]
    simpa [dualClause, Clause.eval, List.any_cons] using congrArg₂ (· || ·) hl ih

private theorem isProof_vars_lt {N : ℕ} {φ : CNF ℕ} (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < N)
    {ls : List (Clause ℕ)} (hp : φ.IsProof ls) :
    ∀ c ∈ ls, ∀ l ∈ c, l.1 < N := by
  induction hp with
  | nil => intro _ h; exact (List.not_mem_nil h).elim
  | mem _ hc ih =>
    intro c hcm l hl
    rcases List.mem_cons.1 hcm with rfl | hrest
    · exact hvars c hc l hl
    · exact ih c hrest l hl
  | resolvent v _ h₁ h₂ _ _ ih =>
    intro c hcm l hl
    rcases List.mem_cons.1 hcm with rfl | hrest
    · simp only [Clause.resolvent, List.mem_append, List.mem_filter] at hl
      rcases hl with ⟨hl₁, _⟩ | ⟨hl₂, _⟩
      · exact ih _ h₁ l hl₁
      · exact ih _ h₂ l hl₂
    · exact ih c hrest l hl

private theorem clauseNegWidth_of_all_pos {c : Clause ℕ} (h : ∀ l ∈ c, l.2 = true) :
    clauseNegWidth c = 0 := by
  rw [clauseNegWidth_eq]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  have hf := List.mem_filter.1 (List.mem_toFinset.1 hl)
  have hpos := h l hf.1
  simp [hpos] at hf

private theorem clauseNegWidth_le_one_of_single_neg {c : Clause ℕ} {v : ℕ}
    (h : ∀ l ∈ c, l.2 = true ∨ l = (v, false)) :
    clauseNegWidth c ≤ 1 := by
  rw [clauseNegWidth_eq]
  have hsub : (c.filter fun l => !l.2).toFinset ⊆ {(v, false)} := by
    intro l hl
    have hf := List.mem_filter.1 (List.mem_toFinset.1 hl)
    rcases h l hf.1 with hpos | rfl
    · simp [hpos] at hf
    · exact Finset.mem_singleton_self _
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Lemma 22 (Resolution upper bound)**: Any resolution refutation of `φ` of size `s` lifts to
a resolution refutation of `dualRail N φ` of size `≤ 3 * s` and negative width `≤ 2`. -/
theorem lemma22_dualRail_resolution {N s : ℕ} {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < N)
    (href : RefutableInSize φ s) :
    RefutableInSizeAndNegWidth (dualRail N φ) (3 * s) 2 := by
  obtain ⟨ls, hp, hnil, hlen⟩ := href
  obtain ⟨ls₀, hp₀, hlen₀, hnt₀_pair, hsub₀⟩ := exists_nontaut_isProof hp
  have hnt₀ : ∀ c ∈ ls₀, ¬ ClauseIsTaut c := fun c hc => (hnt₀_pair c hc).1
  have hnil₀ : [] ∈ ls₀ := by
    obtain ⟨c', hc', hsub⟩ := hsub₀ [] hnil (by simp [clauseIsTaut_iff])
    have hc'_nil : c' = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      List.not_mem_nil (hsub l hl)
    exact hc'_nil ▸ hc'
  have hvars₀ := isProof_vars_lt hvars hp₀
  have hsim : ∀ (ms : List (Clause ℕ)), φ.IsProof ms →
      (∀ c ∈ ms, ¬ ClauseIsTaut c) →
      (∀ c ∈ ms, ∀ l ∈ c, l.1 < N) →
      ∃ ms' : List (Clause ℕ),
        (dualRail N φ).IsProof ms' ∧
        ms'.length ≤ 3 * ms.length ∧
        (∀ c' ∈ ms', clauseNegWidth c' ≤ 2) ∧
        (∀ c ∈ ms, ∃ d ∈ ms', (∀ l ∈ d, l ∈ dualClause c)) := by
    intro ms hpm
    induction hpm with
    | nil =>
      intro _ _
      exact ⟨[], .nil, by simp, fun _ h => (List.not_mem_nil h).elim,
        fun _ h => (List.not_mem_nil h).elim⟩
    | @mem rest c _ hc ih =>
      intro hnt hvm
      obtain ⟨ms', hp', hlen', hnw', hcov'⟩ :=
        ih (fun e he => hnt e (List.mem_cons_of_mem _ he))
          (fun e he => hvm e (List.mem_cons_of_mem _ he))
      have hmem_ax : dualClause c ∈ dualRail N φ :=
        List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      refine ⟨dualClause c :: ms', .mem hp' hmem_ax, by simp; omega, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | her
        · rw [dualClause_negWidth]; omega
        · exact hnw' e her
      · intro e he
        rcases List.mem_cons.1 he with rfl | her
        · exact ⟨dualClause e, List.mem_cons_self, fun _ h => h⟩
        · obtain ⟨d, hdm, hds⟩ := hcov' e her
          exact ⟨d, List.mem_cons_of_mem _ hdm, hds⟩
    | @resolvent rest c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
      intro hnt hvm
      obtain ⟨ms', hp', hlen', hnw', hcov'⟩ :=
        ih (fun e he => hnt e (List.mem_cons_of_mem _ he))
          (fun e he => hvm e (List.mem_cons_of_mem _ he))
      obtain ⟨d₁, hd₁m, hd₁s⟩ := hcov' c₁ h₁
      obtain ⟨d₂, hd₂m, hd₂s⟩ := hcov' c₂ h₂
      set r := c₁.resolvent c₂ v
      have hvlt : v < N := hvm c₁ (List.mem_cons_of_mem _ h₁) (v, true) hv₁
      have hlit_d₁ : ∀ l ∈ d₁, l ≠ (2 * v, true) → l ∈ dualClause r := by
        intro l hl hne
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 (hd₁s l hl)
        refine List.mem_map.2 ⟨l₀, List.mem_append_left _ (List.mem_filter.2 ⟨hl₀, ?_⟩), rfl⟩
        simp only [decide_eq_true_eq]
        intro heq; apply hne; rw [heq]; rfl
      have hlit_d₂ : ∀ l ∈ d₂, l ≠ (2 * v + 1, true) → l ∈ dualClause r := by
        intro l hl hne
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 (hd₂s l hl)
        refine List.mem_map.2 ⟨l₀, List.mem_append_right _ (List.mem_filter.2 ⟨hl₀, ?_⟩), rfl⟩
        simp only [decide_eq_true_eq]
        intro heq; apply hne; rw [heq]; rfl
      by_cases h1p : (2 * v, true) ∈ d₁
      · by_cases h2p : (2 * v + 1, true) ∈ d₂
        · let ax : Clause ℕ := [(2 * v, false), (2 * v + 1, false)]
          have hax_mem : ax ∈ dualRail N φ :=
            List.mem_append_right _ (List.mem_flatMap.2 ⟨v, List.mem_range.2 hvlt, by simp [ax]⟩)
          let ms₁ := ax :: ms'
          have hp₁ : (dualRail N φ).IsProof ms₁ := .mem hp' hax_mem
          let m := d₁.resolvent ax (2 * v)
          have hax_f : (2 * v, false) ∈ ax := List.mem_cons_self
          let ms₂ := m :: ms₁
          have hp₂ : (dualRail N φ).IsProof ms₂ :=
            .resolvent (2 * v) hp₁ (List.mem_cons_of_mem _ hd₁m) List.mem_cons_self h1p hax_f
          have hm_neg : (2 * v + 1, false) ∈ m := by
            refine List.mem_append_right _ (List.mem_filter.2 ⟨?_, by simp⟩)
            exact List.mem_cons_of_mem _ List.mem_cons_self
          have hm_nw : clauseNegWidth m ≤ 1 := by
            apply clauseNegWidth_le_one_of_single_neg (v := 2 * v + 1)
            intro l hl
            simp only [m, Clause.resolvent, List.mem_append, List.mem_filter,
              decide_eq_true_eq] at hl
            rcases hl with ⟨hld₁, _⟩ | ⟨hlax, hne⟩
            · obtain ⟨l₀, _, rfl⟩ := List.mem_map.1 (hd₁s l hld₁)
              exact Or.inl rfl
            · simp only [ax, List.mem_cons, List.not_mem_nil, or_false] at hlax
              rcases hlax with rfl | rfl
              · exact (hne rfl).elim
              · exact Or.inr rfl
          let res := d₂.resolvent m (2 * v + 1)
          let ms₃ := res :: ms₂
          have hp₃ : (dualRail N φ).IsProof ms₃ :=
            .resolvent (2 * v + 1) hp₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd₂m))
              List.mem_cons_self h2p hm_neg
          have hres_sub : ∀ l ∈ res, l ∈ dualClause r := by
            intro l hl
            simp only [res, Clause.resolvent, List.mem_append, List.mem_filter,
              decide_eq_true_eq] at hl
            rcases hl with ⟨hld₂, hne2⟩ | ⟨hlm, hne1⟩
            · exact hlit_d₂ l hld₂ hne2
            · simp only [m, Clause.resolvent, List.mem_append, List.mem_filter,
                decide_eq_true_eq] at hlm
              rcases hlm with ⟨hld₁, hne1'⟩ | ⟨hlax, hne0⟩
              · exact hlit_d₁ l hld₁ hne1'
              · simp only [ax, List.mem_cons, List.not_mem_nil, or_false] at hlax
                rcases hlax with rfl | rfl
                · exact (hne0 rfl).elim
                · exact (hne1 rfl).elim
          have hres_nw : clauseNegWidth res = 0 := by
            apply clauseNegWidth_of_all_pos
            intro l hl
            obtain ⟨l₀, _, rfl⟩ := List.mem_map.1 (hres_sub l hl)
            rfl
          refine ⟨ms₃, hp₃, by simp [ms₃, ms₂, ms₁]; omega, ?_, ?_⟩
          · intro e he
            simp only [ms₃, ms₂, ms₁, List.mem_cons] at he
            rcases he with rfl | rfl | rfl | her
            · omega
            · omega
            · change clauseNegWidth [(2 * v, false), (2 * v + 1, false)] ≤ 2
              simp [clauseNegWidth_eq]
            · exact hnw' e her
          · intro e he
            rcases List.mem_cons.1 he with rfl | her
            · exact ⟨res, List.mem_cons_self, hres_sub⟩
            · obtain ⟨d, hdm, hds⟩ := hcov' e her
              exact ⟨d,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hdm)), hds⟩
        · refine ⟨ms', hp', by simp; omega, hnw', fun e he => ?_⟩
          rcases List.mem_cons.1 he with rfl | her
          · exact ⟨d₂, hd₂m, fun l hl => hlit_d₂ l hl (fun h => h2p (h ▸ hl))⟩
          · exact hcov' e her
      · refine ⟨ms', hp', by simp; omega, hnw', fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | her
        · exact ⟨d₁, hd₁m, fun l hl => hlit_d₁ l hl (fun h => h1p (h ▸ hl))⟩
        · exact hcov' e her
  obtain ⟨ms', hp', hlen', hnw', hcov'⟩ := hsim ls₀ hp₀ hnt₀ hvars₀
  obtain ⟨d, hdm, hds⟩ := hcov' [] hnil₀
  have hd_nil : d = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
    List.not_mem_nil (hds l hl)
  refine ⟨ms', hp', hd_nil ▸ hdm, hlen'.trans (Nat.mul_le_mul_left 3 (hlen₀.trans hlen)), hnw'⟩

/-- Edge-shortcutting helper for `collapseDual`: if node `u` in `P` branches on `w + 1`, jump
directly to its `val`-child; otherwise keep `u`. -/
@[expose] def skipIfOdd {m : ℕ} (P : BranchingProgram.Nodes ℕ Bool m)
    (w : ℕ) (val : Bool) (u : Fin m) : Fin m :=
  match nodesStep P u with
  | .branch w' next' => if w' = w + 1 then (next' val).castLE (Nat.le_of_lt u.isLt) else u
  | .sink _ => u

/-- Transform a `dualRank π`-OBDD node sequence into a `π`-OBDD node sequence of the exact same
size by collapsing adjacent dual-rail variable pairs `(2v, 2v+1)`. -/
@[expose] def collapseDualBuild :
    {m : ℕ} → BranchingProgram.Nodes ℕ Bool m → BranchingProgram.Nodes ℕ Bool m
  | _, .empty => .empty
  | _, .node P (.sink b) => .node (collapseDualBuild P) (.sink b)
  | _, .node P (.branch w next) =>
    if w % 2 = 0 then
      .node (collapseDualBuild P) (.branch (w / 2) fun b => skipIfOdd P w (!b) (next b))
    else
      .node (collapseDualBuild P) (.branch (w / 2) fun b => next (!b))

/-- Collapse a `dualRank π`-OBDD into a `π`-OBDD of the exact same size computing
`fun α => D.eval (subDual α)`. -/
@[expose] def collapseDual (D : BranchingProgram ℕ Bool) : BranchingProgram ℕ Bool where
  nodes := collapseDualBuild D.nodes
  start := D.start

@[simp] theorem size_collapseDual (D : BranchingProgram ℕ Bool) :
    (collapseDual D).size = D.size := rfl

private theorem nodeRank_collapseDualBuild (π : ℕ → ℕ) :
    ∀ {m : ℕ} (P : BranchingProgram.Nodes ℕ Bool m) (u : Fin m),
      nodeRank π (collapseDualBuild P) u =
        match nodesStep P u with
        | .sink _ => ⊤
        | .branch w _ => (π (w / 2) : WithTop ℕ) := by
  intro m P
  induction P with
  | empty => intro u; exact u.elim0
  | node P step ih =>
    intro u
    induction u using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [collapseDualBuild, nodeRank_eq]
      | branch w next =>
        by_cases hw : w % 2 = 0
        · simp only [collapseDualBuild, hw, ↓reduceIte, nodeRank_last, nodesStep_last,
            stepRank_branch]; rfl
        · simp only [collapseDualBuild, hw, ↓reduceIte, nodeRank_last, nodesStep_last,
            stepRank_branch]; rfl
    | cast v =>
      cases step with
      | sink b =>
        simp only [collapseDualBuild, nodeRank_castSucc, nodesStep_castSucc, ih v]
        cases nodesStep P v <;> rfl
      | branch w next =>
        by_cases hw : w % 2 = 0
        · simp only [collapseDualBuild, hw, ↓reduceIte, nodeRank_castSucc, nodesStep_castSucc, ih v]
          cases nodesStep P v <;> rfl
        · simp only [collapseDualBuild, hw, ↓reduceIte, nodeRank_castSucc, nodesStep_castSucc, ih v]
          cases nodesStep P v <;> rfl

theorem isOBDD_collapseDual {π : ℕ → ℕ} (hπ : Function.Injective π)
    {D : BranchingProgram ℕ Bool} (hD : IsOBDD (dualRank π) D) :
    IsOBDD π (collapseDual D) := by
  suffices ∀ {m : ℕ} (P : BranchingProgram.Nodes ℕ Bool m),
      NodesOrdered (dualRank π) P → NodesOrdered π (collapseDualBuild P) from
    this D.nodes hD
  intro m P
  induction P with
  | empty => intro _; trivial
  | node P step ih =>
    intro hP
    cases step with
    | sink b => exact ⟨ih hP.1, trivial⟩
    | branch w next =>
      have hord_next : ∀ b : Bool, (dualRank π w : WithTop ℕ) < nodeRank (dualRank π) P (next b) :=
        hP.2
      by_cases hw : w % 2 = 0
      · simp only [collapseDualBuild, hw, ↓reduceIte]
        refine ⟨ih hP.1, fun b => ?_⟩
        rw [nodeRank_collapseDualBuild]
        have hlt_u := hord_next b
        dsimp only [skipIfOdd]
        cases hsu : nodesStep P (next b) with
        | sink _ =>
          dsimp only
          rw [hsu]
          exact WithTop.coe_lt_top _
        | branch w' next' =>
          dsimp only
          by_cases heq : w' = w + 1
          · rw [ite_eq_left heq]
            have hstep := nodesOrdered_step hP.1 (next b) hsu (!b)
            rw [heq] at hstep
            cases hsu' : nodesStep P ((next' (!b)).castLE (Nat.le_of_lt (next b).isLt)) with
            | sink _ => exact WithTop.coe_lt_top _
            | branch w'' next'' =>
              simp only [nodeRank_eq, hsu', stepRank_branch] at hstep
              have hnat : dualRank π (w + 1) < dualRank π w'' := WithTop.coe_lt_coe.1 hstep
              unfold dualRank at hnat
              have hdiv : (w + 1) / 2 = w / 2 := by omega
              have hmod : (w + 1) % 2 = 1 := by omega
              rw [hdiv, hmod] at hnat
              have hlt : π (w / 2) < π (w'' / 2) := by omega
              exact WithTop.coe_lt_coe.2 hlt
          · rw [ite_eq_right heq, hsu]
            simp only [nodeRank_eq, hsu, stepRank_branch] at hlt_u
            have hnat : dualRank π w < dualRank π w' := WithTop.coe_lt_coe.1 hlt_u
            unfold dualRank at hnat
            rw [hw, Nat.add_zero] at hnat
            have hlt : π (w / 2) < π (w' / 2) := by
              by_contra hge
              have hpeq : π (w' / 2) = π (w / 2) := by omega
              have hdiv : w' / 2 = w / 2 := hπ hpeq
              have hmod : w' % 2 = 1 := by omega
              exact heq (by omega)
            exact WithTop.coe_lt_coe.2 hlt
      · simp only [collapseDualBuild, hw, ↓reduceIte]
        refine ⟨ih hP.1, fun b => ?_⟩
        rw [nodeRank_collapseDualBuild]
        have hlt_u := hord_next (!b)
        cases hsu : nodesStep P (next (!b)) with
        | sink _ => exact WithTop.coe_lt_top _
        | branch w' next' =>
          dsimp only
          simp only [nodeRank_eq, hsu, stepRank_branch] at hlt_u
          have hnat : dualRank π w < dualRank π w' := WithTop.coe_lt_coe.1 hlt_u
          unfold dualRank at hnat
          have hw1 : w % 2 = 1 := by omega
          rw [hw1] at hnat
          have hlt : π (w / 2) < π (w' / 2) := by omega
          exact WithTop.coe_lt_coe.2 hlt

theorem eval_collapseDual (D : BranchingProgram ℕ Bool) (α : ℕ → Bool) :
    (collapseDual D).eval α = D.eval (subDual α) := by
  suffices ∀ {m : ℕ} (P : BranchingProgram.Nodes ℕ Bool m) (u : Fin m),
      (collapseDualBuild P).eval α u = P.eval (subDual α) u from
    this D.nodes D.start
  intro m P
  induction P with
  | empty => intro u; exact u.elim0
  | node P step ih =>
    intro u
    induction u using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [collapseDualBuild]
      | branch w next =>
        by_cases hw : w % 2 = 0
        · simp only [collapseDualBuild, hw, ↓reduceIte,
            BranchingProgram.Nodes.eval_node_last_branch]
          rw [ih]
          have hsub_w : subDual α w = α (w / 2) := by simp [subDual, hw]
          rw [hsub_w]
          unfold skipIfOdd
          cases hsu : nodesStep P (next (α (w / 2))) with
          | sink _ => rfl
          | branch w' next' =>
            by_cases heq : w' = w + 1
            · simp only [heq, ↓reduceIte]
              rw [eval_eq_of_nodesStep_branch P (subDual α) (next (α (w / 2))) hsu, heq]
              have hsub_w1 : subDual α (w + 1) = !(α (w / 2)) := by
                have hdiv : (w + 1) / 2 = w / 2 := by omega
                have hmod : (w + 1) % 2 = 1 := by omega
                simp [subDual, hdiv, hmod]
              rw [hsub_w1]
            · simp [heq]
        · simp only [collapseDualBuild, hw, ↓reduceIte,
            BranchingProgram.Nodes.eval_node_last_branch]
          rw [ih]
          have hsub_w : subDual α w = !(α (w / 2)) := by simp [subDual, hw]
          rw [hsub_w]
    | cast v =>
      cases step with
      | sink b => simp [collapseDualBuild, ih v]
      | branch w next =>
        by_cases hw : w % 2 = 0 <;> simp [collapseDualBuild, hw, ih v]

/-- **Lemma 22 (OBDD lower bound)**: Any `dualRank π`-OBDD refutation of `dualRail N φ` collapses
to a `π`-OBDD refutation of `φ` of no greater size. -/
theorem lemma22_dualRail_obdd {N : ℕ} {π : ℕ → ℕ} (hπ : Function.Injective π)
    {φ : CNF ℕ} {ds' : List (BranchingProgram ℕ Bool)}
    (href : IsOBDDRefutation (dualRank π) (dualRail N φ) ds') :
    ∃ ds : List (BranchingProgram ℕ Bool),
      IsOBDDRefutation π φ ds ∧ obddProofSize ds ≤ obddProofSize ds' := by
  refine obddRefutation_map_of_transform collapseDual subDual
    (fun D hD => isOBDD_collapseDual hπ hD)
    (fun D => le_rfl)
    eval_collapseDual
    (fun c' hc' => ?_) href
  rcases List.mem_append.1 hc' with h1 | h2
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
    exact Or.inr ⟨c, hc, fun α => dualClause_eval_subDual c α⟩
  · left
    obtain ⟨v, _, hcv⟩ := List.mem_flatMap.1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcv
    intro α
    have h0 : subDual α (2 * v) = α v := by simp [subDual, Nat.mul_mod_right]
    have h1 : subDual α (2 * v + 1) = !(α v) := by
      have hdiv : (2 * v + 1) / 2 = v := by omega
      have hmod : (2 * v + 1) % 2 = 1 := by omega
      simp [subDual, hdiv, hmod]
    rcases hcv with rfl | rfl <;>
      cases hα : α v <;> simp [Clause.eval, Literal.eval, h0, h1, hα]

end DualRail

end Papers.lipics_mfcs_2022_59

end

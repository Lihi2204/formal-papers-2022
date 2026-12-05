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

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup

/-!
# Resolution Measures and Pruning

Block-width, negative width, tautology elimination, variable-bounded refutation pruning,
and the falsified-clause search relation `Search_φ` from Section 2 and Section 6.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL

/-- The block-width of a clause `c` with respect to a variable-to-block map `part`: the number
of distinct blocks touched by literals in `c`. -/
@[expose] def clauseBlockWidth {V ι : Type*} [DecidableEq ι] (part : V → ι) (c : Clause V) : ℕ :=
  (c.map fun l => part l.1).toFinset.card

theorem clauseBlockWidth_eq {V ι : Type*} [DecidableEq ι] (part : V → ι) (c : Clause V) :
    clauseBlockWidth part c = (c.map fun l => part l.1).toFinset.card := rfl

@[simp] theorem clauseBlockWidth_nil {V ι : Type*} [DecidableEq ι] (part : V → ι) :
    clauseBlockWidth part ([] : Clause V) = 0 := rfl

theorem clauseBlockWidth_mono {V ι : Type*} [DecidableEq ι] (part : V → ι) {c d : Clause V}
    (h : ∀ l ∈ c, l ∈ d) : clauseBlockWidth part c ≤ clauseBlockWidth part d := by
  refine Finset.card_le_card fun b hb => ?_
  rw [List.mem_toFinset, List.mem_map] at hb ⊢
  obtain ⟨l, hl, rfl⟩ := hb
  exact ⟨l, h l hl, rfl⟩

/-- The negative width of a clause `c`: the number of distinct negative literals in `c`. -/
@[expose] def clauseNegWidth {V : Type*} [DecidableEq V] (c : Clause V) : ℕ :=
  (c.filter fun l => !l.2).toFinset.card

theorem clauseNegWidth_eq {V : Type*} [DecidableEq V] (c : Clause V) :
    clauseNegWidth c = (c.filter fun l => !l.2).toFinset.card := rfl

@[simp] theorem clauseNegWidth_nil {V : Type*} [DecidableEq V] :
    clauseNegWidth ([] : Clause V) = 0 := rfl

theorem clauseNegWidth_mono {V : Type*} [DecidableEq V] {c d : Clause V}
    (h : ∀ l ∈ c, l ∈ d) : clauseNegWidth c ≤ clauseNegWidth d := by
  refine Finset.card_le_card fun l hl => ?_
  rw [List.mem_toFinset, List.mem_filter] at hl ⊢
  exact ⟨h l hl.1, hl.2⟩

/-- `φ` has a resolution refutation of block-width at most `b`. -/
@[expose] def RefutableInBlockWidth {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (part : V → ι) (φ : CNF V) (b : ℕ) : Prop :=
  ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ∀ c ∈ ls, clauseBlockWidth part c ≤ b

/-- `φ` has a resolution refutation of size at most `s` and block-width at most `b`. -/
@[expose] def RefutableInSizeAndBlockWidth {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (part : V → ι) (φ : CNF V) (s b : ℕ) : Prop :=
  ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s ∧ ∀ c ∈ ls, clauseBlockWidth part c ≤ b

/-- `φ` has a resolution refutation of size at most `s` and negative width at most `w`. -/
@[expose] def RefutableInSizeAndNegWidth {V : Type*} [DecidableEq V]
    (φ : CNF V) (s w : ℕ) : Prop :=
  ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s ∧ ∀ c ∈ ls, clauseNegWidth c ≤ w

/-- A clause is tautological if it contains some variable both positively and negatively. -/
@[expose] def ClauseIsTaut {V : Type*} (c : Clause V) : Prop :=
  ∃ v : V, (v, true) ∈ c ∧ (v, false) ∈ c

theorem clauseIsTaut_iff {V : Type*} {c : Clause V} :
    ClauseIsTaut c ↔ ∃ v : V, (v, true) ∈ c ∧ (v, false) ∈ c := Iff.rfl

theorem clauseIsTaut_of_sub {V : Type*} {c d : Clause V} (hc : ClauseIsTaut c)
    (h : ∀ l ∈ c, l ∈ d) : ClauseIsTaut d := by
  obtain ⟨v, h1, h2⟩ := hc
  exact ⟨v, h _ h1, h _ h2⟩

theorem not_clauseIsTaut_nil {V : Type*} : ¬ ClauseIsTaut ([] : Clause V) := by
  rintro ⟨_, h, _⟩
  exact List.not_mem_nil h

/-- Every resolution proof can be cleaned of tautological clauses without increasing its length,
replacing each non-tautological line by a subclause of itself. -/
theorem exists_nontaut_isProof {V : Type*} [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    ∃ ls', φ.IsProof ls' ∧ ls'.length ≤ ls.length ∧
      (∀ c' ∈ ls', ¬ ClauseIsTaut c' ∧ ∃ c ∈ ls, ∀ l ∈ c', l ∈ c) ∧
      (∀ c ∈ ls, ¬ ClauseIsTaut c → ∃ c' ∈ ls', ∀ l ∈ c', l ∈ c) := by
  induction h with
  | nil =>
    exact ⟨[], .nil, le_rfl, fun _ hc => (List.not_mem_nil hc).elim,
      fun _ hc => (List.not_mem_nil hc).elim⟩
  | @mem ls c _ hc ih =>
    obtain ⟨ls', hp', hlen, hnt, hsub⟩ := ih
    classical
    by_cases ht : ClauseIsTaut c
    · refine ⟨ls', hp', hlen.trans (Nat.le_succ _), ?_, ?_⟩
      · intro c' hc'
        obtain ⟨hnt', d, hd, hcd⟩ := hnt c' hc'
        exact ⟨hnt', d, List.mem_cons_of_mem _ hd, hcd⟩
      · intro d hd hntd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact (hntd ht).elim
        · exact hsub d hd hntd
    · refine ⟨c :: ls', hp'.mem hc, Nat.succ_le_succ hlen, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact ⟨ht, c', List.mem_cons_self, fun _ hl => hl⟩
        · obtain ⟨hnt', d, hd, hcd⟩ := hnt c' hc'
          exact ⟨hnt', d, List.mem_cons_of_mem _ hd, hcd⟩
      · intro d hd hntd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨d, List.mem_cons_self, fun _ hl => hl⟩
        · obtain ⟨c', hc', hcd⟩ := hsub d hd hntd
          exact ⟨c', List.mem_cons_of_mem _ hc', hcd⟩
  | @resolvent ls c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨ls', hp', hlen, hnt, hsub⟩ := ih
    set r := c₁.resolvent c₂ v
    classical
    by_cases htr : ClauseIsTaut r
    · refine ⟨ls', hp', hlen.trans (Nat.le_succ _), ?_, ?_⟩
      · intro c' hc'
        obtain ⟨hnt', d, hd, hcd⟩ := hnt c' hc'
        exact ⟨hnt', d, List.mem_cons_of_mem _ hd, hcd⟩
      · intro d hd hntd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact (hntd htr).elim
        · exact hsub d hd hntd
    · have hsub_r₁ : ∀ l ∈ c₁, l ≠ (v, true) → l ∈ r := fun l hl hne =>
        List.mem_append_left _ (List.mem_filter.2 ⟨hl, decide_eq_true hne⟩)
      have hsub_r₂ : ∀ l ∈ c₂, l ≠ (v, false) → l ∈ r := fun l hl hne =>
        List.mem_append_right _ (List.mem_filter.2 ⟨hl, decide_eq_true hne⟩)
      by_cases hv1f : (v, false) ∈ c₁
      · have hc₂r : ∀ l ∈ c₂, l ∈ r := fun l hl => by
          by_cases hlf : l = (v, false)
          · subst hlf; exact hsub_r₁ _ hv1f (by simp)
          · exact hsub_r₂ l hl hlf
        have hnt₂ : ¬ ClauseIsTaut c₂ := fun ht => htr (clauseIsTaut_of_sub ht hc₂r)
        obtain ⟨c₂', hc₂'m, hc₂'s⟩ := hsub c₂ h₂ hnt₂
        refine ⟨ls', hp', hlen.trans (Nat.le_succ _), ?_, ?_⟩
        · intro c' hc'
          obtain ⟨hnt', d, hd, hcd⟩ := hnt c' hc'
          exact ⟨hnt', d, List.mem_cons_of_mem _ hd, hcd⟩
        · intro d hd hntd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact ⟨c₂', hc₂'m, fun l hl => hc₂r l (hc₂'s l hl)⟩
          · exact hsub d hd hntd
      · by_cases hv2t : (v, true) ∈ c₂
        · have hc₁r : ∀ l ∈ c₁, l ∈ r := fun l hl => by
            by_cases hlt : l = (v, true)
            · subst hlt; exact hsub_r₂ _ hv2t (by simp)
            · exact hsub_r₁ l hl hlt
          have hnt₁ : ¬ ClauseIsTaut c₁ := fun ht => htr (clauseIsTaut_of_sub ht hc₁r)
          obtain ⟨c₁', hc₁'m, hc₁'s⟩ := hsub c₁ h₁ hnt₁
          refine ⟨ls', hp', hlen.trans (Nat.le_succ _), ?_, ?_⟩
          · intro c' hc'
            obtain ⟨hnt', d, hd, hcd⟩ := hnt c' hc'
            exact ⟨hnt', d, List.mem_cons_of_mem _ hd, hcd⟩
          · intro d hd hntd
            rcases List.mem_cons.1 hd with rfl | hd
            · exact ⟨c₁', hc₁'m, fun l hl => hc₁r l (hc₁'s l hl)⟩
            · exact hsub d hd hntd
        · have hnt₁ : ¬ ClauseIsTaut c₁ := by
            rintro ⟨w, hw1, hw2⟩
            by_cases hw : w = v
            · subst hw; exact hv1f hw2
            · exact htr ⟨w, hsub_r₁ _ hw1 (by simp [hw]), hsub_r₁ _ hw2 (by simp)⟩
          have hnt₂ : ¬ ClauseIsTaut c₂ := by
            rintro ⟨w, hw1, hw2⟩
            by_cases hw : w = v
            · subst hw; exact hv2t hw1
            · exact htr ⟨w, hsub_r₂ _ hw1 (by simp), hsub_r₂ _ hw2 (by simp [hw])⟩
          obtain ⟨c₁', hc₁'m, hc₁'s⟩ := hsub c₁ h₁ hnt₁
          obtain ⟨c₂', hc₂'m, hc₂'s⟩ := hsub c₂ h₂ hnt₂
          by_cases h1v : (v, true) ∈ c₁'
          · by_cases h2v : (v, false) ∈ c₂'
            · set r' := c₁'.resolvent c₂' v
              have hr'sub : ∀ l ∈ r', l ∈ r := by
                intro l hl
                rcases List.mem_append.1 hl with hl | hl
                · obtain ⟨hl1, hne⟩ := List.mem_filter.1 hl
                  exact hsub_r₁ l (hc₁'s l hl1) (of_decide_eq_true hne)
                · obtain ⟨hl2, hne⟩ := List.mem_filter.1 hl
                  exact hsub_r₂ l (hc₂'s l hl2) (of_decide_eq_true hne)
              have hntr' : ¬ ClauseIsTaut r' := fun ht => htr (clauseIsTaut_of_sub ht hr'sub)
              refine ⟨r' :: ls', hp'.resolvent v hc₁'m hc₂'m h1v h2v,
                Nat.succ_le_succ hlen, ?_, ?_⟩
              · intro c' hc'
                rcases List.mem_cons.1 hc' with rfl | hc'
                · exact ⟨hntr', r, List.mem_cons_self, hr'sub⟩
                · obtain ⟨hnt', d, hd, hcd⟩ := hnt c' hc'
                  exact ⟨hnt', d, List.mem_cons_of_mem _ hd, hcd⟩
              · intro d hd hntd
                rcases List.mem_cons.1 hd with rfl | hd
                · exact ⟨r', List.mem_cons_self, hr'sub⟩
                · obtain ⟨c', hc', hcd⟩ := hsub d hd hntd
                  exact ⟨c', List.mem_cons_of_mem _ hc', hcd⟩
            · refine ⟨ls', hp', hlen.trans (Nat.le_succ _), ?_, ?_⟩
              · intro c' hc'
                obtain ⟨hnt', d, hd, hcd⟩ := hnt c' hc'
                exact ⟨hnt', d, List.mem_cons_of_mem _ hd, hcd⟩
              · intro d hd hntd
                rcases List.mem_cons.1 hd with rfl | hd
                · refine ⟨c₂', hc₂'m, fun l hl => hsub_r₂ l (hc₂'s l hl) fun heq => h2v (heq ▸ hl)⟩
                · exact hsub d hd hntd
          · refine ⟨ls', hp', hlen.trans (Nat.le_succ _), ?_, ?_⟩
            · intro c' hc'
              obtain ⟨hnt', d, hd, hcd⟩ := hnt c' hc'
              exact ⟨hnt', d, List.mem_cons_of_mem _ hd, hcd⟩
            · intro d hd hntd
              rcases List.mem_cons.1 hd with rfl | hd
              · refine ⟨c₁', hc₁'m, fun l hl => hsub_r₁ l (hc₁'s l hl) fun heq => h1v (heq ▸ hl)⟩
              · exact hsub d hd hntd

/-- Every resolution proof of `[]` can be pruned so that every clause is non-tautological and
its distinct variables are bounded in number by the proof length. -/
theorem exists_pruned_refutation {V : Type*} [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ ls', φ.IsProof ls' ∧ [] ∈ ls' ∧ ls'.length ≤ ls.length ∧
      (∀ c' ∈ ls', ¬ ClauseIsTaut c' ∧ (c'.map Prod.fst).toFinset.card ≤ ls'.length ∧
        ∃ c ∈ ls, ∀ l ∈ c', l ∈ c) := by
  obtain ⟨ls₁, hp₁, hlen₁, hnt₁, hsub₁⟩ := exists_nontaut_isProof h
  obtain ⟨c₀, hc₀, hsub₀⟩ := hsub₁ [] hnil not_clauseIsTaut_nil
  have hc₀_nil : c₀ = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
    List.not_mem_nil (hsub₀ l hl)
  subst hc₀_nil
  suffices hprune : ∀ {ls₂ : List (Clause V)}, φ.IsProof ls₂ →
      ∀ (S : Finset (Clause V)), (∀ c ∈ S, c ∈ ls₂) →
        ∃ (ls' : List (Clause V)) (pivs : Finset V),
          φ.IsProof ls' ∧ ls'.length ≤ ls₂.length ∧ pivs.card ≤ ls'.length ∧
          (∀ c ∈ S, c ∈ ls') ∧
          (∀ c ∈ ls', c ∈ ls₂) ∧
          (∀ c ∈ ls', ∀ l ∈ c, l.1 ∈ pivs ∨ ∃ d ∈ S, l ∈ d) by
    obtain ⟨ls', pivs, hp', hlen', hpiv, hSin, hsub2, hvars⟩ :=
      hprune hp₁ {[]} (fun c hc => by simp only [Finset.mem_singleton] at hc; exact hc ▸ hc₀)
    refine ⟨ls', hp', hSin [] (Finset.mem_singleton_self _), hlen'.trans hlen₁, fun c' hc' => ?_⟩
    obtain ⟨hntc', d, hd, hcd⟩ := hnt₁ c' (hsub2 c' hc')
    refine ⟨hntc', ?_, d, hd, hcd⟩
    refine (Finset.card_le_card (t := pivs) fun v hv => ?_).trans hpiv
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨l, hl, rfl⟩ := hv
    rcases hvars c' hc' l hl with hv' | ⟨e, he, hle⟩
    · exact hv'
    · rw [Finset.mem_singleton] at he
      exact (List.not_mem_nil (he ▸ hle)).elim
  intro ls₂ hp₂
  induction hp₂ with
  | nil =>
    intro S hS
    have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun c hc => List.not_mem_nil (hS c hc)
    subst hSe
    exact ⟨[], ∅, .nil, le_rfl, le_rfl, by simp, by simp, by simp⟩
  | @mem ls₂ c _ hp_hc ih =>
    intro S hS
    by_cases hcS : c ∈ S
    · obtain ⟨ls', pivs, hp', hlen', hpiv, hSin, hsub2, hvars⟩ :=
        ih (S.erase c) fun d hd => by
          rcases List.mem_cons.1 (hS d (Finset.mem_of_mem_erase hd)) with rfl | hm
          · exact ((Finset.mem_erase.1 hd).1 rfl).elim
          · exact hm
      refine ⟨c :: ls', pivs, hp'.mem hp_hc, Nat.succ_le_succ hlen',
        hpiv.trans (Nat.le_succ _), ?_, ?_, ?_⟩
      · intro d hd
        by_cases hdc : d = c
        · exact hdc ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hSin d (Finset.mem_erase.2 ⟨hdc, hd⟩))
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub2 d hd)
      · intro d hd l hl
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Or.inr ⟨d, hcS, hl⟩
        · rcases hvars d hd l hl with hv | ⟨e, he, hle⟩
          · exact Or.inl hv
          · exact Or.inr ⟨e, Finset.mem_of_mem_erase he, hle⟩
    · obtain ⟨ls', pivs, hp', hlen', hpiv, hSin, hsub2, hvars⟩ :=
        ih S fun d hd => by
          rcases List.mem_cons.1 (hS d hd) with rfl | hm
          · exact (hcS hd).elim
          · exact hm
      exact ⟨ls', pivs, hp', hlen'.trans (Nat.le_succ _), hpiv, hSin,
        fun d hd => List.mem_cons_of_mem _ (hsub2 d hd), hvars⟩
  | @resolvent ls₂ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    intro S hS
    set r := c₁.resolvent c₂ v
    by_cases hrS : r ∈ S
    · set S' := insert c₁ (insert c₂ (S.erase r))
      have hS' : ∀ d ∈ S', d ∈ ls₂ := by
        intro d hd
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hd
        rcases hd with rfl | rfl | ⟨hne, hd⟩
        · exact h₁
        · exact h₂
        · rcases List.mem_cons.1 (hS d hd) with hEq | hm
          · exact (hne hEq).elim
          · exact hm
      obtain ⟨ls', pivs, hp', hlen', hpiv, hSin, hsub2, hvars⟩ := ih S' hS'
      have hc₁' : c₁ ∈ ls' := hSin c₁ (Finset.mem_insert_self _ _)
      have hc₂' : c₂ ∈ ls' := hSin c₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      refine ⟨r :: ls', insert v pivs, hp'.resolvent v hc₁' hc₂' hv₁ hv₂,
        Nat.succ_le_succ hlen', (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hpiv),
        ?_, ?_, ?_⟩
      · intro d hd
        by_cases hdr : d = r
        · exact hdr ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hSin d (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hdr, hd⟩))))
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub2 d hd)
      · intro d hd l hl
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Or.inr ⟨r, hrS, hl⟩
        · rcases hvars d hd l hl with hv | ⟨e, he, hle⟩
          · exact Or.inl (Finset.mem_insert_of_mem hv)
          · simp only [S', Finset.mem_insert, Finset.mem_erase] at he
            rcases he with rfl | rfl | ⟨_, heS⟩
            · by_cases hlv : l = (v, true)
              · subst hlv; exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr ⟨r, hrS,
                  List.mem_append_left _ (List.mem_filter.2 ⟨hle, decide_eq_true hlv⟩)⟩
            · by_cases hlv : l = (v, false)
              · subst hlv; exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr ⟨r, hrS,
                  List.mem_append_right _ (List.mem_filter.2 ⟨hle, decide_eq_true hlv⟩)⟩
            · exact Or.inr ⟨e, heS, hle⟩
    · obtain ⟨ls', pivs, hp', hlen', hpiv, hSin, hsub2, hvars⟩ :=
        ih S fun d hd => by
          rcases List.mem_cons.1 (hS d hd) with rfl | hm
          · exact (hrS hd).elim
          · exact hm
      exact ⟨ls', pivs, hp', hlen'.trans (Nat.le_succ _), hpiv, hSin,
        fun d hd => List.mem_cons_of_mem _ (hsub2 d hd), hvars⟩

/-- Semantic search problem `Search_φ`: find a clause of `φ` falsified by assignment `x`. -/
@[expose] def searchRel {V : Type*} (φ : CNF V) (x : V → Bool) (c : Clause V) : Prop :=
  c ∈ φ ∧ c.eval x = false

theorem searchRel_total {V : Type*} {φ : CNF V} (h : ¬ φ.Satisfiable) (x : V → Bool) :
    ∃ c, searchRel φ x c := by
  by_contra hnone
  push Not at hnone
  refine h ⟨x, (CNF.eval_eq_true_iff x φ).2 fun c hc => ?_⟩
  cases hcx : c.eval x with
  | true => rfl
  | false => exact (hnone c ⟨hc, hcx⟩).elim

end Papers.lipics_mfcs_2022_59

end

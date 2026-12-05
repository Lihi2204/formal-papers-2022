module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.IndexedGrammars

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Equivalence of Right-Linear Indexed Languages and Context-Free Languages (`IRLIN = CFL`)

This module proves the converse inclusion `irlinFamily ≤ cflFamily`, combining with
`cflFamily_le_irlinFamily` to obtain `irlinFamily_eq_cflFamily` (Duske–Parchmann 1984, cited in
`main.tex:1090, 1118`) and `isFullTrio_irlinFamily`.

## Main results

- `Papers.arxiv_2212_01301.irlinFamily_le_cflFamily`: `irlinFamily ≤ cflFamily`.
- `Papers.arxiv_2212_01301.irlinFamily_eq_cflFamily`: `irlinFamily = cflFamily`.
- `Papers.arxiv_2212_01301.isFullTrio_irlinFamily`: `irlinFamily` is a full trio.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

section IRLINLeCFL

/-- Step-counted right-linear indexed derivation on `(A, σ) ⇒^n w` or `(A, σ) ⇒^n w (B, τ)`. -/
private inductive RlinReachN {V I α : Type} (G : IndexedGrammar V I α) :
    ℕ → V → List I → List α → Option (V × List I) → Prop
  | refl (A : V) (σ : List I) : RlinReachN G 0 A σ [] (some (A, σ))
  | copyTerm {A : V} {σ : List I} {u : List α} :
      (A, u.map Sum.inr) ∈ G.copyRules → RlinReachN G 1 A σ u none
  | copyVar {n : ℕ} {A B : V} {σ : List I} {u w : List α} {endCfg} :
      (A, u.map Sum.inr ++ [Sum.inl B]) ∈ G.copyRules →
      RlinReachN G n B σ w endCfg → RlinReachN G (n + 1) A σ (u ++ w) endCfg
  | push {n : ℕ} {A B : V} {f : I} {σ : List I} {w : List α} {endCfg} :
      (A, B, f) ∈ G.pushRules →
      RlinReachN G n B (f :: σ) w endCfg → RlinReachN G (n + 1) A σ w endCfg
  | popTerm {A : V} {f : I} {σ : List I} {u : List α} :
      (A, f, u.map Sum.inr) ∈ G.popRules → RlinReachN G 1 A (f :: σ) u none
  | popVar {n : ℕ} {A B : V} {f : I} {σ : List I} {u w : List α} {endCfg} :
      (A, f, u.map Sum.inr ++ [Sum.inl B]) ∈ G.popRules →
      RlinReachN G n B σ w endCfg → RlinReachN G (n + 1) A (f :: σ) (u ++ w) endCfg

/-- Step-counted right-linear derivation that stays strictly above the bottom suffix (stops as soon
as `δ` becomes `[]`, or terminates while `δ` is still non-empty). -/
private inductive RlinAboveN {V I α : Type} (G : IndexedGrammar V I α) :
    ℕ → V → List I → List α → Option V → Prop
  | refl (A : V) : RlinAboveN G 0 A [] [] (some A)
  | copyTerm {A : V} {f : I} {δ : List I} {u : List α} :
      (A, u.map Sum.inr) ∈ G.copyRules → RlinAboveN G 1 A (f :: δ) u none
  | copyVar {n : ℕ} {A B : V} {f : I} {δ : List I} {u w : List α} {res} :
      (A, u.map Sum.inr ++ [Sum.inl B]) ∈ G.copyRules →
      RlinAboveN G n B (f :: δ) w res → RlinAboveN G (n + 1) A (f :: δ) (u ++ w) res
  | push {n : ℕ} {A B : V} {g f : I} {δ : List I} {w : List α} {res} :
      (A, B, g) ∈ G.pushRules →
      RlinAboveN G n B (g :: f :: δ) w res → RlinAboveN G (n + 1) A (f :: δ) w res
  | popTerm {A : V} {f : I} {δ : List I} {u : List α} :
      (A, f, u.map Sum.inr) ∈ G.popRules → RlinAboveN G 1 A (f :: δ) u none
  | popVar {n : ℕ} {A B : V} {f : I} {δ : List I} {u w : List α} {res} :
      (A, f, u.map Sum.inr ++ [Sum.inl B]) ∈ G.popRules →
      RlinAboveN G n B δ w res → RlinAboveN G (n + 1) A (f :: δ) (u ++ w) res

private lemma rlinReachN_to_derives {V I α : Type} {G : IndexedGrammar V I α}
    {n : ℕ} {A : V} {σ : List I} {w : List α} {endCfg} (h : RlinReachN G n A σ w endCfg) :
    G.Derives [Sum.inl (A, σ)]
      (w.map Sum.inr ++ match endCfg with | none => [] | some p => [Sum.inl p]) := by
  induction h with
  | refl A σ => exact .refl _
  | copyTerm htr =>
    simpa using IndexedGrammar.Derives.single (IndexedGrammar.Step.copy (pre := []) (post :=
      []) htr)
  | @copyVar _ A B σ u w endCfg htr _ ih =>
    have h1 := IndexedGrammar.Step.copy (G := G) (pre := []) (post := []) (σ := σ) htr
    simp only [List.nil_append, List.append_nil, attachIdx_append, attachIdx_map_inr,
      attachIdx_cons_inl, attachIdx_nil] at h1
    have h2 := ih.append_left (u.map Sum.inr)
    simpa [List.append_assoc] using (IndexedGrammar.Derives.single h1).trans h2
  | @push _ A B f σ w endCfg htr _ ih =>
    exact (IndexedGrammar.Derives.single
      (IndexedGrammar.Step.push (pre := []) (post := []) htr)).trans ih
  | popTerm htr =>
    simpa using IndexedGrammar.Derives.single (IndexedGrammar.Step.pop (pre := []) (post := []) htr)
  | @popVar _ A B f σ u w endCfg htr _ ih =>
    have h1 := IndexedGrammar.Step.pop (G := G) (pre := []) (post := []) (σ := σ) htr
    simp only [List.nil_append, List.append_nil, attachIdx_append, attachIdx_map_inr,
      attachIdx_cons_inl, attachIdx_nil] at h1
    have h2 := ih.append_left (u.map Sum.inr)
    simpa [List.append_assoc] using (IndexedGrammar.Derives.single h1).trans h2

private lemma rlinReachN_of_derives {V I α : Type} {G : IndexedGrammar V I α}
    (hrl : G.IsRightLinear) {A : V} {σ : List I} {w : List α}
    (h : G.Derives [Sum.inl (A, σ)] (w.map Sum.inr)) : ∃ n, RlinReachN G n A σ w none := by
  have hterm_done : ∀ {u : List α} {s' : IndexedForm V I α},
      G.Derives (u.map Sum.inr) s' → s' = u.map Sum.inr := by
    intro u s' hd'
    rcases hd'.cases_head with rfl | ⟨_, hs', _⟩
    · rfl
    · exfalso
      generalize hs1 : u.map (Sum.inr : α → (V × List I) ⊕ α) = s₁ at hs'
      cases hs' with
      | @copy _ _ C τ _ _ =>
        have hm : Sum.inl (C, τ) ∈ u.map (Sum.inr : α → (V × List I) ⊕ α) := by rw [hs1]; simp
        rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
      | @push _ _ C _ _ τ _ =>
        have hm : Sum.inl (C, τ) ∈ u.map (Sum.inr : α → (V × List I) ⊕ α) := by rw [hs1]; simp
        rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
      | @pop _ _ C f τ _ _ =>
        have hm : Sum.inl (C, f :: τ) ∈ u.map (Sum.inr : α → (V × List I) ⊕ α) := by rw [hs1]; simp
        rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
  have haux : ∀ s₁ s₂, G.Derives s₁ s₂ →
      ∀ (v : List α) (B : V) (τ : List I), s₁ = v.map Sum.inr ++ [Sum.inl (B, τ)] →
      s₂ = w.map Sum.inr → ∃ n u, w = v ++ u ∧ RlinReachN G n B τ u none := by
    intro s₁ s₂ hd
    refine hd.head_induction_on (P := fun s₁ =>
      ∀ (v : List α) (B : V) (τ : List I), s₁ = v.map Sum.inr ++ [Sum.inl (B, τ)] →
        s₂ = w.map Sum.inr → ∃ n u, w = v ++ u ∧ RlinReachN G n B τ u none) ?_ ?_
    · intro v B τ h1 h2
      exfalso
      have hmem : Sum.inl (B, τ) ∈ w.map (Sum.inr : α → (V × List I) ⊕ α) := by
        rw [← h2, h1]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
    · intro s₁ sₘ hs hrest ih v B τ h1 h2
      have hsplit : ∀ {pre post : IndexedForm V I α} {C : V} {σC : List I},
          v.map Sum.inr ++ [Sum.inl (B, τ)] = pre ++ Sum.inl (C, σC) :: post →
          pre = v.map Sum.inr ∧ post = [] ∧ B = C ∧ τ = σC := by
        intro pre post C σC heq
        have hlen := congrArg List.length heq
        have hle : pre.length ≤ v.length := by by_contra hgt; simp at hlen; omega
        have hge : ¬ pre.length < v.length := by
          intro hlt
          have hget := congrArg (fun l => l[pre.length]?) heq
          have hl : (v.map (Sum.inr : α → (V × List I) ⊕ α) ++ [Sum.inl (B, τ)])[pre.length]? =
              some (Sum.inr (v[pre.length]'hlt)) := by
            rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
              List.getElem?_eq_getElem hlt]; rfl
          have hr : (pre ++ Sum.inl (C, σC) :: post)[pre.length]? = some (Sum.inl (C, σC)) := by
            rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
          rw [hl, hr] at hget; simp at hget
        have hlen_eq : pre.length = (v.map (Sum.inr : α → (V × List I) ⊕ α)).length := by
          simp; omega
        obtain ⟨ha, hb⟩ := List.append_inj heq hlen_eq.symm
        injection hb with hp hpost; injection hp with hp'; injection hp' with hB hτ
        exact ⟨ha.symm, hpost.symm, hB, hτ⟩
      rw [h1] at hs
      generalize hs1 : v.map (Sum.inr : α → (V × List I) ⊕ α) ++ [Sum.inl (B, τ)] = s₁' at hs
      cases hs with
      | @copy pre post C σC rhs htr =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hsplit hs1
        rcases isRightLinearRHS_iff.mp ((IndexedGrammar.isRightLinear_iff.mp hrl).1 _ htr) with
          ⟨u, rfl⟩ | ⟨u, D, rfl⟩
        · have hsm : (v.map (Sum.inr : α → (V × List I) ⊕ α) ++
              attachIdx τ (u.map (Sum.inr : α → V ⊕ α)) ++ [] : IndexedForm V I α) =
              (v ++ u).map Sum.inr := by simp
          rw [hsm] at hrest
          have hterm_eq : (v ++ u).map (Sum.inr : α → (V × List I) ⊕ α) = w.map Sum.inr := by
            rw [← h2, hterm_done hrest]
          have hw_eq : w = v ++ u := by
            have := congrArg (List.filterMap fun | Sum.inl _ => none | Sum.inr a => some a)
              hterm_eq
            simpa [List.filterMap_map] using this.symm
          exact ⟨1, u, hw_eq, RlinReachN.copyTerm htr⟩
        · obtain ⟨n, u', hw', hrec⟩ := ih (v ++ u) D τ (by simp [List.append_assoc]) h2
          exact ⟨n + 1, u ++ u', by simpa [List.append_assoc] using hw',
            RlinReachN.copyVar htr hrec⟩
      | @push pre post C D f σC htr =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hsplit hs1
        obtain ⟨n, u', hw', hrec⟩ := ih v D (f :: τ) (by simp) h2
        exact ⟨n + 1, u', hw', RlinReachN.push htr hrec⟩
      | @pop pre post C f σC rhs htr =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hsplit hs1
        rcases isRightLinearRHS_iff.mp ((IndexedGrammar.isRightLinear_iff.mp hrl).2 _ htr) with
          ⟨u, rfl⟩ | ⟨u, D, rfl⟩
        · have hsm : (v.map (Sum.inr : α → (V × List I) ⊕ α) ++
              attachIdx σC (u.map (Sum.inr : α → V ⊕ α)) ++ [] : IndexedForm V I α) =
              (v ++ u).map Sum.inr := by simp
          rw [hsm] at hrest
          have hterm_eq : (v ++ u).map (Sum.inr : α → (V × List I) ⊕ α) = w.map Sum.inr := by
            rw [← h2, hterm_done hrest]
          have hw_eq : w = v ++ u := by
            have := congrArg (List.filterMap fun | Sum.inl _ => none | Sum.inr a => some a)
              hterm_eq
            simpa [List.filterMap_map] using this.symm
          exact ⟨1, u, hw_eq, RlinReachN.popTerm htr⟩
        · obtain ⟨n, u', hw', hrec⟩ := ih (v ++ u) D σC (by simp [List.append_assoc]) h2
          exact ⟨n + 1, u ++ u', by simpa [List.append_assoc] using hw',
            RlinReachN.popVar htr hrec⟩
  obtain ⟨n, u, hw, hrec⟩ := haux _ _ h [] A σ rfl rfl
  exact ⟨n, by simpa [hw] using hrec⟩

private lemma rlinAboveN_to_rlinReachN {V I α : Type} {G : IndexedGrammar V I α}
    {n : ℕ} {A : V} {δ σ : List I} {w : List α} {res : Option V}
    (h : RlinAboveN G n A δ w res) :
    RlinReachN G n A (δ ++ σ) w (res.map fun B => (B, σ)) := by
  induction h with
  | refl A => exact RlinReachN.refl A σ
  | copyTerm htr => exact RlinReachN.copyTerm htr
  | copyVar htr _ ih => exact RlinReachN.copyVar htr ih
  | push htr _ ih => exact RlinReachN.push htr ih
  | popTerm htr => exact RlinReachN.popTerm htr
  | popVar htr _ ih => exact RlinReachN.popVar htr ih

private lemma rlinReachN_trans {V I α : Type} {G : IndexedGrammar V I α}
    {n₁ n₂ : ℕ} {A B : V} {σ₁ σ₂ : List I} {w₁ w₂ : List α} {endCfg}
    (h₁ : RlinReachN G n₁ A σ₁ w₁ (some (B, σ₂))) (h₂ : RlinReachN G n₂ B σ₂ w₂ endCfg) :
    RlinReachN G (n₁ + n₂) A σ₁ (w₁ ++ w₂) endCfg := by
  generalize hc : some (B, σ₂) = e at h₁
  induction h₁ with
  | refl _ _ =>
    injection hc with hpair; injection hpair with hB hσ; subst hB; subst hσ
    simpa using h₂
  | copyTerm _ => cases hc
  | copyVar htr _ ih =>
    simpa [List.append_assoc, Nat.add_right_comm,
      Nat.add_assoc] using RlinReachN.copyVar htr (ih hc)
  | push htr _ ih =>
    simpa [Nat.add_right_comm, Nat.add_assoc] using RlinReachN.push htr (ih hc)
  | popTerm _ => cases hc
  | popVar htr _ ih =>
    simpa [List.append_assoc, Nat.add_right_comm, Nat.add_assoc] using RlinReachN.popVar htr (ih hc)

private lemma rlinAboveN_trans {V I α : Type} {G : IndexedGrammar V I α}
    {n₁ n₂ : ℕ} {A B : V} {δ₁ δ₂ : List I} {w₁ w₂ : List α} {res : Option V}
    (h₁ : RlinAboveN G n₁ A δ₁ w₁ (some B)) (h₂ : RlinAboveN G n₂ B δ₂ w₂ res) :
    RlinAboveN G (n₁ + n₂) A (δ₁ ++ δ₂) (w₁ ++ w₂) res := by
  generalize hc : some B = e at h₁
  induction h₁ with
  | refl _ => injection hc with hB; subst hB; simpa using h₂
  | copyTerm _ => cases hc
  | copyVar htr _ ih =>
    simpa [List.append_assoc, Nat.add_right_comm,
      Nat.add_assoc] using RlinAboveN.copyVar htr (ih hc)
  | push htr _ ih =>
    simpa [Nat.add_right_comm, Nat.add_assoc] using RlinAboveN.push htr (ih hc)
  | popTerm _ => cases hc
  | popVar htr _ ih =>
    simpa [List.append_assoc, Nat.add_right_comm, Nat.add_assoc] using RlinAboveN.popVar htr (ih hc)

private lemma rlinAboveN_weaken_none {V I α : Type} {G : IndexedGrammar V I α}
    {n : ℕ} {A : V} {δ : List I} {w : List α}
    (h : RlinAboveN G n A δ w none) (δ₂ : List I) :
    RlinAboveN G n A (δ ++ δ₂) w none := by
  generalize hr : (none : Option V) = res at h
  induction h with
  | refl _ => cases hr
  | copyTerm htr => exact RlinAboveN.copyTerm htr
  | copyVar htr _ ih => exact RlinAboveN.copyVar htr (ih hr)
  | push htr _ ih => exact RlinAboveN.push htr (ih hr)
  | popTerm htr => exact RlinAboveN.popTerm htr
  | popVar htr _ ih => exact RlinAboveN.popVar htr (ih hr)

private lemma rlinReachN_split_prefix {V I α : Type} {G : IndexedGrammar V I α}
    {n : ℕ} {A : V} {δ σ : List I} {w : List α}
    (h : RlinReachN G n A (δ ++ σ) w none) :
    RlinAboveN G n A δ w none ∨
    ∃ n₁ n₂ B w₁ w₂, n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
      RlinAboveN G n₁ A δ w₁ (some B) ∧ RlinReachN G n₂ B σ w₂ none := by
  generalize hstk : δ ++ σ = τ at h
  generalize he : (none : Option (V × List I)) = endCfg at h
  induction h generalizing δ with
  | refl _ _ => cases he
  | @copyTerm A' _ u htr =>
    cases δ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk
      exact Or.inr ⟨0, 1, A', [], u, by omega, rfl, RlinAboveN.refl A', RlinReachN.copyTerm htr⟩
    | cons f δ' => exact Or.inl (RlinAboveN.copyTerm htr)
  | @copyVar m A' B' _ u w' _ htr hrest ih =>
    cases δ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk; subst he
      exact Or.inr ⟨0, m + 1, A', [], u ++ w', by omega, rfl, RlinAboveN.refl A',
        RlinReachN.copyVar htr hrest⟩
    | cons f δ' =>
      rcases ih (δ := f :: δ') hstk he with hterm |
        ⟨n₁, n₂, C, w₁, w₂, hn, rfl, hab, hrem⟩
      · exact Or.inl (RlinAboveN.copyVar htr hterm)
      · exact Or.inr ⟨n₁ + 1, n₂, C, u ++ w₁, w₂, by omega, by simp [List.append_assoc],
          RlinAboveN.copyVar htr hab, hrem⟩
  | @push m A' B' g _ w' _ htr hrest ih =>
    cases δ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk; subst he
      exact Or.inr ⟨0, m + 1, A', [], w', by omega, rfl, RlinAboveN.refl A',
        RlinReachN.push htr hrest⟩
    | cons f δ' =>
      rcases ih (δ := g :: f :: δ') (by simp [hstk]) he with hterm |
        ⟨n₁, n₂, C, w₁, w₂, hn, rfl, hab, hrem⟩
      · exact Or.inl (RlinAboveN.push htr hterm)
      · exact Or.inr ⟨n₁ + 1, n₂, C, w₁, w₂, by omega, rfl, RlinAboveN.push htr hab, hrem⟩
  | @popTerm A' f' τ' u htr =>
    cases δ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk
      exact Or.inr ⟨0, 1, A', [], u, by omega, rfl, RlinAboveN.refl A', RlinReachN.popTerm htr⟩
    | cons f δ' =>
      injection hstk with hf _; subst hf
      exact Or.inl (RlinAboveN.popTerm htr)
  | @popVar m A' B' f' _ u w' _ htr hrest ih =>
    cases δ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk; subst he
      exact Or.inr ⟨0, m + 1, A', [], u ++ w', by omega, rfl, RlinAboveN.refl A',
        RlinReachN.popVar htr hrest⟩
    | cons f δ' =>
      injection hstk with hf htail; subst hf
      rcases ih (δ := δ') htail he with hterm |
        ⟨n₁, n₂, C, w₁, w₂, hn, rfl, hab, hrem⟩
      · exact Or.inl (RlinAboveN.popVar htr hterm)
      · exact Or.inr ⟨n₁ + 1, n₂, C, u ++ w₁, w₂, by omega, by simp [List.append_assoc],
          RlinAboveN.popVar htr hab, hrem⟩

private lemma rlinAboveN_split_prefix {V I α : Type} {G : IndexedGrammar V I α}
    {n : ℕ} {A : V} {δ₁ δ₂ : List I} {w : List α} {res : Option V}
    (h : RlinAboveN G n A (δ₁ ++ δ₂) w res) :
    (res = none ∧ RlinAboveN G n A δ₁ w none) ∨
    ∃ n₁ n₂ B w₁ w₂, n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
      RlinAboveN G n₁ A δ₁ w₁ (some B) ∧ RlinAboveN G n₂ B δ₂ w₂ res := by
  generalize hstk : δ₁ ++ δ₂ = δ at h
  induction h generalizing δ₁ with
  | refl A' =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hstk
    exact Or.inr ⟨0, 0, A', [], [], rfl, rfl, RlinAboveN.refl A', RlinAboveN.refl A'⟩
  | @copyTerm A' _ _ u htr =>
    cases δ₁ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk
      exact Or.inr ⟨0, 1, A', [], u, by omega, rfl, RlinAboveN.refl A', RlinAboveN.copyTerm htr⟩
    | cons f δ₁' => exact Or.inl ⟨rfl, RlinAboveN.copyTerm htr⟩
  | @copyVar m A' B' _ _ u w' res' htr hrest ih =>
    cases δ₁ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk
      exact Or.inr ⟨0, m + 1, A', [], u ++ w', by omega, rfl, RlinAboveN.refl A',
        RlinAboveN.copyVar htr hrest⟩
    | cons f δ₁' =>
      injection hstk with hf htail; subst hf
      rcases ih (δ₁ := f :: δ₁') (by subst htail; rfl) with ⟨rfl, hterm⟩ |
        ⟨n₁, n₂, C, w₁, w₂, hn, rfl, hab1, hab2⟩
      · exact Or.inl ⟨rfl, RlinAboveN.copyVar htr hterm⟩
      · exact Or.inr ⟨n₁ + 1, n₂, C, u ++ w₁, w₂, by omega, by simp [List.append_assoc],
          RlinAboveN.copyVar htr hab1, hab2⟩
  | @push m A' B' g _ _ w' res' htr hrest ih =>
    cases δ₁ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk
      exact Or.inr ⟨0, m + 1, A', [], w', by omega, rfl, RlinAboveN.refl A',
        RlinAboveN.push htr hrest⟩
    | cons f δ₁' =>
      injection hstk with hf htail; subst hf
      rcases ih (δ₁ := g :: f :: δ₁') (by subst htail; rfl) with
        ⟨rfl, hterm⟩ | ⟨n₁, n₂, C, w₁, w₂, hn, rfl, hab1, hab2⟩
      · exact Or.inl ⟨rfl, RlinAboveN.push htr hterm⟩
      · exact Or.inr ⟨n₁ + 1, n₂, C, w₁, w₂, by omega, rfl, RlinAboveN.push htr hab1, hab2⟩
  | @popTerm A' f' _ u htr =>
    cases δ₁ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk
      exact Or.inr ⟨0, 1, A', [], u, by omega, rfl, RlinAboveN.refl A', RlinAboveN.popTerm htr⟩
    | cons f δ₁' =>
      injection hstk with hf _; subst hf
      exact Or.inl ⟨rfl, RlinAboveN.popTerm htr⟩
  | @popVar m A' B' f' _ u w' res' htr hrest ih =>
    cases δ₁ with
    | nil =>
      rw [List.nil_append] at hstk; subst hstk
      exact Or.inr ⟨0, m + 1, A', [], u ++ w', by omega, rfl, RlinAboveN.refl A',
        RlinAboveN.popVar htr hrest⟩
    | cons f δ₁' =>
      injection hstk with hf htail; subst hf
      rcases ih (δ₁ := δ₁') htail with ⟨rfl, hterm⟩ |
        ⟨n₁, n₂, C, w₁, w₂, hn, rfl, hab1, hab2⟩
      · exact Or.inl ⟨rfl, RlinAboveN.popVar htr hterm⟩
      · exact Or.inr ⟨n₁ + 1, n₂, C, u ++ w₁, w₂, by omega, by simp [List.append_assoc],
          RlinAboveN.popVar htr hab1, hab2⟩

/-- Every right-linear indexed language is context-free (`irlinFamily ≤ cflFamily`). -/
theorem irlinFamily_le_cflFamily : irlinFamily ≤ cflFamily := by
  classical
  rintro α _ L hL
  rcases mem_irlinFamily_iff.mp hL with ⟨V, I, _, _, G, hrl, rfl⟩
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype I := Fintype.ofFinite I
  let NT := V ⊕ (V × I × V) ⊕ (V × I)
  let mkRule : NT → List (Symbol α NT) → ContextFreeRule α NT := fun lhs rhs => ⟨lhs, rhs⟩
  let rCopyTerm : Finset (ContextFreeRule α NT) :=
    G.copyRules.biUnion fun r =>
      if h : ∃ u : List α, r.2 = u.map Sum.inr then
        let u := Classical.choose h
        {mkRule (Sum.inl r.1) (u.map Symbol.terminal)} ∪
          (Finset.univ : Finset I).image fun f =>
            mkRule (Sum.inr (Sum.inr (r.1, f))) (u.map Symbol.terminal)
      else ∅
  let rCopyVar : Finset (ContextFreeRule α NT) :=
    G.copyRules.biUnion fun r =>
      if h : ∃ (u : List α) (B : V), r.2 = u.map Sum.inr ++ [Sum.inl B] then
        let u := Classical.choose h
        let B := Classical.choose (Classical.choose_spec h)
        {mkRule (Sum.inl r.1) (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inl B)])} ∪
          ((Finset.univ : Finset (I × V)).image fun p =>
            mkRule (Sum.inr (Sum.inl (r.1, p.1, p.2)))
              (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inr (Sum.inl (B, p.1, p.2)))])) ∪
          ((Finset.univ : Finset I).image fun f =>
            mkRule (Sum.inr (Sum.inr (r.1, f)))
              (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inr (Sum.inr (B, f)))]))
      else ∅
  let rPush : Finset (ContextFreeRule α NT) :=
    G.pushRules.biUnion fun r =>
      ((Finset.univ : Finset V).image fun C =>
        mkRule (Sum.inl r.1)
          [Symbol.nonterminal (Sum.inr (Sum.inl (r.2.1, r.2.2, C))),
           Symbol.nonterminal (Sum.inl C)]) ∪
      {mkRule (Sum.inl r.1) [Symbol.nonterminal (Sum.inr (Sum.inr (r.2.1, r.2.2)))]} ∪
      ((Finset.univ : Finset (I × V × V)).image fun p =>
        mkRule (Sum.inr (Sum.inl (r.1, p.1, p.2.2)))
          [Symbol.nonterminal (Sum.inr (Sum.inl (r.2.1, r.2.2, p.2.1))),
           Symbol.nonterminal (Sum.inr (Sum.inl (p.2.1, p.1, p.2.2)))]) ∪
      ((Finset.univ : Finset (I × V)).image fun p =>
        mkRule (Sum.inr (Sum.inr (r.1, p.1)))
          [Symbol.nonterminal (Sum.inr (Sum.inl (r.2.1, r.2.2, p.2))),
           Symbol.nonterminal (Sum.inr (Sum.inr (p.2, p.1)))]) ∪
      ((Finset.univ : Finset I).image fun f =>
        mkRule (Sum.inr (Sum.inr (r.1, f)))
          [Symbol.nonterminal (Sum.inr (Sum.inr (r.2.1, r.2.2)))])
  let rPopTerm : Finset (ContextFreeRule α NT) :=
    G.popRules.biUnion fun r =>
      if h : ∃ u : List α, r.2.2 = u.map Sum.inr then
        let u := Classical.choose h
        {mkRule (Sum.inr (Sum.inr (r.1, r.2.1))) (u.map Symbol.terminal)}
      else ∅
  let rPopVar : Finset (ContextFreeRule α NT) :=
    G.popRules.biUnion fun r =>
      if h : ∃ (u : List α) (B : V), r.2.2 = u.map Sum.inr ++ [Sum.inl B] then
        let u := Classical.choose h
        let B := Classical.choose (Classical.choose_spec h)
        {mkRule (Sum.inr (Sum.inl (r.1, r.2.1, B))) (u.map Symbol.terminal)}
      else ∅
  let g : ContextFreeGrammar α :=
    ⟨NT, Sum.inl G.start, rCopyTerm ∪ (rCopyVar ∪ (rPush ∪ (rPopTerm ∪ rPopVar)))⟩
  have hmap_inj : ∀ {u₁ u₂ : List α},
      (u₁.map (Sum.inr : α → V ⊕ α)) = u₂.map Sum.inr → u₁ = u₂ := fun h => by
    have := congrArg (List.filterMap fun | Sum.inl _ => none | Sum.inr a => some a) h
    simpa [List.filterMap_map] using this
  have hmap_app_inj : ∀ {u₁ u₂ : List α} {B₁ B₂ : V},
      u₁.map Sum.inr ++ [Sum.inl B₁] = u₂.map Sum.inr ++ [Sum.inl B₂] → u₁ = u₂ ∧ B₁ = B₂ := by
    intro u₁ u₂ B₁ B₂ h
    have hlen : u₁.length = u₂.length := by
      have h' := congrArg List.length h; simpa using h'
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hlen])
    injection h2 with hB _; injection hB with hB
    exact ⟨hmap_inj h1, hB⟩
  let sem : NT → List α → Prop
    | Sum.inl A, w => ∃ n, RlinReachN G n A [] w none
    | Sum.inr (Sum.inl (A, f, B)), w => ∃ n, RlinAboveN G n A [f] w (some B)
    | Sum.inr (Sum.inr (A, f)), w => ∃ n, RlinAboveN G n A [f] w none
  -- Soundness: `PTree g X` implies `sem X t.yield`.
  have hsound_tree : ∀ {X : NT} (t : PTree g X), sem X t.yield := by
    have hstrong : ∀ m : ℕ, ∀ {X : NT} (t : PTree g X), t.size ≤ m → sem X t.yield := by
      intro m
      induction m with
      | zero => intro X t ht; have := t.size_pos; omega
      | succ m ih =>
        intro X t ht
        have hterm_f : ∀ (u : List α) (f : PForest g (u.map Symbol.terminal)), f.yield = u := by
          intro u
          induction u with
          | nil => intro f; cases f; rfl
          | cons a u' ihu =>
            intro f
            cases f with
            | consTerm _ f' => simp [ihu f']
        have hterm_nt_f : ∀ (u : List α) (Y : NT)
            (f : PForest g (u.map Symbol.terminal ++ [Symbol.nonterminal Y])),
            f.size ≤ m → ∃ w, f.yield = u ++ w ∧ sem Y w := by
          intro u Y
          induction u with
          | nil =>
            intro f hf
            match f with
            | .consNode hr ch .nil =>
              have hsz : (PTree.node hr ch).size ≤ m := by
                simp only [PTree.size_node, PForest.size_consNode, PForest.size_nil] at hf ⊢; omega
              exact ⟨(PTree.node hr ch).yield, by simp,
                ih (PTree.node hr ch) hsz⟩
          | cons a u' ihu =>
            intro f hf
            match f with
            | .consTerm _ f' =>
              obtain ⟨w, hw, hsem⟩ := ihu f' (by simpa using hf)
              exact ⟨w, by simp [hw], hsem⟩
        have hpair_f : ∀ (Y₁ Y₂ : NT)
            (f : PForest g [Symbol.nonterminal Y₁, Symbol.nonterminal Y₂]),
            f.size ≤ m → ∃ w₁ w₂, f.yield = w₁ ++ w₂ ∧ sem Y₁ w₁ ∧ sem Y₂ w₂ := by
          intro Y₁ Y₂ f hf
          match f with
          | .consNode hr₁ ch₁ (.consNode hr₂ ch₂ .nil) =>
            have hsz1 : (PTree.node hr₁ ch₁).size ≤ m := by
              simp only [PTree.size_node, PForest.size_consNode, PForest.size_nil] at hf ⊢; omega
            have hsz2 : (PTree.node hr₂ ch₂).size ≤ m := by
              simp only [PTree.size_node, PForest.size_consNode, PForest.size_nil] at hf ⊢; omega
            exact ⟨(PTree.node hr₁ ch₁).yield, (PTree.node hr₂ ch₂).yield,
              by simp,
              ih (PTree.node hr₁ ch₁) hsz1, ih (PTree.node hr₂ ch₂) hsz2⟩
        have hsingle_f : ∀ (Y : NT) (f : PForest g [Symbol.nonterminal Y]),
            f.size ≤ m → sem Y f.yield := by
          intro Y f hf
          obtain ⟨w, hw, hsem⟩ := hterm_nt_f [] Y f hf
          simpa [hw] using hsem
        cases t with
        | @node rhs hr ch =>
          have hch_sz : ch.size ≤ m := by simp only [PTree.size_node] at ht; omega
          simp only [g, Finset.mem_union] at hr
          rcases hr with h1 | h2 | h3 | h4 | h5
          · simp only [rCopyTerm, Finset.mem_biUnion] at h1
            rcases h1 with ⟨r, hrG, hmem⟩
            split_ifs at hmem with hex
            · let u := Classical.choose hex
              have hu : r.2 = u.map Sum.inr := Classical.choose_spec hex
              have hrG' : (r.1, u.map Sum.inr) ∈ G.copyRules := hu ▸ hrG
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
                Finset.mem_univ, true_and] at hmem
              rcases hmem with hEq | ⟨f, hEq⟩
              · injection hEq with hX hrhs; subst hX; subst hrhs
                rw [PTree.yield_node, hterm_f u ch]; exact ⟨1, RlinReachN.copyTerm hrG'⟩
              · injection hEq with hX hrhs; subst hX; subst hrhs
                rw [PTree.yield_node, hterm_f u ch]; exact ⟨1, RlinAboveN.copyTerm hrG'⟩
            · simp at hmem
          · simp only [rCopyVar, Finset.mem_biUnion] at h2
            rcases h2 with ⟨r, hrG, hmem⟩
            split_ifs at hmem with hex
            · let u := Classical.choose hex
              let B := Classical.choose (Classical.choose_spec hex)
              have huB : r.2 = u.map Sum.inr ++ [Sum.inl B] :=
                Classical.choose_spec (Classical.choose_spec hex)
              have hrG' : (r.1, u.map Sum.inr ++ [Sum.inl B]) ∈ G.copyRules := huB ▸ hrG
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
                Finset.mem_univ, true_and] at hmem
              rcases hmem with (hEq | ⟨⟨f, C⟩, hEq⟩) | ⟨f, hEq⟩
              · injection hEq with hX hrhs; subst hX; subst hrhs
                obtain ⟨w, hw, n', hsem⟩ := hterm_nt_f u (Sum.inl B) ch hch_sz
                rw [PTree.yield_node, hw]; exact ⟨n' + 1, RlinReachN.copyVar hrG' hsem⟩
              · injection hEq with hX hrhs; subst hX; subst hrhs
                obtain ⟨w, hw, n', hsem⟩ := hterm_nt_f u (Sum.inr (Sum.inl (B, f, C))) ch hch_sz
                rw [PTree.yield_node, hw]; exact ⟨n' + 1, RlinAboveN.copyVar hrG' hsem⟩
              · injection hEq with hX hrhs; subst hX; subst hrhs
                obtain ⟨w, hw, n', hsem⟩ := hterm_nt_f u (Sum.inr (Sum.inr (B, f))) ch hch_sz
                rw [PTree.yield_node, hw]; exact ⟨n' + 1, RlinAboveN.copyVar hrG' hsem⟩
            · simp at hmem
          · simp only [rPush, Finset.mem_biUnion] at h3
            rcases h3 with ⟨r, hrG, hmem⟩
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_univ, true_and] at hmem
            rcases hmem with (((⟨C, hEq⟩ | hEq) | ⟨⟨f, C, D⟩, hEq⟩) | ⟨⟨f, C⟩, hEq⟩) | ⟨f, hEq⟩
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨w₁, w₂, hw, ⟨n₁, h1⟩, ⟨n₂, h2⟩⟩ := hpair_f _ _ ch hch_sz
              rw [PTree.yield_node, hw]
              exact ⟨n₁ + n₂ + 1,
                RlinReachN.push hrG (rlinReachN_trans (rlinAboveN_to_rlinReachN h1) h2)⟩
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨n₁, h1⟩ := hsingle_f _ ch hch_sz
              rw [PTree.yield_node]
              exact ⟨n₁ + 1,
                RlinReachN.push hrG (by simpa using rlinAboveN_to_rlinReachN (σ := []) h1)⟩
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨w₁, w₂, hw, ⟨n₁, h1⟩, ⟨n₂, h2⟩⟩ := hpair_f _ _ ch hch_sz
              rw [PTree.yield_node, hw]
              exact ⟨n₁ + n₂ + 1, RlinAboveN.push hrG (rlinAboveN_trans h1 h2)⟩
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨w₁, w₂, hw, ⟨n₁, h1⟩, ⟨n₂, h2⟩⟩ := hpair_f _ _ ch hch_sz
              rw [PTree.yield_node, hw]
              exact ⟨n₁ + n₂ + 1, RlinAboveN.push hrG (rlinAboveN_trans h1 h2)⟩
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨n₁, h1⟩ := hsingle_f _ ch hch_sz
              rw [PTree.yield_node]
              exact ⟨n₁ + 1, RlinAboveN.push hrG (rlinAboveN_weaken_none h1 [f])⟩
          · simp only [rPopTerm, Finset.mem_biUnion] at h4
            rcases h4 with ⟨r, hrG, hmem⟩
            split_ifs at hmem with hex
            · let u := Classical.choose hex
              have hu : r.2.2 = u.map Sum.inr := Classical.choose_spec hex
              have hrG' : (r.1, r.2.1, u.map Sum.inr) ∈ G.popRules := hu ▸ hrG
              simp only [Finset.mem_singleton] at hmem
              injection hmem with hX hrhs; subst hX; subst hrhs
              rw [PTree.yield_node, hterm_f u ch]; exact ⟨1, RlinAboveN.popTerm hrG'⟩
            · simp at hmem
          · simp only [rPopVar, Finset.mem_biUnion] at h5
            rcases h5 with ⟨r, hrG, hmem⟩
            split_ifs at hmem with hex
            · let u := Classical.choose hex
              let B := Classical.choose (Classical.choose_spec hex)
              have huB : r.2.2 = u.map Sum.inr ++ [Sum.inl B] :=
                Classical.choose_spec (Classical.choose_spec hex)
              have hrG' : (r.1, r.2.1, u.map Sum.inr ++ [Sum.inl B]) ∈ G.popRules := huB ▸ hrG
              simp only [Finset.mem_singleton] at hmem
              injection hmem with hX hrhs; subst hX; subst hrhs
              rw [PTree.yield_node, hterm_f u ch]
              exact ⟨1, by simpa using RlinAboveN.popVar hrG' (RlinAboveN.refl B)⟩
            · simp at hmem
    exact fun {_} t => hstrong t.size t le_rfl
  -- Completeness for `RlinAboveN G n A [f] w res` by strong induction on `n`:
  have hcomp_above : ∀ n : ℕ, ∀ {A : V} {f : I} {w : List α} {res : Option V},
      RlinAboveN G n A [f] w res →
      match res with
      | some B => g.Derives [Symbol.nonterminal (Sum.inr (Sum.inl (A, f,
        B)))] (w.map Symbol.terminal)
      | none => g.Derives [Symbol.nonterminal (Sum.inr (Sum.inr (A,
        f)))] (w.map Symbol.terminal) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro A f w res ha
      cases ha with
      | copyTerm htr =>
        have hr : mkRule (Sum.inr (Sum.inr (A, f))) (w.map Symbol.terminal) ∈ g.rules := by
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(A, w.map Sum.inr), htr, ?_⟩)
          have hex : ∃ u' : List α, w.map (Sum.inr : α → V ⊕ α) = u'.map Sum.inr := ⟨w, rfl⟩
          simp only [hex, ↓reduceDIte]
          have heq := hmap_inj (Classical.choose_spec hex)
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩)
          simp only [mkRule, ← heq]
        exact Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      | @copyVar m _ B _ _ u w' _ htr hrest =>
        have hrec := ihn m (Nat.lt_succ_self m) hrest
        have hex : ∃ (u' : List α) (B' : V),
            u.map Sum.inr ++ [Sum.inl B] = u'.map Sum.inr ++ [Sum.inl B'] := ⟨u, B, rfl⟩
        have hpair := hmap_app_inj (Classical.choose_spec (Classical.choose_spec hex))
        cases res with
        | none =>
          have hr : mkRule (Sum.inr (Sum.inr (A, f)))
              (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inr (Sum.inr (B, f)))]) ∈
              g.rules := by
            refine Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨(A, u.map Sum.inr ++ [Sum.inl B]), htr, ?_⟩))
            simp only [hex, ↓reduceDIte]
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩)
            have h1 := hpair.1; have h2 := hpair.2
            dsimp only [mkRule]; rw [← h2, ← h1]
          have h1 : g.Derives [Symbol.nonterminal (Sum.inr (Sum.inr (A, f)))]
              (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inr (Sum.inr (B, f)))]) :=
            Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
          simpa [List.map_append] using h1.trans (hrec.append_left (u.map Symbol.terminal))
        | some C =>
          have hr : mkRule (Sum.inr (Sum.inl (A, f, C)))
              (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inr (Sum.inl (B, f, C)))]) ∈
              g.rules := by
            refine Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨(A, u.map Sum.inr ++ [Sum.inl B]), htr, ?_⟩))
            simp only [hex, ↓reduceDIte]
            refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(f, C), Finset.mem_univ _, ?_⟩))
            have h1 := hpair.1; have h2 := hpair.2
            dsimp only [mkRule]; rw [← h2, ← h1]
          have h1 : g.Derives [Symbol.nonterminal (Sum.inr (Sum.inl (A, f, C)))]
              (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inr (Sum.inl (B, f, C)))]) :=
            Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
          simpa [List.map_append] using h1.trans (hrec.append_left (u.map Symbol.terminal))
      | @push m _ B gIdx _ _ _ _ htr hrest =>
        rcases rlinAboveN_split_prefix (δ₁ := [gIdx]) (δ₂ := [f]) hrest with
          ⟨rfl, hterm⟩ | ⟨n₁, n₂, C, w₁, w₂, hn, rfl, h1, h2⟩
        · have hd1 := ihn m (Nat.lt_succ_self m) hterm
          have hr : mkRule (Sum.inr (Sum.inr (A, f)))
              [Symbol.nonterminal (Sum.inr (Sum.inr (B, gIdx)))] ∈ g.rules := by
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨(A, B, gIdx), htr, ?_⟩)))
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩)
          exact (Relation.ReflTransGen.single
            ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩).trans hd1
        · have hd1 := ihn n₁ (by omega) h1
          have hd2 := ihn n₂ (by omega) h2
          cases res with
          | none =>
            have hr : mkRule (Sum.inr (Sum.inr (A, f)))
                [Symbol.nonterminal (Sum.inr (Sum.inl (B, gIdx, C))),
                 Symbol.nonterminal (Sum.inr (Sum.inr (C, f)))] ∈ g.rules := by
              refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨(A, B, gIdx), htr, ?_⟩)))
              refine Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(f, C), Finset.mem_univ _, rfl⟩))
            have hstep : g.Derives [Symbol.nonterminal (Sum.inr (Sum.inr (A, f)))]
                ([Symbol.nonterminal (Sum.inr (Sum.inl (B, gIdx, C)))] ++
                  [Symbol.nonterminal (Sum.inr (Sum.inr (C, f)))]) :=
              Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
            have hmid := hd1.append_right [Symbol.nonterminal (Sum.inr (Sum.inr (C, f)))]
            have hfin := hd2.append_left (w₁.map Symbol.terminal)
            simpa [List.map_append] using (hstep.trans hmid).trans hfin
          | some D =>
            have hr : mkRule (Sum.inr (Sum.inl (A, f, D)))
                [Symbol.nonterminal (Sum.inr (Sum.inl (B, gIdx, C))),
                 Symbol.nonterminal (Sum.inr (Sum.inl (C, f, D)))] ∈ g.rules := by
              refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨(A, B, gIdx), htr, ?_⟩)))
              refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(f, C, D), Finset.mem_univ _, rfl⟩)))
            have hstep : g.Derives [Symbol.nonterminal (Sum.inr (Sum.inl (A, f, D)))]
                ([Symbol.nonterminal (Sum.inr (Sum.inl (B, gIdx, C)))] ++
                  [Symbol.nonterminal (Sum.inr (Sum.inl (C, f, D)))]) :=
              Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
            have hmid := hd1.append_right [Symbol.nonterminal (Sum.inr (Sum.inl (C, f, D)))]
            have hfin := hd2.append_left (w₁.map Symbol.terminal)
            simpa [List.map_append] using (hstep.trans hmid).trans hfin
      | popTerm htr =>
        have hr : mkRule (Sum.inr (Sum.inr (A, f))) (w.map Symbol.terminal) ∈ g.rules := by
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(A, f, w.map Sum.inr), htr, ?_⟩))))
          have hex : ∃ u' : List α, w.map (Sum.inr : α → V ⊕ α) = u'.map Sum.inr := ⟨w, rfl⟩
          simp only [hex, ↓reduceDIte]
          have heq := hmap_inj (Classical.choose_spec hex)
          rw [Finset.mem_singleton]
          simp only [mkRule, ← heq]
        exact Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      | @popVar _ _ B _ _ u _ _ htr hrest =>
        cases hrest with
        | refl _ =>
          have hex : ∃ (u' : List α) (B' : V),
              u.map Sum.inr ++ [Sum.inl B] = u'.map Sum.inr ++ [Sum.inl B'] := ⟨u, B, rfl⟩
          have hpair := hmap_app_inj (Classical.choose_spec (Classical.choose_spec hex))
          have hr : mkRule (Sum.inr (Sum.inl (A, f, B))) (u.map Symbol.terminal) ∈ g.rules := by
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨(A, f, u.map Sum.inr ++ [Sum.inl B]), htr, ?_⟩))))
            simp only [hex, ↓reduceDIte, Finset.mem_singleton]
            have h1 := hpair.1; have h2 := hpair.2
            dsimp only [mkRule]; rw [← h2, ← h1]
          simpa using Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
  -- Completeness for `RlinReachN G n A [] w none` by strong induction on `n`:
  have hcomp_reach : ∀ n : ℕ, ∀ {A : V} {w : List α},
      RlinReachN G n A [] w none →
      g.Derives [Symbol.nonterminal (Sum.inl A)] (w.map Symbol.terminal) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro A w hr0
      cases hr0 with
      | copyTerm htr =>
        have hr : mkRule (Sum.inl A) (w.map Symbol.terminal) ∈ g.rules := by
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(A, w.map Sum.inr), htr, ?_⟩)
          have hex : ∃ u' : List α, w.map (Sum.inr : α → V ⊕ α) = u'.map Sum.inr := ⟨w, rfl⟩
          simp only [hex, ↓reduceDIte]
          have heq := hmap_inj (Classical.choose_spec hex)
          exact Finset.mem_union_left _ (by rw [Finset.mem_singleton]; simp only [mkRule, ← heq])
        exact Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      | @copyVar m _ B _ u w' _ htr hrest =>
        have hrec := ihn m (Nat.lt_succ_self m) hrest
        have hex : ∃ (u' : List α) (B' : V),
            u.map Sum.inr ++ [Sum.inl B] = u'.map Sum.inr ++ [Sum.inl B'] := ⟨u, B, rfl⟩
        have hpair := hmap_app_inj (Classical.choose_spec (Classical.choose_spec hex))
        have hr : mkRule (Sum.inl A)
            (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inl B)]) ∈ g.rules := by
          refine Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨(A, u.map Sum.inr ++ [Sum.inl B]), htr, ?_⟩))
          simp only [hex, ↓reduceDIte]
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [Finset.mem_singleton]
          have h1 := hpair.1; have h2 := hpair.2
          dsimp only [mkRule]; rw [← h2, ← h1]
        have h1 : g.Derives [Symbol.nonterminal (Sum.inl A)]
            (u.map Symbol.terminal ++ [Symbol.nonterminal (Sum.inl B)]) :=
          Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
        simpa [List.map_append] using h1.trans (hrec.append_left (u.map Symbol.terminal))
      | @push m _ B f _ _ _ htr hrest =>
        rcases rlinReachN_split_prefix (δ := [f]) (σ := []) hrest with
          hterm | ⟨n₁, n₂, C, w₁, w₂, hn, rfl, h1, h2⟩
        · have hd1 := hcomp_above m hterm
          have hr : mkRule (Sum.inl A) [Symbol.nonterminal (Sum.inr (Sum.inr (B,
            f)))] ∈ g.rules := by
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨(A, B, f), htr, ?_⟩)))
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
          exact (Relation.ReflTransGen.single
            ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩).trans hd1
        · have hd1 := hcomp_above n₁ h1
          have hd2 := ihn n₂ (by omega) h2
          have hr : mkRule (Sum.inl A)
              [Symbol.nonterminal (Sum.inr (Sum.inl (B, f, C))),
               Symbol.nonterminal (Sum.inl C)] ∈ g.rules := by
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨(A, B, f), htr, ?_⟩)))
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨C, Finset.mem_univ C, rfl⟩))))
          have hstep : g.Derives [Symbol.nonterminal (Sum.inl A)]
              ([Symbol.nonterminal (Sum.inr (Sum.inl (B, f, C)))] ++
                [Symbol.nonterminal (Sum.inl C)]) :=
            Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
          have hmid := hd1.append_right [Symbol.nonterminal (Sum.inl C)]
          have hfin := hd2.append_left (w₁.map Symbol.terminal)
          simpa [List.map_append] using (hstep.trans hmid).trans hfin
  refine mem_cflFamily_iff.mpr ⟨g, ?_⟩
  ext w
  rw [IndexedGrammar.mem_lang]
  constructor
  · intro hw
    obtain ⟨t, rfl⟩ := mem_cfg_language_iff_ptree.mp hw
    obtain ⟨n, hreach⟩ := hsound_tree t
    simpa using rlinReachN_to_derives hreach
  · intro hw
    obtain ⟨n, hreach⟩ := rlinReachN_of_derives hrl hw
    exact hcomp_reach n hreach

/-- Right-linear indexed languages equal context-free languages (`IRLIN = CFL`,
Duske–Parchmann 1984, cited in `main.tex:1090, 1118`). -/
theorem irlinFamily_eq_cflFamily : irlinFamily = cflFamily :=
  le_antisymm irlinFamily_le_cflFamily cflFamily_le_irlinFamily

/-- `irlinFamily` is a full trio. -/
theorem isFullTrio_irlinFamily : IsFullTrio irlinFamily := by
  rw [irlinFamily_eq_cflFamily]
  exact isFullTrio_cflFamily

end IRLINLeCFL

end Papers.arxiv_2212_01301

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Carton, Sylvain Perifel,
   "Deterministic pushdown automata can compress some normal sequences", arXiv:2205.00734,
   https://arxiv.org/abs/2205.00734, DOI: https://doi.org/10.46298/lmcs-20(3:15)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.Termination
import Mathlib.Data.List.Chain

/-!
# Adjacent-Pair Cancellation Rewriting System

This module formalizes the rewriting system `→` on `List A` from Section 3 of Olivier Carton
and Sylvain Perifel, *Deterministic pushdown automata can compress some normal sequences*
(`arXiv:2205.00734`, `main.tex` lines 311–358):

* `RewriteStep`: `w → w'` iff `w = u ++ [a, a] ++ v` and `w' = u ++ v`.
* `rewriteStep_terminating` and `rewriteStep_confluent`: the unlabeled Lemma at `main.tex:324–326`
  proving that `→` is Noetherian (terminating, with no infinite chain) and confluent, via
  `Cslib`'s Newman's lemma (`Relation.LocallyConfluent.terminating_toConfluent`).
* `reduceWord`: the unique irreducible normal form `ŵ` of `w` (`existsUnique_normal_rewriteStep`),
  equivalence `w ∼ w'`, congruence under concatenation, and cancellation of even palindromes
  `reduceWord (w ++ w.reverse) = []`.
-/

public section

namespace Papers.arxiv_2205_00734

/-- Single-step adjacent duplicate cancellation `w → w'`: `w = u a a v` and `w' = u v`
(`main.tex` lines 312–316). -/
def RewriteStep {A : Type*} (w w' : List A) : Prop :=
  ∃ (u v : List A) (a : A), w = u ++ [a, a] ++ v ∧ w' = u ++ v

theorem rewriteStep_length {A : Type*} {w w' : List A} (h : RewriteStep w w') :
    w'.length + 2 = w.length := by
  rcases h with ⟨u, v, a, rfl, rfl⟩
  simp
  omega

/-- The relation `→` is Noetherian (`Relation.Terminating`, i.e., reverse-well-founded)
(`main.tex` lines 324–326, 328–329). -/
theorem rewriteStep_terminating (A : Type*) : Relation.Terminating (@RewriteStep A) := by
  refine Subrelation.wf (r := InvImage (· < ·) List.length) ?_
    (InvImage.wf List.length Nat.lt_wfRel.wf)
  intro x y h
  change x.length < y.length
  have := rewriteStep_length h
  omega

/-- Equivalent chain-free formulation of Noetherianity (`main.tex` lines 319–320). -/
theorem rewriteStep_no_infinite_chain (A : Type*) :
    IsEmpty { f : ℕ → List A // ∀ n, RewriteStep (f n) (f (n + 1)) } :=
  Relation.Terminating.iff_isEmpty_chain.mp (rewriteStep_terminating A)

private theorem rewriteStep_local_confluence_aux {A : Type*} {w w₁ w₂ : List A}
    {u₁ v₁ u₂ v₂ : List A} {a b : A}
    (h₁ : w = u₁ ++ [a, a] ++ v₁) (hw₁ : w₁ = u₁ ++ v₁)
    (h₂ : w = u₂ ++ [b, b] ++ v₂) (hw₂ : w₂ = u₂ ++ v₂)
    (hle : u₁.length ≤ u₂.length) :
    Relation.Join (Relation.ReflTransGen (@RewriteStep A)) w₁ w₂ := by
  have heq : u₁ ++ ([a, a] ++ v₁) = u₂ ++ ([b, b] ++ v₂) := by
    simpa [List.append_assoc] using h₁.symm.trans h₂
  have hex : ∃ r : List A, u₂ = u₁ ++ r ∧ [a, a] ++ v₁ = r ++ ([b, b] ++ v₂) := by
    rcases List.append_eq_append_iff.mp heq with ⟨r, rfl, hr⟩ | ⟨s, rfl, hs⟩
    · exact ⟨r, rfl, hr⟩
    · have hs0 : s.length = 0 := by
        have := congrArg List.length (rfl : u₂ ++ s = u₂ ++ s)
        simp only [List.length_append] at hle
        omega
      rcases List.eq_nil_of_length_eq_zero hs0 with rfl
      exact ⟨[], by simp, by simpa using hs.symm⟩
  rcases hex with ⟨r, rfl, hr⟩
  rcases r with _ | ⟨c₁, _ | ⟨c₂, mid⟩⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr
    rcases hr with ⟨rfl, _, rfl⟩
    refine ⟨w₁, .refl, ?_⟩
    rw [hw₁, hw₂, List.append_nil]
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    refine ⟨u₁ ++ [a] ++ v₂, ?_, ?_⟩
    · rw [hw₁, List.append_assoc, List.singleton_append]
    · rw [hw₂]
  · simp only [List.cons_append, List.cons.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    refine ⟨u₁ ++ mid ++ v₂, .single ?_, .single ?_⟩
    · refine ⟨u₁ ++ mid, v₂, b, ?_, rfl⟩
      rw [hw₁]
      simp [List.append_assoc]
    · refine ⟨u₁, mid ++ v₂, a, ?_, by simp [List.append_assoc]⟩
      rw [hw₂]
      simp [List.append_assoc]

/-- The relation `→` is locally confluent (`main.tex` lines 329–340). -/
theorem rewriteStep_locallyConfluent (A : Type*) : Relation.LocallyConfluent (@RewriteStep A) := by
  intro w w₁ w₂ h₁ h₂
  rcases h₁ with ⟨u₁, v₁, a, h₁, hw₁⟩
  rcases h₂ with ⟨u₂, v₂, b, h₂, hw₂⟩
  rcases le_total u₁.length u₂.length with hle | hle
  · exact rewriteStep_local_confluence_aux h₁ hw₁ h₂ hw₂ hle
  · rcases rewriteStep_local_confluence_aux h₂ hw₂ h₁ hw₁ hle with ⟨z, hz₁, hz₂⟩
    exact ⟨z, hz₂, hz₁⟩

/-- The relation `→` is confluent (Lemma at `main.tex:324–326`, via Newman's lemma). -/
theorem rewriteStep_confluent (A : Type*) : Relation.Confluent (@RewriteStep A) :=
  Relation.LocallyConfluent.terminating_toConfluent
    (rewriteStep_locallyConfluent A) (rewriteStep_terminating A)

/-- The relation `→` is convergent (both Noetherian and confluent; `main.tex:324–326`). -/
theorem rewriteStep_convergent (A : Type*) : Relation.Convergent (@RewriteStep A) :=
  ⟨rewriteStep_confluent A, rewriteStep_terminating A⟩

/-- Every word `w` reduces to a unique irreducible word `ŵ` (`main.tex` lines 343–345). -/
theorem existsUnique_normal_rewriteStep {A : Type*} (w : List A) :
    ∃! wHat : List A, Relation.ReflTransGen (@RewriteStep A) w wHat ∧
      Relation.Normal (@RewriteStep A) wHat :=
  (rewriteStep_convergent A).unique_normal w

theorem rewriteStep_append_left {A : Type*} (u : List A) {w w' : List A} (h : RewriteStep w w') :
    RewriteStep (u ++ w) (u ++ w') := by
  rcases h with ⟨p, q, a, rfl, rfl⟩
  exact ⟨u ++ p, q, a, by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem rewriteStep_append_right {A : Type*} {w w' : List A} (h : RewriteStep w w') (v : List A) :
    RewriteStep (w ++ v) (w' ++ v) := by
  rcases h with ⟨p, q, a, rfl, rfl⟩
  exact ⟨p, q ++ v, a, by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem reflTransGen_rewriteStep_append_left {A : Type*} (u : List A) {w w' : List A}
    (h : Relation.ReflTransGen (@RewriteStep A) w w') :
    Relation.ReflTransGen (@RewriteStep A) (u ++ w) (u ++ w') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (rewriteStep_append_left u hstep)

theorem reflTransGen_rewriteStep_append_right {A : Type*} {w w' : List A}
    (h : Relation.ReflTransGen (@RewriteStep A) w w') (v : List A) :
    Relation.ReflTransGen (@RewriteStep A) (w ++ v) (w' ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (rewriteStep_append_right hstep v)

/-- A word is irreducible (`Relation.Normal RewriteStep`) iff it contains no two consecutive
identical symbols (`List.IsChain (· ≠ ·)`; `main.tex` lines 316–317). -/
theorem normal_rewriteStep_iff_isChain {A : Type*} (w : List A) :
    Relation.Normal (@RewriteStep A) w ↔ w.IsChain (· ≠ ·) := by
  rw [Relation.normal_iff]
  constructor
  · intro hnorm
    induction w with
    | nil => exact List.IsChain.nil
    | cons a ws ih =>
      cases ws with
      | nil => exact List.IsChain.singleton a
      | cons b rest =>
        refine List.IsChain.cons_cons ?_ (ih ?_)
        · intro hab
          subst hab
          exact hnorm rest ⟨[], rest, a, rfl, rfl⟩
        · intro y hy
          exact hnorm (a :: y) (rewriteStep_append_left [a] hy)
  · intro hchain y hy
    rcases hy with ⟨u, v, a, rfl, _⟩
    have hsub : [a, a] <:+: u ++ [a, a] ++ v := ⟨u, v, rfl⟩
    have hch := hchain.infix hsub
    exact (List.isChain_cons_cons.mp hch).1 rfl

/-- Push-or-cancel step on a bottom-up reduced word: appending `a` cancels if the last element
equals `a`, and appends `a` otherwise. -/
def pushReduce {A : Type*} [DecidableEq A] (s : List A) (a : A) : List A :=
  match s.reverse with
  | [] => [a]
  | b :: rest => if b = a then rest.reverse else s ++ [a]

@[simp]
theorem pushReduce_nil {A : Type*} [DecidableEq A] (a : A) :
    pushReduce [] a = [a] := by
  rfl

theorem pushReduce_append_singleton {A : Type*} [DecidableEq A] (s : List A) (b a : A) :
    pushReduce (s ++ [b]) a = if b = a then s else s ++ [b, a] := by
  unfold pushReduce
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.reverse_reverse, List.append_assoc]

/-- The unique irreducible normal form `ŵ` of a word `w`, computed left-to-right by the stack
cancellation rule. -/
def reduceWord {A : Type*} [DecidableEq A] (w : List A) : List A :=
  w.foldl pushReduce []

theorem reduceWord_eq_foldl {A : Type*} [DecidableEq A] (w : List A) :
    reduceWord w = w.foldl pushReduce [] := by rfl

@[simp]
theorem reduceWord_nil {A : Type*} [DecidableEq A] : reduceWord ([] : List A) = [] := by
  rfl

theorem reduceWord_append_singleton {A : Type*} [DecidableEq A] (w : List A) (a : A) :
    reduceWord (w ++ [a]) = pushReduce (reduceWord w) a := by
  simp [reduceWord]

private theorem isChain_pushReduce {A : Type*} [DecidableEq A] {s : List A}
    (hs : s.IsChain (· ≠ ·)) (a : A) :
    (pushReduce s a).IsChain (· ≠ ·) := by
  rcases s.eq_nil_or_concat with rfl | ⟨t, b, rfl⟩
  · simp [pushReduce]
  · rw [List.concat_eq_append] at hs ⊢
    rw [pushReduce_append_singleton]
    split_ifs with hba
    · exact hs.infix ⟨[], [b], by simp⟩
    · have heq : t ++ [b, a] = (t ++ [b]) ++ [a] := by simp [List.append_assoc]
      rw [heq, List.isChain_append]
      refine ⟨hs, List.IsChain.singleton a, ?_⟩
      intro x hx y hy
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b []),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx
      subst hy
      exact hba

theorem normal_reduceWord {A : Type*} [DecidableEq A] (w : List A) :
    Relation.Normal (@RewriteStep A) (reduceWord w) := by
  rw [normal_rewriteStep_iff_isChain]
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [reduceWord_append_singleton]
    exact isChain_pushReduce ih a

theorem reflTransGen_reduceWord {A : Type*} [DecidableEq A] (w : List A) :
    Relation.ReflTransGen (@RewriteStep A) w (reduceWord w) := by
  induction w using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton w a ih =>
    rw [reduceWord_append_singleton]
    have h1 : Relation.ReflTransGen (@RewriteStep A) (w ++ [a]) (reduceWord w ++ [a]) :=
      reflTransGen_rewriteStep_append_right ih [a]
    rcases (reduceWord w).eq_nil_or_concat with hnil | ⟨t, b, heq⟩
    · rw [hnil] at h1 ⊢
      simpa [pushReduce] using h1
    · rw [List.concat_eq_append] at heq
      rw [heq] at h1 ⊢
      rw [pushReduce_append_singleton]
      split_ifs with hba
      · subst hba
        exact h1.tail ⟨t, [], b, by simp [List.append_assoc], by simp⟩
      · simpa [List.append_assoc] using h1

/-- Characterization: `reduceWord w` is the unique irreducible word reachable from `w`. -/
theorem reduceWord_eq_of_reflTransGen_normal {A : Type*} [DecidableEq A] {w wHat : List A}
    (hreach : Relation.ReflTransGen (@RewriteStep A) w wHat)
    (hnorm : Relation.Normal (@RewriteStep A) wHat) :
    wHat = reduceWord w :=
  ((existsUnique_normal_rewriteStep w).unique ⟨hreach, hnorm⟩
    ⟨reflTransGen_reduceWord w, normal_reduceWord w⟩)

/-- Equivalence relation `w ∼ w'` defined by `ŵ = ŵ'` (`main.tex` lines 345–353). -/
theorem eqvGen_rewriteStep_iff_reduceWord_eq {A : Type*} [DecidableEq A] {w₁ w₂ : List A} :
    Relation.EqvGen (@RewriteStep A) w₁ w₂ ↔ reduceWord w₁ = reduceWord w₂ := by
  have hcr : Relation.ChurchRosser (@RewriteStep A) :=
    Relation.confluent_iff_churchRosser.mp (rewriteStep_confluent A)
  constructor
  · intro heqv
    have h1 : Relation.EqvGen (@RewriteStep A) (reduceWord w₁) (reduceWord w₂) :=
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.ReflTransGen.to_eqvGen (reflTransGen_reduceWord w₁)))
        (Relation.EqvGen.trans _ _ _ heqv
          (Relation.ReflTransGen.to_eqvGen (reflTransGen_reduceWord w₂)))
    exact hcr.normal_eq (normal_reduceWord w₁) (normal_reduceWord w₂) h1
  · intro heq
    have h1 := Relation.ReflTransGen.to_eqvGen (reflTransGen_reduceWord w₁)
    have h2 := Relation.ReflTransGen.to_eqvGen (reflTransGen_reduceWord w₂)
    rw [heq] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)

theorem reduceWord_append {A : Type*} [DecidableEq A] (u v : List A) :
    reduceWord (u ++ v) = reduceWord (reduceWord u ++ reduceWord v) := by
  have h1 : Relation.ReflTransGen (@RewriteStep A) (u ++ v) (reduceWord u ++ v) :=
    reflTransGen_rewriteStep_append_right (reflTransGen_reduceWord u) v
  have h2 : Relation.ReflTransGen (@RewriteStep A) (reduceWord u ++ v)
      (reduceWord u ++ reduceWord v) :=
    reflTransGen_rewriteStep_append_left (reduceWord u) (reflTransGen_reduceWord v)
  have h3 : Relation.ReflTransGen (@RewriteStep A) (u ++ v)
      (reduceWord (reduceWord u ++ reduceWord v)) :=
    (h1.trans h2).trans (reflTransGen_reduceWord _)
  exact (reduceWord_eq_of_reflTransGen_normal h3 (normal_reduceWord _)).symm

/-- Congruence of `∼` under word concatenation (`main.tex` lines 353–354). -/
theorem reduceWord_append_congr {A : Type*} [DecidableEq A] {u u' v v' : List A}
    (hu : reduceWord u = reduceWord u') (hv : reduceWord v = reduceWord v') :
    reduceWord (u ++ v) = reduceWord (u' ++ v') := by
  rw [reduceWord_append, hu, hv, ← reduceWord_append]

/-- Every even palindrome `w w̃` reduces to the empty word (`main.tex` lines 354–356). -/
theorem reduceWord_append_reverse {A : Type*} [DecidableEq A] (w : List A) :
    reduceWord (w ++ w.reverse) = [] := by
  have hreach : Relation.ReflTransGen (@RewriteStep A) (w ++ w.reverse) [] := by
    induction w using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton w a ih =>
      have hstep : RewriteStep ((w ++ [a]) ++ (w ++ [a]).reverse) (w ++ w.reverse) :=
        ⟨w, w.reverse, a, by simp [List.append_assoc], rfl⟩
      exact Relation.ReflTransGen.head hstep ih
  exact (reduceWord_eq_of_reflTransGen_normal hreach
    ((normal_rewriteStep_iff_isChain []).mpr List.IsChain.nil)).symm

/-- A pair `[a, a]` of identical symbols reduces to the empty word. -/
theorem reduceWord_pair_eq_nil {A : Type*} [DecidableEq A] (a : A) :
    reduceWord [a, a] = [] :=
  reduceWord_append_reverse [a]

end Papers.arxiv_2205_00734

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "Abductive Reasoning in
   Intuitionistic Propositional Logic via Theorem Synthesis", arXiv:2205.05728,
   https://arxiv.org/abs/2205.05728. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2205_05728.Abduction

import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Mints Normal Form, Set-Partition Variable Labeling, and Canonical Premises (Section 4)

This module formalizes the core constructions and theorems of Section 4 (`main.tex:908-1020`) of
Paul Tarau, *"Abductive Reasoning in Intuitionistic Propositional Logic via Theorem Synthesis"*
(`arXiv:2205.05728`):

- **Mints' normal form and equiprovability theorem (`main.tex:914-922`)**: the eight Mints clause
  shapes (`IsMintsClause`), a linear-size Tseitin-style transformation (`mintsTransform`,
  `mintsTransform_length_le`), and a constructive proof that every `Proposition Atom` is
  intuitionistically equiprovable with `X_f → g` over `Atom ⊕ ℕ` (`mints_equiprovability`).
- **Variable labeling via partitions (`part_as_equiv/2`, `main.tex:969-1011`)**: `complementMasks`,
  `fillMask`, and `partAsEquivList`, proved to enumerate without duplicates all length-`n` lists
  with first-occurrence order `Us` (`mem_partAsEquivList_iff`, `nodup_partAsEquivList`), with exact
  cardinality `Nat.stirlingSecond n Us.length` (`length_partAsEquivList_eq_stirlingSecond`),
  verifying **Example 8** (`main.tex:1001-1011`, all 7 lists for `n = 4, [a, b]`).
- **Mints premise synthesis (`main.tex:930-966, 1013-1020`)**: DCG clause and conjunct generators
  (`mintsFormulaSteps`, `mintsConjuncts`, `anyMintsPremise`, `weakestMintsPremise`) with soundness
  for every deductive prover (`mem_anyMintsPremise_sound`).
-/

public section

universe u

namespace Papers.arxiv_2205_05728

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### Section 4.1: Mints Clauses and Mints' Equiprovability Theorem (`main.tex:914-922`) -/

/-- The eight canonical Mints clause forms (`main.tex:919, 938-941`):
`p`, `~p`, `p → q`, `(p → q) → r`, `p → (q → r)`, `p → (q ∨ r)`, `p → ~q`, `~p → q`. -/
inductive IsMintsClause {Atom : Type u} : ExtFormula Atom → Prop where
  /-- Positive atomic literal `p`. -/
  | atom (p : Atom) : IsMintsClause (.atom p)
  /-- Negated atomic literal `~p`. -/
  | neg (p : Atom) : IsMintsClause (.neg (.atom p))
  /-- Atomic implication `p → q`. -/
  | imp (p q : Atom) : IsMintsClause (.imp (.atom p) (.atom q))
  /-- Nested left implication `(p → q) → r`. -/
  | impImpLeft (p q r : Atom) : IsMintsClause (.imp (.imp (.atom p) (.atom q)) (.atom r))
  /-- Nested right implication `p → (q → r)`. -/
  | impImpRight (p q r : Atom) : IsMintsClause (.imp (.atom p) (.imp (.atom q) (.atom r)))
  /-- Disjunctive head implication `p → (q ∨ r)`. -/
  | impOr (p q r : Atom) : IsMintsClause (.imp (.atom p) (.or (.atom q) (.atom r)))
  /-- Negated head implication `p → ~q`. -/
  | impNeg (p q : Atom) : IsMintsClause (.imp (.atom p) (.neg (.atom q)))
  /-- Negated antecedent implication `~p → q`. -/
  | negImp (p q : Atom) : IsMintsClause (.imp (.neg (.atom p)) (.atom q))

/-- Recursive state-passing Tseitin/Mints transformation (`main.tex:914-921`) allocating fresh
indices `≥ next` in `Atom ⊕ ℕ` and returning `(clauses, rootAtom, next')`. -/
@[expose] def mintsTransformAux {Atom : Type u} (next : ℕ) :
    Proposition Atom → List (ExtFormula (Atom ⊕ ℕ)) × (Atom ⊕ ℕ) × ℕ
  | .atom p => ([], .inl p, next)
  | .falsum => ([.neg (.atom (.inr next))], .inr next, next + 1)
  | .and A B =>
    let rA := mintsTransformAux next A
    let rB := mintsTransformAux rA.2.2 B
    let x : Atom ⊕ ℕ := .inr rB.2.2
    let cs := rA.1 ++ rB.1 ++
      [ .imp (.atom x) (.atom rA.2.1),
        .imp (.atom x) (.atom rB.2.1),
        .imp (.atom rA.2.1) (.imp (.atom rB.2.1) (.atom x)) ]
    (cs, x, rB.2.2 + 1)
  | .or A B =>
    let rA := mintsTransformAux next A
    let rB := mintsTransformAux rA.2.2 B
    let x : Atom ⊕ ℕ := .inr rB.2.2
    let cs := rA.1 ++ rB.1 ++
      [ .imp (.atom x) (.or (.atom rA.2.1) (.atom rB.2.1)),
        .imp (.atom rA.2.1) (.atom x),
        .imp (.atom rB.2.1) (.atom x) ]
    (cs, x, rB.2.2 + 1)
  | .imp A B =>
    let rA := mintsTransformAux next A
    let rB := mintsTransformAux rA.2.2 B
    let x : Atom ⊕ ℕ := .inr rB.2.2
    let cs := rA.1 ++ rB.1 ++
      [ .imp (.atom x) (.imp (.atom rA.2.1) (.atom rB.2.1)),
        .imp (.imp (.atom rA.2.1) (.atom rB.2.1)) (.atom x) ]
    (cs, x, rB.2.2 + 1)

/-- Linear-size Mints normal-form transformation (`main.tex:914-921`): maps any formula `f` to a
list of Mints clauses `X_f` and a target atom `g` over `Atom ⊕ ℕ`. -/
@[expose] def mintsTransform {Atom : Type u} (f : Proposition Atom) :
    List (ExtFormula (Atom ⊕ ℕ)) × (Atom ⊕ ℕ) :=
  let r := mintsTransformAux 0 f
  (r.1, r.2.1)

private theorem mintsTransformAux_props {Atom : Type u} (next : ℕ) (f : Proposition Atom) :
    (∀ c ∈ (mintsTransformAux next f).1, IsMintsClause c) ∧
    (mintsTransformAux next f).1.length ≤ 3 * propSize f ∧
    next ≤ (mintsTransformAux next f).2.2 ∧
    (mintsTransformAux next f).2.2 ≤ next + propSize f ∧
    (∀ k, (mintsTransformAux next f).2.1 = .inr k →
      next ≤ k ∧ k < (mintsTransformAux next f).2.2) := by
  induction f generalizing next with
  | atom p =>
    simp [mintsTransformAux]
  | falsum =>
    refine ⟨?_, by simp [mintsTransformAux], by simp [mintsTransformAux],
      by simp [mintsTransformAux], ?_⟩
    · intro c hc
      simp only [mintsTransformAux, List.mem_singleton] at hc
      subst hc
      exact IsMintsClause.neg _
    · intro k hk
      simp only [mintsTransformAux, Sum.inr.injEq] at hk
      subst hk
      simp only [mintsTransformAux]
      omega
  | and A B ihA ihB =>
    obtain ⟨hcA, hlA, hleA, hubA, _⟩ := ihA next
    obtain ⟨hcB, hlB, hleB, hubB, _⟩ := ihB (mintsTransformAux next A).2.2
    refine ⟨?_, ?_, by simp [mintsTransformAux]; omega,
      by simp [mintsTransformAux]; omega, ?_⟩
    · intro c hc
      simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with (h1 | h2) | rfl | rfl | rfl
      · exact hcA c h1
      · exact hcB c h2
      · exact IsMintsClause.imp _ _
      · exact IsMintsClause.imp _ _
      · exact IsMintsClause.impImpRight _ _ _
    · simp only [mintsTransformAux, List.length_append, List.length_cons, List.length_nil,
        propSize_and]
      omega
    · intro k hk
      simp only [mintsTransformAux, Sum.inr.injEq] at hk
      subst hk
      simp only [mintsTransformAux]
      omega
  | or A B ihA ihB =>
    obtain ⟨hcA, hlA, hleA, hubA, _⟩ := ihA next
    obtain ⟨hcB, hlB, hleB, hubB, _⟩ := ihB (mintsTransformAux next A).2.2
    refine ⟨?_, ?_, by simp [mintsTransformAux]; omega,
      by simp [mintsTransformAux]; omega, ?_⟩
    · intro c hc
      simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with (h1 | h2) | rfl | rfl | rfl
      · exact hcA c h1
      · exact hcB c h2
      · exact IsMintsClause.impOr _ _ _
      · exact IsMintsClause.imp _ _
      · exact IsMintsClause.imp _ _
    · simp only [mintsTransformAux, List.length_append, List.length_cons, List.length_nil,
        propSize_or]
      omega
    · intro k hk
      simp only [mintsTransformAux, Sum.inr.injEq] at hk
      subst hk
      simp only [mintsTransformAux]
      omega
  | imp A B ihA ihB =>
    obtain ⟨hcA, hlA, hleA, hubA, _⟩ := ihA next
    obtain ⟨hcB, hlB, hleB, hubB, _⟩ := ihB (mintsTransformAux next A).2.2
    refine ⟨?_, ?_, by simp [mintsTransformAux]; omega,
      by simp [mintsTransformAux]; omega, ?_⟩
    · intro c hc
      simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with (h1 | h2) | rfl | rfl
      · exact hcA c h1
      · exact hcB c h2
      · exact IsMintsClause.impImpRight _ _ _
      · exact IsMintsClause.impImpLeft _ _ _
    · simp only [mintsTransformAux, List.length_append, List.length_cons, List.length_nil,
        propSize_imp]
      omega
    · intro k hk
      simp only [mintsTransformAux, Sum.inr.injEq] at hk
      subst hk
      simp only [mintsTransformAux]
      omega

/-- Every clause emitted by `mintsTransform` has one of the eight Mints clause forms
(`main.tex:919`). -/
theorem mintsTransform_all_clauses {Atom : Type u} (f : Proposition Atom) :
    ∀ c ∈ (mintsTransform f).1, IsMintsClause c :=
  (mintsTransformAux_props 0 f).1

/-- Linear size bound for `mintsTransform` (`main.tex:921`): the number of emitted Mints clauses
is at most `3 * propSize f`. -/
theorem mintsTransform_length_le {Atom : Type u} (f : Proposition Atom) :
    (mintsTransform f).1.length ≤ 3 * propSize f :=
  (mintsTransformAux_props 0 f).2.1

private theorem forces_joinWithOp_and_iff {Atom : Type u} (M : KripkeModel.{u, u} Atom)
    (w : M.World) (cs : List (ExtFormula Atom)) :
    M.Forces w (joinWithOp .and cs).toProposition ↔ ∀ c ∈ cs, M.Forces w c.toProposition := by
  induction cs with
  | nil =>
    simp only [joinWithOp_nil, ExtFormula.toProposition_verum, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, iff_true]
    exact M.forces_verum w
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [joinWithOp_cons_cons, AggregatorOp.apply_and, ExtFormula.toProposition_and,
        KripkeModel.forces_and_iff, ih, List.mem_cons, forall_eq_or_imp]

private abbrev restrictSumModel {Atom : Type u} (N : KripkeModel.{u, u} (Atom ⊕ ℕ)) :
    KripkeModel.{u, u} Atom where
  World := N.World
  le := N.le
  le_refl := N.le_refl
  le_trans := N.le_trans
  val u p := N.val u (.inl p)
  val_mono h hv := N.val_mono h hv

private theorem mintsTransformAux_forces_iff {Atom : Type u}
    (N : KripkeModel.{u, u} (Atom ⊕ ℕ)) (next : ℕ) (f : Proposition Atom) :
    ∀ u : N.World, (∀ c ∈ (mintsTransformAux next f).1, N.Forces u c.toProposition) →
      (N.Forces u (.atom (mintsTransformAux next f).2.1) ↔ (restrictSumModel N).Forces u f) := by
  induction f generalizing next with
  | atom p => intro u _; exact Iff.rfl
  | falsum =>
    intro u hcs
    have hneg := hcs (.neg (.atom (.inr next))) (by simp [mintsTransformAux])
    constructor
    · intro hx; exact hneg u (N.le_refl u) hx
    · intro hf; exact False.elim hf
  | and A B ihA ihB =>
    intro u hcs
    let rA := mintsTransformAux next A
    let rB := mintsTransformAux rA.2.2 B
    let x : Atom ⊕ ℕ := .inr rB.2.2
    have hA : ∀ c ∈ rA.1, N.Forces u c.toProposition :=
      fun c hc ↦ hcs c (by simp [mintsTransformAux, rA, hc])
    have hB : ∀ c ∈ rB.1, N.Forces u c.toProposition :=
      fun c hc ↦ hcs c (by simp [mintsTransformAux, rA, rB, hc])
    have hxA := hcs (.imp (.atom x) (.atom rA.2.1)) (by simp [mintsTransformAux, rA, rB, x])
    have hxB := hcs (.imp (.atom x) (.atom rB.2.1)) (by simp [mintsTransformAux, rA, rB, x])
    have hABx := hcs (.imp (.atom rA.2.1) (.imp (.atom rB.2.1) (.atom x)))
      (by simp [mintsTransformAux, rA, rB, x])
    constructor
    · intro hx
      exact ⟨(ihA next u hA).mp (hxA u (N.le_refl u) hx),
        (ihB rA.2.2 u hB).mp (hxB u (N.le_refl u) hx)⟩
    · rintro ⟨hAu, hBu⟩
      exact hABx u (N.le_refl u) ((ihA next u hA).mpr hAu) u (N.le_refl u)
        ((ihB rA.2.2 u hB).mpr hBu)
  | or A B ihA ihB =>
    intro u hcs
    let rA := mintsTransformAux next A
    let rB := mintsTransformAux rA.2.2 B
    let x : Atom ⊕ ℕ := .inr rB.2.2
    have hA : ∀ c ∈ rA.1, N.Forces u c.toProposition :=
      fun c hc ↦ hcs c (by simp [mintsTransformAux, rA, hc])
    have hB : ∀ c ∈ rB.1, N.Forces u c.toProposition :=
      fun c hc ↦ hcs c (by simp [mintsTransformAux, rA, rB, hc])
    have hxAB := hcs (.imp (.atom x) (.or (.atom rA.2.1) (.atom rB.2.1)))
      (by simp [mintsTransformAux, rA, rB, x])
    have hAx := hcs (.imp (.atom rA.2.1) (.atom x)) (by simp [mintsTransformAux, rA, rB, x])
    have hBx := hcs (.imp (.atom rB.2.1) (.atom x)) (by simp [mintsTransformAux, rA, rB, x])
    constructor
    · intro hx
      rcases hxAB u (N.le_refl u) hx with ha | hb
      · exact Or.inl ((ihA next u hA).mp ha)
      · exact Or.inr ((ihB rA.2.2 u hB).mp hb)
    · rintro (hAu | hBu)
      · exact hAx u (N.le_refl u) ((ihA next u hA).mpr hAu)
      · exact hBx u (N.le_refl u) ((ihB rA.2.2 u hB).mpr hBu)
  | imp A B ihA ihB =>
    intro u hcs
    let rA := mintsTransformAux next A
    let rB := mintsTransformAux rA.2.2 B
    let x : Atom ⊕ ℕ := .inr rB.2.2
    have hA : ∀ (t : N.World), N.le u t → ∀ c ∈ rA.1, N.Forces t c.toProposition :=
      fun t hut c hc ↦ N.forces_mono hut (hcs c (by simp [mintsTransformAux, rA, hc]))
    have hB : ∀ (t : N.World), N.le u t → ∀ c ∈ rB.1, N.Forces t c.toProposition :=
      fun t hut c hc ↦ N.forces_mono hut (hcs c (by simp [mintsTransformAux, rA, rB, hc]))
    have hxAB := hcs (.imp (.atom x) (.imp (.atom rA.2.1) (.atom rB.2.1)))
      (by simp [mintsTransformAux, rA, rB, x])
    have hABx := hcs (.imp (.imp (.atom rA.2.1) (.atom rB.2.1)) (.atom x))
      (by simp [mintsTransformAux, rA, rB, x])
    constructor
    · intro hx t hut hAt
      have ha : N.Forces t (.atom rA.2.1) := (ihA next t (hA t hut)).mpr hAt
      have hb : N.Forces t (.atom rB.2.1) := hxAB u (N.le_refl u) hx t hut ha
      exact (ihB rA.2.2 t (hB t hut)).mp hb
    · intro hAB
      refine hABx u (N.le_refl u) fun t hut hat ↦ ?_
      have hAt : (restrictSumModel N).Forces t A := (ihA next t (hA t hut)).mp hat
      exact (ihB rA.2.2 t (hB t hut)).mpr (hAB t hut hAt)

/-- Fresh-variable semantic assignment for the backward direction of Mints' theorem. -/
private def mintsSubstAux {Atom : Type u} (next : ℕ) (f : Proposition Atom)
    (env : ℕ → Proposition Atom) : ℕ → Proposition Atom :=
  match f with
  | .atom _ => env
  | .falsum => fun k ↦ if k = next then .falsum else env k
  | .and A B =>
    let rA := mintsTransformAux next A
    let envA := mintsSubstAux next A env
    let rB := mintsTransformAux rA.2.2 B
    let envB := mintsSubstAux rA.2.2 B envA
    fun k ↦ if k = rB.2.2 then .and A B else envB k
  | .or A B =>
    let rA := mintsTransformAux next A
    let envA := mintsSubstAux next A env
    let rB := mintsTransformAux rA.2.2 B
    let envB := mintsSubstAux rA.2.2 B envA
    fun k ↦ if k = rB.2.2 then .or A B else envB k
  | .imp A B =>
    let rA := mintsTransformAux next A
    let envA := mintsSubstAux next A env
    let rB := mintsTransformAux rA.2.2 B
    let envB := mintsSubstAux rA.2.2 B envA
    fun k ↦ if k = rB.2.2 then .imp A B else envB k

private theorem mintsSubstAux_outside {Atom : Type u} (next : ℕ) (f : Proposition Atom)
    (env : ℕ → Proposition Atom) (k : ℕ)
    (hk : k < next ∨ (mintsTransformAux next f).2.2 ≤ k) :
    mintsSubstAux next f env k = env k := by
  induction f generalizing next env with
  | atom _ => rfl
  | falsum =>
    simp only [mintsTransformAux] at hk
    have hne : k ≠ next := by omega
    simp [mintsSubstAux, hne]
  | and A B ihA ihB =>
    have hA := (mintsTransformAux_props next A).2.2.1
    have hB := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.1
    simp only [mintsTransformAux] at hk
    have hne : k ≠ (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2 := by omega
    simp only [mintsSubstAux, hne, ↓reduceIte]
    rw [ihB _ _ (by omega), ihA _ _ (by omega)]
  | or A B ihA ihB =>
    have hA := (mintsTransformAux_props next A).2.2.1
    have hB := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.1
    simp only [mintsTransformAux] at hk
    have hne : k ≠ (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2 := by omega
    simp only [mintsSubstAux, hne, ↓reduceIte]
    rw [ihB _ _ (by omega), ihA _ _ (by omega)]
  | imp A B ihA ihB =>
    have hA := (mintsTransformAux_props next A).2.2.1
    have hB := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.1
    simp only [mintsTransformAux] at hk
    have hne : k ≠ (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2 := by omega
    simp only [mintsSubstAux, hne, ↓reduceIte]
    rw [ihB _ _ (by omega), ihA _ _ (by omega)]

private abbrev liftModelByEnv {Atom : Type u} (M : KripkeModel.{u, u} Atom)
    (env : ℕ → Proposition Atom) : KripkeModel.{u, u} (Atom ⊕ ℕ) where
  World := M.World
  le := M.le
  le_refl := M.le_refl
  le_trans := M.le_trans
  val u s := match s with
    | .inl p => M.val u p
    | .inr k => M.Forces u (env k)
  val_mono {u₁ u₂ s} hu hs := by
    cases s with
    | inl p => exact M.val_mono hu hs
    | inr k => exact M.forces_mono hu hs

private theorem liftModelByEnv_atom_iff {Atom : Type u} (M : KripkeModel.{u, u} Atom)
    {env₁ env₂ : ℕ → Proposition Atom} {lo hi : ℕ}
    (hag : ∀ k, lo ≤ k → k < hi → env₁ k = env₂ k)
    (a : Atom ⊕ ℕ) (ha : ∀ k, a = .inr k → lo ≤ k ∧ k < hi) (v : M.World) :
    (liftModelByEnv M env₁).Forces v (.atom a) ↔
      (liftModelByEnv M env₂).Forces v (.atom a) := by
  cases a with
  | inl p => exact Iff.rfl
  | inr k =>
    obtain ⟨h1, h2⟩ := ha k rfl
    simp [hag k h1 h2]

private theorem mintsTransformAux_clause_indices {Atom : Type u} (next : ℕ) (f : Proposition Atom)
    {c : ExtFormula (Atom ⊕ ℕ)} (hc : c ∈ (mintsTransformAux next f).1)
    {M : KripkeModel.{u, u} Atom} {env₁ env₂ : ℕ → Proposition Atom}
    (hag : ∀ k, next ≤ k → k < (mintsTransformAux next f).2.2 → env₁ k = env₂ k)
    (u : M.World) :
    (liftModelByEnv M env₁).Forces u c.toProposition ↔
      (liftModelByEnv M env₂).Forces u c.toProposition := by
  induction f generalizing next c u with
  | atom _ => simp [mintsTransformAux] at hc
  | falsum =>
    simp only [mintsTransformAux, List.mem_singleton] at hc
    subst hc
    have heq := hag next (Nat.le_refl _) (by simp [mintsTransformAux])
    simp [KripkeModel.forces_neg_iff, heq]
  | and A B ihA ihB =>
    have hA_le := (mintsTransformAux_props next A).2.2.1
    have hB_le := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.1
    have hA_rt := (mintsTransformAux_props next A).2.2.2.2
    have hB_rt := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.2.2
    have hagA : ∀ k, next ≤ k → k < (mintsTransformAux next A).2.2 → env₁ k = env₂ k :=
      fun k h1 h2 ↦ hag k h1 (by simp [mintsTransformAux]; omega)
    have hagB : ∀ k, (mintsTransformAux next A).2.2 ≤ k →
        k < (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2 → env₁ k = env₂ k :=
      fun k h1 h2 ↦ hag k (by omega) (by simp [mintsTransformAux]; omega)
    have hrA := liftModelByEnv_atom_iff M hag (mintsTransformAux next A).2.1
      (fun k hk ↦ by have := hA_rt k hk; simp [mintsTransformAux]; omega)
    have hrB := liftModelByEnv_atom_iff M hag
      (mintsTransformAux (mintsTransformAux next A).2.2 B).2.1
      (fun k hk ↦ by have := hB_rt k hk; simp [mintsTransformAux]; omega)
    have hrx := liftModelByEnv_atom_iff M hag
      (.inr (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2)
      (fun k hk ↦ by
        simp only [Sum.inr.injEq] at hk; subst hk; simp [mintsTransformAux]; omega)
    simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with (h1 | h2) | rfl | rfl | rfl
    · exact ihA next h1 hagA u
    · exact ihB _ h2 hagB u
    · simp only [ExtFormula.toProposition_imp, ExtFormula.toProposition_atom,
        KripkeModel.forces_imp_iff]
      constructor <;> intro h v hle hv
      · exact (hrA v).mp (h v hle ((hrx v).mpr hv))
      · exact (hrA v).mpr (h v hle ((hrx v).mp hv))
    · simp only [ExtFormula.toProposition_imp, ExtFormula.toProposition_atom,
        KripkeModel.forces_imp_iff]
      constructor <;> intro h v hle hv
      · exact (hrB v).mp (h v hle ((hrx v).mpr hv))
      · exact (hrB v).mpr (h v hle ((hrx v).mp hv))
    · simp only [ExtFormula.toProposition_imp, ExtFormula.toProposition_atom,
        KripkeModel.forces_imp_iff]
      constructor <;> intro h v hle hv t hut ht
      · exact (hrx t).mp (h v hle ((hrA v).mpr hv) t hut ((hrB t).mpr ht))
      · exact (hrx t).mpr (h v hle ((hrA v).mp hv) t hut ((hrB t).mp ht))
  | or A B ihA ihB =>
    have hA_le := (mintsTransformAux_props next A).2.2.1
    have hB_le := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.1
    have hA_rt := (mintsTransformAux_props next A).2.2.2.2
    have hB_rt := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.2.2
    have hagA : ∀ k, next ≤ k → k < (mintsTransformAux next A).2.2 → env₁ k = env₂ k :=
      fun k h1 h2 ↦ hag k h1 (by simp [mintsTransformAux]; omega)
    have hagB : ∀ k, (mintsTransformAux next A).2.2 ≤ k →
        k < (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2 → env₁ k = env₂ k :=
      fun k h1 h2 ↦ hag k (by omega) (by simp [mintsTransformAux]; omega)
    have hrA := liftModelByEnv_atom_iff M hag (mintsTransformAux next A).2.1
      (fun k hk ↦ by have := hA_rt k hk; simp [mintsTransformAux]; omega)
    have hrB := liftModelByEnv_atom_iff M hag
      (mintsTransformAux (mintsTransformAux next A).2.2 B).2.1
      (fun k hk ↦ by have := hB_rt k hk; simp [mintsTransformAux]; omega)
    have hrx := liftModelByEnv_atom_iff M hag
      (.inr (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2)
      (fun k hk ↦ by
        simp only [Sum.inr.injEq] at hk; subst hk; simp [mintsTransformAux]; omega)
    simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with (h1 | h2) | rfl | rfl | rfl
    · exact ihA next h1 hagA u
    · exact ihB _ h2 hagB u
    · simp only [ExtFormula.toProposition_imp, ExtFormula.toProposition_or,
        ExtFormula.toProposition_atom, KripkeModel.forces_imp_iff, KripkeModel.forces_or_iff]
      constructor <;> intro h v hle hv
      · rcases h v hle ((hrx v).mpr hv) with ha | hb
        · exact Or.inl ((hrA v).mp ha)
        · exact Or.inr ((hrB v).mp hb)
      · rcases h v hle ((hrx v).mp hv) with ha | hb
        · exact Or.inl ((hrA v).mpr ha)
        · exact Or.inr ((hrB v).mpr hb)
    · simp only [ExtFormula.toProposition_imp, ExtFormula.toProposition_atom,
        KripkeModel.forces_imp_iff]
      constructor <;> intro h v hle hv
      · exact (hrx v).mp (h v hle ((hrA v).mpr hv))
      · exact (hrx v).mpr (h v hle ((hrA v).mp hv))
    · simp only [ExtFormula.toProposition_imp, ExtFormula.toProposition_atom,
        KripkeModel.forces_imp_iff]
      constructor <;> intro h v hle hv
      · exact (hrx v).mp (h v hle ((hrB v).mpr hv))
      · exact (hrx v).mpr (h v hle ((hrB v).mp hv))
  | imp A B ihA ihB =>
    have hA_le := (mintsTransformAux_props next A).2.2.1
    have hB_le := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.1
    have hA_rt := (mintsTransformAux_props next A).2.2.2.2
    have hB_rt := (mintsTransformAux_props (mintsTransformAux next A).2.2 B).2.2.2.2
    have hagA : ∀ k, next ≤ k → k < (mintsTransformAux next A).2.2 → env₁ k = env₂ k :=
      fun k h1 h2 ↦ hag k h1 (by simp [mintsTransformAux]; omega)
    have hagB : ∀ k, (mintsTransformAux next A).2.2 ≤ k →
        k < (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2 → env₁ k = env₂ k :=
      fun k h1 h2 ↦ hag k (by omega) (by simp [mintsTransformAux]; omega)
    have hrA := liftModelByEnv_atom_iff M hag (mintsTransformAux next A).2.1
      (fun k hk ↦ by have := hA_rt k hk; simp [mintsTransformAux]; omega)
    have hrB := liftModelByEnv_atom_iff M hag
      (mintsTransformAux (mintsTransformAux next A).2.2 B).2.1
      (fun k hk ↦ by have := hB_rt k hk; simp [mintsTransformAux]; omega)
    have hrx := liftModelByEnv_atom_iff M hag
      (.inr (mintsTransformAux (mintsTransformAux next A).2.2 B).2.2)
      (fun k hk ↦ by
        simp only [Sum.inr.injEq] at hk; subst hk; simp [mintsTransformAux]; omega)
    simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with (h1 | h2) | rfl | rfl
    · exact ihA next h1 hagA u
    · exact ihB _ h2 hagB u
    · simp only [ExtFormula.toProposition_imp, ExtFormula.toProposition_atom,
        KripkeModel.forces_imp_iff]
      constructor <;> intro h v hle hv t hut ht
      · exact (hrB t).mp (h v hle ((hrx v).mpr hv) t hut ((hrA t).mpr ht))
      · exact (hrB t).mpr (h v hle ((hrx v).mp hv) t hut ((hrA t).mp ht))
    · simp only [ExtFormula.toProposition_imp, ExtFormula.toProposition_atom,
        KripkeModel.forces_imp_iff]
      constructor <;> intro h v hle hv
      · refine (hrx v).mp (h v hle fun t hut ht ↦ ?_)
        exact (hrB t).mpr (hv t hut ((hrA t).mp ht))
      · refine (hrx v).mpr (h v hle fun t hut ht ↦ ?_)
        exact (hrB t).mp (hv t hut ((hrA t).mpr ht))

private theorem mintsSubstAux_valid {Atom : Type u} (M : KripkeModel.{u, u} Atom)
    (next : ℕ) (f : Proposition Atom) (env : ℕ → Proposition Atom) :
    let env' := mintsSubstAux next f env
    (∀ u : M.World,
      (liftModelByEnv M env').Forces u (.atom (mintsTransformAux next f).2.1) ↔ M.Forces u f) ∧
    (∀ c ∈ (mintsTransformAux next f).1, ∀ u : M.World,
      (liftModelByEnv M env').Forces u c.toProposition) := by
  induction f generalizing next env with
  | atom p =>
    exact ⟨fun _ ↦ Iff.rfl, fun c hc ↦ by simp [mintsTransformAux] at hc⟩
  | falsum =>
    refine ⟨fun u ↦ by simp [mintsTransformAux, mintsSubstAux],
      fun c hc u ↦ ?_⟩
    simp only [mintsTransformAux, List.mem_singleton] at hc
    subst hc
    intro v _ hv
    simp [mintsSubstAux] at hv
  | and A B ihA ihB =>
    let n1 := (mintsTransformAux next A).2.2
    let n2 := (mintsTransformAux n1 B).2.2
    have hA_rt := (mintsTransformAux_props next A).2.2.2.2
    have hB_rt := (mintsTransformAux_props n1 B).2.2.2.2
    have hA_le : next ≤ n1 := (mintsTransformAux_props next A).2.2.1
    have hB_le : n1 ≤ n2 := (mintsTransformAux_props n1 B).2.2.1
    let envA := mintsSubstAux next A env
    let envB := mintsSubstAux n1 B envA
    let env' := mintsSubstAux next (.and A B) env
    have hagA : ∀ k, next ≤ k → k < n1 → envA k = env' k := by
      intro k _ h2
      have hne : k ≠ n2 := by omega
      have h1' : envB k = envA k := mintsSubstAux_outside n1 B envA k (Or.inl h2)
      change envA k = if k = n2 then .and A B else envB k
      simp only [hne, ↓reduceIte]
      exact h1'.symm
    have hagB : ∀ k, n1 ≤ k → k < n2 → envB k = env' k := by
      intro k _ h2
      have hne : k ≠ n2 := by omega
      change envB k = if k = n2 then .and A B else envB k
      simp only [hne, ↓reduceIte]
    have hrootA : ∀ u, (liftModelByEnv M env').Forces u (.atom (mintsTransformAux next A).2.1) ↔
        M.Forces u A := by
      intro u
      have h0 := (ihA next env).1 u
      cases ha : (mintsTransformAux next A).2.1 with
      | inl p => simpa [ha] using h0
      | inr k =>
        obtain ⟨h1, h2⟩ := hA_rt k ha
        have hk := hagA k h1 h2
        simpa [ha, ← hk] using h0
    have hrootB : ∀ u, (liftModelByEnv M env').Forces u (.atom (mintsTransformAux n1 B).2.1) ↔
        M.Forces u B := by
      intro u
      have h0 := (ihB n1 envA).1 u
      cases hb : (mintsTransformAux n1 B).2.1 with
      | inl p => simpa [hb] using h0
      | inr k =>
        obtain ⟨h1, h2⟩ := hB_rt k hb
        have hk := hagB k h1 h2
        simpa [hb, ← hk] using h0
    have hrootX : ∀ u, (liftModelByEnv M env').Forces u (.atom (.inr n2)) ↔
        M.Forces u (.and A B) := by
      intro u
      change M.Forces u (if n2 = n2 then .and A B else envB n2) ↔ M.Forces u (.and A B)
      simp
    refine ⟨fun u ↦ hrootX u, fun c hc u ↦ ?_⟩
    simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with (h1 | h2) | rfl | rfl | rfl
    · exact (mintsTransformAux_clause_indices next A h1 hagA u).mp ((ihA next env).2 c h1 u)
    · exact (mintsTransformAux_clause_indices n1 B h2 hagB u).mp ((ihB n1 envA).2 c h2 u)
    · intro v _ hv; exact (hrootA v).mpr ((hrootX v).mp hv).1
    · intro v _ hv; exact (hrootB v).mpr ((hrootX v).mp hv).2
    · intro v _ hv t hut ht
      exact (hrootX t).mpr ⟨M.forces_mono hut ((hrootA v).mp hv), (hrootB t).mp ht⟩
  | or A B ihA ihB =>
    let n1 := (mintsTransformAux next A).2.2
    let n2 := (mintsTransformAux n1 B).2.2
    have hA_rt := (mintsTransformAux_props next A).2.2.2.2
    have hB_rt := (mintsTransformAux_props n1 B).2.2.2.2
    have hA_le : next ≤ n1 := (mintsTransformAux_props next A).2.2.1
    have hB_le : n1 ≤ n2 := (mintsTransformAux_props n1 B).2.2.1
    let envA := mintsSubstAux next A env
    let envB := mintsSubstAux n1 B envA
    let env' := mintsSubstAux next (.or A B) env
    have hagA : ∀ k, next ≤ k → k < n1 → envA k = env' k := by
      intro k _ h2
      have hne : k ≠ n2 := by omega
      have h1' : envB k = envA k := mintsSubstAux_outside n1 B envA k (Or.inl h2)
      change envA k = if k = n2 then .or A B else envB k
      simp only [hne, ↓reduceIte]
      exact h1'.symm
    have hagB : ∀ k, n1 ≤ k → k < n2 → envB k = env' k := by
      intro k _ h2
      have hne : k ≠ n2 := by omega
      change envB k = if k = n2 then .or A B else envB k
      simp only [hne, ↓reduceIte]
    have hrootA : ∀ u, (liftModelByEnv M env').Forces u (.atom (mintsTransformAux next A).2.1) ↔
        M.Forces u A := by
      intro u
      have h0 := (ihA next env).1 u
      cases ha : (mintsTransformAux next A).2.1 with
      | inl p => simpa [ha] using h0
      | inr k =>
        obtain ⟨h1, h2⟩ := hA_rt k ha
        have hk := hagA k h1 h2
        simpa [ha, ← hk] using h0
    have hrootB : ∀ u, (liftModelByEnv M env').Forces u (.atom (mintsTransformAux n1 B).2.1) ↔
        M.Forces u B := by
      intro u
      have h0 := (ihB n1 envA).1 u
      cases hb : (mintsTransformAux n1 B).2.1 with
      | inl p => simpa [hb] using h0
      | inr k =>
        obtain ⟨h1, h2⟩ := hB_rt k hb
        have hk := hagB k h1 h2
        simpa [hb, ← hk] using h0
    have hrootX : ∀ u, (liftModelByEnv M env').Forces u (.atom (.inr n2)) ↔
        M.Forces u (.or A B) := by
      intro u
      change M.Forces u (if n2 = n2 then .or A B else envB n2) ↔ M.Forces u (.or A B)
      simp
    refine ⟨fun u ↦ hrootX u, fun c hc u ↦ ?_⟩
    simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with (h1 | h2) | rfl | rfl | rfl
    · exact (mintsTransformAux_clause_indices next A h1 hagA u).mp ((ihA next env).2 c h1 u)
    · exact (mintsTransformAux_clause_indices n1 B h2 hagB u).mp ((ihB n1 envA).2 c h2 u)
    · intro v _ hv
      rcases (hrootX v).mp hv with hAv | hBv
      · exact Or.inl ((hrootA v).mpr hAv)
      · exact Or.inr ((hrootB v).mpr hBv)
    · intro v _ hv; exact (hrootX v).mpr (Or.inl ((hrootA v).mp hv))
    · intro v _ hv; exact (hrootX v).mpr (Or.inr ((hrootB v).mp hv))
  | imp A B ihA ihB =>
    let n1 := (mintsTransformAux next A).2.2
    let n2 := (mintsTransformAux n1 B).2.2
    have hA_rt := (mintsTransformAux_props next A).2.2.2.2
    have hB_rt := (mintsTransformAux_props n1 B).2.2.2.2
    have hA_le : next ≤ n1 := (mintsTransformAux_props next A).2.2.1
    have hB_le : n1 ≤ n2 := (mintsTransformAux_props n1 B).2.2.1
    let envA := mintsSubstAux next A env
    let envB := mintsSubstAux n1 B envA
    let env' := mintsSubstAux next (.imp A B) env
    have hagA : ∀ k, next ≤ k → k < n1 → envA k = env' k := by
      intro k _ h2
      have hne : k ≠ n2 := by omega
      have h1' : envB k = envA k := mintsSubstAux_outside n1 B envA k (Or.inl h2)
      change envA k = if k = n2 then .imp A B else envB k
      simp only [hne, ↓reduceIte]
      exact h1'.symm
    have hagB : ∀ k, n1 ≤ k → k < n2 → envB k = env' k := by
      intro k _ h2
      have hne : k ≠ n2 := by omega
      change envB k = if k = n2 then .imp A B else envB k
      simp only [hne, ↓reduceIte]
    have hrootA : ∀ u, (liftModelByEnv M env').Forces u (.atom (mintsTransformAux next A).2.1) ↔
        M.Forces u A := by
      intro u
      have h0 := (ihA next env).1 u
      cases ha : (mintsTransformAux next A).2.1 with
      | inl p => simpa [ha] using h0
      | inr k =>
        obtain ⟨h1, h2⟩ := hA_rt k ha
        have hk := hagA k h1 h2
        simpa [ha, ← hk] using h0
    have hrootB : ∀ u, (liftModelByEnv M env').Forces u (.atom (mintsTransformAux n1 B).2.1) ↔
        M.Forces u B := by
      intro u
      have h0 := (ihB n1 envA).1 u
      cases hb : (mintsTransformAux n1 B).2.1 with
      | inl p => simpa [hb] using h0
      | inr k =>
        obtain ⟨h1, h2⟩ := hB_rt k hb
        have hk := hagB k h1 h2
        simpa [hb, ← hk] using h0
    have hrootX : ∀ u, (liftModelByEnv M env').Forces u (.atom (.inr n2)) ↔
        M.Forces u (.imp A B) := by
      intro u
      change M.Forces u (if n2 = n2 then .imp A B else envB n2) ↔ M.Forces u (.imp A B)
      simp
    refine ⟨fun u ↦ hrootX u, fun c hc u ↦ ?_⟩
    simp only [mintsTransformAux, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with (h1 | h2) | rfl | rfl
    · exact (mintsTransformAux_clause_indices next A h1 hagA u).mp ((ihA next env).2 c h1 u)
    · exact (mintsTransformAux_clause_indices n1 B h2 hagB u).mp ((ihB n1 envA).2 c h2 u)
    · intro v _ hv t hut ht
      exact (hrootB t).mpr ((hrootX v).mp hv t hut ((hrootA t).mp ht))
    · intro v _ hv
      refine (hrootX v).mpr fun t hut hAt ↦ ?_
      exact (hrootB t).mp (hv t hut ((hrootA t).mpr hAt))

/-- **Mints' Equiprovability Theorem** (`main.tex:914-922`, citing Mints 1992): any formula `f`
is provable in intuitionistic propositional logic (`IPL`) if and only if `X_f → g` is provable in
`IPL`, where `(X_f, g) = mintsTransform f` consists of at most `3 * propSize f` Mints clauses. -/
theorem mints_equiprovability {Atom : Type u} [DecidableEq Atom] (f : Proposition Atom) :
    DerivableIn (ND₁ (IPL Atom)) f ↔
      DerivableIn (ND₁ (IPL (Atom ⊕ ℕ)))
        (Proposition.imp (joinWithOp .and (mintsTransform f).1).toProposition
          (.atom (mintsTransform f).2)) := by
  rw [derivableIn_ipl_iff_kripkeValid.{u, u}, derivableIn_ipl_iff_kripkeValid.{u, u}]
  constructor
  · intro hf N _ v _ hX
    have hcs : ∀ c ∈ (mintsTransformAux 0 f).1, N.Forces v c.toProposition :=
      (forces_joinWithOp_and_iff N v (mintsTransformAux 0 f).1).mp hX
    exact (mintsTransformAux_forces_iff N 0 f v hcs).mpr (hf (restrictSumModel N) v)
  · intro hm M w
    let env' := mintsSubstAux 0 f (fun _ ↦ .falsum)
    obtain ⟨hroot, hclauses⟩ := mintsSubstAux_valid M 0 f (fun _ ↦ .falsum)
    have hX : (liftModelByEnv M env').Forces w
        (joinWithOp .and (mintsTransform f).1).toProposition :=
      (forces_joinWithOp_and_iff (liftModelByEnv M env') w (mintsTransform f).1).mpr
        fun c hc ↦ hclauses c hc w
    exact (hroot w).mp (hm (liftModelByEnv M env') w w (M.le_refl w) hX)

/-! ### Section 4.2: Variable Labeling via `part_as_equiv/2` and Stirling Numbers
(`main.tex:969-1011`) -/

/-- Binary masks of length `m` matching the backtracking order of `complement_of/3`
(`main.tex:993-997`): `false` places the current representative `u`, `true` draws from `Rs`. -/
@[expose] def complementMasks : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (complementMasks m).flatMap fun bs ↦ [false :: bs, true :: bs]

/-- `complementMasks` at length `0`. -/
@[simp] theorem complementMasks_zero : complementMasks 0 = [[]] := rfl

/-- `complementMasks` at successor length. -/
@[simp] theorem complementMasks_succ (m : ℕ) :
    complementMasks (m + 1) = (complementMasks m).flatMap fun bs ↦ [false :: bs, true :: bs] := rfl

/-- Interleaves representative `u` (at `false` positions) with elements of `rs` (at `true`
positions), realizing the reverse execution of `complement_of/3` (`main.tex:993-997`). -/
@[expose] def fillMask {α : Type u} (u : α) : List Bool → List α → List α
  | [], _ => []
  | false :: bs, rs => u :: fillMask u bs rs
  | true :: _, [] => []
  | true :: bs, r :: rs => r :: fillMask u bs rs

/-- `fillMask` on an empty mask. -/
@[simp] theorem fillMask_nil {α : Type u} (u : α) (rs : List α) : fillMask u [] rs = [] := rfl

/-- `fillMask` on a `false` mask entry inserts `u`. -/
@[simp] theorem fillMask_false {α : Type u} (u : α) (bs : List Bool) (rs : List α) :
    fillMask u (false :: bs) rs = u :: fillMask u bs rs := rfl

/-- `fillMask` on a `true` mask entry with no remaining elements is empty. -/
@[simp] theorem fillMask_true_nil {α : Type u} (u : α) (bs : List Bool) :
    fillMask u (true :: bs) [] = [] := rfl

/-- `fillMask` on a `true` mask entry consumes the head of `rs`. -/
@[simp] theorem fillMask_true_cons {α : Type u} (u : α) (bs : List Bool) (r : α) (rs : List α) :
    fillMask u (true :: bs) (r :: rs) = r :: fillMask u bs rs := rfl

/-- Reverse generator for `part_as_equiv(Vs, Us)` (`main.tex:986-987, 1007-1010`): enumerates all
length-`n` lists whose distinct elements appear for the first time in the exact order of `Us`. -/
@[expose] def partAsEquivList {α : Type u} : ℕ → List α → List (List α)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _ + 1, [] => []
  | m + 1, u :: us =>
    (complementMasks m).flatMap fun mask ↦
      (partAsEquivList (mask.count true) us).map fun rs ↦ u :: fillMask u mask rs

/-- `partAsEquivList` at length `0` with no atoms. -/
@[simp] theorem partAsEquivList_zero_nil {α : Type u} :
    partAsEquivList 0 ([] : List α) = [[]] := rfl

/-- `partAsEquivList` at length `0` with a nonempty atom list is empty. -/
@[simp] theorem partAsEquivList_zero_cons {α : Type u} (u : α) (us : List α) :
    partAsEquivList 0 (u :: us) = [] := rfl

/-- `partAsEquivList` at positive length with no atoms is empty. -/
@[simp] theorem partAsEquivList_succ_nil {α : Type u} (m : ℕ) :
    partAsEquivList (m + 1) ([] : List α) = [] := rfl

/-- `partAsEquivList` at positive length with a nonempty atom list. -/
@[simp] theorem partAsEquivList_succ_cons {α : Type u} (m : ℕ) (u : α) (us : List α) :
    partAsEquivList (m + 1) (u :: us) =
      (complementMasks m).flatMap fun mask ↦
        (partAsEquivList (mask.count true) us).map fun rs ↦ u :: fillMask u mask rs := rfl

private theorem mem_complementMasks_iff (m : ℕ) (bs : List Bool) :
    bs ∈ complementMasks m ↔ bs.length = m := by
  induction m generalizing bs with
  | zero =>
    simp only [complementMasks, List.mem_singleton, List.length_eq_zero_iff]
  | succ m ih =>
    simp only [complementMasks, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ⟨cs, hlen, rfl | rfl⟩ <;> simp [hlen]
    · intro hlen
      cases bs with
      | nil => simp at hlen
      | cons b cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        cases b
        · exact ⟨cs, hlen, Or.inl rfl⟩
        · exact ⟨cs, hlen, Or.inr rfl⟩

private theorem nodup_complementMasks (m : ℕ) : (complementMasks m).Nodup := by
  induction m with
  | zero => simp [complementMasks]
  | succ m ih =>
    simp only [complementMasks]
    rw [List.nodup_flatMap]
    refine ⟨fun bs _ ↦ by simp, ?_⟩
    exact ih.imp fun hne x hx1 hx2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        simp only [List.cons.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false,
          false_and] at h
      · exact hne h
      · exact hne h

private theorem length_fillMask {α : Type u} (u : α) (bs : List Bool) (rs : List α)
    (h : rs.length = bs.count true) : (fillMask u bs rs).length = bs.length := by
  induction bs generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      rw [List.count_cons_of_ne (by decide)] at h
      simp [fillMask, ih rs h]
    | true =>
      cases rs with
      | nil => simp at h
      | cons r rs =>
        rw [List.count_cons_self] at h
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp [fillMask, ih rs h]

private theorem filter_fillMask {α : Type u} [DecidableEq α] (u : α) (bs : List Bool)
    (rs : List α) (h : rs.length = bs.count true) (hnot : u ∉ rs) :
    (fillMask u bs rs).filter (fun x ↦ !x == u) = rs := by
  induction bs generalizing rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b bs ih =>
    cases b with
    | false =>
      rw [List.count_cons_of_ne (by decide)] at h
      simp [fillMask, ih rs h hnot]
    | true =>
      cases rs with
      | nil => simp at h
      | cons r rs =>
        rw [List.count_cons_self] at h
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        have hne : r ≠ u := fun heq ↦ hnot (heq ▸ List.mem_cons_self)
        have hnot' : u ∉ rs := fun hm ↦ hnot (List.mem_cons_of_mem _ hm)
        simp [fillMask, hne, ih rs h hnot']

private theorem map_ne_fillMask {α : Type u} [DecidableEq α] (u : α) (bs : List Bool)
    (rs : List α) (h : rs.length = bs.count true) (hnot : u ∉ rs) :
    (fillMask u bs rs).map (fun x ↦ !x == u) = bs := by
  induction bs generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      rw [List.count_cons_of_ne (by decide)] at h
      simp [fillMask, ih rs h hnot]
    | true =>
      cases rs with
      | nil => simp at h
      | cons r rs =>
        rw [List.count_cons_self] at h
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        have hne : r ≠ u := fun heq ↦ hnot (heq ▸ List.mem_cons_self)
        have hnot' : u ∉ rs := fun hm ↦ hnot (List.mem_cons_of_mem _ hm)
        simp [fillMask, hne, ih rs h hnot']

private theorem fillMask_map_filter {α : Type u} [DecidableEq α] (u : α) (xs : List α) :
    fillMask u (xs.map fun x ↦ !x == u) (xs.filter fun x ↦ !x == u) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = u
    · subst hx; simp [ih]
    · have hne : (!x == u) = true := by simp [hx]
      simp [hne, ih]

private theorem count_true_map_ne {α : Type u} [DecidableEq α] (u : α) (xs : List α) :
    (xs.map fun x ↦ !x == u).count true = (xs.filter fun x ↦ !x == u).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = u
    · subst hx; simp [ih]
    · have hne : (!x == u) = true := by simp [hx]
      simp [hne, ih]

/-- Exact characterization of `partAsEquivList` (`main.tex:978-987`): for duplicate-free `Us`,
a list `Vs` is generated by `partAsEquivList n Us` if and only if `Vs.length = n` and
`Vs.eraseDups = Us` (using `CslibFrontier`'s `List.eraseDups` API). -/
theorem mem_partAsEquivList_iff {α : Type u} [DecidableEq α] {n : ℕ} {Us : List α}
    (hnd : Us.Nodup) (Vs : List α) :
    Vs ∈ partAsEquivList n Us ↔ Vs.length = n ∧ Vs.eraseDups = Us := by
  induction n using Nat.strong_induction_on generalizing Us Vs with
  | _ n ih =>
    cases n with
    | zero =>
      cases Us with
      | nil =>
        simp only [partAsEquivList, List.mem_singleton, List.length_eq_zero_iff]
        exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩
      | cons u us =>
        simp only [partAsEquivList, List.not_mem_nil, false_iff, not_and]
        intro hlen heq
        have hnil := List.length_eq_zero_iff.mp hlen
        subst hnil
        simp at heq
    | succ m =>
      cases Us with
      | nil =>
        simp only [partAsEquivList, List.not_mem_nil, false_iff, not_and]
        intro hlen heq
        cases Vs with
        | nil => simp at hlen
        | cons v vs => simp [List.eraseDups_cons] at heq
      | cons u us =>
        rw [List.nodup_cons] at hnd
        simp only [partAsEquivList, List.mem_flatMap, List.mem_map, mem_complementMasks_iff]
        constructor
        · rintro ⟨mask, hmlen, rs, hrs, rfl⟩
          have hcnt_le : mask.count true ≤ m := by
            have := List.count_le_length (a := true) (l := mask)
            omega
          have hih := (ih (mask.count true) (by omega) hnd.2 rs).mp hrs
          have hunot : u ∉ rs := fun hm ↦ hnd.1 (hih.2 ▸ List.mem_eraseDups.mpr hm)
          refine ⟨?_, ?_⟩
          · simp [length_fillMask u mask rs hih.1, hmlen]
          · rw [List.eraseDups_cons, filter_fillMask u mask rs hih.1 hunot, hih.2]
        · rintro ⟨hlen, heq⟩
          cases Vs with
          | nil => simp at hlen
          | cons v xs =>
            rw [List.eraseDups_cons] at heq
            simp only [List.cons.injEq] at heq
            rcases heq with ⟨rfl, hfilt⟩
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            let mask := xs.map fun x ↦ !x == v
            let rs := xs.filter fun x ↦ !x == v
            have hcnt : mask.count true = rs.length := count_true_map_ne v xs
            have hle : rs.length ≤ m :=
              Nat.le_trans (List.length_filter_le (fun x ↦ !x == v) xs) (Nat.le_of_eq hlen)
            refine ⟨mask, by simp [mask, hlen], rs, ?_, ?_⟩
            · exact (ih (mask.count true) (by omega) hnd.2 rs).mpr ⟨hcnt.symm, hfilt⟩
            · exact congrArg (v :: ·) (fillMask_map_filter v xs)

/-- Duplicate-freeness of `partAsEquivList` whenever `Us` is duplicate-free. -/
theorem nodup_partAsEquivList {α : Type u} {n : ℕ} {Us : List α}
    (hnd : Us.Nodup) : (partAsEquivList n Us).Nodup := by
  classical
  induction n using Nat.strong_induction_on generalizing Us with
  | _ n ih =>
    cases n with
    | zero => cases Us <;> simp [partAsEquivList]
    | succ m =>
      cases Us with
      | nil => simp [partAsEquivList]
      | cons u us =>
        rw [List.nodup_cons] at hnd
        simp only [partAsEquivList]
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro mask hmask
          have hmlen := (mem_complementMasks_iff m mask).mp hmask
          have hcnt_le : mask.count true ≤ m := by
            have := List.count_le_length (a := true) (l := mask)
            omega
          have hnd_rec := ih (mask.count true) (by omega) hnd.2
          refine List.Nodup.map_on ?_ hnd_rec
          intro rs₁ hrs₁ rs₂ hrs₂ heq
          simp only [List.cons.injEq, true_and] at heq
          have h1 := (mem_partAsEquivList_iff hnd.2 rs₁).mp hrs₁
          have h2 := (mem_partAsEquivList_iff hnd.2 rs₂).mp hrs₂
          have hu1 : u ∉ rs₁ := fun hm ↦ hnd.1 (h1.2 ▸ List.mem_eraseDups.mpr hm)
          have hu2 : u ∉ rs₂ := fun hm ↦ hnd.1 (h2.2 ▸ List.mem_eraseDups.mpr hm)
          have hf1 := filter_fillMask u mask rs₁ h1.1 hu1
          have hf2 := filter_fillMask u mask rs₂ h2.1 hu2
          rw [← hf1, heq, hf2]
        · refine (nodup_complementMasks m).imp ?_
          intro m₁ m₂ hne xs hx₁ hx₂
          simp only [List.mem_map] at hx₁ hx₂
          obtain ⟨rs₁, hrs₁, rfl⟩ := hx₁
          obtain ⟨rs₂, hrs₂, heq⟩ := hx₂
          simp only [List.cons.injEq, true_and] at heq
          have h1 := (mem_partAsEquivList_iff hnd.2 rs₁).mp hrs₁
          have h2 := (mem_partAsEquivList_iff hnd.2 rs₂).mp hrs₂
          have hu1 : u ∉ rs₁ := fun hm ↦ hnd.1 (h1.2 ▸ List.mem_eraseDups.mpr hm)
          have hu2 : u ∉ rs₂ := fun hm ↦ hnd.1 (h2.2 ▸ List.mem_eraseDups.mpr hm)
          have hmap1 := map_ne_fillMask u m₁ rs₁ h1.1 hu1
          have hmap2 := map_ne_fillMask u m₂ rs₂ h2.1 hu2
          exact hne (by rw [← hmap1, ← heq, hmap2])

private theorem eraseDups_append_singleton {α : Type u} [DecidableEq α] (l : List α) (x : α) :
    (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [List.eraseDups_cons]
    | cons a as =>
      rw [List.cons_append, List.eraseDups_cons, List.eraseDups_cons]
      by_cases hxa : x = a
      · subst hxa
        simp only [List.filter_append, List.filter_cons, beq_self_eq_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil, List.mem_cons,
          true_or]
      · have hne : (!x == a) = true := by simp [hxa]
        simp only [List.filter_append, List.filter_cons, hne, ↓reduceIte, List.filter_nil]
        have hlt : (as.filter fun b ↦ !b == a).length < n := by
          have := List.length_filter_le (fun b ↦ !b == a) as
          simp only [List.length_cons] at hn
          omega
        rw [ih _ hlt _ rfl]
        have hmem_iff : x ∈ as.filter (fun b ↦ !b == a) ↔ x ∈ a :: as := by
          simp [hxa]
        by_cases hm : x ∈ a :: as
        · simp [hmem_iff.mpr hm, hm]
        · simp [show x ∉ as.filter (fun b ↦ !b == a) from fun h ↦ hm (hmem_iff.mp h), hm]

/-- Stirling number cardinality theorem (`main.tex:978-987, 1007-1010`): for any duplicate-free
list `Us`, the number of lists generated by `partAsEquivList n Us` equals the Stirling number of
the second kind `Nat.stirlingSecond n Us.length`. -/
theorem length_partAsEquivList_eq_stirlingSecond {α : Type u}
    (n : ℕ) {Us : List α} (hnd : Us.Nodup) :
    (partAsEquivList n Us).length = Nat.stirlingSecond n Us.length := by
  classical
  induction n generalizing Us with
  | zero =>
    cases Us <;> simp [partAsEquivList]
  | succ n ih =>
    rcases Us.eq_nil_or_concat with rfl | ⟨Us', u, rfl⟩
    · simp [partAsEquivList]
    · simp only [List.concat_eq_append] at hnd ⊢
      have hnd' : Us'.Nodup := List.Nodup.of_append_left hnd
      have hunot : u ∉ Us' := by
        intro hm
        have hdisj := List.disjoint_of_nodup_append hnd
        exact hdisj hm List.mem_cons_self
      let S (m : ℕ) (L : List α) : Finset (List α) := (partAsEquivList m L).toFinset
      have hcard_eq : ∀ (m : ℕ) (L : List α), L.Nodup →
          (partAsEquivList m L).length = (S m L).card :=
        fun m L hL ↦ (List.toFinset_card_of_nodup (nodup_partAsEquivList hL)).symm
      let Us := Us' ++ [u]
      have hndUs : Us.Nodup := hnd
      let A : Finset (List α) := (Us.toFinset ×ˢ S n Us).image fun p ↦ p.2 ++ [p.1]
      let B : Finset (List α) := (S n Us').image fun Ws ↦ Ws ++ [u]
      have hunion : S (n + 1) Us = A ∪ B := by
        ext Vs
        simp only [S, A, B, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          List.mem_toFinset, mem_partAsEquivList_iff hndUs, mem_partAsEquivList_iff hnd',
          Prod.exists]
        constructor
        · rintro ⟨hlen, heq⟩
          rcases Vs.eq_nil_or_concat with rfl | ⟨Ws, x, rfl⟩
          · simp at hlen
          · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
              Nat.add_right_cancel_iff] at hlen
            simp only [List.concat_eq_append, eraseDups_append_singleton] at heq
            by_cases hx : x ∈ Ws
            · simp only [hx, ↓reduceIte] at heq
              left
              exact ⟨x, Ws, ⟨heq ▸ List.mem_eraseDups.mpr hx, hlen, heq⟩,
                List.concat_eq_append.symm⟩
            · simp only [hx, ↓reduceIte] at heq
              have hpair := List.append_inj_right' heq rfl
              have hleft := List.append_inj_left' heq rfl
              simp only [List.cons.injEq, and_true] at hpair
              subst hpair
              right
              exact ⟨Ws, ⟨hlen, hleft⟩, List.concat_eq_append.symm⟩
        · rintro (⟨x, Ws, ⟨hxUs, hlen, hWs⟩, rfl⟩ | ⟨Ws, ⟨hlen, hWs⟩, rfl⟩)
          · have hxWs : x ∈ Ws := List.mem_eraseDups.mp (hWs.symm ▸ hxUs)
            refine ⟨by simp [hlen], ?_⟩
            simp only [eraseDups_append_singleton, hxWs, ↓reduceIte, hWs]
          · have huWs : u ∉ Ws := fun hm ↦ hunot (hWs ▸ List.mem_eraseDups.mpr hm)
            refine ⟨by simp [hlen], ?_⟩
            simp only [eraseDups_append_singleton, huWs, ↓reduceIte, hWs, Us]
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro Vs hVA hVB
        simp only [A, B, S, Finset.mem_image, Finset.mem_product, List.mem_toFinset,
          mem_partAsEquivList_iff hndUs, mem_partAsEquivList_iff hnd', Prod.exists] at hVA hVB
        obtain ⟨x, Ws₁, ⟨_, _, hWs₁⟩, rfl⟩ := hVA
        obtain ⟨Ws₂, ⟨_, hWs₂⟩, heq⟩ := hVB
        have hW : Ws₂ = Ws₁ := List.append_inj_left' heq rfl
        subst hW
        have hlenEq : Us.length = Us'.length := congrArg List.length (hWs₁.symm.trans hWs₂)
        simp [Us] at hlenEq
      have hcardA : A.card = Us.length * (S n Us).card := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_product, List.toFinset_card_of_nodup hndUs]
        · intro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ heq
          have hw := List.append_inj_left' heq rfl
          have hx := List.append_inj_right' heq rfl
          simp only [List.cons.injEq, and_true] at hx
          exact Prod.ext hx hw
      have hcardB : B.card = (S n Us').card := by
        rw [Finset.card_image_of_injective]
        intro w₁ w₂ heq
        exact List.append_inj_left' heq rfl
      rw [hcard_eq (n + 1) Us hndUs, hunion, Finset.card_union_of_disjoint hdisj, hcardA, hcardB,
        ← hcard_eq n Us hndUs, ← hcard_eq n Us' hnd', ih hndUs, ih hnd']
      simp [Us, Nat.stirlingSecond_succ_succ]

/-- Example 8 (`main.tex:1001-1011`): `partAsEquivList 4 [a, b]` enumerates the exact 7 lists
reported by Prolog (`S(4, 2) = 7`), in identical order. -/
theorem example_part_as_equiv_4 {α : Type u} {a b : α} (hab : a ≠ b) :
    partAsEquivList 4 [a, b] =
      [ [a, b, a, a], [a, a, b, a], [a, b, b, a],
        [a, a, a, b], [a, b, a, b], [a, a, b, b], [a, b, b, b] ] ∧
    (partAsEquivList 4 [a, b]).length = Nat.stirlingSecond 4 2 := by
  have hnd : ([a, b] : List α).Nodup := by simp [hab]
  exact ⟨rfl, length_partAsEquivList_eq_stirlingSecond 4 hnd⟩

/-- Unconditional ground witness for Example 8 on `Fin 2`. -/
theorem example_part_as_equiv_4_fin2 :
    partAsEquivList 4 [(0 : Fin 2), 1] =
      [ [0, 1, 0, 0], [0, 0, 1, 0], [0, 1, 1, 0],
        [0, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1], [0, 1, 1, 1] ] ∧
    (partAsEquivList 4 [(0 : Fin 2), 1]).length = Nat.stirlingSecond 4 2 :=
  example_part_as_equiv_4 (by decide)

/-! ### Section 4.1–4.2: Tarau's Mints DCG and Weakest Mints Premise Synthesis
(`main.tex:938-1020`) -/

/-- One-step DCG generator `mints_formula/3` (`main.tex:938-941`): consumes 1, 2, or 3 atoms
from the front of `atoms` and emits every matching Mints clause paired with the remaining atoms. -/
@[expose] def mintsFormulaSteps {Atom : Type u} :
    List Atom → List (ExtFormula Atom × List Atom)
  | [] => []
  | [p] => [(.atom p, []), (.neg (.atom p), [])]
  | [p, q] =>
    [ (.atom p, [q]), (.neg (.atom p), [q]),
      (.imp (.atom p) (.atom q), []),
      (.imp (.atom p) (.neg (.atom q)), []),
      (.imp (.neg (.atom p)) (.atom q), []) ]
  | p :: q :: r :: rest =>
    [ (.atom p, q :: r :: rest),
      (.neg (.atom p), q :: r :: rest),
      (.imp (.atom p) (.atom q), r :: rest),
      (.imp (.imp (.atom p) (.atom q)) (.atom r), rest),
      (.imp (.atom p) (.imp (.atom q) (.atom r)), rest),
      (.imp (.atom p) (.or (.atom q) (.atom r)), rest),
      (.imp (.atom p) (.neg (.atom q)), r :: rest),
      (.imp (.neg (.atom p)) (.atom q), r :: rest) ]

/-- Every formula emitted by `mintsFormulaSteps` is a Mints clause and strictly reduces the atom
list length. -/
theorem mem_mintsFormulaSteps_props {Atom : Type u} {atoms rest : List Atom}
    {φ : ExtFormula Atom} (h : (φ, rest) ∈ mintsFormulaSteps atoms) :
    IsMintsClause φ ∧ rest.length < atoms.length := by
  match atoms with
  | [] => simp [mintsFormulaSteps] at h
  | [p] =>
    simp only [mintsFormulaSteps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.atom p, by simp⟩
    · exact ⟨.neg p, by simp⟩
  | [p, q] =>
    simp only [mintsFormulaSteps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.atom p, by simp⟩
    · exact ⟨.neg p, by simp⟩
    · exact ⟨.imp p q, by simp⟩
    · exact ⟨.impNeg p q, by simp⟩
    · exact ⟨.negImp p q, by simp⟩
  | p :: q :: r :: rs =>
    simp only [mintsFormulaSteps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.atom p, by simp⟩
    · exact ⟨.neg p, by simp⟩
    · exact ⟨.imp p q, by simp⟩
    · exact ⟨.impImpLeft p q r, by simp; omega⟩
    · exact ⟨.impImpRight p q r, by simp; omega⟩
    · exact ⟨.impOr p q r, by simp; omega⟩
    · exact ⟨.impNeg p q, by simp⟩
    · exact ⟨.negImp p q, by simp⟩

/-- Fuel-indexed DCG parser for `mints_conjuncts/3` (`main.tex:947-948`). -/
@[expose] def mintsConjunctsFuel {Atom : Type u} :
    ℕ → List Atom → List (List (ExtFormula Atom))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n + 1, a :: as =>
    (mintsFormulaSteps (a :: as)).flatMap fun p ↦
      (mintsConjunctsFuel n p.2).map (p.1 :: ·)

/-- `mintsConjunctsFuel` on the empty atom list. -/
@[simp] theorem mintsConjunctsFuel_nil {Atom : Type u} (n : ℕ) :
    mintsConjunctsFuel n ([] : List Atom) = [[]] := by
  cases n <;> rfl

/-- `mintsConjunctsFuel` with zero fuel on a nonempty atom list is empty. -/
@[simp] theorem mintsConjunctsFuel_zero_cons {Atom : Type u} (a : Atom) (as : List Atom) :
    mintsConjunctsFuel 0 (a :: as) = [] := rfl

/-- `mintsConjunctsFuel` with positive fuel on a nonempty atom list. -/
@[simp] theorem mintsConjunctsFuel_succ_cons {Atom : Type u} (n : ℕ) (a : Atom) (as : List Atom) :
    mintsConjunctsFuel (n + 1) (a :: as) =
      (mintsFormulaSteps (a :: as)).flatMap fun p ↦
        (mintsConjunctsFuel n p.2).map (p.1 :: ·) := rfl

/-- `mintsFormulaSteps` on the empty atom list. -/
@[simp] theorem mintsFormulaSteps_nil {Atom : Type u} :
    mintsFormulaSteps ([] : List Atom) = [] := rfl

/-- `mintsFormulaSteps` on a singleton atom list. -/
@[simp] theorem mintsFormulaSteps_singleton {Atom : Type u} (p : Atom) :
    mintsFormulaSteps [p] = [(.atom p, []), (.neg (.atom p), [])] := rfl

/-- `mintsFormulaSteps` on a two-element atom list. -/
@[simp] theorem mintsFormulaSteps_pair {Atom : Type u} (p q : Atom) :
    mintsFormulaSteps [p, q] =
      [ (.atom p, [q]), (.neg (.atom p), [q]),
        (.imp (.atom p) (.atom q), []),
        (.imp (.atom p) (.neg (.atom q)), []),
        (.imp (.neg (.atom p)) (.atom q), []) ] := rfl

/-- Deduplicated Mints conjunct lists generated from `atoms` (`mints_conjuncts/2`,
`main.tex:947-952`). -/
@[expose] def mintsConjuncts {Atom : Type u} [DecidableEq Atom]
    (atoms : List Atom) : List (List (ExtFormula Atom)) :=
  (mintsConjunctsFuel atoms.length atoms).map List.eraseDups

/-- Membership characterization for `mintsConjuncts`. -/
theorem mem_mintsConjuncts_iff {Atom : Type u} [DecidableEq Atom]
    (atoms : List Atom) (cs : List (ExtFormula Atom)) :
    cs ∈ mintsConjuncts atoms ↔
      ∃ raw ∈ mintsConjunctsFuel atoms.length atoms, raw.eraseDups = cs := by
  simp [mintsConjuncts]

/-- All candidate Mints premises generated by `any_mints_premise/4` before consistency and
entailment filtering (`main.tex:956-962`), with `Atoms.length ≤ abs.length` as in
`template_from/2` (`main.tex:959, 966`). -/
@[expose] def mintsPremiseCandidates {Atom : Type u} [DecidableEq Atom]
    (abducibles : Option (List Atom)) (formula : ExtFormula Atom) : List (ExtFormula Atom) :=
  let abs := abduciblesOf formula abducibles
  ((subsetsByLength abs).flatMap fun chosen ↦
    (List.range (abs.length + 1)).flatMap fun len ↦
      (partAsEquivList len chosen).flatMap fun atoms ↦
        (mintsConjuncts atoms).map (joinWithOp .and)).eraseDups

/-- Membership characterization for `mintsPremiseCandidates`. -/
theorem mem_mintsPremiseCandidates_iff {Atom : Type u} [DecidableEq Atom]
    (abducibles : Option (List Atom)) (formula P : ExtFormula Atom) :
    P ∈ mintsPremiseCandidates abducibles formula ↔
      ∃ chosen, chosen.Sublist (abduciblesOf formula abducibles) ∧
      ∃ len ≤ (abduciblesOf formula abducibles).length,
      ∃ atoms ∈ partAsEquivList len chosen,
      ∃ raw ∈ mintsConjunctsFuel atoms.length atoms,
        joinWithOp .and raw.eraseDups = P := by
  simp only [mintsPremiseCandidates, List.mem_eraseDups, List.mem_flatMap, List.mem_map,
    mem_subsetsByLength_iff, List.mem_range, Nat.lt_succ_iff, mem_mintsConjuncts_iff]
  constructor
  · rintro ⟨chosen, hch, len, hlen, atoms, hat, _, ⟨raw, hraw, rfl⟩, rfl⟩
    exact ⟨chosen, hch, len, hlen, atoms, hat, raw, hraw, rfl⟩
  · rintro ⟨chosen, hch, len, hlen, atoms, hat, raw, hraw, rfl⟩
    exact ⟨chosen, hch, len, hlen, atoms, hat, raw.eraseDups, ⟨raw, hraw, rfl⟩, rfl⟩

/-- `mintsPremiseCandidates` is duplicate-free. -/
theorem nodup_mintsPremiseCandidates {Atom : Type u} [DecidableEq Atom]
    (abducibles : Option (List Atom)) (formula : ExtFormula Atom) :
    (mintsPremiseCandidates abducibles formula).Nodup :=
  List.nodup_eraseDups _

/-- Mints premise generator (`any_mints_premise/4`, `main.tex:956-965`, deduplicated as in `setof/3`
on `main.tex:1016-1018`). -/
@[expose] def anyMintsPremise {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (abducibles : Option (List Atom))
    (formula : ExtFormula Atom) : List (ExtFormula Atom) :=
  (mintsPremiseCandidates abducibles formula).filter fun P ↦
    !prover (.imp P .falsum) && prover (.imp P formula)

/-- Membership characterization for `anyMintsPremise`. -/
theorem mem_anyMintsPremise_iff {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (abducibles : Option (List Atom))
    (formula P : ExtFormula Atom) :
    P ∈ anyMintsPremise prover abducibles formula ↔
      P ∈ mintsPremiseCandidates abducibles formula ∧
      prover (.imp P .falsum) = false ∧ prover (.imp P formula) = true := by
  simp [anyMintsPremise, Bool.and_eq_true]

/-- `anyMintsPremise` is duplicate-free. -/
theorem nodup_anyMintsPremise {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (abducibles : Option (List Atom))
    (formula : ExtFormula Atom) :
    (anyMintsPremise prover abducibles formula).Nodup :=
  List.Nodup.filter _ (nodup_mintsPremiseCandidates abducibles formula)

/-- Weakest Mints premise synthesis (`weakest_mints_premise/4`, `main.tex:1015-1020`). -/
@[expose] def weakestMintsPremise {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (abducibles : Option (List Atom))
    (formula : ExtFormula Atom) : List (ExtFormula Atom) :=
  weakestWith prover (anyMintsPremise prover abducibles formula)

/-- When `true ∈ anyMintsPremise`, `weakestMintsPremise` returns `[true]`. -/
theorem weakestMintsPremise_of_mem_verum {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (abducibles : Option (List Atom))
    (formula : ExtFormula Atom) (h : .verum ∈ anyMintsPremise prover abducibles formula) :
    weakestMintsPremise prover abducibles formula = [.verum] :=
  weakestWith_of_mem_verum prover h

/-- `weakestMintsPremise` is duplicate-free. -/
theorem nodup_weakestMintsPremise {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (abducibles : Option (List Atom))
    (formula : ExtFormula Atom) :
    (weakestMintsPremise prover abducibles formula).Nodup :=
  nodup_weakestWith prover (nodup_anyMintsPremise prover abducibles formula)

/-- Membership characterization for `weakestMintsPremise` when `true ∉ anyMintsPremise`. -/
theorem mem_weakestMintsPremise_iff_of_not_mem_verum {Atom : Type u} [DecidableEq Atom]
    (prover : ExtFormula Atom → Bool) (abducibles : Option (List Atom))
    (formula : ExtFormula Atom) (h : .verum ∉ anyMintsPremise prover abducibles formula)
    (P : ExtFormula Atom) :
    P ∈ weakestMintsPremise prover abducibles formula ↔
      P ∈ anyMintsPremise prover abducibles formula ∧
      ∀ other ∈ anyMintsPremise prover abducibles formula, weakerWith prover other P = false :=
  mem_weakestWith_iff_of_not_mem_verum prover h P

private theorem mem_mintsConjunctsFuel_all_clauses {Atom : Type u}
    (n : ℕ) (atoms : List Atom) {cs : List (ExtFormula Atom)}
    (h : cs ∈ mintsConjunctsFuel n atoms) : ∀ c ∈ cs, IsMintsClause c := by
  induction n generalizing atoms cs with
  | zero =>
    cases atoms with
    | nil =>
      simp only [mintsConjunctsFuel, List.mem_singleton] at h
      subst h; intro _ hc; simp at hc
    | cons _ _ => simp [mintsConjunctsFuel] at h
  | succ n ih =>
    cases atoms with
    | nil =>
      simp only [mintsConjunctsFuel, List.mem_singleton] at h
      subst h; intro _ hc; simp at hc
    | cons a as =>
      simp only [mintsConjunctsFuel, List.mem_flatMap, List.mem_map] at h
      obtain ⟨⟨φ, rest⟩, hstep, cs', hcs', rfl⟩ := h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (mem_mintsFormulaSteps_props hstep).1
      · exact ih rest hcs' c hc'

/-- Soundness of `anyMintsPremise` (`main.tex:956-965`): every synthesized premise is a conjunction
of Mints clauses that is consistent and entails `formula` under any deductive prover for `T`. -/
theorem mem_anyMintsPremise_sound {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {prover : ExtFormula Atom → Bool}
    (hp : IsDeductiveProver T prover) (abducibles : Option (List Atom))
    (formula P : ExtFormula Atom) (hP : P ∈ anyMintsPremise prover abducibles formula) :
    (∃ cs : List (ExtFormula Atom), P = joinWithOp .and cs ∧ ∀ c ∈ cs, IsMintsClause c) ∧
    ¬DerivableIn (ND₁ T) (Proposition.imp P.toProposition .falsum) ∧
    DerivableIn (ND₁ T) (Proposition.imp P.toProposition formula.toProposition) := by
  simp only [anyMintsPremise, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, hp.eq_true_iff, ExtFormula.toProposition_imp,
    ExtFormula.toProposition_falsum] at hP
  obtain ⟨hcand, hcons, himp⟩ := hP
  refine ⟨?_, hcons, himp⟩
  simp only [mintsPremiseCandidates, List.mem_eraseDups, List.mem_flatMap, List.mem_map,
    mintsConjuncts] at hcand
  obtain ⟨_, _, _, _, atoms, _, _, ⟨raw, hraw, rfl⟩, rfl⟩ := hcand
  exact ⟨raw.eraseDups, rfl, fun c hc ↦
    mem_mintsConjunctsFuel_all_clauses atoms.length atoms hraw c (List.mem_eraseDups.mp hc)⟩

end Papers.arxiv_2205_05728

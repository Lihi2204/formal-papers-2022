module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Glueability and `RPigeon` Foundations (Section 7.1–7.2)

Formalizes Section 7.1 and the `RPigeon` / pairwise-inconsistent infrastructure of Section 7.2 of
Göös et al. (`arXiv:2205.02168`, `main.tex:1653-1703`):
- Partial assignments, consistency, union, witnessing, `k`-glueability, decision-tree completions,
  and `f`-glueable / glueable problem sequences (`main.tex:1653-1668`).
- `RPigeon_n` (`rpigeonProblem`, `rpigeonSeq`) and its reduction to `SoL` (`rpigeonPtr_to_solPtr`,
  `main.tex:1676-1683`).
- Public counterexample `counterexample_claim_inconsistent_literal` refuting the literal
  hole-label-omitted statement of Claim `clm:inconsistent` (`main.tex:1690-1692`) under all
  standing hypotheses, together with the sharp repaired `claim_inconsistent_same_hole`.
- **Lemma `lem:PPP_and_glueable_implies_PPADS` (`lemma_ppp_glueable_implies_ppads`)**:
  if `R ∈ PPP^{dt}` and `R` is glueable, then `R ∈ PPADS^{dt}`.
- Active-bit encoding `sodAltSeq` of `SoD` (`main.tex:1707`) and **Lemma `lem:sod_glueable`
  (`lemma_sod_glueable`)**: `sodAltSeq` is glueable.
- **Theorem 4 (`theorem_pls_not_subset_ppp`, `main.tex:460-462`)**: `PLS^{dt} ⊈ PPP^{dt}`.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-! ## Section 7.1: Partial assignments, completions, and glueability (`main.tex:1653-1668`) -/

/-- A partial Boolean assignment `x ∈ {0, 1, *}^ι` (`none` represents `*`). -/
public abbrev PartialAssign (ι : Type*) := ι → Option Bool

/-- Empty partial assignment (`*` everywhere). -/
@[expose] public def PartialAssign.empty (ι : Type*) : PartialAssign ι := fun _ => none

public theorem PartialAssign.empty_apply {ι : Type*} (i : ι) :
    PartialAssign.empty ι i = none := rfl

/-- Size of a partial assignment: number of assigned (non-`*`) variables. -/
@[expose] public noncomputable def PartialAssign.size {ι : Type*} [Fintype ι]
    (p : PartialAssign ι) : ℕ :=
  let _ := Classical.decEq (Option Bool)
  (Finset.univ.filter fun i => (p i).isSome).card

public theorem PartialAssign.size_eq_card {ι : Type*} [Fintype ι]
    (p : PartialAssign ι) :
    p.size = (Finset.univ.filter fun i => (p i).isSome).card := by
  classical
  rfl

/-- Two partial assignments are consistent if they agree on every jointly assigned variable. -/
@[expose] public def PartialAssign.Consistent {ι : Type*} (p q : PartialAssign ι) : Prop :=
  ∀ i b₁ b₂, p i = some b₁ → q i = some b₂ → b₁ = b₂

/-- Total assignment `x : ι → Bool` extends partial assignment `p`. -/
@[expose] public def PartialAssign.Extends {ι : Type*} (x : ι → Bool)
    (p : PartialAssign ι) : Prop :=
  ∀ i b, p i = some b → x i = b

/-- Pointwise union `p ∪ q` of two partial assignments (prefers `p` on overlap). -/
@[expose] public def PartialAssign.union {ι : Type*} (p q : PartialAssign ι) : PartialAssign ι :=
  fun i => (p i).or (q i)

public theorem PartialAssign.union_apply {ι : Type*} (p q : PartialAssign ι) (i : ι) :
    (p.union q) i = (p i).or (q i) := rfl

/-- A partial assignment `p` is *witnessing* for `R` if some fixed output `o` solves `R` on every
total extension of `p`. -/
@[expose] public def PartialAssign.Witnessing {ι O : Type*} (R : TotalSearchProblem ι O)
    (p : PartialAssign ι) : Prop :=
  ∃ o : O, ∀ x : ι → Bool, p.Extends x → R.rel x o

/-- Decision tree `T` solves the restricted search problem `(R ↾ p)`. -/
@[expose] public def dtSolvesRestricted {ι O : Type*} (R : TotalSearchProblem ι O)
    (p : PartialAssign ι) (T : DecisionTree ι O) : Prop :=
  ∀ x : ι → Bool, p.Extends x → R.rel x (T.eval x)

/-- **Definition (`main.tex:1657-1659`)**: `P` is `k`-glueable for `R` if for every pair of
consistent non-witnessing `p, p' ∈ P`, their union `p ∪ p'` is non-witnessing and every decision
tree solving `(R ↾ p ∪ p')` has depth strictly greater than `k`. -/
@[expose] public def IsKGlueable {ι O : Type*} (R : TotalSearchProblem ι O) (k : ℕ)
    (P : Set (PartialAssign ι)) : Prop :=
  ∀ p ∈ P, ∀ p' ∈ P, ¬ p.Witnessing R → ¬ p'.Witnessing R → p.Consistent p' →
    ¬ (p.union p').Witnessing R ∧
    ∀ T : DecisionTree ι O, dtSolvesRestricted R (p.union p') T → k < T.depth

/-- Leaf partial assignments and labels of a decision tree starting from partial prefix `acc`. -/
@[expose] public def dtPartialLeavesAux {ι β : Type*} [DecidableEq ι]
    (acc : PartialAssign ι) : DecisionTree ι β → List (PartialAssign ι × β)
  | DecisionTree.leaf b => [(acc, b)]
  | DecisionTree.node i l r =>
    match acc i with
    | some false => dtPartialLeavesAux acc l
    | some true => dtPartialLeavesAux acc r
    | none =>
      dtPartialLeavesAux (Function.update acc i (some false)) l ++
      dtPartialLeavesAux (Function.update acc i (some true)) r

public theorem dtPartialLeavesAux_leaf {ι β : Type*} [DecidableEq ι]
    (acc : PartialAssign ι) (b : β) :
    dtPartialLeavesAux acc (DecisionTree.leaf b) = [(acc, b)] := rfl

public theorem dtPartialLeavesAux_node {ι β : Type*} [DecidableEq ι]
    (acc : PartialAssign ι) (i : ι) (l r : DecisionTree ι β) :
    dtPartialLeavesAux acc (DecisionTree.node i l r) =
      match acc i with
      | some false => dtPartialLeavesAux acc l
      | some true => dtPartialLeavesAux acc r
      | none =>
        dtPartialLeavesAux (Function.update acc i (some false)) l ++
        dtPartialLeavesAux (Function.update acc i (some true)) r := rfl

/-- Leaf partial assignments and output labels of a decision tree `T`. -/
@[expose] public def dtPartialLeaves {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) : List (PartialAssign ι × β) :=
  dtPartialLeavesAux (PartialAssign.empty ι) T

public theorem dtPartialLeaves_eq_aux {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) :
    dtPartialLeaves T = dtPartialLeavesAux (PartialAssign.empty ι) T := rfl

/-- **Definition (`main.tex:1661-1663`)**: Completion `C(T, x)` of partial assignment `x` by
decision tree `T`: `{x ∪ p : p is a leaf of T consistent with x}`. -/
@[expose] public def completionSet {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) (x : PartialAssign ι) : Set (PartialAssign ι) :=
  { q | ∃ p b, (p, b) ∈ dtPartialLeaves T ∧ x.Consistent p ∧ q = x.union p }

/-- **Definition (`main.tex:1665-1667`)**: `R` is `f`-glueable if for any polylogarithmic bound
`k` (at least `⌈log₂(N_n + 2)⌉`), for all sufficiently large `n`, every set `P` of partial
assignments of size `≤ k` can be completed by decision trees of depth `≤ f(k)` so that the union
of completions is `k`-glueable. -/
@[expose] public def IsFGlueable (R : QuerySearchProblemSeq) (f : ℕ → ℕ) : Prop :=
  ∀ C_k e_k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k : ℕ,
    Nat.clog 2 (R.inputLen n + 2) ≤ k →
    k ≤ C_k * (Nat.clog 2 (R.inputLen n + 2)) ^ e_k →
    ∀ P : Set (PartialAssign (Fin (R.inputLen n))),
      (∀ p ∈ P, p.size ≤ k) →
      ∃ T : PartialAssign (Fin (R.inputLen n)) → DecisionTree (Fin (R.inputLen n)) Unit,
        (∀ p ∈ P, (T p).depth ≤ f k) ∧
        IsKGlueable (R.problem n) k (⋃ p ∈ P, completionSet (T p) p)

/-- **Definition (`main.tex:1666-1667`)**: `R` is *glueable* if it is `poly(k)`-glueable. -/
@[expose] public def IsGlueable (R : QuerySearchProblemSeq) : Prop :=
  ∃ C d : ℕ, IsFGlueable R (fun k => C * k ^ d)

/-! ### Basic lemmas on `PartialAssign` and `dtPartialLeaves` -/

public theorem PartialAssign.consistent_symm {ι : Type*} {p q : PartialAssign ι}
    (h : p.Consistent q) : q.Consistent p :=
  fun i b₁ b₂ hq hp => (h i b₂ b₁ hp hq).symm

public theorem PartialAssign.consistent_self {ι : Type*} (p : PartialAssign ι) :
    p.Consistent p :=
  fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)

public theorem PartialAssign.extends_union_iff {ι : Type*} {p q : PartialAssign ι}
    (h : p.Consistent q) (x : ι → Bool) :
    (p.union q).Extends x ↔ p.Extends x ∧ q.Extends x := by
  constructor
  · intro hext
    refine ⟨fun i b hp => hext i b (by simp [PartialAssign.union, hp]), fun i b hq => ?_⟩
    cases hp : p i with
    | none => exact hext i b (by simp [PartialAssign.union, hp, hq])
    | some b' =>
      have hbb : b' = b := h i b' b hp hq
      exact hext i b' (by simp [PartialAssign.union, hp]) |> fun hx => hbb ▸ hx
  · rintro ⟨hp, hq⟩ i b hu
    unfold PartialAssign.union at hu
    cases hpi : p i with
    | none => simp only [hpi, Option.none_or] at hu; exact hq i b hu
    | some b' =>
      simp only [hpi, Option.some_or, Option.some.injEq] at hu; subst hu; exact hp i b' hpi

public theorem PartialAssign.consistent_of_exists_extends {ι : Type*} {p q : PartialAssign ι}
    (h : ∃ x : ι → Bool, p.Extends x ∧ q.Extends x) : p.Consistent q := by
  rcases h with ⟨x, hp, hq⟩
  intro i b₁ b₂ h1 h2
  rw [← hp i b₁ h1, ← hq i b₂ h2]

public theorem PartialAssign.exists_extends_of_consistent {ι : Type*} {p q : PartialAssign ι}
    (h : p.Consistent q) : ∃ x : ι → Bool, p.Extends x ∧ q.Extends x := by
  refine ⟨fun i => ((p.union q) i).getD false, ?_⟩
  rw [← PartialAssign.extends_union_iff h]
  intro i b hu
  simp [hu]

public theorem PartialAssign.exists_extends {ι : Type*} (p : PartialAssign ι) :
    ∃ x : ι → Bool, p.Extends x :=
  ⟨fun i => (p i).getD false, fun i b hp => by simp [hp]⟩

public theorem PartialAssign.extends_empty {ι : Type*} (x : ι → Bool) :
    (PartialAssign.empty ι).Extends x :=
  fun _ _ h => nomatch h

public theorem PartialAssign.consistent_empty_left {ι : Type*} (p : PartialAssign ι) :
    (PartialAssign.empty ι).Consistent p :=
  fun _ _ _ h => nomatch h

public theorem PartialAssign.consistent_empty_right {ι : Type*} (p : PartialAssign ι) :
    p.Consistent (PartialAssign.empty ι) :=
  fun _ _ _ _ h => nomatch h

public theorem PartialAssign.size_empty {ι : Type*} [Fintype ι] :
    (PartialAssign.empty ι).size = 0 := by
  simp [PartialAssign.size, PartialAssign.empty]

public theorem PartialAssign.size_update_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PartialAssign ι) (i : ι) (b : Bool) :
    PartialAssign.size (Function.update p i (some b)) ≤ p.size + 1 := by
  classical
  unfold PartialAssign.size
  have hsub : (Finset.univ.filter fun j => (Function.update p i (some b) j).isSome) ⊆
      insert i (Finset.univ.filter fun j => (p j).isSome) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_cases hij : j = i
    · subst hij; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, by simpa [Function.update, hij] using hj.2⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

public theorem PartialAssign.size_union_le {ι : Type*} [Fintype ι]
    (p q : PartialAssign ι) : (p.union q).size ≤ p.size + q.size := by
  classical
  unfold PartialAssign.size
  have hsub : (Finset.univ.filter fun j => ((p.union q) j).isSome) ⊆
      (Finset.univ.filter fun j => (p j).isSome) ∪
      (Finset.univ.filter fun j => (q j).isSome) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    unfold PartialAssign.union at hj
    cases hp : p j with
    | none =>
      simp only [hp, Option.none_or] at hj
      exact Or.inr ⟨Finset.mem_univ j, hj.2⟩
    | some _ => exact Or.inl ⟨Finset.mem_univ j, by simp⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

public theorem PartialAssign.witnessing_mono {ι O : Type*} {R : TotalSearchProblem ι O}
    {p q : PartialAssign ι} (hsub : ∀ i b, p i = some b → q i = some b)
    (hw : p.Witnessing R) : q.Witnessing R := by
  rcases hw with ⟨o, ho⟩
  exact ⟨o, fun x hx => ho x (fun i b hp => hx i b (hsub i b hp))⟩

public theorem dtPartialLeavesAux_eval {ι β : Type*} [DecidableEq ι] :
    ∀ (T : DecisionTree ι β) (acc : PartialAssign ι) {p : PartialAssign ι} {b : β},
      (p, b) ∈ dtPartialLeavesAux acc T →
      (∀ i c, acc i = some c → p i = some c) ∧
      ∀ x : ι → Bool, p.Extends x → T.eval x = b
  | DecisionTree.leaf b₀, acc, p, b, hmem => by
    simp only [dtPartialLeavesAux, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
  | DecisionTree.node i l r, acc, p, b, hmem => by
    simp only [dtPartialLeavesAux] at hmem
    cases haci : acc i with
    | some c =>
      rw [haci] at hmem
      cases c with
      | false =>
        obtain ⟨hsub, hev⟩ := dtPartialLeavesAux_eval l acc hmem
        refine ⟨hsub, fun x hx => ?_⟩
        have hxi : x i = false := hx i false (hsub i false haci)
        simp only [DecisionTree.eval_node, hxi]
        exact hev x hx
      | true =>
        obtain ⟨hsub, hev⟩ := dtPartialLeavesAux_eval r acc hmem
        refine ⟨hsub, fun x hx => ?_⟩
        have hxi : x i = true := hx i true (hsub i true haci)
        simp only [DecisionTree.eval_node, hxi]
        exact hev x hx
    | none =>
      rw [haci, List.mem_append] at hmem
      rcases hmem with hl | hr
      · obtain ⟨hsub, hev⟩ := dtPartialLeavesAux_eval l _ hl
        refine ⟨fun j c hj => hsub j c (by
          have hne : j ≠ i := fun h => by subst h; rw [haci] at hj; cases hj
          simp [Function.update, hne, hj]), fun x hx => ?_⟩
        have hxi : x i = false := hx i false (hsub i false (by simp))
        simp only [DecisionTree.eval_node, hxi]
        exact hev x hx
      · obtain ⟨hsub, hev⟩ := dtPartialLeavesAux_eval r _ hr
        refine ⟨fun j c hj => hsub j c (by
          have hne : j ≠ i := fun h => by subst h; rw [haci] at hj; cases hj
          simp [Function.update, hne, hj]), fun x hx => ?_⟩
        have hxi : x i = true := hx i true (hsub i true (by simp))
        simp only [DecisionTree.eval_node, hxi]
        exact hev x hx

public theorem dtPartialLeavesAux_exists_extends {ι β : Type*} [DecidableEq ι] :
    ∀ (T : DecisionTree ι β) (acc : PartialAssign ι) (x : ι → Bool),
      acc.Extends x →
      ∃ p : PartialAssign ι, (p, T.eval x) ∈ dtPartialLeavesAux acc T ∧ p.Extends x
  | DecisionTree.leaf b, acc, x, hacc => ⟨acc, by simp [dtPartialLeavesAux], hacc⟩
  | DecisionTree.node i l r, acc, x, hacc => by
    simp only [dtPartialLeavesAux, DecisionTree.eval_node]
    cases haci : acc i with
    | some c =>
      have hxi : x i = c := hacc i c haci
      rw [hxi]
      cases c with
      | false => exact dtPartialLeavesAux_exists_extends l acc x hacc
      | true => exact dtPartialLeavesAux_exists_extends r acc x hacc
    | none =>
      cases hxi : x i with
      | false =>
        have hacc' : PartialAssign.Extends x (Function.update acc i (some false)) :=
          fun j b hj => by
          by_cases hji : j = i
          · subst hji; rw [Function.update_self] at hj; rw [← Option.some.inj hj, hxi]
          · rw [Function.update_of_ne hji] at hj; exact hacc j b hj
        obtain ⟨p, hp, hext⟩ := dtPartialLeavesAux_exists_extends l _ x hacc'
        exact ⟨p, List.mem_append_left _ hp, hext⟩
      | true =>
        have hacc' : PartialAssign.Extends x (Function.update acc i (some true)) := fun j b hj => by
          by_cases hji : j = i
          · subst hji; rw [Function.update_self] at hj; rw [← Option.some.inj hj, hxi]
          · rw [Function.update_of_ne hji] at hj; exact hacc j b hj
        obtain ⟨p, hp, hext⟩ := dtPartialLeavesAux_exists_extends r _ x hacc'
        exact ⟨p, List.mem_append_right _ hp, hext⟩

public theorem dtPartialLeavesAux_unique {ι β : Type*} [DecidableEq ι] :
    ∀ (T : DecisionTree ι β) (acc : PartialAssign ι)
      {p₁ p₂ : PartialAssign ι} {b₁ b₂ : β},
      (p₁, b₁) ∈ dtPartialLeavesAux acc T →
      (p₂, b₂) ∈ dtPartialLeavesAux acc T →
      p₁.Consistent p₂ → p₁ = p₂ ∧ b₁ = b₂
  | DecisionTree.leaf b₀, acc, p₁, p₂, b₁, b₂, h1, h2, _ => by
    simp only [dtPartialLeavesAux, List.mem_singleton, Prod.mk.injEq] at h1 h2
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  | DecisionTree.node i l r, acc, p₁, p₂, b₁, b₂, h1, h2, hcons => by
    simp only [dtPartialLeavesAux] at h1 h2
    cases haci : acc i with
    | some c =>
      rw [haci] at h1 h2
      cases c with
      | false => exact dtPartialLeavesAux_unique l acc h1 h2 hcons
      | true => exact dtPartialLeavesAux_unique r acc h1 h2 hcons
    | none =>
      rw [haci, List.mem_append] at h1 h2
      rcases h1 with h1l | h1r <;> rcases h2 with h2l | h2r
      · exact dtPartialLeavesAux_unique l _ h1l h2l hcons
      · exfalso
        have hp1 := (dtPartialLeavesAux_eval l _ h1l).1 i false (by simp)
        have hp2 := (dtPartialLeavesAux_eval r _ h2r).1 i true (by simp)
        exact Bool.false_ne_true (hcons i false true hp1 hp2)
      · exfalso
        have hp1 := (dtPartialLeavesAux_eval r _ h1r).1 i true (by simp)
        have hp2 := (dtPartialLeavesAux_eval l _ h2l).1 i false (by simp)
        exact Bool.false_ne_true (hcons i true false hp1 hp2).symm
      · exact dtPartialLeavesAux_unique r _ h1r h2r hcons

public theorem dtPartialLeavesAux_size_le {ι β : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (T : DecisionTree ι β) (acc : PartialAssign ι) {p : PartialAssign ι} {b : β},
      (p, b) ∈ dtPartialLeavesAux acc T → p.size ≤ acc.size + T.depth
  | DecisionTree.leaf _, acc, p, b, hmem => by
    simp only [dtPartialLeavesAux, List.mem_singleton, Prod.mk.injEq] at hmem
    rw [hmem.1]; simp [DecisionTree.depth_leaf]
  | DecisionTree.node i l r, acc, p, b, hmem => by
    simp only [dtPartialLeavesAux] at hmem
    rw [DecisionTree.depth_node]
    cases haci : acc i with
    | some c =>
      rw [haci] at hmem
      cases c with
      | false =>
        have := dtPartialLeavesAux_size_le l acc hmem
        have := le_max_left l.depth r.depth; omega
      | true =>
        have := dtPartialLeavesAux_size_le r acc hmem
        have := le_max_right l.depth r.depth; omega
    | none =>
      rw [haci, List.mem_append] at hmem
      rcases hmem with hl | hr
      · have h1 := dtPartialLeavesAux_size_le l _ hl
        have h2 := PartialAssign.size_update_le acc i false
        have := le_max_left l.depth r.depth; omega
      · have h1 := dtPartialLeavesAux_size_le r _ hr
        have h2 := PartialAssign.size_update_le acc i true
        have := le_max_right l.depth r.depth; omega

public theorem dtPartialLeaves_size_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (T : DecisionTree ι β) {p : PartialAssign ι} {b : β}
    (h : (p, b) ∈ dtPartialLeaves T) : p.size ≤ T.depth := by
  simpa [PartialAssign.size_empty] using dtPartialLeavesAux_size_le T (PartialAssign.empty ι) h

public theorem dtPartialLeaves_eval {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) {p : PartialAssign ι} {b : β}
    (h : (p, b) ∈ dtPartialLeaves T) (x : ι → Bool) (hx : p.Extends x) :
    T.eval x = b :=
  (dtPartialLeavesAux_eval T _ h).2 x hx

public theorem dtPartialLeaves_exists_extends {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) (x : ι → Bool) :
    ∃ p : PartialAssign ι, (p, T.eval x) ∈ dtPartialLeaves T ∧ p.Extends x :=
  dtPartialLeavesAux_exists_extends T (PartialAssign.empty ι) x (PartialAssign.extends_empty x)

/-- Append a completion tree `C_p` to each leaf `(p, b)` of `T`, preserving the output `b` while
refining the leaf partial assignments to `completionSet (C_p) p`. -/
@[expose] public def dtCompleteLeavesAux {ι β γ : Type*} [DecidableEq ι]
    (C : PartialAssign ι → DecisionTree ι γ) (acc : PartialAssign ι) :
    DecisionTree ι β → DecisionTree ι β
  | DecisionTree.leaf b => (C acc).map (fun _ => b)
  | DecisionTree.node i l r =>
    match acc i with
    | some false => dtCompleteLeavesAux C acc l
    | some true => dtCompleteLeavesAux C acc r
    | none =>
      DecisionTree.node i
        (dtCompleteLeavesAux C (Function.update acc i (some false)) l)
        (dtCompleteLeavesAux C (Function.update acc i (some true)) r)

/-- Complete every leaf `p` of `T` with `C p`, preserving the function computed by `T`. -/
@[expose] public def dtCompleteLeaves {ι β γ : Type*} [DecidableEq ι]
    (C : PartialAssign ι → DecisionTree ι γ) (T : DecisionTree ι β) : DecisionTree ι β :=
  dtCompleteLeavesAux C (PartialAssign.empty ι) T

public theorem eval_dtCompleteLeavesAux {ι β γ : Type*} [DecidableEq ι] :
    ∀ (C : PartialAssign ι → DecisionTree ι γ) (T : DecisionTree ι β)
      (acc : PartialAssign ι) (x : ι → Bool),
      acc.Extends x → (dtCompleteLeavesAux C acc T).eval x = T.eval x
  | _, DecisionTree.leaf b, _, _, _ => by simp [dtCompleteLeavesAux, DecisionTree.eval_map]
  | C, DecisionTree.node i l r, acc, x, hacc => by
    simp only [dtCompleteLeavesAux, DecisionTree.eval_node]
    cases haci : acc i with
    | some c =>
      have hxi : x i = c := hacc i c haci
      rw [hxi]
      cases c with
      | false => exact eval_dtCompleteLeavesAux C l acc x hacc
      | true => exact eval_dtCompleteLeavesAux C r acc x hacc
    | none =>
      simp only [DecisionTree.eval_node]
      cases hxi : x i with
      | false =>
        refine eval_dtCompleteLeavesAux C l _ x fun j b hj => ?_
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]
        · simp only [Function.update_of_ne hji] at hj; exact hacc j b hj
      | true =>
        refine eval_dtCompleteLeavesAux C r _ x fun j b hj => ?_
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]
        · simp only [Function.update_of_ne hji] at hj; exact hacc j b hj

public theorem eval_dtCompleteLeaves {ι β γ : Type*} [DecidableEq ι]
    (C : PartialAssign ι → DecisionTree ι γ) (T : DecisionTree ι β) (x : ι → Bool) :
    (dtCompleteLeaves C T).eval x = T.eval x :=
  eval_dtCompleteLeavesAux C T _ x (PartialAssign.extends_empty x)

public theorem depth_dtCompleteLeavesAux_le {ι β γ : Type*} [DecidableEq ι] :
    ∀ (C : PartialAssign ι → DecisionTree ι γ) (T : DecisionTree ι β)
      (acc : PartialAssign ι) (dC : ℕ),
      (∀ p b, (p, b) ∈ dtPartialLeavesAux acc T → (C p).depth ≤ dC) →
      (dtCompleteLeavesAux C acc T).depth ≤ T.depth + dC
  | C, DecisionTree.leaf b, acc, dC, hC => by
    simp only [dtCompleteLeavesAux, DecisionTree.depth_map, DecisionTree.depth_leaf, zero_add]
    exact hC acc b (by simp [dtPartialLeavesAux])
  | C, DecisionTree.node i l r, acc, dC, hC => by
    simp only [dtCompleteLeavesAux, DecisionTree.depth_node]
    cases haci : acc i with
    | some c =>
      cases c with
      | false =>
        dsimp only
        have h1 := depth_dtCompleteLeavesAux_le C l acc dC (fun p b hp =>
          hC p b (by simpa [dtPartialLeavesAux, haci] using hp))
        have := le_max_left l.depth r.depth; omega
      | true =>
        dsimp only
        have h1 := depth_dtCompleteLeavesAux_le C r acc dC (fun p b hp =>
          hC p b (by simpa [dtPartialLeavesAux, haci] using hp))
        have := le_max_right l.depth r.depth; omega
    | none =>
      rw [DecisionTree.depth_node]
      have hl := depth_dtCompleteLeavesAux_le C l _ dC (fun p b hp =>
        hC p b (by simp only [dtPartialLeavesAux, haci, List.mem_append]; exact Or.inl hp))
      have hr := depth_dtCompleteLeavesAux_le C r _ dC (fun p b hp =>
        hC p b (by simp only [dtPartialLeavesAux, haci, List.mem_append]; exact Or.inr hp))
      omega

public theorem depth_dtCompleteLeaves_le {ι β γ : Type*} [DecidableEq ι]
    (C : PartialAssign ι → DecisionTree ι γ) (T : DecisionTree ι β) (dC : ℕ)
    (hC : ∀ p b, (p, b) ∈ dtPartialLeaves T → (C p).depth ≤ dC) :
    (dtCompleteLeaves C T).depth ≤ T.depth + dC :=
  depth_dtCompleteLeavesAux_le C T (PartialAssign.empty ι) dC hC

private theorem dtPartialLeavesAux_map_eq_completion {ι β γ : Type*} [DecidableEq ι]
    (U : DecisionTree ι γ) (b : β) :
    ∀ (acc : PartialAssign ι) (q : PartialAssign ι) (b' : β),
      (q, b') ∈ dtPartialLeavesAux acc (U.map fun _ => b) →
      b' = b ∧ q ∈ completionSet U acc := by
  intro acc q b' hq
  -- Prove by induction on `U` that any `(q, b') ∈ dtPartialLeavesAux acc (U.map _)` is of the
  -- form `acc.union p` for some `(p, c) ∈ dtPartialLeaves U` consistent with `acc`.
  have hgen : ∀ (V : DecisionTree ι γ) (a₁ a₂ : PartialAssign ι),
      a₁.Consistent a₂ →
      ∀ (q : PartialAssign ι) (b' : β),
        (q, b') ∈ dtPartialLeavesAux (a₁.union a₂) (V.map fun _ => b) →
        b' = b ∧ ∃ p c, (p, c) ∈ dtPartialLeavesAux a₂ V ∧ a₁.Consistent p ∧ q = a₁.union p := by
    intro V
    induction V with
    | leaf c =>
      intro a₁ a₂ hcons q b' hq
      simp only [DecisionTree.map, dtPartialLeavesAux, List.mem_singleton, Prod.mk.injEq] at hq
      exact ⟨hq.2, a₂, c, by simp [dtPartialLeavesAux], hcons, hq.1⟩
    | node i l r ihl ihr =>
      intro a₁ a₂ hcons q b' hq
      simp only [DecisionTree.map, dtPartialLeavesAux] at hq
      have hupd_union : ∀ (d : Bool), a₁ i = none →
          Function.update (a₁.union a₂) i (some d) = a₁.union (Function.update a₂ i (some d)) := by
        intro d ha1; funext j
        by_cases hji : j = i
        · subst hji; simp [PartialAssign.union, ha1]
        · simp [PartialAssign.union, hji]
      cases ha1 : a₁ i with
      | some d =>
        have hun : (a₁.union a₂) i = some d := by simp [PartialAssign.union, ha1]
        rw [hun] at hq
        cases ha2 : a₂ i with
        | some d₂ =>
          have hdd : d = d₂ := hcons i d d₂ ha1 ha2
          subst hdd
          cases d with
          | false =>
            obtain ⟨hb, p, c, hp, hc, hqeq⟩ := ihl a₁ a₂ hcons q b' hq
            exact ⟨hb, p, c, by simpa [dtPartialLeavesAux, ha2] using hp, hc, hqeq⟩
          | true =>
            obtain ⟨hb, p, c, hp, hc, hqeq⟩ := ihr a₁ a₂ hcons q b' hq
            exact ⟨hb, p, c, by simpa [dtPartialLeavesAux, ha2] using hp, hc, hqeq⟩
        | none =>
          have hcons_d : a₁.Consistent (Function.update a₂ i (some d)) := fun j b₁ b₂ h1 h2 => by
            by_cases hji : j = i
            · subst hji
              simp only [Function.update_self, Option.some.injEq] at h2
              rw [ha1, Option.some.injEq] at h1; exact h1.symm.trans h2
            · simp only [Function.update_of_ne hji] at h2; exact hcons j b₁ b₂ h1 h2
          have hun_eq : a₁.union (Function.update a₂ i (some d)) = a₁.union a₂ := by
            funext j
            by_cases hji : j = i
            · subst hji; simp [PartialAssign.union, ha1]
            · simp [PartialAssign.union, hji]
          cases d with
          | false =>
            obtain ⟨hb, p, c, hp, hc, hqeq⟩ := ihl a₁ _ hcons_d q b' (hun_eq.symm ▸ hq)
            exact ⟨hb, p, c, by simp [dtPartialLeavesAux, ha2, hp], hc, hqeq⟩
          | true =>
            obtain ⟨hb, p, c, hp, hc, hqeq⟩ := ihr a₁ _ hcons_d q b' (hun_eq.symm ▸ hq)
            exact ⟨hb, p, c, by simp [dtPartialLeavesAux, ha2, hp], hc, hqeq⟩
      | none =>
        have hun : (a₁.union a₂) i = a₂ i := by simp [PartialAssign.union, ha1]
        rw [hun] at hq
        cases ha2 : a₂ i with
        | some d =>
          rw [ha2] at hq
          cases d with
          | false =>
            obtain ⟨hb, p, c, hp, hc, hqeq⟩ := ihl a₁ a₂ hcons q b' hq
            exact ⟨hb, p, c, by simpa [dtPartialLeavesAux, ha2] using hp, hc, hqeq⟩
          | true =>
            obtain ⟨hb, p, c, hp, hc, hqeq⟩ := ihr a₁ a₂ hcons q b' hq
            exact ⟨hb, p, c, by simpa [dtPartialLeavesAux, ha2] using hp, hc, hqeq⟩
        | none =>
          rw [ha2, List.mem_append] at hq
          have hcons_u : ∀ d : Bool, a₁.Consistent (Function.update a₂ i (some d)) :=
            fun d j b₁ b₂ h1 h2 => by
              by_cases hji : j = i
              · subst hji; rw [ha1] at h1; cases h1
              · simp only [Function.update_of_ne hji] at h2; exact hcons j b₁ b₂ h1 h2
          rcases hq with hql | hqr
          · rw [hupd_union false ha1] at hql
            obtain ⟨hb, p, c, hp, hc, hqeq⟩ := ihl a₁ _ (hcons_u false) q b' hql
            exact ⟨hb, p, c, by simp [dtPartialLeavesAux, ha2, hp], hc, hqeq⟩
          · rw [hupd_union true ha1] at hqr
            obtain ⟨hb, p, c, hp, hc, hqeq⟩ := ihr a₁ _ (hcons_u true) q b' hqr
            exact ⟨hb, p, c, by simp [dtPartialLeavesAux, ha2, hp], hc, hqeq⟩
  have heq : acc.union (PartialAssign.empty ι) = acc := by
    funext i; cases h : acc i <;> simp [PartialAssign.union, PartialAssign.empty, h]
  obtain ⟨hb, p, c, hp, hcons, hqeq⟩ := hgen U acc (PartialAssign.empty ι)
    (PartialAssign.consistent_empty_right acc) q b' (heq.symm ▸ hq)
  exact ⟨hb, p, c, hp, hcons, hqeq⟩

public theorem dtPartialLeaves_dtCompleteLeaves_mem {ι β γ : Type*} [DecidableEq ι]
    (C : PartialAssign ι → DecisionTree ι γ) (T : DecisionTree ι β) :
    ∀ {q : PartialAssign ι} {b : β},
      (q, b) ∈ dtPartialLeaves (dtCompleteLeaves C T) →
      ∃ p : PartialAssign ι, (p, b) ∈ dtPartialLeaves T ∧ q ∈ completionSet (C p) p := by
  have hgen : ∀ (U : DecisionTree ι β) (acc : PartialAssign ι) (q : PartialAssign ι) (b : β),
      (q, b) ∈ dtPartialLeavesAux acc (dtCompleteLeavesAux C acc U) →
      ∃ p : PartialAssign ι, (p, b) ∈ dtPartialLeavesAux acc U ∧ q ∈ completionSet (C p) p := by
    intro U
    induction U with
    | leaf b₀ =>
      intro acc q b hq
      simp only [dtCompleteLeavesAux] at hq
      obtain ⟨rfl, hmem⟩ := dtPartialLeavesAux_map_eq_completion (C acc) b₀ acc q b hq
      exact ⟨acc, by simp [dtPartialLeavesAux], hmem⟩
    | node i l r ihl ihr =>
      intro acc q b hq
      simp only [dtCompleteLeavesAux] at hq
      cases haci : acc i with
      | some c =>
        rw [haci] at hq
        cases c with
        | false =>
          obtain ⟨p, hp, hmem⟩ := ihl acc q b hq
          exact ⟨p, by simpa [dtPartialLeavesAux, haci] using hp, hmem⟩
        | true =>
          obtain ⟨p, hp, hmem⟩ := ihr acc q b hq
          exact ⟨p, by simpa [dtPartialLeavesAux, haci] using hp, hmem⟩
      | none =>
        rw [haci] at hq
        simp only [dtPartialLeavesAux, haci, List.mem_append] at hq
        rcases hq with hql | hqr
        · obtain ⟨p, hp, hmem⟩ := ihl _ q b hql
          exact ⟨p, by simp [dtPartialLeavesAux, haci, hp], hmem⟩
        · obtain ⟨p, hp, hmem⟩ := ihr _ q b hqr
          exact ⟨p, by simp [dtPartialLeavesAux, haci, hp], hmem⟩
  intro q b hq
  exact hgen T (PartialAssign.empty ι) q b hq

/-! ## Section 7.2: `RPigeon_n` and `PPADS^{dt}`-completeness (`main.tex:1676-1683`) -/

/-- Input bit index for `RPigeon_n`: `Sum.inl` = pigeon hole pointer, `Sum.inr` = hole reverse
pointer (`Option (Fin n)`). -/
public abbrev RPigeonVar (n : ℕ) := PigeonVar n ⊕ (Fin (n - 1) × Fin (ptrBits n))

/-- Output type for `RPigeon_n`: either a collision pair `(u₁, u₂)` or a mismatch pigeon `u`. -/
public abbrev RPigeonOut (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

/-- Hole pointer `s_u ∈ Fin (n - 1)` of pigeon `u` in `RPigeon_n`. -/
@[expose] public def rpigeonSucc {n : ℕ} [NeZero (n - 1)]
    (x : RPigeonVar n → Bool) (u : Fin n) : Fin (n - 1) :=
  pigeonHole (fun p => x (Sum.inl p)) u

/-- Reverse pointer `p_h ∈ Option (Fin n)` of hole `h` in `RPigeon_n`. -/
@[expose] public def rpigeonPred {n : ℕ} (x : RPigeonVar n → Bool) (h : Fin (n - 1)) :
    Option (Fin n) :=
  decodeOpt n (fun t => x (Sum.inr (h, t)))

/-- Solution relation for `RPigeon_n` (`main.tex:1677-1681`). -/
@[expose] public def rpigeonRel {n : ℕ} [NeZero (n - 1)]
    (x : RPigeonVar n → Bool) : RPigeonOut n → Prop
  | Sum.inl (u₁, u₂) => u₁ ≠ u₂ ∧ rpigeonSucc x u₁ = rpigeonSucc x u₂
  | Sum.inr u => rpigeonPred x (rpigeonSucc x u) ≠ some u

public theorem exists_rpigeonRel {n : ℕ} (hn : 2 ≤ n) [NeZero (n - 1)]
    (x : RPigeonVar n → Bool) : ∃ o : RPigeonOut n, rpigeonRel x o := by
  obtain ⟨⟨u₁, u₂⟩, hne, heq⟩ := (pigeonProblem n hn).total (fun p => x (Sum.inl p))
  exact ⟨Sum.inl (u₁, u₂), hne, heq⟩

/-- Total search problem `RPigeon_n` (`n ≥ 2`). -/
@[expose] public def rpigeonProblem (n : ℕ) (hn : 2 ≤ n) :
    TotalSearchProblem (RPigeonVar n) (RPigeonOut n) :=
  have : NeZero (n - 1) := ⟨by omega⟩
  { rel := rpigeonRel
    total := exists_rpigeonRel hn }

/-- Canonical `RPigeon` problem sequence (`n ↦ RPigeon_{n + 2}`). -/
@[expose] public noncomputable def rpigeonSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => rpigeonProblem (n + 2) (by omega))

/-- Pointer-level `RPigeon_m` formulation of a search problem `R`. -/
public structure RPigeonPtrFormulation {ι O : Type*} (R : TotalSearchProblem ι O)
    (m : ℕ) (hm : 2 ≤ m) where
  /-- Decision tree computing each pigeon's assigned hole. -/
  succ : Fin m → DecisionTree ι (Fin (m - 1))
  /-- Decision tree computing each hole's optional back-pointer to a pigeon. -/
  pred : Fin (m - 1) → DecisionTree ι (Option (Fin m))
  /-- Decision tree extracting an `R`-solution from a colliding pigeon pair. -/
  solColl : Fin m × Fin m → DecisionTree ι O
  /-- Decision tree extracting an `R`-solution from a mismatched pigeon. -/
  solMis : Fin m → DecisionTree ι O
  /-- Soundness on colliding pigeon pairs. -/
  correctColl : ∀ (x : ι → Bool) (u₁ u₂ : Fin m),
    u₁ ≠ u₂ → (succ u₁).eval x = (succ u₂).eval x → R.rel x ((solColl (u₁, u₂)).eval x)
  correctMis : ∀ (x : ι → Bool) (u : Fin m),
    (pred ((succ u).eval x)).eval x ≠ some u → R.rel x ((solMis u).eval x)

/-- Depth bound for a pointer-level `RPigeon_m` formulation. -/
@[expose] public def RPigeonPtrFormulation.HasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {m : ℕ} {hm : 2 ≤ m} (F : RPigeonPtrFormulation R m hm) (d : ℕ) : Prop :=
  (∀ u, (F.succ u).depth ≤ d) ∧ (∀ h, (F.pred h).depth ≤ d) ∧
  (∀ p, (F.solColl p).depth ≤ d) ∧ (∀ u, (F.solMis u).depth ≤ d)

/-- **Direction 1 of `RPigeon^{dt} = PPADS^{dt}` (`main.tex:1683`)**: Any depth-`d` pointer-level
`RPigeon_m` formulation of `R` reduces directly to a depth-`d` pointer-level `SoL_{m + 1}`
formulation of `R`. -/
public def rpigeonPtr_to_solPtr {ι O : Type*} {R : TotalSearchProblem ι O}
    {m : ℕ} {hm : 2 ≤ m} (F : RPigeonPtrFormulation R m hm) :
    LinePtrFormulation R (m + 1) false where
  succ v :=
    if hv : v.val < m then
      (F.succ ⟨v.val, hv⟩).map fun h => ⟨h.val + 1, by have := h.isLt; omega⟩
    else DecisionTree.leaf ⟨0, Nat.succ_pos m⟩
  pred v :=
    if hv0 : v.val = 0 then DecisionTree.leaf ⟨m, Nat.lt_succ_self m⟩
    else if hvm : v.val < m then
      (F.pred ⟨v.val - 1, by omega⟩).map fun opt =>
        match opt with
        | some u => ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
        | none => ⟨m, Nat.lt_succ_self m⟩
    else DecisionTree.leaf ⟨m, Nat.lt_succ_self m⟩
  sol v :=
    if hv : v.val < m then F.solMis ⟨v.val, hv⟩
    else F.solMis ⟨0, by omega⟩
  correct x v hv := by
    let succT (u : Fin (m + 1)) : DecisionTree ι (Fin (m + 1)) :=
      if hu : u.val < m then
        (F.succ ⟨u.val, hu⟩).map fun h => ⟨h.val + 1, by have := h.isLt; omega⟩
      else DecisionTree.leaf ⟨0, Nat.succ_pos m⟩
    let predT (u : Fin (m + 1)) : DecisionTree ι (Fin (m + 1)) :=
      if hu0 : u.val = 0 then DecisionTree.leaf ⟨m, Nat.lt_succ_self m⟩
      else if hum : u.val < m then
        (F.pred ⟨u.val - 1, by omega⟩).map fun opt =>
          match opt with
          | some w => ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩
          | none => ⟨m, Nat.lt_succ_self m⟩
      else DecisionTree.leaf ⟨m, Nat.lt_succ_self m⟩
    let y : LineVar (m + 1) → Bool := fun
      | (false, u, t) => bitOfNat (finBits (m + 1)) ((succT u).eval x).val t
      | (true, u, t) => bitOfNat (finBits (m + 1)) ((predT u).eval x).val t
    have hy_succ : ∀ u : Fin (m + 1), lineSucc y u =
        if hu : u.val < m then ⟨((F.succ ⟨u.val, hu⟩).eval x).val + 1,
          by have := ((F.succ ⟨u.val, hu⟩).eval x).isLt; omega⟩
        else ⟨0, Nat.succ_pos m⟩ := by
      intro u; simp only [lineSucc_eq_decodeFin, decodeFin_eq_dite]
      by_cases hu : u.val < m
      · have hlt : ((F.succ ⟨u.val, hu⟩).eval x).val + 1 < 2 ^ finBits (m + 1) :=
          lt_of_lt_of_le (by have := ((F.succ ⟨u.val, hu⟩).eval x).isLt; omega)
            (le_two_pow_finBits (m + 1))
        have hltm : ((F.succ ⟨u.val, hu⟩).eval x).val + 1 < m + 1 := by
          have := ((F.succ ⟨u.val, hu⟩).eval x).isLt; omega
        simp [y, succT, hu, DecisionTree.eval_map, decodeNat_bitOfNat hlt, hltm]
      · have hlt : 0 < 2 ^ finBits (m + 1) := Nat.two_pow_pos _
        simp [y, succT, hu, DecisionTree.eval_leaf, decodeNat_bitOfNat hlt]
    have hy_pred : ∀ u : Fin (m + 1), linePred y u =
        if hu0 : u.val = 0 then ⟨m, Nat.lt_succ_self m⟩
        else if hum : u.val < m then
          match (F.pred ⟨u.val - 1, by omega⟩).eval x with
          | some w => ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩
          | none => ⟨m, Nat.lt_succ_self m⟩
        else ⟨m, Nat.lt_succ_self m⟩ := by
      intro u
      have h : linePred y u = (predT u).eval x := by
        rw [linePred_eq_decodeFin]
        exact decodeFin_encodeFin (le_two_pow_finBits (m + 1)) ((predT u).eval x)
      rw [h]
      dsimp only [predT]
      split_ifs <;> simp [DecisionTree.eval_leaf, DecisionTree.eval_map]
    have hsol_y : solRel y v := by
      change solRel _ v at hv
      convert hv using 1
      funext ⟨b, w, t⟩; cases b <;> rfl
    have hv_lt : v.val < m := by
      rcases hsol_y with ⟨hv0, _⟩ | ⟨_, ⟨_, hsp⟩, _⟩
      · omega
      · by_contra hge
        have hvm : v.val = m := by have := v.isLt; omega
        rw [hy_succ] at hsp
        split_ifs at hsp with hu
        · have h1 := congrArg Fin.val hsp
          have h2 := ((F.succ ⟨(linePred y v).val, hu⟩).eval x).isLt
          dsimp only at h1; omega
        · have h1 := congrArg Fin.val hsp; dsimp only at h1; omega
    have hnot_out : ¬ lineHasOut y v := by
      rcases hsol_y with ⟨_, hno⟩ | ⟨_, _, hno⟩ <;> exact hno
    rw [dite_eq_left hv_lt]
    refine F.correctMis x ⟨v.val, hv_lt⟩ fun hmatch => hnot_out ?_
    simp only [lineHasOut_iff]
    rw [hy_succ v, dite_eq_left hv_lt]
    set h := (F.succ ⟨v.val, hv_lt⟩).eval x
    refine ⟨by dsimp; omega, ?_⟩
    rw [hy_pred]
    have hne0 : ¬ (h.val + 1 = 0) := by omega
    have hltm : h.val + 1 < m := by have := h.isLt; omega
    rw [dite_eq_right hne0, dite_eq_left hltm]
    have hheq : (⟨h.val + 1 - 1, by omega⟩ : Fin (m - 1)) = h :=
      Fin.ext (Nat.add_sub_cancel h.val 1)
    rw [hheq, hmatch]

public theorem rpigeonPtr_to_solPtr_hasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {m d : ℕ} {hm : 2 ≤ m} (F : RPigeonPtrFormulation R m hm) (hd : F.HasDepth d) :
    (rpigeonPtr_to_solPtr F).HasDepth d := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · unfold rpigeonPtr_to_solPtr; dsimp only
    split_ifs
    · rw [DecisionTree.depth_map]; exact hd.1 _
    · simp [DecisionTree.depth_leaf]
  · unfold rpigeonPtr_to_solPtr; dsimp only
    split_ifs
    · simp [DecisionTree.depth_leaf]
    · rw [DecisionTree.depth_map]; exact hd.2.1 _
    · simp [DecisionTree.depth_leaf]
  · unfold rpigeonPtr_to_solPtr; dsimp only
    split_ifs <;> exact hd.2.2.2 _

/-! ## Claim `clm:inconsistent` (`main.tex:1690-1692`): Literal counterexample & sharp repair -/

/-- Pointer-level `Pigeon_m` formulation (`PPP^{dt}`). -/
public structure PigeonPtrFormulation {ι O : Type*} (R : TotalSearchProblem ι O)
    (m : ℕ) (hm : 2 ≤ m) where
  /-- Decision tree computing each pigeon's assigned hole. -/
  hole : Fin m → DecisionTree ι (Fin (m - 1))
  /-- Decision tree extracting an `R`-solution from a colliding pigeon pair. -/
  sol : Fin m × Fin m → DecisionTree ι O
  /-- Soundness on colliding pigeon pairs. -/
  correct : ∀ (x : ι → Bool) (i₁ i₂ : Fin m),
    i₁ ≠ i₂ → (hole i₁).eval x = (hole i₂).eval x → R.rel x ((sol (i₁, i₂)).eval x)

/-- Depth bound for a pointer-level `Pigeon_m` formulation. -/
@[expose] public def PigeonPtrFormulation.HasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {m : ℕ} {hm : 2 ≤ m} (F : PigeonPtrFormulation R m hm) (d : ℕ) : Prop :=
  (∀ i, (F.hole i).depth ≤ d) ∧ (∀ p, (F.sol p).depth ≤ d)

/-- Convert a bit-level `Pigeon_m` formulation into a pointer-level one. -/
public def ofPigeonFormulation {ι O : Type*} {R : TotalSearchProblem ι O} {m : ℕ} (hm : 2 ≤ m)
    (F : Formulation R (pigeonProblem m hm)) : PigeonPtrFormulation R m hm :=
  have : NeZero (m - 1) := ⟨by omega⟩
  { hole := fun u => (dtCombineBits fun t => F.f (u, t)).map (decodeFin (m - 1))
    sol := F.g
    correct := fun x i₁ i₂ hne heq => by
      apply F.correct x (i₁, i₂)
      refine ⟨hne, ?_⟩
      simpa [pigeonHole_eq_decodeFin, DecisionTree.eval_map, eval_dtCombineBits] using heq }

public theorem ofPigeonFormulation_hasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {m d : ℕ} (hm : 2 ≤ m) (F : Formulation R (pigeonProblem m hm)) (hd : F.HasDepth d) :
    (ofPigeonFormulation hm F).HasDepth (max d (finBits (m - 1) * d)) := by
  refine ⟨fun u => ?_, fun p => le_trans (hd.2 p) (le_max_left _ _)⟩
  unfold ofPigeonFormulation; dsimp only; rw [DecisionTree.depth_map]
  exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (u, t)) (le_max_right _ _)

/-- **Counterexample to the literal statement of Claim `clm:inconsistent` (`main.tex:1690-1692`)**:
In `main.tex:1690-1692`, Claim `clm:inconsistent` states that any two distinct non-witnessing leaves
`p ∈ leaves(T'_i)` and `p' ∈ leaves(T'_{i'})` are inconsistent, omitting the hypothesis that both
leaves output the *same* hole `j`. Under all standing hypotheses (for every `k : ℕ`, with a
genuine total search problem `R`, a valid `Pigeon_3` formulation `(T', S)` of `R` whose `S`-trees
have depth `≤ k`, and whose leaf set `P = ⋃ i, leaves(T'_i)` is `k`-glueable), there exist
distinct non-witnessing leaves `p ∈ leaves(T'_0)` (outputting hole `0`) and `p' ∈ leaves(T'_1)`
(outputting hole `1`) that are **consistent**. -/
public theorem counterexample_claim_inconsistent_literal (k : ℕ) :
    ∃ (R : TotalSearchProblem (Fin (k + 2)) Bool)
      (F : PigeonPtrFormulation R 3 (by decide)),
      (∀ p, (F.sol p).depth ≤ k) ∧
      IsKGlueable R k
        { p | ∃ (i : Fin 3) (h : Fin 2), (p, h) ∈ dtPartialLeaves (F.hole i) } ∧
      ∃ (i₁ i₂ : Fin 3) (h₁ h₂ : Fin 2) (p₁ p₂ : PartialAssign (Fin (k + 2))),
        (p₁, h₁) ∈ dtPartialLeaves (F.hole i₁) ∧
        (p₂, h₂) ∈ dtPartialLeaves (F.hole i₂) ∧
        p₁ ≠ p₂ ∧ ¬ p₁.Witnessing R ∧ ¬ p₂.Witnessing R ∧ p₁.Consistent p₂ := by
  -- `R` outputs the parity of the first `k + 1` input bits (`0, ..., k`); bit `k + 1` is unused.
  let parity (x : Fin (k + 2) → Bool) : Bool :=
    (List.finRange (k + 1)).foldl (fun acc j => xor acc (x ⟨j.val, by omega⟩)) false
  let R : TotalSearchProblem (Fin (k + 2)) Bool := {
    rel := fun x b => b = parity x
    total := fun x => ⟨parity x, rfl⟩
  }
  -- Parity of `k + 1` bits flips whenever any single bit `j < k + 1` is flipped.
  have hparity_flip : ∀ (x : Fin (k + 2) → Bool) (j₀ : Fin (k + 1)),
      parity (Function.update x ⟨j₀.val, by omega⟩ (!x ⟨j₀.val, by omega⟩)) = !parity x := by
    intro x j₀
    let i₀ : Fin (k + 2) := ⟨j₀.val, by omega⟩
    have hgen : ∀ (L : List (Fin (k + 1))) (init : Bool), L.Nodup →
        L.foldl (fun acc j => xor acc (Function.update x i₀ (!x i₀) ⟨j.val, by omega⟩)) init =
        if j₀ ∈ L then !(L.foldl (fun acc j => xor acc (x ⟨j.val, by omega⟩)) init)
        else L.foldl (fun acc j => xor acc (x ⟨j.val, by omega⟩)) init := by
      intro L
      induction L with
      | nil => intro init _; simp
      | cons a tl ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.mem_cons]
        by_cases ha : j₀ = a
        · subst ha
          have hnot : j₀ ∉ tl := hnd.1
          have hfold_not : ∀ (b₁ b₂ : Bool),
              tl.foldl (fun acc j => xor acc (x ⟨j.val, by omega⟩)) (xor b₁ (!b₂)) =
              !(tl.foldl (fun acc j => xor acc (x ⟨j.val, by omega⟩)) (xor b₁ b₂)) := by
            have hxor : ∀ (M : List (Fin (k + 1))) (u : Bool),
                M.foldl (fun acc j => xor acc (x ⟨j.val, by omega⟩)) (!u) =
                !(M.foldl (fun acc j => xor acc (x ⟨j.val, by omega⟩)) u) := by
              intro M
              induction M with
              | nil => intro u; rfl
              | cons c cs ihc =>
                intro u; simp only [List.foldl_cons]
                have hx : xor (!u) (x ⟨c.val, by omega⟩) = !(xor u (x ⟨c.val, by omega⟩)) := by
                  cases u <;> cases x ⟨c.val, by omega⟩ <;> rfl
                rw [hx, ihc]
            intro b₁ b₂
            have hx : xor b₁ (!b₂) = !(xor b₁ b₂) := by cases b₁ <;> cases b₂ <;> rfl
            rw [hx, hxor]
          rw [ih _ hnd.2, ite_eq_right hnot, ite_eq_left (Or.inl rfl)]
          have heq : (⟨j₀.val, by omega⟩ : Fin (k + 2)) = i₀ := rfl
          rw [heq, Function.update_self]
          exact hfold_not init (x i₀)
        · have hne : (⟨a.val, by omega⟩ : Fin (k + 2)) ≠ i₀ := fun h =>
            ha (Fin.ext (congrArg Fin.val h).symm)
          rw [Function.update_of_ne hne, ih _ hnd.2]
          by_cases htl : j₀ ∈ tl
          · rw [ite_eq_left htl, ite_eq_left (Or.inr htl)]
          · rw [ite_eq_right htl, ite_eq_right (fun h => h.elim (by rintro rfl; exact ha rfl) htl)]
    have h := hgen (List.finRange (k + 1)) false (List.nodup_finRange (k + 1))
    simpa [parity, List.mem_finRange] using h
  -- Helper: any partial assignment `p` assigning NO bit in `{0, ..., k}` is non-witnessing AND
  -- requires depth `> k` to solve `R ↾ p`.
  have hparity_lb : ∀ (p : PartialAssign (Fin (k + 2))),
      (∀ j : Fin (k + 1), p ⟨j.val, by omega⟩ = none) →
      ¬ p.Witnessing R ∧ ∀ T : DecisionTree (Fin (k + 2)) Bool,
        dtSolvesRestricted R p T → k < T.depth := by
    intro p hp_none
    constructor
    · rintro ⟨o, ho⟩
      obtain ⟨x, hx⟩ := p.exists_extends
      have h1 := ho x hx
      let j₀ : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
      let x' := Function.update x ⟨j₀.val, by omega⟩ (!x ⟨j₀.val, by omega⟩)
      have hx' : p.Extends x' := fun i b hi => by
        by_cases h0 : i = ⟨j₀.val, by omega⟩
        · subst h0; rw [hp_none j₀] at hi; cases hi
        · simp [x', h0, hx i b hi]
      have h2 := ho x' hx'
      dsimp only [R] at h1 h2
      rw [hparity_flip x j₀, ← h1] at h2
      cases o <;> simp at h2
    · intro T hT
      by_contra hle
      have hd : T.depth ≤ k := by omega
      obtain ⟨x, hx⟩ := p.exists_extends
      obtain ⟨q, hq_mem, hq_ext⟩ := dtPartialLeaves_exists_extends T x
      have hq_sz : q.size ≤ k := le_trans (dtPartialLeaves_size_le T hq_mem) hd
      -- Since `q.size ≤ k < k + 1`, some bit `j₀ : Fin (k + 1)` is unassigned in `q`!
      have hex_j : ∃ j₀ : Fin (k + 1), q ⟨j₀.val, by omega⟩ = none := by
        by_contra hall; push Not at hall
        let emb : Fin (k + 1) → Fin (k + 2) := fun j => ⟨j.val, by omega⟩
        have hinj : Function.Injective emb := fun a b h =>
          Fin.ext (congrArg (Fin.val : Fin (k + 2) → ℕ) h)
        have hsub : Finset.univ.image emb ⊆ Finset.univ.filter fun i => (q i).isSome := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr (hall j)⟩
        have hcard : k + 1 ≤ q.size := by
          calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := by simp
            _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
            _ ≤ q.size := Finset.card_le_card hsub
        omega
      obtain ⟨j₀, hj₀⟩ := hex_j
      let x' := Function.update x ⟨j₀.val, by omega⟩ (!x ⟨j₀.val, by omega⟩)
      have hx'_p : p.Extends x' := fun i b hi => by
        by_cases h0 : i = ⟨j₀.val, by omega⟩
        · subst h0; rw [hp_none j₀] at hi; cases hi
        · simp [x', h0, hx i b hi]
      have hx'_q : q.Extends x' := fun i b hi => by
        by_cases h0 : i = ⟨j₀.val, by omega⟩
        · subst h0; rw [hj₀] at hi; cases hi
        · simp [x', h0, hq_ext i b hi]
      have hev1 : T.eval x = parity x := hT x hx
      have hev2 : T.eval x' = parity x' := hT x' hx'_p
      have hsame : T.eval x' = T.eval x := dtPartialLeaves_eval T hq_mem x' hx'_q
      rw [hsame, hev1, hparity_flip x j₀] at hev2
      cases parity x <;> simp at hev2
  -- Construct `T'_0 = leaf 0`, `T'_1 = node (k+1) (leaf 1) (leaf 1)`, `T'_2 = queryAll parity`.
  let T0 : DecisionTree (Fin (k + 2)) (Fin 2) := DecisionTree.leaf 0
  let T1 : DecisionTree (Fin (k + 2)) (Fin 2) :=
    DecisionTree.node ⟨k + 1, Nat.lt_succ_self _⟩ (DecisionTree.leaf 1) (DecisionTree.leaf 1)
  let parityVars : List (Fin (k + 2)) := (List.finRange (k + 1)).map fun j => ⟨j.val, by omega⟩
  let T2 : DecisionTree (Fin (k + 2)) (Fin 2) :=
    DecisionTree.queryAll (fun x => if parity x then (1 : Fin 2) else 0) parityVars (fun _ => false)
  have hT2_eval : ∀ x, T2.eval x = if parity x then (1 : Fin 2) else 0 := by
    intro x
    dsimp only [T2]; rw [DecisionTree.eval_queryAll]
    have hpar : parity (fun i => if i ∈ parityVars then x i else false) = parity x := by
      dsimp only [parity]
      have hgen : ∀ (L : List (Fin (k + 1))) (init : Bool),
          L.foldl (fun acc j => xor acc (if (⟨j.val, by omega⟩ : Fin (k + 2)) ∈ parityVars then
            x ⟨j.val, by omega⟩ else false)) init =
          L.foldl (fun acc j => xor acc (x ⟨j.val, by omega⟩)) init := by
        intro L
        induction L with
        | nil => intro init; rfl
        | cons a tl ih =>
          intro init; simp only [List.foldl_cons]
          have hmem : (⟨a.val, by omega⟩ : Fin (k + 2)) ∈ parityVars :=
            List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
          rw [ite_eq_left hmem, ih]
      exact hgen _ _
    rw [hpar]
  let F : PigeonPtrFormulation R 3 (by decide) := {
    hole := fun i =>
      if i.val = 0 then T0
      else if i.val = 1 then T1
      else T2
    sol := fun (i₁, i₂) =>
      if i₁.val = 0 ∨ i₂.val = 0 then DecisionTree.leaf false
      else DecisionTree.leaf true
    correct := fun x i₁ i₂ hne heq => by
      have h0 : T0.eval x = 0 := rfl
      have h1 : T1.eval x = 1 := by
        dsimp only [T1]; rw [DecisionTree.eval_node]; cases x ⟨k + 1, _⟩ <;> rfl
      have h2 := hT2_eval x
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [R]
  }
  have hFsol_d : ∀ p, (F.sol p).depth ≤ k := fun ⟨i₁, i₂⟩ => by
    dsimp only [F]; split_ifs <;> simp [DecisionTree.depth_leaf]
  -- Every leaf of `T2` is witnessing (since `T2` computes `parity x`).
  have hT2_wit : ∀ p h, (p, h) ∈ dtPartialLeaves T2 → p.Witnessing R := by
    intro p h hp
    refine ⟨decide (h = 1), fun x hx => ?_⟩
    have hev := dtPartialLeaves_eval T2 hp x hx
    rw [hT2_eval x] at hev
    dsimp only [R]
    cases hp : parity x
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hev; rw [← hev]; decide
    · simp only [hp, ↓reduceIte] at hev; rw [← hev]; decide
  -- Every leaf of `T0` or `T1` leaves all bits `j < k + 1` unassigned.
  have hT01_none : ∀ (i : Fin 3) (p : PartialAssign (Fin (k + 2))) (h : Fin 2),
      (p, h) ∈ dtPartialLeaves (F.hole i) → ¬ p.Witnessing R →
      ∀ j : Fin (k + 1), p ⟨j.val, by omega⟩ = none := by
    intro i p h hp hnw j
    fin_cases i
    · simp only [F, T0, ↓reduceIte, dtPartialLeaves, dtPartialLeavesAux, List.mem_singleton,
        Prod.mk.injEq] at hp
      rw [hp.1]; rfl
    · have hp' :
          (p = Function.update (PartialAssign.empty (Fin (k + 2))) ⟨k + 1, Nat.lt_succ_self _⟩
            (some false) ∧ h = 1) ∨
          (p = Function.update (PartialAssign.empty (Fin (k + 2))) ⟨k + 1, Nat.lt_succ_self _⟩
            (some true) ∧ h = 1) := by
        simpa [F, T1, dtPartialLeaves, dtPartialLeavesAux, PartialAssign.empty] using hp
      have hne : (⟨j.val, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, Nat.lt_succ_self _⟩ := by
        intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
      rcases hp' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hne, PartialAssign.empty]
    · exact (hnw (hT2_wit p h hp)).elim
  have hglue : IsKGlueable R k
      { p | ∃ (i : Fin 3) (h : Fin 2), (p, h) ∈ dtPartialLeaves (F.hole i) } := by
    rintro p ⟨i₁, h₁, hp₁⟩ p' ⟨i₂, h₂, hp₂⟩ hnw₁ hnw₂ _
    refine hparity_lb (p.union p') fun j => ?_
    simp [PartialAssign.union, hT01_none i₁ p h₁ hp₁ hnw₁ j, hT01_none i₂ p' h₂ hp₂ hnw₂ j]
  -- Witness the two distinct, consistent, non-witnessing leaves `p₁ ∈ leaves(T0)` and
  -- `p₂ ∈ leaves(T1)`.
  let p₁ : PartialAssign (Fin (k + 2)) := PartialAssign.empty (Fin (k + 2))
  let p₂ : PartialAssign (Fin (k + 2)) :=
    Function.update (PartialAssign.empty (Fin (k + 2))) ⟨k + 1, Nat.lt_succ_self _⟩ (some false)
  refine ⟨R, F, hFsol_d, hglue, ⟨0, by decide⟩, ⟨1, by decide⟩, 0, 1, p₁, p₂,
    ?_, ?_, ?_, ?_, ?_, PartialAssign.consistent_empty_left p₂⟩
  · simp [F, T0, p₁, dtPartialLeaves, dtPartialLeavesAux]
  · simp [F, T1, p₂, dtPartialLeaves, dtPartialLeavesAux, PartialAssign.empty]
  · intro heq
    have h := congrFun heq ⟨k + 1, Nat.lt_succ_self _⟩
    simp [p₁, p₂, PartialAssign.empty] at h
  · exact (hparity_lb p₁ fun _ => rfl).1
  · refine (hparity_lb p₂ fun j => ?_).1
    have hne : (⟨j.val, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, Nat.lt_succ_self _⟩ := by
      intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    simp [p₂, PartialAssign.empty, hne]

/-- **Sharp repaired Claim `clm:inconsistent` (`main.tex:1690-1692`)**: Two non-witnessing leaves
`(p, j) ∈ leaves(T'_i)` and `(p', j) ∈ leaves(T'_{i'})` labelled with the **same hole `j`**
cannot be consistent unless `i = i'` and `p = p'`. -/
public theorem claim_inconsistent_same_hole {ι O : Type*} [DecidableEq ι]
    {R : TotalSearchProblem ι O} {m k : ℕ} {hm : 2 ≤ m}
    (F : PigeonPtrFormulation R m hm) (hsol_d : ∀ pair, (F.sol pair).depth ≤ k)
    (hglue : IsKGlueable R k
      { p | ∃ (i : Fin m) (h : Fin (m - 1)), (p, h) ∈ dtPartialLeaves (F.hole i) })
    {i₁ i₂ : Fin m} {j : Fin (m - 1)} {p₁ p₂ : PartialAssign ι}
    (hp₁ : (p₁, j) ∈ dtPartialLeaves (F.hole i₁))
    (hp₂ : (p₂, j) ∈ dtPartialLeaves (F.hole i₂))
    (hnw₁ : ¬ p₁.Witnessing R) (hnw₂ : ¬ p₂.Witnessing R)
    (hcons : p₁.Consistent p₂) :
    i₁ = i₂ ∧ p₁ = p₂ := by
  by_cases hi : i₁ = i₂
  · subst hi
    exact ⟨rfl, (dtPartialLeavesAux_unique (F.hole i₁) _ hp₁ hp₂ hcons).1⟩
  · exfalso
    have hgt := (hglue p₁ ⟨i₁, j, hp₁⟩ p₂ ⟨i₂, j, hp₂⟩ hnw₁ hnw₂ hcons).2 (F.sol (i₁, i₂))
      (fun x hx => by
        obtain ⟨hx₁, hx₂⟩ := (PartialAssign.extends_union_iff hcons x).mp hx
        have hev₁ := dtPartialLeaves_eval (F.hole i₁) hp₁ x hx₁
        have hev₂ := dtPartialLeaves_eval (F.hole i₂) hp₂ x hx₂
        exact F.correct x i₁ i₂ hi (hev₁.trans hev₂.symm))
    have hle := hsol_d (i₁, i₂)
    omega

/-! ## Pairwise-inconsistent decision-tree finder (used in `lem:PPP_and_glueable_implies_PPADS`
and `lem:ueopl-fp`) -/

/-- Query every variable assigned in partial assignment `p` in order of `vars`, returning `true` iff
the input extends `p`. -/
@[expose] public def dtQueryPartial {ι : Type*} :
    List ι → PartialAssign ι → DecisionTree ι Bool
  | [], _ => DecisionTree.leaf true
  | i :: is, p =>
    match p i with
    | none => dtQueryPartial is p
    | some false => DecisionTree.node i (dtQueryPartial is p) (DecisionTree.leaf false)
    | some true => DecisionTree.node i (DecisionTree.leaf false) (dtQueryPartial is p)

public theorem eval_dtQueryPartial {ι : Type*} :
    ∀ (vars : List ι) (p : PartialAssign ι) (x : ι → Bool),
      (dtQueryPartial vars p).eval x = true ↔ ∀ i ∈ vars, ∀ b, p i = some b → x i = b
  | [], _, _ => by simp [dtQueryPartial, DecisionTree.eval_leaf]
  | i :: is, p, x => by
    simp only [dtQueryPartial, List.mem_cons, forall_eq_or_imp]
    cases hpi : p i with
    | none =>
      simp [eval_dtQueryPartial is p x]
    | some b =>
      cases b with
      | false =>
        simp only [DecisionTree.eval_node]
        cases hxi : x i with
        | false => simp [eval_dtQueryPartial is p x]
        | true => simp [DecisionTree.eval_leaf]
      | true =>
        simp only [DecisionTree.eval_node]
        cases hxi : x i with
        | false => simp [DecisionTree.eval_leaf]
        | true => simp [eval_dtQueryPartial is p x]

public theorem depth_dtQueryPartial_le {ι : Type*} :
    ∀ (vars : List ι) (_ : vars.Nodup) (p : PartialAssign ι),
      (dtQueryPartial vars p).depth ≤ (vars.filter fun i => (p i).isSome).length
  | [], _, _ => by simp [dtQueryPartial, DecisionTree.depth_leaf]
  | i :: is, hnd, p => by
    rw [List.nodup_cons] at hnd
    simp only [dtQueryPartial, List.filter_cons]
    cases hpi : p i with
    | none => simpa [hpi] using depth_dtQueryPartial_le is hnd.2 p
    | some b =>
      have ih := depth_dtQueryPartial_le is hnd.2 p
      cases b <;>
        simp only [DecisionTree.depth_node, DecisionTree.depth_leaf,
          Option.isSome_some, ↓reduceIte, List.length_cons] <;>
        omega

/-- Query all assigned variables of `p` (from `vars`) and branch on the full resulting assignment
`x` restricted to those variables (depth `≤ p.size`). -/
@[expose] public def dtQueryVars {ι α : Type*} [DecidableEq ι]
    (vars : List ι) (p : PartialAssign ι) (cont : PartialAssign ι → DecisionTree ι α) :
    DecisionTree ι α :=
  match vars with
  | [] => cont (PartialAssign.empty ι)
  | i :: is =>
    match p i with
    | none => dtQueryVars is p cont
    | some _ =>
      DecisionTree.node i
        (dtQueryVars is p fun q => cont (Function.update q i (some false)))
        (dtQueryVars is p fun q => cont (Function.update q i (some true)))

public theorem eval_dtQueryVars {ι α : Type*} [DecidableEq ι] :
    ∀ (vars : List ι) (p : PartialAssign ι) (cont : PartialAssign ι → DecisionTree ι α)
      (x : ι → Bool),
      (dtQueryVars vars p cont).eval x =
        (cont (fun j => if j ∈ vars ∧ (p j).isSome then some (x j) else none)).eval x
  | [], _, cont, _ => by
    simp only [dtQueryVars, List.not_mem_nil, false_and, ↓reduceIte]
    rfl
  | i :: is, p, cont, x => by
    simp only [dtQueryVars]
    cases hpi : p i with
    | none =>
      rw [eval_dtQueryVars is p cont x]
      congr 2; funext j
      by_cases hji : j = i
      · subst hji; simp [hpi]
      · simp [hji]
    | some _ =>
      simp only [DecisionTree.eval_node]
      cases hxi : x i <;>
      · simp only [Bool.cond_false, Bool.cond_true]
        rw [eval_dtQueryVars is p _ x]
        congr 2; funext j
        by_cases hji : j = i
        · subst hji; simp [hpi, hxi]
        · simp [hji]

public theorem depth_dtQueryVars_le {ι α : Type*} [DecidableEq ι] :
    ∀ (vars : List ι) (p : PartialAssign ι) (cont : PartialAssign ι → DecisionTree ι α) (dc : ℕ),
      (∀ q, (cont q).depth ≤ dc) →
      (dtQueryVars vars p cont).depth ≤ (vars.filter fun i => (p i).isSome).length + dc
  | [], _, cont, dc, hcont => by simp [dtQueryVars, hcont]
  | i :: is, p, cont, dc, hcont => by
    simp only [dtQueryVars, List.filter_cons]
    cases hpi : p i with
    | none => simpa [hpi] using depth_dtQueryVars_le is p cont dc hcont
    | some _ =>
      simp only [DecisionTree.depth_node, Option.isSome_some, ↓reduceIte, List.length_cons]
      have hl := depth_dtQueryVars_le is p (fun q => cont (Function.update q i (some false)))
        dc (fun q => hcont _)
      have hr := depth_dtQueryVars_le is p (fun q => cont (Function.update q i (some true)))
        dc (fun q => hcont _)
      omega

/-- **Pairwise-inconsistent finder (`main.tex:1696-1702, 1739`)**: Given a finite list `L` of
labeled partial assignments `(p, a)` of size `≤ d` whose partial assignments are pairwise
inconsistent (`p ≠ p' → ¬ p.Consistent p'`, and `p = p' → a = a'`), builds a decision tree of
depth `≤ d ^ 2` that returns `some a` if some `(p, a) ∈ L` extends the input `x`, and `none`
otherwise. -/
public theorem exists_dt_find_pairwise_inconsistent {ι α : Type*} [Fintype ι]
    (d : ℕ) (L : List (PartialAssign ι × α))
    (hsize : ∀ p a, (p, a) ∈ L → p.size ≤ d)
    (hincons : ∀ p₁ a₁ p₂ a₂, (p₁, a₁) ∈ L → (p₂, a₂) ∈ L → p₁.Consistent p₂ →
      p₁ = p₂ ∧ a₁ = a₂) :
    ∃ T : DecisionTree ι (Option α), T.depth ≤ d * d ∧
      ∀ x : ι → Bool,
        (∀ p a, (p, a) ∈ L → p.Extends x → T.eval x = some a) ∧
        ((∀ p a, (p, a) ∈ L → ¬ p.Extends x) → T.eval x = none) := by
  classical
  let vars : List ι := Finset.univ.toList
  have hvars_mem : ∀ i : ι, i ∈ vars := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  have hvars_nd : vars.Nodup := Finset.nodup_toList Finset.univ
  have hfilter_len : ∀ p : PartialAssign ι,
      (vars.filter fun i => (p i).isSome).length = p.size := by
    intro p
    have hnd := hvars_nd.filter (fun i => (p i).isSome)
    rw [← List.toFinset_card_of_nodup hnd]
    unfold PartialAssign.size
    congr 1; ext i; simp [hvars_mem i]
  -- Strong induction on the maximum remaining unassigned-variable count `r ≤ d` of any
  -- `acc`-consistent entry of `L`.
  have hrec : ∀ (r : ℕ) (acc : PartialAssign ι),
      (∀ p a, (p, a) ∈ L → acc.Consistent p →
        (Finset.univ.filter fun i => (p i).isSome ∧ acc i = none).card ≤ r) →
      ∃ T : DecisionTree ι (Option α), T.depth ≤ r * d ∧
        ∀ x : ι → Bool, acc.Extends x →
          (∀ p a, (p, a) ∈ L → p.Extends x → T.eval x = some a) ∧
          ((∀ p a, (p, a) ∈ L → ¬ p.Extends x) → T.eval x = none) := by
    intro r
    induction r with
    | zero =>
      intro acc hrem
      by_cases hex : ∃ p a, (p, a) ∈ L ∧ acc.Consistent p
      · rcases hex with ⟨p₀, a₀, hmem₀, hcons₀⟩
        refine ⟨DecisionTree.leaf (some a₀), by simp [DecisionTree.depth_leaf], fun x hacc => ?_⟩
        have hp₀_ext : p₀.Extends x := fun i b hpi => by
          have h0 := hrem p₀ a₀ hmem₀ hcons₀
          rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
          have hne : acc i ≠ none := by
            intro hnone
            exact h0 (Finset.mem_univ i) ⟨by simp [hpi], hnone⟩
          cases haci : acc i with
          | none => exact (hne haci).elim
          | some c =>
            have hcb : c = b := hcons₀ i c b haci hpi
            rw [← hcb]; exact hacc i c haci
        refine ⟨fun p a hmem hpx => ?_, fun hnone => (hnone p₀ a₀ hmem₀ hp₀_ext).elim⟩
        have hcons : p₀.Consistent p :=
          PartialAssign.consistent_of_exists_extends ⟨x, hp₀_ext, hpx⟩
        rw [DecisionTree.eval_leaf, (hincons p₀ a₀ p a hmem₀ hmem hcons).2]
      · refine ⟨DecisionTree.leaf none, by simp [DecisionTree.depth_leaf], fun x hacc => ?_⟩
        refine ⟨fun p a hmem hpx => ?_, fun _ => rfl⟩
        exfalso; exact hex ⟨p, a, hmem, PartialAssign.consistent_of_exists_extends ⟨x, hacc, hpx⟩⟩
    | succ r ih =>
      intro acc hrem
      by_cases hex : ∃ p a, (p, a) ∈ L ∧ acc.Consistent p
      · rcases hex with ⟨p₀, a₀, hmem₀, hcons₀⟩
        let cont (q : PartialAssign ι) : DecisionTree ι (Option α) :=
          if hq : acc.Consistent q then
            let acc' := acc.union q
            if hdec : ∀ p a, (p, a) ∈ L → acc'.Consistent p →
                (Finset.univ.filter fun i => (p i).isSome ∧ acc' i = none).card ≤ r then
              Classical.choose (ih acc' hdec)
            else DecisionTree.leaf (some a₀)
          else DecisionTree.leaf none
        let T := dtQueryVars vars p₀ cont
        have hcont_d : ∀ q, (cont q).depth ≤ r * d := fun q => by
          dsimp only [cont]
          split_ifs with hq hdec
          · exact (Classical.choose_spec (ih (acc.union q) hdec)).1
          · simp [DecisionTree.depth_leaf]
          · simp [DecisionTree.depth_leaf]
        refine ⟨T, ?_, fun x hacc => ?_⟩
        · dsimp only [T]
          have h1 := depth_dtQueryVars_le vars p₀ cont (r * d) hcont_d
          rw [hfilter_len p₀] at h1
          have h2 := hsize p₀ a₀ hmem₀
          have hmul : (r + 1) * d = r * d + d := Nat.succ_mul r d
          omega
        · rw [eval_dtQueryVars]
          set q : PartialAssign ι := fun j => if j ∈ vars ∧ (p₀ j).isSome then some (x j) else none
          have hq_ext : q.Extends x := fun j b hqj => by
            dsimp only [q] at hqj
            split_ifs at hqj with h
            exact Option.some.inj hqj
          have hq_cons : acc.Consistent q :=
            PartialAssign.consistent_of_exists_extends ⟨x, hacc, hq_ext⟩
          set acc' := acc.union q
          have hacc'_ext : acc'.Extends x :=
            (PartialAssign.extends_union_iff hq_cons x).mpr ⟨hacc, hq_ext⟩
          dsimp only [cont]
          rw [dite_eq_left hq_cons]
          by_cases hp₀x : p₀.Extends x
          · have hdone : ∀ p a, (p, a) ∈ L → p.Extends x → a₀ = a := fun p a hm hpx =>
              (hincons p₀ a₀ p a hmem₀ hm
                (PartialAssign.consistent_of_exists_extends ⟨x, hp₀x, hpx⟩)).2
            by_cases hdec : ∀ p a, (p, a) ∈ L → acc'.Consistent p →
                (Finset.univ.filter fun i => (p i).isSome ∧ acc' i = none).card ≤ r
            · rw [dite_eq_left hdec]
              exact (Classical.choose_spec (ih acc' hdec)).2 x hacc'_ext
            · rw [dite_eq_right hdec, DecisionTree.eval_leaf]
              exact ⟨fun p a hm hpx => congrArg some (hdone p a hm hpx),
                fun hnone => (hnone p₀ a₀ hmem₀ hp₀x).elim⟩
          · have hdec : ∀ p a, (p, a) ∈ L → acc'.Consistent p →
                (Finset.univ.filter fun i => (p i).isSome ∧ acc' i = none).card ≤ r := by
              intro p a hmem hcons'
              have hacc_p : acc.Consistent p := fun i b₁ b₂ ha hp =>
                hcons' i b₁ b₂ (by simp [acc', PartialAssign.union, ha]) hp
              have hle_old := hrem p a hmem hacc_p
              have hsub : (Finset.univ.filter fun i => (p i).isSome ∧ acc' i = none) ⊆
                  (Finset.univ.filter fun i => (p i).isSome ∧ acc i = none) := by
                intro i hi
                rcases Finset.mem_filter.mp hi with ⟨_, hpi, ha'⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi, ?_⟩
                cases hai : acc i with
                | none => rfl
                | some c => simp [acc', PartialAssign.union, hai] at ha'
              have hnot_cons : ¬ p.Consistent p₀ := by
                intro hcp
                have hpeq : p = p₀ := (hincons p a p₀ a₀ hmem hmem₀ hcp).1
                subst hpeq
                apply hp₀x
                intro i b hpi
                cases hai : acc i with
                | some c =>
                  have hcb : c = b := hcons₀ i c b hai hpi
                  rw [← hcb]; exact hacc i c hai
                | none =>
                  have hqi : q i = some (x i) := by simp [q, hvars_mem i, hpi]
                  have ha'i : acc' i = some (x i) := by simp [acc', PartialAssign.union, hai, hqi]
                  exact hcons' i (x i) b ha'i hpi
              have hex_diff : ∃ i b₁ b₂, p i = some b₁ ∧ p₀ i = some b₂ ∧ b₁ ≠ b₂ := by
                by_contra hall
                push Not at hall
                exact hnot_cons fun i b₁ b₂ h1 h2 => hall i b₁ b₂ h1 h2
              rcases hex_diff with ⟨i, b₁, b₂, hpi, hp₀i, hne⟩
              have haci : acc i = none := by
                cases h : acc i with
                | none => rfl
                | some c =>
                  have h1 : c = b₁ := hacc_p i c b₁ h hpi
                  have h2 : c = b₂ := hcons₀ i c b₂ h hp₀i
                  exact (hne (h1.symm.trans h2)).elim
              have hqi : q i = some (x i) := by simp [q, hvars_mem i, hp₀i]
              have ha'i : acc' i = some (x i) := by simp [acc', PartialAssign.union, haci, hqi]
              have hssub : (Finset.univ.filter fun j => (p j).isSome ∧ acc' j = none) ⊂
                  (Finset.univ.filter fun j => (p j).isSome ∧ acc j = none) :=
                Finset.ssubset_iff_of_subset hsub |>.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hpi], haci⟩,
                    by simp [ha'i]⟩
              have hlt := Finset.card_lt_card hssub
              omega
            rw [dite_eq_left hdec]
            exact (Classical.choose_spec (ih acc' hdec)).2 x hacc'_ext
      · refine ⟨DecisionTree.leaf none, by simp [DecisionTree.depth_leaf], fun x hacc => ?_⟩
        refine ⟨fun p a hmem hpx => ?_, fun _ => rfl⟩
        exfalso; exact hex ⟨p, a, hmem, PartialAssign.consistent_of_exists_extends ⟨x, hacc, hpx⟩⟩
  obtain ⟨T, hd, hspec⟩ := hrec d (PartialAssign.empty ι) (fun p a hmem _ => by
    have h1 := hsize p a hmem
    unfold PartialAssign.size at h1
    have heq : (Finset.univ.filter fun i => (p i).isSome ∧ PartialAssign.empty ι i = none) =
        Finset.univ.filter fun i => (p i).isSome := by
      ext i; simp [PartialAssign.empty]
    rw [heq]; exact h1)
  exact ⟨T, hd, fun x => hspec x (PartialAssign.extends_empty x)⟩

end

end Papers.arxiv_2205_02168

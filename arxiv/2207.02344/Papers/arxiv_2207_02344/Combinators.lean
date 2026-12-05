module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Defs
public import Papers.arxiv_2207_02344.Singleton

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Deterministic Lower Bounds and Parallel Combinators

Shared deterministic fooling-set machinery (Katona's lower bound, Appendix B.2) and zero-false-
positive parallel composition combinators for non-adaptive IS query algorithms used across
Sections 4, 5, and 6 of Ron Kupfer and Noam Nisan, *"Finding a Hidden Edge"* (`arXiv:2207.02344`).

## Main definitions

* `detGeneralUpperAlg`: trivial deterministic non-adaptive algorithm querying all `C(n, 2)` pairs.
* `singleEdgeToFinder`: adapts a `SingleEdgeMsg` algorithm to an `Option (Sym2 V)` edge-finder.
* `combineDetAlgs`, `combineRandAlgsFin`, `combineRandAlgs`, `repeatRandAlg`: parallel combinators
  preserving zero false positives and upper-bounding failure probability by each component / `t`-th
  power.

## Main results

* `detGeneralUpperBound`: `C(n, 2)` deterministic upper bound (`main.tex:166`).
* `katona_or_query_lower_bound`: Katona fooling-set lower bound for OR queries on finite ground
  sets (reused for General, Star, and Matching deterministic lower bounds).
* `lemma_det_general_lower`: Lemma `\label{thm:LDgeneral}` (`main.tex:451-453`, Appendix B.2
  `main.tex:798-809`), `C(n, 2)` deterministic lower bound (Katona 2011).
* `zero_query_rand_max_error_ge`: minimax error lower bound `1 - 1 / (C(n, 2) + 1)` for any
  `0`-query randomized algorithm (reused for small-`c` counterexamples).
-/

public section

namespace Papers.arxiv_2207_02344

open scoped NNReal ENNReal

section GeneralDeterministic

/-- Cardinality of off-diagonal unordered pairs `{e : Sym2 V // ¬ e.IsDiag}` equals `C(|V|, 2)`. -/
lemma card_offDiag_sym2 (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card {e : Sym2 V // ¬ e.IsDiag} = Nat.choose (Fintype.card V) 2 := by
  have h1 : Fintype.card {e : Sym2 V // ¬ e.IsDiag} =
      (Finset.univ.powersetCard 2 : Finset (Finset V)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun e => ⟨e.1.toFinset, by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he
            simpa [Sym2.toFinset_mk_eq] using Finset.card_pair hab⟩
        invFun := fun s =>
          have h2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
          let p := Finset.card_eq_two.mp h2
          ⟨s(p.choose, p.choose_spec.choose), by
            simpa [Sym2.mk_isDiag_iff] using p.choose_spec.choose_spec.1⟩
        left_inv := fun ⟨e, he⟩ => by
          ext1
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he
            set s : Finset V := s(a, b).toFinset
            have h2 : s.card = 2 := by simpa [s, Sym2.toFinset_mk_eq] using Finset.card_pair hab
            set u := (Finset.card_eq_two.mp h2).choose
            set v := (Finset.card_eq_two.mp h2).choose_spec.choose
            rcases (Finset.card_eq_two.mp h2).choose_spec.choose_spec with ⟨huv, hs_eq⟩
            have hpair : ({u, v} : Finset V) = {a, b} := by
              rw [← hs_eq]; simp [s, Sym2.toFinset_mk_eq]
            have hu : u = a ∨ u = b := by
              have : u ∈ ({a, b} : Finset V) := by rw [← hpair]; simp
              simpa using this
            have hv : v = a ∨ v = b := by
              have : v ∈ ({a, b} : Finset V) := by rw [← hpair]; simp
              simpa using this
            change s(u, v) = s(a, b)
            rcases hu with hua | hub <;> rcases hv with hva | hvb
            · exact (huv (hua.trans hva.symm)).elim
            · rw [hua, hvb]
            · rw [hub, hva, Sym2.eq_swap]
            · exact (huv (hub.trans hvb.symm)).elim
        right_inv := fun ⟨s, hs⟩ => by
          ext1
          have h2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
          set u := (Finset.card_eq_two.mp h2).choose
          set v := (Finset.card_eq_two.mp h2).choose_spec.choose
          have hs_eq : s = {u, v} := (Finset.card_eq_two.mp h2).choose_spec.choose_spec.2
          change s(u, v).toFinset = s
          rw [hs_eq, Sym2.toFinset_mk_eq] }
  rw [h1, Finset.card_powersetCard, Finset.card_univ]

/-- Trivial deterministic non-adaptive algorithm querying all `C(n, 2)` unordered pairs
(`main.tex:166`). -/
noncomputable def detGeneralUpperAlg (V : Type*) [Fintype V] :
    DetNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical
  let U := {e : Sym2 V // ¬ e.IsDiag}
  let equiv : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  exact
    { numQueries := Fintype.card U
      queries := fun i => (equiv i).1.toFinset
      decode := fun ans =>
        if h : ∃ i, ans i = true then some (equiv h.choose).1 else none }

/-- Trivial deterministic upper bound (`main.tex:166`): querying all `C(n, 2)` pairs finds an edge
deterministically in any graph. -/
theorem detGeneralUpperBound (V : Type*) [Fintype V] :
    (detGeneralUpperAlg V).numQueries = Nat.choose (Fintype.card V) 2 ∧
    DetFindsEdge (detGeneralUpperAlg V) Set.univ := by
  classical
  let U := {e : Sym2 V // ¬ e.IsDiag}
  let equiv : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  refine ⟨by simpa [detGeneralUpperAlg] using card_offDiag_sym2 V, fun G _ => ?_⟩
  have hq : ∀ i : Fin (Fintype.card U),
      isQuery G (equiv i).1.toFinset = true ↔ (equiv i).1 ∈ G.edgeSet := by
    intro i
    rcases equiv i with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.toFinset_mk_eq, isQuery_pair]
      rfl
  change FindsEdge G (if h : ∃ i : Fin (Fintype.card U),
      isQuery G (equiv i).1.toFinset = true then some (equiv h.choose).1 else none)
  split_ifs with h
  · rw [findsEdge_some_iff]
    exact (hq h.choose).mp h.choose_spec
  · rw [findsEdge_none_iff]
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
    let i := equiv.symm ⟨e, hnd⟩
    have hi : isQuery G (equiv i).1.toFinset = true := by
      rw [hq]; simpa [i] using he
    exact h ⟨i, hi⟩

/-- Reusable Katona fooling-set lower bound (Appendix B.2, `main.tex:798-809`): any deterministic
non-adaptive OR-query algorithm that identifies an element of every nonempty subset `E ⊆ U` (and
never outputs an element outside `E`) must make at least `|U|` queries. -/
theorem katona_or_query_lower_bound {U : Type*} [Fintype U] [DecidableEq U]
    {q : ℕ} (Q : Fin q → Finset U) (dec : (Fin q → Bool) → Option U)
    (hsound : ∀ E : Finset U, ∀ u : U,
      dec (fun i => decide (∃ x ∈ E, x ∈ Q i)) = some u → u ∈ E)
    (hcomp : ∀ E : Finset U, E.Nonempty →
      (dec (fun i => decide (∃ x ∈ E, x ∈ Q i))).isSome) :
    Fintype.card U ≤ q := by
  by_contra hlt
  push Not at hlt
  let zeroCount (E : Finset U) : ℕ :=
    (Finset.univ.filter fun i : Fin q => Disjoint (Q i) E).card
  let goodSets : Finset (Finset U) :=
    Finset.univ.filter fun E : Finset U => Fintype.card U ≤ E.card + zeroCount E
  have huniv_good : Finset.univ ∈ goodSets := by
    simp only [goodSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_univ]
    omega
  obtain ⟨E, hE_good, hE_min⟩ :=
    Finset.exists_min_image goodSets Finset.card ⟨Finset.univ, huniv_good⟩
  have hE_ineq : Fintype.card U ≤ E.card + zeroCount E := (Finset.mem_filter.mp hE_good).2
  have hno_one : ∀ i : Fin q, (Q i ∩ E).card ≠ 1 := by
    intro i h1
    rcases Finset.card_eq_one.mp h1 with ⟨u, hu_eq⟩
    have hu_mem : u ∈ Q i ∩ E := by rw [hu_eq]; exact Finset.mem_singleton_self u
    have huE : u ∈ E := (Finset.mem_inter.mp hu_mem).2
    let E' := E.erase u
    have hdisj_i : Disjoint (Q i) E' := by
      rw [Finset.disjoint_left]
      intro x hxQ hxE'
      have hx_inter : x ∈ Q i ∩ E := Finset.mem_inter.mpr ⟨hxQ, Finset.mem_of_mem_erase hxE'⟩
      rw [hu_eq, Finset.mem_singleton] at hx_inter
      exact (Finset.ne_of_mem_erase hxE') hx_inter
    have hnot_disj_i : ¬ Disjoint (Q i) E := by
      intro hd
      exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hu_mem).1 huE
    have hsub_zero : Finset.univ.filter (fun j : Fin q => Disjoint (Q j) E) ⊂
        Finset.univ.filter (fun j : Fin q => Disjoint (Q j) E') := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj_i⟩, ?_⟩
        simp [hnot_disj_i]
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hj).2.mono_right (Finset.erase_subset u E)
    have hzc : zeroCount E < zeroCount E' := Finset.card_lt_card hsub_zero
    have hcardE' : E'.card + 1 = E.card := Finset.card_erase_add_one huE
    have hE'_good : E' ∈ goodSets := by
      simp only [goodSets, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hle := hE_min E' hE'_good
    omega
  have hzc_le : zeroCount E ≤ q := by
    calc zeroCount E ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_filter_le _ _
      _ = q := Fintype.card_fin q
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
  have hisSome := hcomp E hE_ne
  rcases Option.isSome_iff_exists.mp hisSome with ⟨u, hu_dec⟩
  have huE : u ∈ E := hsound E u hu_dec
  let E' := E.erase u
  have hans_eq : (fun i : Fin q => decide (∃ x ∈ E', x ∈ Q i)) =
      (fun i : Fin q => decide (∃ x ∈ E, x ∈ Q i)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨x, hxE', hxQ⟩
      exact ⟨x, Finset.mem_of_mem_erase hxE', hxQ⟩
    · rintro ⟨x, hxE, hxQ⟩
      have hpos : 0 < (Q i ∩ E).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxQ, hxE⟩⟩
      have hge2 : 2 ≤ (Q i ∩ E).card := by
        have hne1 := hno_one i
        omega
      obtain ⟨y, hy_inter, hy_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (Q i ∩ E).card) u
      exact ⟨y, Finset.mem_erase.mpr ⟨hy_ne, (Finset.mem_inter.mp hy_inter).2⟩,
        (Finset.mem_inter.mp hy_inter).1⟩
  have huE' : u ∈ E' := hsound E' u (by rw [hans_eq]; exact hu_dec)
  exact Finset.notMem_erase u E huE'

/-- **Lemma `\label{thm:LDgeneral}`** (`main.tex:451-453`, reproved Appendix B.2
`main.tex:798-809`, Katona 2011): any deterministic non-adaptive IS algorithm that finds an edge
in every hidden graph on `V` requires at least `C(|V|, 2)` queries. -/
theorem lemma_det_general_lower {V : Type*} [Fintype V]
    (alg : DetNonAdaptiveAlg V (Option (Sym2 V))) (h : DetFindsEdge alg Set.univ) :
    Nat.choose (Fintype.card V) 2 ≤ alg.numQueries := by
  classical
  let U := {e : Sym2 V // ¬ e.IsDiag}
  rw [← card_offDiag_sym2 V]
  let Q : Fin alg.numQueries → Finset U := fun i =>
    Finset.univ.filter fun e : U => ∀ v ∈ e.1, v ∈ alg.queries i
  let dec : (Fin alg.numQueries → Bool) → Option U := fun ans =>
    match alg.decode ans with
    | none => none
    | some e => if hnd : ¬ e.IsDiag then some ⟨e, hnd⟩ else none
  let graphOf (E : Finset U) : SimpleGraph V :=
    { Adj := fun a b => ∃ hnd : ¬ (s(a, b) : Sym2 V).IsDiag, (⟨s(a, b), hnd⟩ : U) ∈ E
      symm := ⟨fun a b ⟨hnd, hmem⟩ =>
        ⟨by simpa [Sym2.eq_swap] using hnd, by simpa [Sym2.eq_swap] using hmem⟩⟩
      loopless := ⟨fun a ⟨hnd, _⟩ => hnd (Sym2.mk_isDiag_iff.mpr rfl)⟩ }
  have hedge_iff : ∀ (E : Finset U) (e : Sym2 V),
      e ∈ (graphOf E).edgeSet ↔ ∃ hnd : ¬ e.IsDiag, (⟨e, hnd⟩ : U) ∈ E := by
    intro E e
    induction e using Sym2.ind with
    | _ a b => rfl
  have hans : ∀ (E : Finset U) (i : Fin alg.numQueries),
      alg.answers (graphOf E) i = decide (∃ x ∈ E, x ∈ Q i) := by
    intro E i
    apply Bool.eq_iff_iff.mpr
    simp only [DetNonAdaptiveAlg.answers_apply, isQuery_eq_true_iff_exists_edge, decide_eq_true_eq,
      Q, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, hsub⟩
      rcases (hedge_iff E e).mp he with ⟨hnd, hmem⟩
      exact ⟨⟨e, hnd⟩, hmem, hsub⟩
    · rintro ⟨⟨e, hnd⟩, hmem, hsub⟩
      exact ⟨e, (hedge_iff E e).mpr ⟨hnd, hmem⟩, hsub⟩
  refine katona_or_query_lower_bound Q dec ?_ ?_
  · intro E u hu
    have hans_fun : (fun i => decide (∃ x ∈ E, x ∈ Q i)) = alg.answers (graphOf E) :=
      funext fun i => (hans E i).symm
    rw [hans_fun] at hu
    have hfe := h (graphOf E) trivial
    dsimp only [dec] at hu
    cases hdec : alg.decode (alg.answers (graphOf E)) with
    | none => rw [hdec] at hu; cases hu
    | some e =>
      rw [hdec] at hu
      dsimp only at hu
      split_ifs at hu with hnd
      injection hu with hu_eq
      have he_edge : e ∈ (graphOf E).edgeSet := hfe.1 e hdec
      rcases (hedge_iff E e).mp he_edge with ⟨_, hmem⟩
      subst hu_eq
      exact hmem
  · intro E hE
    have hans_fun : (fun i => decide (∃ x ∈ E, x ∈ Q i)) = alg.answers (graphOf E) :=
      funext fun i => (hans E i).symm
    rw [hans_fun]
    have hG_ne : (graphOf E).edgeSet.Nonempty := by
      rcases hE with ⟨⟨e, hnd⟩, hmem⟩
      exact ⟨e, (hedge_iff E e).mpr ⟨hnd, hmem⟩⟩
    have hfe := h (graphOf E) trivial
    rcases Option.isSome_iff_exists.mp (hfe.2 hG_ne) with ⟨e, he_dec⟩
    have hnd : ¬ e.IsDiag := (graphOf E).not_isDiag_of_mem_edgeSet (hfe.1 e he_dec)
    change alg.decode (alg.answers (graphOf E)) = some e at he_dec
    dsimp only [dec]
    rw [he_dec]
    simp [hnd]

end GeneralDeterministic

section RandCombinators

variable {V : Type*}

/-- Monotonicity of `PMF.toOuterMeasure` restricted to the support of `p`. -/
lemma toOuterMeasure_mono_on_support {α : Type*} (p : PMF α) {A B : Set α}
    (h : ∀ x ∈ p.support, x ∈ A → x ∈ B) :
    p.toOuterMeasure A ≤ p.toOuterMeasure B := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ p.support
  · by_cases hA : x ∈ A
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (h x hx hA)]
    · rw [Set.indicator_of_notMem hA]; exact bot_le
  · have hp0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB, hp0]

/-- Convert a `SingleEdgeMsg`-returning algorithm into an `Option (Sym2 V)` edge-finder. -/
@[expose] def singleEdgeToFinder (alg : DetNonAdaptiveAlg V (SingleEdgeMsg V)) :
    DetNonAdaptiveAlg V (Option (Sym2 V)) where
  numQueries := alg.numQueries
  queries := alg.queries
  decode ans :=
    match alg.decode ans with
    | .edge e => some e
    | .none => none
    | .moreThanOne => none

lemma singleEdgeToFinder_numQueries (alg : DetNonAdaptiveAlg V (SingleEdgeMsg V)) :
    (singleEdgeToFinder alg).numQueries = alg.numQueries := rfl

lemma singleEdgeToFinder_eval_eq_some_iff (alg : DetNonAdaptiveAlg V (SingleEdgeMsg V))
    (G : SimpleGraph V) (e : Sym2 V) :
    (singleEdgeToFinder alg).eval G = some e ↔ alg.eval G = .edge e := by
  unfold singleEdgeToFinder
  rw [DetNonAdaptiveAlg.eval_mk, DetNonAdaptiveAlg.eval_eq_decode]
  have hans : (fun i => isQuery G (alg.queries i)) = alg.answers G :=
    funext fun i => (DetNonAdaptiveAlg.answers_apply alg G i).symm
  rw [hans]
  cases alg.decode (alg.answers G) <;> simp

/-- Parallel combination of a finite family of deterministic non-adaptive edge-finding algorithms:
runs all queries simultaneously and outputs any edge reported by any component algorithm. -/
noncomputable def combineDetAlgs {ι : Type*} [Fintype ι]
    (algs : ι → DetNonAdaptiveAlg V (Option (Sym2 V))) :
    DetNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical
  let idxType := Σ i : ι, Fin (algs i).numQueries
  let e : idxType ≃ Fin (Fintype.card idxType) := Fintype.equivFin idxType
  exact
    { numQueries := Fintype.card idxType
      queries := fun k => (algs (e.symm k).1).queries (e.symm k).2
      decode := fun ans =>
        let res : ι → Option (Sym2 V) :=
          fun i => (algs i).decode (fun j => ans (e ⟨i, j⟩))
        if h : ∃ i : ι, (res i).isSome then res h.choose else none }

lemma combineDetAlgs_numQueries {ι : Type*} [Fintype ι]
    (algs : ι → DetNonAdaptiveAlg V (Option (Sym2 V))) :
    (combineDetAlgs algs).numQueries = ∑ i : ι, (algs i).numQueries := by
  classical
  change Fintype.card (Σ i : ι, Fin (algs i).numQueries) = _
  rw [Fintype.card_sigma]
  simp

private lemma sigma_queries_eq {ι : Type*} {algs : ι → DetNonAdaptiveAlg V (Option (Sym2 V))}
    {p q : Σ i : ι, Fin (algs i).numQueries} (hpq : p = q) :
    (algs p.1).queries p.2 = (algs q.1).queries q.2 := by
  subst hpq; rfl

lemma combineDetAlgs_eval_spec {ι : Type*} [Fintype ι]
    (algs : ι → DetNonAdaptiveAlg V (Option (Sym2 V))) (G : SimpleGraph V) :
    ((combineDetAlgs algs).eval G = none ∧ ∀ i, (algs i).eval G = none) ∨
    (∃ i, (combineDetAlgs algs).eval G = (algs i).eval G ∧ ((algs i).eval G).isSome) := by
  classical
  have hcomb : (combineDetAlgs algs).eval G =
      if h : ∃ i : ι, ((algs i).eval G).isSome then (algs h.choose).eval G else none := by
    unfold combineDetAlgs
    rw [DetNonAdaptiveAlg.eval_mk]
    have hdec : ∀ i : ι, (algs i).decode (fun j : Fin (algs i).numQueries =>
        isQuery G ((algs ((Fintype.equivFin (Σ i : ι, Fin (algs i).numQueries)).symm
          ((Fintype.equivFin (Σ i : ι, Fin (algs i).numQueries)) ⟨i, j⟩)).1).queries
          ((Fintype.equivFin (Σ i : ι, Fin (algs i).numQueries)).symm
          ((Fintype.equivFin (Σ i : ι, Fin (algs i).numQueries)) ⟨i, j⟩)).2)) =
        (algs i).eval G := by
      intro i
      rw [DetNonAdaptiveAlg.eval_eq_decode]
      congr 1; funext j
      rw [sigma_queries_eq (Equiv.symm_apply_apply _ ⟨i, j⟩), DetNonAdaptiveAlg.answers_apply]
    simp_rw [hdec]
  rw [hcomb]
  split_ifs with h
  · right; exact ⟨h.choose, rfl, h.choose_spec⟩
  · left
    refine ⟨rfl, fun i => ?_⟩
    exact Option.not_isSome_iff_eq_none.mp fun hs => h ⟨i, hs⟩

lemma combineDetAlgs_sound {ι : Type*} [Fintype ι]
    (algs : ι → DetNonAdaptiveAlg V (Option (Sym2 V))) (G : SimpleGraph V)
    (hsound : ∀ i e, (algs i).eval G = some e → e ∈ G.edgeSet) :
    ∀ e, (combineDetAlgs algs).eval G = some e → e ∈ G.edgeSet := by
  intro e he
  rcases combineDetAlgs_eval_spec algs G with ⟨hnone, _⟩ | ⟨i, hEq, _⟩
  · rw [hnone] at he; cases he
  · exact hsound i e (hEq ▸ he)

lemma combineDetAlgs_findsEdge_of_exists {ι : Type*} [Fintype ι]
    (algs : ι → DetNonAdaptiveAlg V (Option (Sym2 V))) (G : SimpleGraph V)
    (hsound : ∀ i e, (algs i).eval G = some e → e ∈ G.edgeSet)
    (hex : ∃ i, FindsEdge G ((algs i).eval G)) :
    FindsEdge G ((combineDetAlgs algs).eval G) := by
  refine ⟨combineDetAlgs_sound algs G hsound, fun hne => ?_⟩
  rcases hex with ⟨i₀, hi₀⟩
  rcases combineDetAlgs_eval_spec algs G with ⟨_, hall⟩ | ⟨i, hEq, his⟩
  · have hsome := hi₀.2 hne
    rw [hall i₀] at hsome
    simp at hsome
  · rwa [hEq]

lemma combineDetAlgs_findsEdge_of_empty {ι : Type*} [Fintype ι]
    (algs : ι → DetNonAdaptiveAlg V (Option (Sym2 V))) (G : SimpleGraph V)
    (hsound : ∀ i e, (algs i).eval G = some e → e ∈ G.edgeSet) (h0 : G.edgeSet = ∅) :
    FindsEdge G ((combineDetAlgs algs).eval G) := by
  refine ⟨combineDetAlgs_sound algs G hsound, fun hne => ?_⟩
  rw [h0] at hne
  exact (Set.not_nonempty_empty hne).elim

/-- Parallel combination of `k` independent randomized non-adaptive algorithms. -/
noncomputable def combineRandAlgsFin {k : ℕ}
    (μs : Fin k → RandNonAdaptiveAlg V (Option (Sym2 V))) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  (Cslib.Probability.PMF.piFin μs).map combineDetAlgs

lemma combineRandAlgsFin_queryBound {k : ℕ}
    (μs : Fin k → RandNonAdaptiveAlg V (Option (Sym2 V))) (qs : Fin k → ℕ)
    (hq : ∀ i, RandQueryBound (μs i) (qs i)) :
    RandQueryBound (combineRandAlgsFin μs) (∑ i, qs i) := by
  intro alg halg
  rw [combineRandAlgsFin, PMF.mem_support_map_iff] at halg
  rcases halg with ⟨v, hv, rfl⟩
  rw [Cslib.Probability.PMF.mem_support_piFin_iff] at hv
  rw [combineDetAlgs_numQueries]
  exact Finset.sum_le_sum fun i _ => hq i (v i) (hv i)

lemma combineRandAlgsFin_zeroFalsePositive {k : ℕ}
    (μs : Fin k → RandNonAdaptiveAlg V (Option (Sym2 V)))
    (hz : ∀ i, ZeroFalsePositive (μs i)) :
    ZeroFalsePositive (combineRandAlgsFin μs) := by
  intro alg halg G e he
  rw [combineRandAlgsFin, PMF.mem_support_map_iff] at halg
  rcases halg with ⟨v, hv, rfl⟩
  rw [Cslib.Probability.PMF.mem_support_piFin_iff] at hv
  exact combineDetAlgs_sound v G (fun i e' he' => hz i (v i) (hv i) G e' he') e he

lemma combineRandAlgsFin_fail_le {k : ℕ}
    (μs : Fin k → RandNonAdaptiveAlg V (Option (Sym2 V)))
    (hz : ∀ i, ZeroFalsePositive (μs i)) (G : SimpleGraph V) (j₀ : Fin k) :
    ((combineRandAlgsFin μs).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤
      ((μs j₀).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal := by
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  rw [combineRandAlgsFin, PMF.toOuterMeasure_map_apply]
  calc (Cslib.Probability.PMF.piFin μs).toOuterMeasure
        (combineDetAlgs ⁻¹' {alg | ¬ FindsEdge G (alg.eval G)})
      ≤ (Cslib.Probability.PMF.piFin μs).toOuterMeasure
        ((fun v : Fin k → DetNonAdaptiveAlg V (Option (Sym2 V)) => v j₀) ⁻¹'
          {alg | ¬ FindsEdge G (alg.eval G)}) := by
        refine toOuterMeasure_mono_on_support _ fun v hv hfail => ?_
        rw [Cslib.Probability.PMF.mem_support_piFin_iff] at hv
        intro hgood
        exact hfail (combineDetAlgs_findsEdge_of_exists v G
          (fun i e he => hz i (v i) (hv i) G e he) ⟨j₀, hgood⟩)
    _ = ((Cslib.Probability.PMF.piFin μs).map (fun v => v j₀)).toOuterMeasure
          {alg | ¬ FindsEdge G (alg.eval G)} := (PMF.toOuterMeasure_map_apply _ _ _).symm
    _ = (μs j₀).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)} := by
        rw [Cslib.Probability.PMF.piFin_map_eval]

lemma combineRandAlgsFin_fail_zero_of_empty {k : ℕ}
    (μs : Fin k → RandNonAdaptiveAlg V (Option (Sym2 V)))
    (hz : ∀ i, ZeroFalsePositive (μs i)) {G : SimpleGraph V} (h0 : G.edgeSet = ∅) :
    ((combineRandAlgsFin μs).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal = 0 := by
  have hle : (combineRandAlgsFin μs).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)} ≤ 0 := by
    calc (combineRandAlgsFin μs).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}
        ≤ (combineRandAlgsFin μs).toOuterMeasure ∅ := by
          refine toOuterMeasure_mono_on_support _ fun alg halg hfail => ?_
          have hz' := combineRandAlgsFin_zeroFalsePositive μs hz alg halg G
          exact (hfail ⟨hz', fun hne => by
            rw [h0] at hne; exact (Set.not_nonempty_empty hne).elim⟩).elim
      _ = 0 := MeasureTheory.OuterMeasure.empty _
  rw [nonpos_iff_eq_zero] at hle
  simp [hle]

/-- Parallel combination of an arbitrary `Fintype`-indexed family of independent randomized
non-adaptive algorithms. -/
noncomputable def combineRandAlgs {ι : Type*} [Fintype ι]
    (μs : ι → RandNonAdaptiveAlg V (Option (Sym2 V))) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  combineRandAlgsFin (fun j : Fin (Fintype.card ι) => μs ((Fintype.equivFin ι).symm j))

lemma combineRandAlgs_queryBound {ι : Type*} [Fintype ι]
    (μs : ι → RandNonAdaptiveAlg V (Option (Sym2 V))) (qs : ι → ℕ)
    (hq : ∀ i, RandQueryBound (μs i) (qs i)) :
    RandQueryBound (combineRandAlgs μs) (∑ i, qs i) := by
  unfold combineRandAlgs
  have h1 := combineRandAlgsFin_queryBound
    (fun j => μs ((Fintype.equivFin ι).symm j))
    (fun j => qs ((Fintype.equivFin ι).symm j))
    (fun j => hq _)
  have hsum : (∑ j : Fin (Fintype.card ι), qs ((Fintype.equivFin ι).symm j)) = ∑ i : ι, qs i :=
    Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)
  rwa [hsum] at h1

lemma combineRandAlgs_zeroFalsePositive {ι : Type*} [Fintype ι]
    (μs : ι → RandNonAdaptiveAlg V (Option (Sym2 V)))
    (hz : ∀ i, ZeroFalsePositive (μs i)) :
    ZeroFalsePositive (combineRandAlgs μs) :=
  combineRandAlgsFin_zeroFalsePositive _ (fun _ => hz _)

lemma combineRandAlgs_fail_le {ι : Type*} [Fintype ι]
    (μs : ι → RandNonAdaptiveAlg V (Option (Sym2 V)))
    (hz : ∀ i, ZeroFalsePositive (μs i)) (G : SimpleGraph V) (i₀ : ι) :
    ((combineRandAlgs μs).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤
      ((μs i₀).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal := by
  unfold combineRandAlgs
  have h := combineRandAlgsFin_fail_le (fun j => μs ((Fintype.equivFin ι).symm j))
    (fun _ => hz _) G ((Fintype.equivFin ι) i₀)
  simpa using h

lemma combineRandAlgs_fail_zero_of_empty {ι : Type*} [Fintype ι]
    (μs : ι → RandNonAdaptiveAlg V (Option (Sym2 V)))
    (hz : ∀ i, ZeroFalsePositive (μs i)) {G : SimpleGraph V} (h0 : G.edgeSet = ∅) :
    ((combineRandAlgs μs).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal = 0 :=
  combineRandAlgsFin_fail_zero_of_empty _ (fun _ => hz _) h0

/-- `t` independent parallel repetitions of a randomized zero-false-positive algorithm `μ`. -/
noncomputable def repeatRandAlg (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (t : ℕ) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  combineRandAlgsFin (fun _ : Fin t => μ)

lemma repeatRandAlg_queryBound (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) {q : ℕ}
    (hq : RandQueryBound μ q) (t : ℕ) :
    RandQueryBound (repeatRandAlg μ t) (t * q) := by
  unfold repeatRandAlg
  have h := combineRandAlgsFin_queryBound (fun _ : Fin t => μ) (fun _ => q) (fun _ => hq)
  simpa using h

lemma repeatRandAlg_zeroFalsePositive (μ : RandNonAdaptiveAlg V (Option (Sym2 V)))
    (hz : ZeroFalsePositive μ) (t : ℕ) :
    ZeroFalsePositive (repeatRandAlg μ t) :=
  combineRandAlgsFin_zeroFalsePositive _ (fun _ => hz)

lemma repeatRandAlg_fail_le (μ : RandNonAdaptiveAlg V (Option (Sym2 V)))
    (hz : ZeroFalsePositive μ) (t : ℕ) (G : SimpleGraph V) :
    ((repeatRandAlg μ t).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤
      ((μ.toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal) ^ t := by
  let E : Set (DetNonAdaptiveAlg V (Option (Sym2 V))) := {alg | ¬ FindsEdge G (alg.eval G)}
  have hle : (repeatRandAlg μ t).toOuterMeasure E ≤ (μ.toOuterMeasure E) ^ t := by
    rw [repeatRandAlg, combineRandAlgsFin, Cslib.Probability.PMF.piFin_const,
      PMF.toOuterMeasure_map_apply]
    calc (Cslib.Probability.PMF.iid μ t).toOuterMeasure (combineDetAlgs ⁻¹' E)
        ≤ (Cslib.Probability.PMF.iid μ t).toOuterMeasure {v | ∀ i : Fin t, v i ∈ E} := by
          refine toOuterMeasure_mono_on_support _ fun v hv hfail i hgood => ?_
          rw [Cslib.Probability.PMF.mem_support_iid_iff] at hv
          exact hfail (combineDetAlgs_findsEdge_of_exists v G
            (fun j e he => hz (v j) (hv j) G e he) ⟨i, hgood⟩)
      _ = (μ.toOuterMeasure E) ^ t := Cslib.Probability.PMF.toOuterMeasure_iid_forall μ E t
  have hpow_ne : (μ.toOuterMeasure E) ^ t ≠ ⊤ :=
    ENNReal.pow_ne_top (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  calc ((repeatRandAlg μ t).toOuterMeasure E).toReal
      ≤ ((μ.toOuterMeasure E) ^ t).toReal := ENNReal.toReal_mono hpow_ne hle
    _ = ((μ.toOuterMeasure E).toReal) ^ t := ENNReal.toReal_pow _ t

/-- Elementary inequality: for every integer `d ≥ 1`, `(1 - 1/d)^(d - 1) ≥ exp (-1)`. -/
lemma one_sub_inv_pow_pred_ge_exp_neg_one {d : ℕ} (hd : 1 ≤ d) :
    Real.exp (-1) ≤ (1 - (1 : ℝ) / (d : ℝ)) ^ (d - 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp [Real.exp_le_one_iff]
  · have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < d - 1 by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hinv_le : (1 + (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1) ≤ Real.exp 1 := by
      calc (1 + (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1)
          ≤ (Real.exp ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))) ^ (d - 1) := by
            gcongr
            linarith [Real.add_one_le_exp ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))]
        _ = Real.exp (((d - 1 : ℕ) : ℝ) * ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by
            congr 1; field_simp
    have hprod : (1 - (1 : ℝ) / (d : ℝ)) * (1 + (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) = 1 := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      rw [hcast]
      have hne : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hpow_prod : (1 + (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1) *
        (1 - (1 : ℝ) / (d : ℝ)) ^ (d - 1) = 1 := by
      rw [← mul_pow, mul_comm, hprod, one_pow]
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹
        ≤ ((1 + (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1))⁻¹ :=
          inv_anti₀ (by positivity) hinv_le
      _ = (1 - (1 : ℝ) / (d : ℝ)) ^ (d - 1) := inv_eq_of_mul_eq_one_right hpow_prod

/-- Elementary inequality: for `p ≤ 1` and `k : ℕ`, `(1 - p)^k ≤ exp (- k * p)`. -/
lemma one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) :
    (1 - p) ^ k ≤ Real.exp (-(k : ℝ) * p) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ k
      ≤ (Real.exp (-p)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp ((k : ℝ) * (-p)) := (Real.exp_nat_mul (-p) k).symm
    _ = Real.exp (-(k : ℝ) * p) := by ring_nf

/-- Standard exponential error decay for `t ≥ ⌈c · ln n / p⌉` i.i.d. trials of a zero-false-positive
algorithm whose single-trial success probability is at least `p > 0`. -/
lemma repeatRandAlg_fail_le_rpow {μ : RandNonAdaptiveAlg V (Option (Sym2 V))}
    (hz : ZeroFalsePositive μ) {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n) {c p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsucc : p ≤ (μ.toOuterMeasure {alg | FindsEdge G (alg.eval G)}).toReal)
    {t : ℕ} (ht : c * Real.log (n : ℝ) / p ≤ (t : ℝ)) :
    ((repeatRandAlg μ t).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤
      (n : ℝ) ^ (-c) := by
  have hfail1 : (μ.toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤ 1 - p := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {alg | FindsEdge G (alg.eval G)}
    change (μ.toOuterMeasure {alg | FindsEdge G (alg.eval G)}).toReal +
      (μ.toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal = 1 at hadd
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc ((repeatRandAlg μ t).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal
      ≤ ((μ.toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal) ^ t :=
        repeatRandAlg_fail_le μ hz t G
    _ ≤ (1 - p) ^ t := pow_le_pow_left₀ ENNReal.toReal_nonneg hfail1 t
    _ ≤ Real.exp (-(t : ℝ) * p) := one_sub_pow_le_exp hp1 t
    _ ≤ Real.exp (-c * Real.log (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have htp : c * Real.log (n : ℝ) ≤ (t : ℝ) * p := (div_le_iff₀ hp0).mp ht
        linarith
    _ = (n : ℝ) ^ (-c) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]

/-- Minimax error lower bound for any `0`-query randomized algorithm on any graph family
containing `⊥` and all singleton graphs (including `Set.univ`, Star, Clique, and Matching). -/
theorem zero_query_rand_max_error_ge {V : Type*} [Fintype V]
    {Family : Set (SimpleGraph V)}
    (hbot : (⊥ : SimpleGraph V) ∈ Family)
    (hsing : ∀ G : SimpleGraph V, IsSingletonGraph G → G ∈ Family)
    (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (hq : RandQueryBound μ 0)
    {ε : ℝ} (hsolve : RandFindsEdge μ Family ε) :
    1 - 1 / ((Nat.choose (Fintype.card V) 2 + 1 : ℕ) : ℝ) ≤ ε := by
  classical
  let U := {e : Sym2 V // ¬ e.IsDiag}
  let Gof : Option U → SimpleGraph V
    | none => ⊥
    | some ⟨e, _⟩ => SimpleGraph.fromEdgeSet {e}
  have hGof_edge : ∀ u : U, (Gof (some u)).edgeSet = {u.1} := by
    rintro ⟨e, hnd⟩
    ext x
    induction x using Sym2.ind with
    | _ a b =>
      simp only [Gof, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hab => hnd (h ▸ Sym2.mk_isDiag_iff.mpr hab)⟩⟩
  have hGof_mem : ∀ x : Option U, Gof x ∈ Family := by
    intro x
    cases x with
    | none => exact hbot
    | some u => exact hsing (Gof (some u)) ⟨u.1, hGof_edge u⟩
  let S (x : Option U) : Set (DetNonAdaptiveAlg V (Option (Sym2 V))) :=
    {alg | alg.numQueries = 0 ∧ FindsEdge (Gof x) (alg.eval (Gof x))}
  have hdisj : ((Finset.univ : Finset (Option U)) : Set (Option U)).PairwiseDisjoint S := by
    intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro alg hx hy
    have h0 : alg.numQueries = 0 := hx.1
    have heval_eq : alg.eval (Gof x) = alg.eval (Gof y) :=
      alg.eval_eq_of_answers_eq fun i => (Fin.elim0 (h0 ▸ i))
    cases x with
    | none =>
      cases y with
      | none => exact hxy rfl
      | some u =>
        have hnone : alg.eval (Gof none) = none := by
          cases h : alg.eval (Gof none) with
          | none => rfl
          | some e =>
            have := hx.2.1 e h
            simp [Gof] at this
        have hy2 := hy.2
        rw [← heval_eq, hnone, findsEdge_none_iff, hGof_edge] at hy2
        exact Set.singleton_ne_empty u.1 hy2
    | some u =>
      have hu_ne : (Gof (some u)).edgeSet.Nonempty := by
        rw [hGof_edge]; exact Set.singleton_nonempty u.1
      rcases (findsEdge_iff_of_nonempty hu_ne _).mp hx.2 with ⟨e, he, heval⟩
      rw [hGof_edge, Set.mem_singleton_iff] at he
      subst he
      cases y with
      | none =>
        have := hy.2.1 u.1 (heval_eq ▸ heval)
        simp [Gof] at this
      | some v =>
        have hv : u.1 ∈ (Gof (some v)).edgeSet := hy.2.1 u.1 (heval_eq ▸ heval)
        rw [hGof_edge, Set.mem_singleton_iff] at hv
        exact hxy (congrArg some (Subtype.ext hv))
  have hsum_le1 : ∑ x : Option U, (μ.toOuterMeasure (S x)).toReal ≤ 1 := by
    have hle := Cslib.Probability.PMF.sum_toOuterMeasure_le_one μ Finset.univ hdisj
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_sum (fun x _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      ENNReal.toReal_one] at hreal
    exact hreal
  have hterm_ge : ∀ x : Option U, 1 - ε ≤ (μ.toOuterMeasure (S x)).toReal := by
    intro x
    have herr : (μ.toOuterMeasure {alg | ¬ FindsEdge (Gof x) (alg.eval (Gof x))}).toReal ≤ ε :=
      hsolve (Gof x) (hGof_mem x)
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {alg | FindsEdge (Gof x) (alg.eval (Gof x))}
    change (μ.toOuterMeasure {alg | FindsEdge (Gof x) (alg.eval (Gof x))}).toReal +
      (μ.toOuterMeasure {alg | ¬ FindsEdge (Gof x) (alg.eval (Gof x))}).toReal = 1 at hadd
    have hmon : μ.toOuterMeasure {alg | FindsEdge (Gof x) (alg.eval (Gof x))} ≤
        μ.toOuterMeasure (S x) :=
      toOuterMeasure_mono_on_support μ fun alg halg hf =>
        ⟨Nat.le_zero.mp (hq alg halg), hf⟩
    have hmonR := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmon
    linarith
  have hcard_opt : Fintype.card (Option U) = Nat.choose (Fintype.card V) 2 + 1 := by
    rw [Fintype.card_option, card_offDiag_sym2]
  have hsum_ge : ((Nat.choose (Fintype.card V) 2 + 1 : ℕ) : ℝ) * (1 - ε) ≤
      ∑ x : Option U, (μ.toOuterMeasure (S x)).toReal := by
    calc ((Nat.choose (Fintype.card V) 2 + 1 : ℕ) : ℝ) * (1 - ε)
        = ∑ _x : Option U, (1 - ε) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_opt, nsmul_eq_mul]
      _ ≤ ∑ x : Option U, (μ.toOuterMeasure (S x)).toReal :=
          Finset.sum_le_sum fun x _ => hterm_ge x
  have hden_pos : (0 : ℝ) < ((Nat.choose (Fintype.card V) 2 + 1 : ℕ) : ℝ) := by positivity
  have h1 : 1 - ε ≤ 1 / ((Nat.choose (Fintype.card V) 2 + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    exact hsum_ge.trans hsum_le1
  linarith

end RandCombinators

end Papers.arxiv_2207_02344

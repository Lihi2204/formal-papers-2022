/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Park, "Extension of Simple Algorithms
   to the Matroid Secretary Problem", arXiv:2211.02755, https://arxiv.org/abs/2211.02755.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02755.HatGraph

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_02755.ModifiedHatGraphProb
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Core Combinatorial & Concentration Machinery for Greedy Algorithms on the Hat Graph

This module provides the deterministic Greedy Algorithm properties on the Hat Graph, the
elementary Finite Urn Strategy Lemma, and Markov/Chebyshev concentration bounds for independent
block indicators used in `Papers.arxiv_2211_02755.HatGraphGreedyLowerBound` to give an
unconditional proof of the BBSW 2022 impossibility theorem cited in Section 3.4 (L381–383) of
Simon Park, *Extension of Simple Algorithms to the Matroid Secretary Problem* (`arXiv:2211.02755`).

## Main definitions

* `Papers.arxiv_2211_02755.HasActiveBlocker`: presence of an active blocker claw at time `τ`.
* `Papers.arxiv_2211_02755.urnPrefix`, `Papers.arxiv_2211_02755.urnHitsQ`:
  prefix and first-stopping hit predicate for the Finite Urn Strategy Lemma.

## Main results

* `Papers.arxiv_2211_02755.greedy_accepted_iff_not_mem_closure`,
  `Papers.arxiv_2211_02755.greedy_accept_botEdge_of_lt`,
  `Papers.arxiv_2211_02755.greedy_topEdge_rejected_exists_blocker`,
  `Papers.arxiv_2211_02755.greedy_not_hasActiveBlocker_of_sampled_top_botEdge_accepted`.
* `Papers.arxiv_2211_02755.card_urn_win_le`: Finite Urn Strategy Lemma.
* `Papers.arxiv_2211_02755.markov_bernoulli_blocks`,
  `Papers.arxiv_2211_02755.chebyshev_lower_bernoulli_blocks`:
  Markov and Chebyshev bounds for sums of independent coordinate-block indicators.
-/

public section

open Set Matroid MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2211_02755

/-! ### Deterministic Hat Graph Greedy Facts -/

section HatGraphGreedyFacts

/-- Closure-based acceptance characterization for any Greedy Algorithm on `hatMatroid n`:
an element `u` arriving at `t u ≥ alg.p` is accepted iff it does not lie in the closure of
`{x ∈ I_{t(u)} \ A_{t(u)} | v u < v x} ∪ A_{t(u)}`. -/
theorem greedy_accepted_iff_not_mem_closure {n : ℕ} {v : HatEdge n → ℝ}
    {alg : OnlineMSPAlgo (hatMatroid n)} (G : IsGreedyAlgo (hatMatroid n) v alg)
    {t : HatEdge n → ℝ} (ht_inj : Function.Injective t) {u : HatEdge n} (hp : alg.p ≤ t u) :
    u ∈ alg.accepted t ↔
      u ∉ (hatMatroid n).closure
        ({x ∈ G.refSet t (t u) \ acceptedBefore alg t (t u) | v u < v x} ∪
          acceptedBefore alg t (t u)) := by
  set I := G.refSet t (t u)
  set A := acceptedBefore alg t (t u)
  set N := (hatMatroid n ↾ insert u I) ／ A
  have huA : u ∉ A := fun h => lt_irrefl _ (mem_acceptedBefore.mp h).2
  have hAI : A ⊆ I := G.acceptedBefore_subset_refSet t ht_inj (t u) hp
  have hNE : N.E = insert u (I \ A) := by
    change ((hatMatroid n ↾ insert u I).E) \ A = insert u (I \ A)
    simp only [restrict_ground_eq, insert_sdiff_of_notMem _ huA]
  have hH_eq : {x ∈ N.E | v u < v x} = {x ∈ I \ A | v u < v x} := by
    rw [hNE]
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨Or.inr hx, hlt⟩
  rw [G.accepted_iff t ht_inj u hp, mem_mwb_iff, hH_eq, hNE]
  have hu_mem : u ∈ insert u (I \ A) := mem_insert u _
  simp only [hu_mem, true_and]
  have hsub_ins : ({x ∈ I \ A | v u < v x} ∪ A) ⊆ insert u I := by
    rintro x (hx | hx)
    · exact Or.inr hx.1.1
    · exact Or.inr (hAI hx)
  have hcl : u ∈ N.closure {x ∈ I \ A | v u < v x} ↔
      u ∈ (hatMatroid n).closure ({x ∈ I \ A | v u < v x} ∪ A) := by
    change u ∈ ((hatMatroid n ↾ insert u I) ／ A).closure {x ∈ I \ A | v u < v x} ↔ _
    rw [contract_closure_eq, mem_sdiff, restrict_closure_eq _ hsub_ins (by
      rw [hatMatroid_ground]; exact subset_univ _)]
    simp only [mem_inter_iff, mem_insert u I, and_true, huA, not_false_eq_true]
  exact not_congr hcl

/-- Presence of an active blocker claw at time `τ`: some claw `r` has `t_r ∈ I_τ` and
`b_r ∈ A_τ`. -/
def HasActiveBlocker {n : ℕ} {v : HatEdge n → ℝ} {alg : OnlineMSPAlgo (hatMatroid n)}
    (G : IsGreedyAlgo (hatMatroid n) v alg) (t : HatEdge n → ℝ) (τ : ℝ) : Prop :=
  ∃ r : Fin n, HatEdge.topEdge r ∈ G.refSet t τ ∧ HatEdge.botEdge r ∈ acceptedBefore alg t τ

/-- Unfolding characterization of `HasActiveBlocker`. -/
theorem hasActiveBlocker_iff {n : ℕ} {v : HatEdge n → ℝ} {alg : OnlineMSPAlgo (hatMatroid n)}
    {G : IsGreedyAlgo (hatMatroid n) v alg} {t : HatEdge n → ℝ} {τ : ℝ} :
    HasActiveBlocker G t τ ↔
      ∃ r : Fin n,
        HatEdge.topEdge r ∈ G.refSet t τ ∧ HatEdge.botEdge r ∈ acceptedBefore alg t τ := by
  rw [HasActiveBlocker]

/-- Online causality of `HasActiveBlocker` for any `IsOnlineGreedyAlgo`. -/
theorem hasActiveBlocker_causal {n : ℕ} {v : HatEdge n → ℝ} {alg : OnlineMSPAlgo (hatMatroid n)}
    (G : IsOnlineGreedyAlgo (hatMatroid n) v alg) {t₁ t₂ : HatEdge n → ℝ}
    (ht₁ : Function.Injective t₁) (ht₂ : Function.Injective t₂) {τ : ℝ} (hp : alg.p ≤ τ)
    (hagree : ∀ e, t₁ e < τ ∨ t₂ e < τ → t₁ e = t₂ e) :
    HasActiveBlocker G.toIsGreedyAlgo t₁ τ ↔ HasActiveBlocker G.toIsGreedyAlgo t₂ τ := by
  have href := G.refSet_causal t₁ t₂ ht₁ ht₂ τ hp hagree
  have hacc := acceptedBefore_eq_of_eq_lt alg ht₁ ht₂ hagree
  simp only [HasActiveBlocker, href, hacc]

/-- Fact 1 (bottom-first coloop): if `alg.p ≤ t(b_i) < t(t_i)`, then any Greedy Algorithm on the
Hat Graph accepts `b_i`. -/
theorem greedy_accept_botEdge_of_lt {n : ℕ} {v : HatEdge n → ℝ}
    {alg : OnlineMSPAlgo (hatMatroid n)} (G : IsGreedyAlgo (hatMatroid n) v alg)
    {t : HatEdge n → ℝ} (ht_inj : Function.Injective t) {i : Fin n}
    (hp : alg.p ≤ t (.botEdge i)) (hbt : t (.botEdge i) < t (.topEdge i)) :
    HatEdge.botEdge i ∈ alg.accepted t := by
  rw [greedy_accepted_iff_not_mem_closure G ht_inj hp, hatMatroid_mem_closure_botEdge_iff]
  rintro (hb | ⟨ht, _⟩)
  · rcases hb with ⟨_, hlt⟩ | hbA
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ (mem_acceptedBefore.mp hbA).2
  · have hIsub : G.refSet t (t (.botEdge i)) ⊆ arrivedBefore t (t (.botEdge i)) := by
      intro x hx
      rcases G.refSet_subset t ht_inj (t (.botEdge i)) hp hx with hA | hS
      · exact acceptedBefore_subset_arrivedBefore alg t _ hA
      · exact sampleSet_subset_arrivedBefore hp hS
    have ht_arr : HatEdge.topEdge i ∈ arrivedBefore t (t (.botEdge i)) := by
      rcases ht with htH | htA
      · exact hIsub htH.1.1
      · exact acceptedBefore_subset_arrivedBefore alg t _ htA
    exact not_lt.mpr (le_of_lt hbt) (mem_arrivedBefore.mp ht_arr)

/-- Fact 2 (top arrival with accepted bottom): if `e_∞ ∈ A`, `alg.p ≤ t(t_i) < t(e_∞)`, and
`b_i ∈ A_{t(t_i)}`, then there is an active blocker `r < i` with `t_r ∈ I_{t(t_i)}`,
`t_r ∈ S`, and `b_r ∈ A_{t(t_i)}`. -/
theorem greedy_topEdge_rejected_exists_blocker {n : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v)
    {alg : OnlineMSPAlgo (hatMatroid n)} (G : IsGreedyAlgo (hatMatroid n) v alg)
    {t : HatEdge n → ℝ} (ht_inj : Function.Injective t) (he_acc : HatEdge.eInfty ∈ alg.accepted t)
    {i : Fin n} (hp : alg.p ≤ t (.topEdge i)) (ht_lt_e : t (.topEdge i) < t .eInfty)
    (hbiA : HatEdge.botEdge i ∈ acceptedBefore alg t (t (.topEdge i))) :
    ∃ r : Fin n, r < i ∧
      HatEdge.topEdge r ∈ G.refSet t (t (.topEdge i)) ∧
      HatEdge.topEdge r ∈ sampleSet t alg.p ∧
      HatEdge.botEdge r ∈ acceptedBefore alg t (t (.topEdge i)) := by
  have hind := (hatMatroid_indep_iff (alg.accepted t)).mp (alg.indep_accepted t ht_inj)
  have hno_claw : ∀ k : Fin n, ¬ (HatEdge.topEdge k ∈ alg.accepted t ∧
      HatEdge.botEdge k ∈ alg.accepted t) := hind.1 he_acc
  have hti_not_acc : HatEdge.topEdge i ∉ alg.accepted t :=
    fun hti => hno_claw i ⟨hti, (mem_acceptedBefore.mp hbiA).1⟩
  have hcl : HatEdge.topEdge i ∈ (hatMatroid n).closure
      ({x ∈ G.refSet t (t (.topEdge i)) \ acceptedBefore alg t (t (.topEdge i)) |
          v (.topEdge i) < v x} ∪
        acceptedBefore alg t (t (.topEdge i))) := by
    by_contra hnot
    exact hti_not_acc ((greedy_accepted_iff_not_mem_closure G ht_inj hp).mpr hnot)
  rw [hatMatroid_mem_closure_topEdge_iff] at hcl
  have hIsub : G.refSet t (t (.topEdge i)) ⊆ arrivedBefore t (t (.topEdge i)) := by
    intro x hx
    rcases G.refSet_subset t ht_inj (t (.topEdge i)) hp hx with hA | hS
    · exact acceptedBefore_subset_arrivedBefore alg t _ hA
    · exact sampleSet_subset_arrivedBefore hp hS
  rcases hcl with hti | ⟨_, he | ⟨r, hri, htr, hbr⟩⟩
  · rcases hti with ⟨_, hlt⟩ | hA
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (mem_acceptedBefore.mp hA).2 (lt_irrefl _)
  · exfalso
    have he_arr : HatEdge.eInfty ∈ arrivedBefore t (t (.topEdge i)) := by
      rcases he with heH | heA
      · exact hIsub heH.1.1
      · exact acceptedBefore_subset_arrivedBefore alg t _ heA
    exact not_lt.mpr (le_of_lt ht_lt_e) (mem_arrivedBefore.mp he_arr)
  · have hbrA : HatEdge.botEdge r ∈ acceptedBefore alg t (t (.topEdge i)) := by
      rcases hbr with ⟨_, hlt⟩ | hA
      · exact absurd hlt (not_lt.mpr (le_of_lt (hv.bot_lt_top r i)))
      · exact hA
    have htr_notA : HatEdge.topEdge r ∉ acceptedBefore alg t (t (.topEdge i)) :=
      fun htrA => hno_claw r ⟨(mem_acceptedBefore.mp htrA).1, (mem_acceptedBefore.mp hbrA).1⟩
    have htrH : HatEdge.topEdge r ∈
        {x ∈ G.refSet t (t (.topEdge i)) \ acceptedBefore alg t (t (.topEdge i)) |
          v (.topEdge i) < v x} :=
      htr.resolve_right htr_notA
    have hri_lt : r < i := by
      rcases lt_trichotomy r i with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hri
      · exact absurd htrH.2 (not_lt.mpr (le_of_lt (hv.top_anti i r hgt)))
    have htrS : HatEdge.topEdge r ∈ sampleSet t alg.p :=
      (G.refSet_subset t ht_inj (t (.topEdge i)) hp htrH.1.1).resolve_left htr_notA
    exact ⟨r, hri_lt, htrH.1.1, htrS, hbrA⟩

/-- Fact 3 (sampled-top bottom arrival): if `t_j ∈ S`, `alg.p ≤ t(b_j)`, and `b_j ∈ A`,
then there is NO active blocker at time `t(b_j)`. -/
theorem greedy_not_hasActiveBlocker_of_sampled_top_botEdge_accepted {n : ℕ}
    {v : HatEdge n → ℝ} (hv : IsHatWeight n v)
    {alg : OnlineMSPAlgo (hatMatroid n)} (G : IsGreedyAlgo (hatMatroid n) v alg)
    {t : HatEdge n → ℝ} (ht_inj : Function.Injective t) {j : Fin n}
    (htjS : HatEdge.topEdge j ∈ sampleSet t alg.p)
    (hp : alg.p ≤ t (.botEdge j))
    (hbj_acc : HatEdge.botEdge j ∈ alg.accepted t) :
    ¬ HasActiveBlocker G t (t (.botEdge j)) := by
  rintro ⟨r, htrI, hbrA⟩
  set τ := t (.botEdge j)
  set I := G.refSet t τ
  set A := acceptedBefore alg t τ
  set H := {x ∈ I \ A | v (.botEdge j) < v x}
  have hnotcl : HatEdge.botEdge j ∉ (hatMatroid n).closure (H ∪ A) :=
    (greedy_accepted_iff_not_mem_closure G ht_inj hp).mp hbj_acc
  apply hnotcl
  rw [hatMatroid_mem_closure_botEdge_iff]
  have hrj : r ≠ j := by
    rintro rfl
    exact lt_irrefl τ (mem_acceptedBefore.mp hbrA).2
  have htrHA : HatEdge.topEdge r ∈ H ∪ A := by
    by_cases hA : HatEdge.topEdge r ∈ A
    · exact Or.inr hA
    · exact Or.inl ⟨⟨htrI, hA⟩, hv.bot_lt_top j r⟩
  have htj_clI : HatEdge.topEdge j ∈ (hatMatroid n).closure I :=
    G.arrivedBefore_subset_closure_refSet t ht_inj τ hp (sampleSet_subset_arrivedBefore hp htjS)
  rw [hatMatroid_mem_closure_topEdge_iff] at htj_clI
  have hbj_notI : HatEdge.botEdge j ∉ I := by
    intro hbjI
    rcases G.refSet_subset t ht_inj τ hp hbjI with hA | hS
    · exact lt_irrefl τ (mem_acceptedBefore.mp hA).2
    · exact not_lt.mpr hp (mem_sampleSet.mp hS)
  have htjI : HatEdge.topEdge j ∈ I := htj_clI.resolve_right (fun h => hbj_notI h.1)
  have htjHA : HatEdge.topEdge j ∈ H ∪ A := by
    by_cases hA : HatEdge.topEdge j ∈ A
    · exact Or.inr hA
    · exact Or.inl ⟨⟨htjI, hA⟩, hv.bot_lt_top j j⟩
  exact Or.inr ⟨htjHA, Or.inr ⟨r, hrj, htrHA, Or.inr hbrA⟩⟩

end HatGraphGreedyFacts

/-! ### Finite Urn Strategy Lemma -/

section FiniteUrnLemma

/-- Prefix of the first `s.1` elements visited by an ordering `π : Fin m ≃ R`. -/
def urnPrefix {R : Type*} {m : ℕ} (π : Fin m ≃ R) (s : Fin m) : List R :=
  (List.finRange s.1).map fun j => π ⟨j.1, lt_trans j.2 s.2⟩

/-- Length of `urnPrefix π s` is `s.1`. -/
@[simp]
theorem urnPrefix_length {R : Type*} {m : ℕ} (π : Fin m ≃ R) (s : Fin m) :
    (urnPrefix π s).length = s.1 := by
  simp [urnPrefix]

/-- Entry `j` of `urnPrefix π s` (for `j < s`) is `π j`. -/
theorem urnPrefix_getElem {R : Type*} {m : ℕ} (π : Fin m ≃ R) (s : Fin m)
    {j : Fin m} (hj : j < s) :
    (urnPrefix π s)[j.1]'(by rw [urnPrefix_length]; exact hj) = π j := by
  simp only [urnPrefix, List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.eta]

/-- `π : Fin m ≃ R` hits `Q` at the first stopping time of `stop`. -/
def urnHitsQ {R : Type*} {m : ℕ} (Q : Finset R) (stop : List R → Bool)
    (π : Fin m ≃ R) : Prop :=
  ∃ s : Fin m, stop (urnPrefix π s) = true ∧
    (∀ s' : Fin m, s' < s → stop (urnPrefix π s') = false) ∧
    π s ∈ Q

/-- Unfolding characterization of `urnHitsQ`. -/
theorem urnHitsQ_iff {R : Type*} {m : ℕ} {Q : Finset R} {stop : List R → Bool}
    {π : Fin m ≃ R} :
    urnHitsQ Q stop π ↔
      ∃ s : Fin m, stop (urnPrefix π s) = true ∧
        (∀ s' : Fin m, s' < s → stop (urnPrefix π s') = false) ∧
        π s ∈ Q := by
  rw [urnHitsQ]

/-- Congruence of `urnPrefix` under `finCongr`. -/
theorem urnPrefix_equivCongr_finCongr {R : Type*} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (π : Fin m₁ ≃ R) (s : Fin m₁) :
    urnPrefix (Equiv.equivCongr (finCongr h) (Equiv.refl R) π) (finCongr h s) =
      urnPrefix π s := by
  subst h
  rfl

private def equivConsFin {R : Type*} {m : ℕ} (r₀ : R) [DecidableEq R] :
    (Fin m ≃ {x : R // x ≠ r₀}) ≃ {π : Fin (m + 1) ≃ R // π 0 = r₀} where
  toFun π' :=
    ⟨{ toFun := Fin.cases r₀ (fun j => (π' j).1)
       invFun := fun x => if h : x = r₀ then 0 else (π'.symm ⟨x, h⟩).succ
       left_inv := fun k => by
         refine Fin.cases ?_ (fun j => ?_) k
         · simp
         · simp [(π' j).2]
       right_inv := fun x => by
         by_cases h : x = r₀
         · subst h; simp
         · simp [h] },
     by simp⟩
  invFun π :=
    { toFun := fun j => ⟨π.1 j.succ, fun h => by
        have := π.1.injective (h.trans π.2.symm)
        exact Fin.succ_ne_zero j this⟩
      invFun := fun x =>
        have hne : π.1.symm x.1 ≠ 0 := fun h => x.2 (by
          have := congr_arg π.1 h; simpa [π.2] using this)
        (π.1.symm x.1).pred hne
      left_inv := fun j => by simp
      right_inv := fun x => by
        apply Subtype.ext
        have hne : π.1.symm x.1 ≠ 0 := fun h => x.2 (by
          have := congr_arg π.1 h; simpa [π.2] using this)
        simp [Fin.succ_pred _ hne] }
  left_inv π' := by
    ext j
    simp
  right_inv π := by
    apply Subtype.ext
    ext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [π.2]
    · simp

private theorem urnPrefix_zero {R : Type*} {m : ℕ} (π : Fin (m + 1) ≃ R) :
    urnPrefix π 0 = [] := by
  rw [urnPrefix]; rfl

private theorem urnPrefix_equivCons_succ {R : Type*} {m : ℕ} [DecidableEq R] (r₀ : R)
    (π' : Fin m ≃ {x : R // x ≠ r₀}) (s : Fin m) :
    urnPrefix (equivConsFin r₀ π').1 s.succ = r₀ :: (urnPrefix π' s).map Subtype.val := by
  simp only [urnPrefix, List.map_map, Fin.val_succ, List.finRange_succ, List.map_cons]
  rfl

/-- Elementary Finite Urn Strategy Lemma: for any finite set `R` of cardinality `m + 1`,
any target subset `Q ⊆ R`, and any adaptive stopping rule `stop : List R → Bool`, at most
`|Q| * m!` of the `(m + 1)!` orderings `π : Fin (m + 1) ≃ R` hit `Q` at the first stopping time. -/
theorem card_urn_win_le :
    ∀ (m : ℕ) {R : Type*} [Fintype R] [DecidableEq R],
      Fintype.card R = m + 1 →
      ∀ (Q : Finset R) (stop : List R → Bool)
        [DecidablePred (urnHitsQ (m := m + 1) Q stop)],
        (Finset.univ.filter (urnHitsQ (m := m + 1) Q stop)).card ≤ Q.card * m.factorial
  | 0, R, _, _, hcard, Q, stop, _ => by
    classical
    by_cases h0 : stop [] = true
    · have hsub : Finset.univ.filter (urnHitsQ (m := 1) Q stop) ⊆
          Finset.univ.filter (fun π : Fin 1 ≃ R => π 0 ∈ Q) := by
        intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        rcases hπ with ⟨s, _, _, hsQ⟩
        rwa [Subsingleton.elim (0 : Fin 1) s]
      calc (Finset.univ.filter (urnHitsQ (m := 1) Q stop)).card
          ≤ (Finset.univ.filter (fun π : Fin 1 ≃ R => π 0 ∈ Q)).card := Finset.card_le_card hsub
        _ ≤ Q.card := by
            refine Finset.card_le_card_of_injOn (fun π => π 0) (fun π hπ => ?_) ?_
            · exact (Finset.mem_filter.mp hπ).2
            · intro π₁ _ π₂ _ heq
              ext k; rw [Subsingleton.elim k 0]; exact heq
        _ = Q.card * Nat.factorial 0 := by simp
    · have hempty : Finset.univ.filter (urnHitsQ (m := 1) Q stop) = ∅ := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨s, hs, _, _⟩
        rw [Subsingleton.elim s 0, urnPrefix_zero] at hs
        exact h0 hs
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  | m + 1, R, _, _, hcard, Q, stop, _ => by
    classical
    by_cases h0 : stop [] = true
    · have hiff : ∀ π : Fin (m + 2) ≃ R, urnHitsQ Q stop π ↔ π 0 ∈ Q := fun π => by
        constructor
        · rintro ⟨s, _, hprev, hsQ⟩
          by_cases hs0 : s = 0
          · rwa [← hs0]
          · have hlt : (0 : Fin (m + 2)) < s := Fin.pos_of_ne_zero hs0
            have hfalse := hprev 0 hlt
            rw [urnPrefix_zero, h0] at hfalse
            exact Bool.noConfusion hfalse
        · intro hQ0
          exact ⟨0, h0, fun s' hs' => absurd hs' (Fin.not_lt_zero s'), hQ0⟩
      have hcard_fiber : ∀ r₀ : R,
          (Finset.univ.filter (fun π : Fin (m + 2) ≃ R => π 0 = r₀)).card = (m + 1).factorial := by
        intro r₀
        have hR' : Fintype.card {x : R // x ≠ r₀} = m + 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
        rw [← Fintype.card_subtype]
        rw [← Fintype.card_congr (equivConsFin (m := m + 1) r₀)]
        have heq : Fin (m + 1) ≃ {x : R // x ≠ r₀} := Fintype.equivOfCardEq (by simp [hR'])
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (m + 1))) heq.symm),
          Fintype.card_perm, Fintype.card_fin]
      have hbi : Finset.univ.filter (urnHitsQ (m := m + 2) Q stop) =
          Q.biUnion (fun r₀ => Finset.univ.filter (fun π : Fin (m + 2) ≃ R => π 0 = r₀)) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hiff]
        exact ⟨fun h => ⟨π 0, h, rfl⟩, fun ⟨_, hr, heq⟩ => heq ▸ hr⟩
      rw [hbi, Finset.card_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
        hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2))]
      simp only [hcard_fiber, Finset.sum_const, smul_eq_mul, le_rfl]
    · have h0f : stop [] = false := Bool.eq_false_iff.mpr h0
      have hpart : Finset.univ.filter (urnHitsQ (m := m + 2) Q stop) =
          Finset.univ.biUnion (fun r₀ : R =>
            Finset.univ.filter (fun π : Fin (m + 2) ≃ R => π 0 = r₀ ∧ urnHitsQ Q stop π)) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨π 0, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
      rw [hpart, Finset.card_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
        hne (((Finset.mem_filter.mp h1).2.1).symm.trans (Finset.mem_filter.mp h2).2.1))]
      have hfiber_le : ∀ r₀ : R,
          (Finset.univ.filter (fun π : Fin (m + 2) ≃ R => π 0 = r₀ ∧ urnHitsQ Q stop π)).card ≤
            (Q.erase r₀).card * m.factorial := by
        intro r₀
        let R' := {x : R // x ≠ r₀}
        have hR' : Fintype.card R' = m + 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
        let Q' : Finset R' := Finset.univ.filter fun x => x.1 ∈ Q
        let stop' : List R' → Bool := fun l => stop (r₀ :: l.map Subtype.val)
        have hQ'_card : Q'.card = (Q.erase r₀).card := by
          refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ?_)
          · exact Finset.mem_erase.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
          · exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hy).2⟩, rfl⟩
        have hbij : (Finset.univ.filter
              (fun π : Fin (m + 2) ≃ R => π 0 = r₀ ∧ urnHitsQ Q stop π)).card =
            (Finset.univ.filter (urnHitsQ (m := m + 1) Q' stop')).card := by
          refine Finset.card_bij
            (fun π hπ => (equivConsFin r₀).symm ⟨π, (Finset.mem_filter.mp hπ).2.1⟩)
            (fun π hπ => ?_) (fun π₁ hπ₁ π₂ hπ₂ heq => ?_) (fun π' hπ' => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
            set π' := (equivConsFin r₀).symm ⟨π, hπ.1⟩
            have hπ_eq : π = (equivConsFin r₀ π').1 := by
              have := (equivConsFin r₀).apply_symm_apply ⟨π, hπ.1⟩
              exact (congr_arg Subtype.val this).symm
            rcases hπ.2 with ⟨s, hs, hprev, hsQ⟩
            have hs_ne : s ≠ 0 := fun h => by
              rw [h, urnPrefix_zero, h0f] at hs; exact Bool.noConfusion hs
            obtain ⟨s', rfl⟩ := Fin.exists_succ_eq.mpr hs_ne
            refine ⟨s', ?_, ?_, ?_⟩
            · rw [hπ_eq, urnPrefix_equivCons_succ] at hs; exact hs
            · intro t ht
              have hlt : t.succ < s'.succ := Fin.succ_lt_succ_iff.mpr ht
              have hf := hprev t.succ hlt
              rw [hπ_eq, urnPrefix_equivCons_succ] at hf; exact hf
            · simp only [Q', Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hπ_eq] at hsQ; simpa [equivConsFin] using hsQ
          · have := congr_arg (equivConsFin r₀) heq
            simp only [Equiv.apply_symm_apply] at this
            exact congr_arg Subtype.val this
          · refine ⟨(equivConsFin r₀ π').1, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ' ⊢
            refine ⟨(equivConsFin r₀ π').2, ?_⟩
            rcases hπ' with ⟨s', hs', hprev', hs'Q⟩
            refine ⟨s'.succ, ?_, ?_, ?_⟩
            · rw [urnPrefix_equivCons_succ]; exact hs'
            · intro t
              refine Fin.cases ?_ (fun t' ht' => ?_) t
              · intro _; exact h0f
              · rw [urnPrefix_equivCons_succ]
                exact hprev' t' (Fin.succ_lt_succ_iff.mp ht')
            · simp only [Q', Finset.mem_filter, Finset.mem_univ, true_and] at hs'Q
              simpa [equivConsFin] using hs'Q
        rw [hbij, ← hQ'_card]
        exact card_urn_win_le m hR' Q' stop'
      calc ∑ r₀ : R,
            (Finset.univ.filter (fun π : Fin (m + 2) ≃ R => π 0 = r₀ ∧ urnHitsQ Q stop π)).card
          ≤ ∑ r₀ : R, (Q.erase r₀).card * m.factorial := Finset.sum_le_sum fun r₀ _ => hfiber_le r₀
        _ = (∑ r₀ : R, (Q.erase r₀).card) * m.factorial := (Finset.sum_mul _ _ _).symm
        _ = Q.card * (m + 1) * m.factorial := by
            congr 1
            have hsum_er : ∑ r₀ : R, (Q.erase r₀).card =
                ∑ x ∈ Q, (Finset.univ.erase x : Finset R).card := by
              have h1 : ∀ r₀ : R, (Q.erase r₀).card = ∑ x ∈ Q, if x ≠ r₀ then 1 else 0 :=
                fun r₀ => by
                  rw [Finset.sum_boole, Nat.cast_id]
                  congr 1; ext x; simp [Finset.mem_erase, and_comm]
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext r₀; simp [Finset.mem_erase, ne_comm]
            rw [hsum_er]
            have hcard_er : ∀ x ∈ Q, (Finset.univ.erase x : Finset R).card = m + 1 := fun x _ => by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]; omega
            rw [Finset.sum_congr rfl hcard_er, Finset.sum_const, smul_eq_mul]
        _ = Q.card * (m + 1).factorial := by
            rw [Nat.factorial_succ]; ring

end FiniteUrnLemma

/-! ### Concentration for Sums of Independent Block Indicators -/

section BlockConcentration

private theorem integral_block_indicator {E κ : Type*} [Fintype E] [Fintype κ]
    (emb : κ ↪ E) {B : Set (κ → ℝ)} (hB : MeasurableSet B) :
    ∫ t, ({t : E → ℝ | (fun c => t (emb c)) ∈ B}).indicator (1 : (E → ℝ) → ℝ) t
        ∂arrivalMeasure E = (arrivalMeasure κ B).toReal := by
  have hmeas : MeasurableSet {t : E → ℝ | (fun c => t (emb c)) ∈ B} :=
    (measurable_pi_iff.mpr fun c => measurable_pi_apply (emb c)) hB
  rw [integral_indicator_one hmeas, Measure.real_def]
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : E => TauCeti.Probability.uniformMeasure 0 1) emb
  have hpre : (fun t : E → ℝ => fun c : κ => t (emb c)) ⁻¹' B =
      {t : E → ℝ | (fun c => t (emb c)) ∈ B} := rfl
  rw [← hpre, arrivalMeasure_eq_pi, hmp.measure_preimage hB.nullMeasurableSet, arrivalMeasure_eq_pi]

/-- Markov's inequality for the count of hits among `N` i.i.d. coordinate blocks. -/
theorem markov_bernoulli_blocks {E κ : Type*} [Fintype E] [Fintype κ] {N : ℕ}
    (emb : ((_ : Fin N) × κ) ↪ E) {B : Set (κ → ℝ)} (hB : MeasurableSet B)
    {C : ℝ} (hC : 0 < C) :
    (arrivalMeasure E {t : E → ℝ |
        C ≤ ∑ i : Fin N, ({t : E → ℝ | (fun c => t (emb ⟨i, c⟩)) ∈ B}).indicator
          (1 : (E → ℝ) → ℝ) t}).toReal ≤
      (N : ℝ) * (arrivalMeasure κ B).toReal / C := by
  set μ := arrivalMeasure E
  let A : Fin N → Set (E → ℝ) := fun i => {t | (fun c => t (emb ⟨i, c⟩)) ∈ B}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i =>
    (measurable_pi_iff.mpr fun c => measurable_pi_apply (emb ⟨i, c⟩)) hB
  let X : Fin N → (E → ℝ) → ℝ := fun i => (A i).indicator (1 : (E → ℝ) → ℝ)
  have hX_int : ∀ i, Integrable (X i) μ := fun i =>
    (integrable_const (1 : ℝ)).indicator (hA_meas i)
  have hX_nonneg : ∀ i t, 0 ≤ X i t := fun i t => Set.indicator_nonneg (fun _ _ => zero_le_one) t
  let S : (E → ℝ) → ℝ := fun t => ∑ i : Fin N, X i t
  have hS_int : Integrable S μ := integrable_finsetSum Finset.univ fun i _ => hX_int i
  have hS_nn : 0 ≤ᵐ[μ] S := ae_of_all _ fun t => Finset.sum_nonneg fun i _ => hX_nonneg i t
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nn hS_int C
  rw [Measure.real_def] at hmarkov
  have hint_S : ∫ t, S t ∂μ = (N : ℝ) * (arrivalMeasure κ B).toReal := by
    change ∫ t, ∑ i : Fin N, X i t ∂μ = _
    rw [integral_finsetSum Finset.univ fun i _ => hX_int i]
    have heach : ∀ i : Fin N, ∫ t, X i t ∂μ = (arrivalMeasure κ B).toReal := fun i => by
      let emi : κ ↪ E := ⟨fun c => emb ⟨i, c⟩, fun c₁ c₂ h => by
        have := emb.injective h; exact eq_of_heq (Sigma.mk.inj this).2⟩
      exact integral_block_indicator emi hB
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hint_S] at hmarkov
  exact (le_div_iff₀ hC).mpr (by linarith)

/-- Lower-tail Chebyshev bound for the count of hits among `N` i.i.d. coordinate blocks:
`Pr[S ≤ N q / 2] ≤ 4 / (N q)`. -/
theorem chebyshev_lower_bernoulli_blocks {E κ : Type*} [Fintype E] [Fintype κ] {N : ℕ}
    (emb : ((_ : Fin N) × κ) ↪ E) {B : Set (κ → ℝ)} (hB : MeasurableSet B)
    (hpos : 0 < (N : ℝ) * (arrivalMeasure κ B).toReal) :
    (arrivalMeasure E {t : E → ℝ |
        ∑ i : Fin N, ({t : E → ℝ | (fun c => t (emb ⟨i, c⟩)) ∈ B}).indicator
          (1 : (E → ℝ) → ℝ) t ≤ (N : ℝ) * (arrivalMeasure κ B).toReal / 2}).toReal ≤
      4 / ((N : ℝ) * (arrivalMeasure κ B).toReal) := by
  set μ := arrivalMeasure E
  set q := (arrivalMeasure κ B).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    simpa using (measure_mono (subset_univ B)).trans (by rw [measure_univ]))
  let A : Fin N → Set (E → ℝ) := fun i => {t | (fun c => t (emb ⟨i, c⟩)) ∈ B}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i =>
    (measurable_pi_iff.mpr fun c => measurable_pi_apply (emb ⟨i, c⟩)) hB
  let X : Fin N → (E → ℝ) → ℝ := fun i => (A i).indicator (1 : (E → ℝ) → ℝ)
  have hX_int : ∀ i, Integrable (X i) μ := fun i =>
    (integrable_const (1 : ℝ)).indicator (hA_meas i)
  have hX_eval : ∀ i, ∫ t, X i t ∂μ = q := fun i => by
    let emi : κ ↪ E := ⟨fun c => emb ⟨i, c⟩, fun c₁ c₂ h => by
      have := emb.injective h; exact eq_of_heq (Sigma.mk.inj this).2⟩
    exact integral_block_indicator emi hB
  have hXX_int : ∀ i j, Integrable (fun t => (X i t - q) * (X j t - q)) μ := fun i j => by
    refine Integrable.of_bound ?_ 4 (ae_of_all _ fun t => ?_)
    · exact (((measurable_const.indicator (hA_meas i)).sub measurable_const).mul
        ((measurable_const.indicator (hA_meas j)).sub measurable_const)).aestronglyMeasurable
    · have hb : ∀ k, |X k t - q| ≤ 2 := fun k => by
        dsimp only [X]
        by_cases hk : t ∈ A k
        · rw [Set.indicator_of_mem hk, Pi.one_apply, abs_le]; constructor <;> linarith
        · rw [Set.indicator_of_notMem hk, abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul]
      calc |X i t - q| * |X j t - q| ≤ 2 * 2 :=
            mul_le_mul (hb i) (hb j) (abs_nonneg _) zero_le_two
        _ = 4 := by norm_num
  have hcov_ne : ∀ i j : Fin N, i ≠ j → ∫ t, (X i t - q) * (X j t - q) ∂μ = 0 := by
    intro i j hij
    have hprod_ind : (fun t => X i t * X j t) = (A i ∩ A j).indicator (1 : (E → ℝ) → ℝ) := by
      ext t
      dsimp only [X]
      by_cases hi : t ∈ A i <;> by_cases hj : t ∈ A j <;> simp [hi, hj]
    have hprod_int : Integrable (fun t => X i t * X j t) μ := by
      rw [hprod_ind]; exact (integrable_const (1 : ℝ)).indicator ((hA_meas i).inter (hA_meas j))
    have hprod_val : ∫ t, X i t * X j t ∂μ = q * q := by
      have heq : (∫ t, X i t * X j t ∂μ) =
          ∫ t, (A i ∩ A j).indicator (1 : (E → ℝ) → ℝ) t ∂μ := congr_arg (integral μ) hprod_ind
      rw [heq, integral_indicator_one ((hA_meas i).inter (hA_meas j)), Measure.real_def]
      let em1 : κ ↪ E := ⟨fun c => emb ⟨i, c⟩, fun c₁ c₂ h => by
        have := emb.injective h; exact eq_of_heq (Sigma.mk.inj this).2⟩
      let em2 : κ ↪ E := ⟨fun c => emb ⟨j, c⟩, fun c₁ c₂ h => by
        have := emb.injective h; exact eq_of_heq (Sigma.mk.inj this).2⟩
      have hdisj : ∀ a b, em1 a ≠ em2 b := fun a b h =>
        hij (congr_arg Sigma.fst (emb.injective h))
      have hmeas_inter := arrivalMeasure_inter_disjoint_blocks_eq em1 em2 hdisj B B hB hB
      change (arrivalMeasure E {t | (fun a => t (em1 a)) ∈ B ∧ (fun b => t (em2 b)) ∈ B}).toReal = _
      rw [hmeas_inter, ENNReal.toReal_mul]
    have hexp : ∀ t, (X i t - q) * (X j t - q) =
        ((X i t * X j t - q * X j t) - q * X i t) + q * q := fun t => by ring
    simp_rw [hexp]
    have hsub1 : Integrable (fun t => X i t * X j t - q * X j t) μ :=
      hprod_int.sub ((hX_int j).const_mul q)
    have hsub2 : Integrable (fun t => (X i t * X j t - q * X j t) - q * X i t) μ :=
      hsub1.sub ((hX_int i).const_mul q)
    rw [integral_add hsub2 (integrable_const (q * q)),
      integral_sub hsub1 ((hX_int i).const_mul q),
      integral_sub hprod_int ((hX_int j).const_mul q),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      hprod_val, hX_eval i, hX_eval j]
    ring
  have hvar_eq : ∀ i : Fin N, ∫ t, (X i t - q) * (X i t - q) ∂μ = q * (1 - q) := by
    intro i
    have hsq : ∀ t, (X i t - q) * (X i t - q) = (1 - 2 * q) * X i t + q * q := fun t => by
      dsimp only [X]
      by_cases hi : t ∈ A i
      · simp [hi]; ring
      · simp [hi]
    simp_rw [hsq]
    rw [integral_add ((hX_int i).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hX_eval i]
    ring
  let f : (E → ℝ) → ℝ := fun t => (∑ i : Fin N, X i t - (N : ℝ) * q) ^ 2
  have hf_eq : f = fun t => ∑ i : Fin N, ∑ j : Fin N, (X i t - q) * (X j t - q) := by
    ext t
    have h1 : ∑ i : Fin N, X i t - (N : ℝ) * q = ∑ i : Fin N, (X i t - q) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [show f t = (∑ i : Fin N, X i t - (N : ℝ) * q) ^ 2 from rfl, h1, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hf_int : Integrable f μ := by
    rw [hf_eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hXX_int i j
  have hf_val : ∫ t, f t ∂μ = (N : ℝ) * (q * (1 - q)) := by
    rw [hf_eq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hXX_int i j]
    have hrow : ∀ i : Fin N,
        ∫ t, ∑ j : Fin N, (X i t - q) * (X j t - q) ∂μ = q * (1 - q) := fun i => by
      rw [integral_finsetSum _ fun j _ => hXX_int i j,
        Finset.sum_eq_single i (fun j _ hji => hcov_ne i j hji.symm)
          (fun h => absurd (Finset.mem_univ i) h),
        hvar_eq i]
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : {t : E → ℝ | ∑ i : Fin N, X i t ≤ (N : ℝ) * q / 2} ⊆
      {t : E → ℝ | ((N : ℝ) * q / 2) ^ 2 ≤ f t} := by
    intro t ht
    change ∑ i : Fin N, X i t ≤ (N : ℝ) * q / 2 at ht
    change ((N : ℝ) * q / 2) ^ 2 ≤ (∑ i : Fin N, X i t - (N : ℝ) * q) ^ 2
    have hle : (N : ℝ) * q / 2 ≤ (N : ℝ) * q - ∑ i : Fin N, X i t := by linarith
    nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun t => sq_nonneg _) hf_int
    (((N : ℝ) * q / 2) ^ 2)
  rw [Measure.real_def, hf_val] at hmarkov
  have hmono : (μ {t | ∑ i : Fin N, X i t ≤ (N : ℝ) * q / 2}).toReal ≤
      (μ {t | ((N : ℝ) * q / 2) ^ 2 ≤ f t}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hsq_pos : 0 < ((N : ℝ) * q / 2) ^ 2 := by positivity
  have hvar_le : (N : ℝ) * (q * (1 - q)) ≤ (N : ℝ) * q := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hmul_le : ((N : ℝ) * q / 2) ^ 2 *
      (μ {t | ∑ i : Fin N, X i t ≤ (N : ℝ) * q / 2}).toReal ≤ (N : ℝ) * q := by
    calc ((N : ℝ) * q / 2) ^ 2 * (μ {t | ∑ i : Fin N, X i t ≤ (N : ℝ) * q / 2}).toReal
        ≤ ((N : ℝ) * q / 2) ^ 2 * (μ {t | ((N : ℝ) * q / 2) ^ 2 ≤ f t}).toReal :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt hsq_pos)
      _ ≤ (N : ℝ) * (q * (1 - q)) := hmarkov
      _ ≤ (N : ℝ) * q := hvar_le
  rw [le_div_iff₀ hpos]
  nlinarith

end BlockConcentration

end Papers.arxiv_2211_02755

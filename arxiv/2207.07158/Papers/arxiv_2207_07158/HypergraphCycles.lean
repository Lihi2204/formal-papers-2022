module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2207_07158.Analytics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Hypergraph Cycle-Freeness and Connected-Component Analyses

This module formalizes Section 5 (`files/05-hypergraphs.tex`) together with Lemmas 4.2, 4.3, and
the concluding remark of Section 4 (`files/04-lb-proof.tex:16–20, 48–54, 102–104`) of Saxena,
Singer, Sudan, and Velusamy, *"Streaming complexity of CSPs with randomly ordered constraints"*
(`arXiv:2207.07158`), under standard Lean axioms:

- **Cycle-freeness of random `k`-hypergraphs**: `IsCycleFree`,
  Proposition 5.1 (`\label{prop:edge-connects-vertices}`, `edge_contains_pair_prob`), and Lemma 4.3
  (`\label{lemma:cycle-ub}`, `not_cycleFree_prob_le`).
- **Canonical connected-component partitions, `S_valid`, and `h_{k, α}(ℓ, n)`**:
  `IsCanonicalPartition`, `ccPart`, `IsValidPartition`,
  `partRType`, `HasRType`, `HasRTotalType`, `isValidMask`, `svalidFinset`, `hypergraphMul`,
  `hypergraphTransposeMul`, `combExpect`, `combParam`, and Proposition 5.2
  (`\label{prop:comb-impl}`, `cycleFree_svalid_solutions_prop`).
- **Component-size tail bounds**: Lemma 5.3 (`\label{lemma:comb-comp-vert}`,
  `comp_rType_ge_prob_le`), Lemma 5.4 (`\label{lem:comb-single-comp}`,
  `single_comp_rType_prob_le`), Lemma 5.5 (`\label{lem:comb:t-part}`, both the singleton-partition
  counterexample `not_tPart_rTotalType_unvalidated` when validity is omitted and the sharp
  valid-partition theorem `valid_tPart_rTotalType_prob_le`), Lemma 5.6 (`\label{lem:comb:r}`,
  `valid_rTotalType_prob_le`), Lemma 4.2 (`\label{lemma:comb-ub}`, `combParam_le`), and Remark 4.4
  (`combParam_le_arbitrary_const`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open scoped BigOperators ENNReal NNReal

/-! ### Section 5.1: Cycle-Freeness in Random Hypergraphs -/

section CycleAnalysis

/-- Underlying `k`-element vertex set `e(j) ⊆ Fin n` of an ordered `k`-hyperedge
`e : Fin k ↪ Fin n`. -/
def edgeSet {k n : ℕ} (e : KHyperedge k n) : Finset (Fin n) :=
  Finset.univ.map e

/-- Membership in `edgeSet e` characterizes adjacency in `incidenceGraph`. -/
@[simp]
lemma mem_edgeSet_iff {k n : ℕ} (e : KHyperedge k n) (u : Fin n) :
    u ∈ edgeSet e ↔ ∃ r : Fin k, e r = u := by
  simp [edgeSet]

/-- Every `k`-hyperedge has exact vertex-set cardinality `k`. -/
@[simp]
lemma card_edgeSet {k n : ℕ} (e : KHyperedge k n) : (edgeSet e).card = k := by
  simp [edgeSet]

/-- A `k`-hypergraph `G` is cycle-free (`cycle-free(G)`, `files/04-lb-proof.tex:16`) if its
bipartite vertex-hyperedge incidence graph `B_G` is acyclic. -/
def IsCycleFree {k n m : ℕ} (G : KHypergraph k n m) : Prop :=
  (incidenceGraph G).IsAcyclic

private lemma descFactorial_eq_mul_pred : ∀ (n k : ℕ), 1 ≤ k →
    n.descFactorial k = n * (n - 1).descFactorial (k - 1)
  | 0, k + 1, _ => by simp
  | n + 1, 1, _ => by simp
  | n + 1, k + 2, _ => by
    have ih := descFactorial_eq_mul_pred (n + 1) (k + 1) (by omega)
    rw [Nat.descFactorial_succ, ih]
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl, Nat.descFactorial_succ,
      Nat.add_sub_add_right]
    ring

/-- Single-vertex inclusion probability `Pr_{e ~ Unif}[u ∈ e] = k / n` for `k ≤ n`, `1 ≤ n`. -/
lemma single_edge_mem_prob {k n : ℕ} (hkn : k ≤ n) (hn : 0 < n) (u : Fin n) :
    ((Finset.univ.filter fun e : KHyperedge k n ↦ u ∈ edgeSet e).card : ℝ) /
      (Fintype.card (KHyperedge k n) : ℝ) = (k : ℝ) / (n : ℝ) := by
  classical
  have : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  have hcard_tot : Fintype.card (KHyperedge k n) = n.descFactorial k := by
    simp [Fintype.card_embedding_eq]
  have htot_pos : (0 : ℝ) < Fintype.card (KHyperedge k n) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [edgeSet]
  have hper_r : ∀ r : Fin k,
      (Finset.univ.filter fun e : KHyperedge k n ↦ e r = u).card =
        (n - 1).descFactorial (k - 1) := fun r ↦ by
    let eqv : {e : KHyperedge k n // e r = u} ≃ ({s : Fin k // s ≠ r} ↪ {v : Fin n // v ≠ u}) :=
      { toFun := fun ⟨e, he⟩ ↦
          ⟨fun s ↦ ⟨e s.1, fun h ↦ s.2 (e.injective (h.trans he.symm))⟩,
           fun s₁ s₂ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))⟩
        invFun := fun f ↦
          ⟨⟨fun s ↦ if hs : s = r then u else (f ⟨s, hs⟩).1, fun s₁ s₂ h ↦ by
              by_cases h1 : s₁ = r <;> by_cases h2 : s₂ = r
              · exact h1.trans h2.symm
              · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h.symm (f ⟨s₂, h2⟩).2
              · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h (f ⟨s₁, h1⟩).2
              · simp only [h1, h2, ↓reduceDIte] at h
                exact congrArg Subtype.val (f.injective (Subtype.ext h))⟩,
           by simp⟩
        left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| Function.Embedding.ext fun s ↦ by
          change (if hs : s = r then u else e s) = e s
          split_ifs with hs
          · exact hs ▸ he.symm
          · rfl
        right_inv := fun f ↦ Function.Embedding.ext fun s ↦ Subtype.ext (by simp [s.2]) }
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_embedding_eq,
      Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unique, Fintype.card_unique]
  have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun r ↦ Finset.univ.filter fun e : KHyperedge k n ↦ e r = u) := fun r₁ _ r₂ _ hne ↦
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      hne (e.injective ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
  have hunion : (Finset.univ.filter fun e : KHyperedge k n ↦ u ∈ edgeSet e) =
      Finset.univ.biUnion (fun r : Fin k ↦ Finset.univ.filter fun e ↦ e r = u) := by
    ext e; simp
  have hmul : (Finset.univ.filter fun e : KHyperedge k n ↦ u ∈ edgeSet e).card * n =
      k * Fintype.card (KHyperedge k n) := by
    rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun r _ ↦ hper_r r,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hcard_tot,
      descFactorial_eq_mul_pred n k hk]
    ring
  rw [div_eq_div_iff htot_pos.ne' hn_pos.ne']
  exact_mod_cast hmul

/-- Exact pair-inclusion probability `Pr_{e ~ Unif}[u ∈ e ∧ v ∈ e] = k.choose 2 / n.choose 2` for
`2 ≤ k ≤ n` and distinct vertices `u ≠ v`. -/
lemma single_edge_pair_prob {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {u v : Fin n} (huv : u ≠ v) :
    ((Finset.univ.filter fun e : KHyperedge k n ↦ u ∈ edgeSet e ∧ v ∈ edgeSet e).card : ℝ) /
      (Fintype.card (KHyperedge k n) : ℝ) =
      (Nat.choose k 2 : ℝ) / (Nat.choose n 2 : ℝ) := by
  classical
  have hn2 : 2 ≤ n := hk.trans hkn
  have : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  have hcard_tot : Fintype.card (KHyperedge k n) = n.descFactorial k := by
    simp [Fintype.card_embedding_eq]
  have htot_pos : (0 : ℝ) < Fintype.card (KHyperedge k n) := Nat.cast_pos.mpr Fintype.card_pos
  have hcn2_pos : 0 < Nat.choose n 2 := Nat.choose_pos hn2
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_card : pairs.card = k * (k - 1) := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k × Fin k))) (p := fun p ↦ p.1 ≠ p.2)
    have hdiag : (Finset.univ.filter fun p : Fin k × Fin k ↦ ¬ p.1 ≠ p.2).card = k := by
      rw [show (Finset.univ.filter fun p : Fin k × Fin k ↦ ¬ p.1 ≠ p.2) =
        Finset.univ.image (fun r : Fin k ↦ (r, r)) by ext ⟨a, b⟩; simp [eq_comm],
        Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1]
      simp
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hadd
    change pairs.card + _ = k * k at hadd
    rw [hdiag] at hadd
    cases k with
    | zero => omega
    | succ k' => simp only [Nat.add_sub_cancel]; nlinarith
  have hper_p : ∀ p ∈ pairs,
      (Finset.univ.filter fun e : KHyperedge k n ↦ e p.1 = u ∧ e p.2 = v).card =
        (n - 2).descFactorial (k - 2) := fun ⟨r₁, r₂⟩ hp ↦ by
    have hr12 : r₁ ≠ r₂ := (Finset.mem_filter.mp hp).2
    let Sk := {s : Fin k // s ≠ r₁ ∧ s ≠ r₂}
    let Sn := {w : Fin n // w ≠ u ∧ w ≠ v}
    let eqv : {e : KHyperedge k n // e r₁ = u ∧ e r₂ = v} ≃ (Sk ↪ Sn) :=
      { toFun := fun ⟨e, h1, h2⟩ ↦
          ⟨fun s ↦ ⟨e s.1, fun h ↦ s.2.1 (e.injective (h.trans h1.symm)),
              fun h ↦ s.2.2 (e.injective (h.trans h2.symm))⟩,
           fun s₁ s₂ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))⟩
        invFun := fun f ↦
          ⟨⟨fun s ↦ if hs1 : s = r₁ then u else if hs2 : s = r₂ then v else (f ⟨s, hs1, hs2⟩).1,
            fun s₁ s₂ h ↦ by
              by_cases a1 : s₁ = r₁ <;> by_cases b1 : s₂ = r₁
              · exact a1.trans b1.symm
              · by_cases b2 : s₂ = r₂
                · simp only [a1, b2, hr12.symm, ↓reduceDIte] at h; exact (huv h).elim
                · simp only [a1, b1, b2, ↓reduceDIte] at h
                  exact absurd h.symm (f ⟨s₂, b1, b2⟩).2.1
              · by_cases a2 : s₁ = r₂
                · simp only [a2, b1, hr12.symm, ↓reduceDIte] at h; exact (huv h.symm).elim
                · simp only [a1, a2, b1, ↓reduceDIte] at h
                  exact absurd h (f ⟨s₁, a1, a2⟩).2.1
              · by_cases a2 : s₁ = r₂ <;> by_cases b2 : s₂ = r₂
                · exact a2.trans b2.symm
                · simp only [a2, b1, b2, hr12.symm, ↓reduceDIte] at h
                  exact ((f ⟨s₂, b1, b2⟩).2.2 h.symm).elim
                · simp only [a1, a2, b2, hr12.symm, ↓reduceDIte] at h
                  exact ((f ⟨s₁, a1, a2⟩).2.2 h).elim
                · simp only [a1, a2, b1, b2, ↓reduceDIte] at h
                  exact congrArg Subtype.val (f.injective (Subtype.ext h))⟩,
           by simp [hr12.symm]⟩
        left_inv := fun ⟨e, h1, h2⟩ ↦ Subtype.ext <| Function.Embedding.ext fun s ↦ by
          change (if hs1 : s = r₁ then u else if hs2 : s = r₂ then v else e s) = e s
          split_ifs with hs1 hs2
          · exact hs1 ▸ h1.symm
          · exact hs2 ▸ h2.symm
          · rfl
        right_inv := fun f ↦ Function.Embedding.ext fun s ↦ Subtype.ext (by simp [s.2.1, s.2.2]) }
    have hcard_Sk : Fintype.card Sk = k - 2 := by
      have hc : (Finset.univ.filter fun s : Fin k ↦ s ≠ r₁ ∧ s ≠ r₂) =
          (Finset.univ.erase r₁).erase r₂ := by ext s; simp [and_comm]
      rw [Fintype.card_subtype, hc, Finset.card_erase_of_mem (by simp [hr12.symm]),
        Finset.card_erase_of_mem (by simp), Finset.card_univ, Fintype.card_fin]; omega
    have hcard_Sn : Fintype.card Sn = n - 2 := by
      have hc : (Finset.univ.filter fun w : Fin n ↦ w ≠ u ∧ w ≠ v) =
          (Finset.univ.erase u).erase v := by ext w; simp [and_comm]
      rw [Fintype.card_subtype, hc, Finset.card_erase_of_mem (by simp [huv.symm]),
        Finset.card_erase_of_mem (by simp), Finset.card_univ, Fintype.card_fin]; omega
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_embedding_eq,
      hcard_Sk, hcard_Sn]
  have hdisj : (pairs : Set (Fin k × Fin k)).PairwiseDisjoint
      (fun p ↦ Finset.univ.filter fun e : KHyperedge k n ↦ e p.1 = u ∧ e p.2 = v) :=
    fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦ hne <| Prod.ext
      (e.injective ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
      (e.injective ((Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm))
  have hunion : (Finset.univ.filter fun e : KHyperedge k n ↦ u ∈ edgeSet e ∧ v ∈ edgeSet e) =
      pairs.biUnion (fun p ↦ Finset.univ.filter fun e ↦ e p.1 = u ∧ e p.2 = v) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeSet_iff,
      Finset.mem_biUnion, pairs, Prod.exists]
    refine ⟨fun ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩⟩ ↦ ⟨r₁, r₂, fun h ↦ huv (h1 ▸ h ▸ h2), h1, h2⟩,
      fun ⟨r₁, r₂, _, h1, h2⟩ ↦ ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩⟩⟩
  have hdesc2 : n.descFactorial k = n * (n - 1) * (n - 2).descFactorial (k - 2) := by
    rw [descFactorial_eq_mul_pred n k (by omega),
      descFactorial_eq_mul_pred (n - 1) (k - 1) (by omega)]
    simp only [Nat.sub_sub, mul_assoc]
  have hmul : (Finset.univ.filter fun e : KHyperedge k n ↦ u ∈ edgeSet e ∧ v ∈ edgeSet e).card *
      (2 * Nat.choose n 2) = (2 * Nat.choose k 2) * Fintype.card (KHyperedge k n) := by
    rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hper_p, Finset.sum_const,
      smul_eq_mul, hpairs_card, hcard_tot, hdesc2,
      show 2 * Nat.choose n 2 = n * (n - 1) by rw [Nat.choose_two_right, mul_comm,
        Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd],
      show 2 * Nat.choose k 2 = k * (k - 1) by rw [Nat.choose_two_right, mul_comm,
        Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]]
    ring
  have hreal : ((Finset.univ.filter fun e : KHyperedge k n ↦
      u ∈ edgeSet e ∧ v ∈ edgeSet e).card : ℝ) * (2 * (Nat.choose n 2 : ℝ)) =
      (2 * (Nat.choose k 2 : ℝ)) * (Fintype.card (KHyperedge k n) : ℝ) := by exact_mod_cast hmul
  rw [div_eq_div_iff htot_pos.ne' (Nat.cast_pos.mpr hcn2_pos).ne']
  linarith

/-- Uniform product coordinate independence helper: for any injective sequence `idx : Fin ℓ ↪ Fin m`
and coordinate predicates `P : Fin ℓ → KHyperedge k n → Prop`, the uniform probability that
`∀ i, P i (G (idx i))` equals the product of single-edge probabilities. -/
lemma prod_coord_prob_eq {k n m ℓ : ℕ} (hkn : k ≤ n) (idx : Fin ℓ ↪ Fin m)
    (P : Fin ℓ → KHyperedge k n → Prop) [∀ i, DecidablePred (P i)] :
    (∑ G ∈ Finset.univ.filter (fun G : KHypergraph k n m ↦ ∀ i : Fin ℓ, P i (G (idx i))),
        ((randomHypergraphPMF k n m hkn) G).toReal) =
      ∏ i : Fin ℓ,
        ((Finset.univ.filter (P i)).card : ℝ) / (Fintype.card (KHyperedge k n) : ℝ) := by
  classical
  let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  let S : Finset (Fin m) := Finset.univ.map idx
  let eqv : KHypergraph k n m ≃ ((Fin ℓ → KHyperedge k n) × ({j : Fin m // j ∉ S} →
      KHyperedge k n)) :=
    { toFun := fun G ↦ (fun i ↦ G (idx i), fun j ↦ G j.1)
      invFun := fun ⟨a, b⟩ j ↦
        if hj : j ∈ S then a (Classical.choose (Finset.mem_map.mp hj)) else b ⟨j, hj⟩
      left_inv := fun G ↦ funext fun j ↦ by
        by_cases hj : j ∈ S
        · have hspec := (Classical.choose_spec (Finset.mem_map.mp hj)).2
          simp only [hj, ↓reduceDIte]; exact congrArg G hspec
        · simp only [hj, ↓reduceDIte]
      right_inv := fun ⟨a, b⟩ ↦ by
        ext i
        · have hi : idx i ∈ S := Finset.mem_map_of_mem idx (Finset.mem_univ i)
          have hch : Classical.choose (Finset.mem_map.mp hi) = i :=
            idx.injective (Classical.choose_spec (Finset.mem_map.mp hi)).2
          simp only [hi, ↓reduceDIte, hch]
        · simp only [i.2, ↓reduceDIte] }
  have hcard_filt : (Finset.univ.filter fun G : KHypergraph k n m ↦
        ∀ i : Fin ℓ, P i (G (idx i))).card =
      (∏ i : Fin ℓ, (Finset.univ.filter (P i)).card) *
        Fintype.card ({j : Fin m // j ∉ S} → KHyperedge k n) := by
    have hpi : Fintype.card {a : Fin ℓ → KHyperedge k n // ∀ i, P i (a i)} =
        ∏ i : Fin ℓ, (Finset.univ.filter (P i)).card := by
      rw [Fintype.card_subtype]
      have heq : (Finset.univ.filter fun a : Fin ℓ → KHyperedge k n ↦ ∀ i, P i (a i)) =
          Fintype.piFinset (fun i ↦ Finset.univ.filter (P i)) := by
        ext a; simp [Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
    rw [← Fintype.card_subtype, ← hpi, ← Fintype.card_prod]
    exact Fintype.card_congr
      { toFun := fun ⟨G, hG⟩ ↦ (⟨(eqv G).1, hG⟩, (eqv G).2)
        invFun := fun ⟨a, b⟩ ↦ ⟨eqv.symm (a.1, b), by
          intro i
          have h := congrFun (congrArg Prod.fst (eqv.apply_symm_apply (a.1, b))) i
          change eqv.symm (a.1, b) (idx i) = a.1 i at h; rw [h]; exact a.2 i⟩
        left_inv := fun ⟨G, _⟩ ↦ Subtype.ext (eqv.symm_apply_apply G)
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext
          (Subtype.ext (funext fun i ↦
            congrFun (congrArg Prod.fst (eqv.apply_symm_apply (a.1, b))) i))
          (funext fun j ↦
            congrFun (congrArg Prod.snd (eqv.apply_symm_apply (a.1, b))) j) }
  have hcard_tot : Fintype.card (KHypergraph k n m) =
      (Fintype.card (KHyperedge k n)) ^ ℓ *
        Fintype.card ({j : Fin m // j ∉ S} → KHyperedge k n) := by
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hrest_ne : (Fintype.card ({j : Fin m // j ∉ S} → KHyperedge k n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [randomHypergraphPMF_apply_toReal, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  rw [hcard_filt, hcard_tot, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hrest_ne,
    Nat.cast_prod, Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **Proposition 5.1** (`\label{prop:edge-connects-vertices}`, `files/05-hypergraphs.tex:8–10`):
for `2 ≤ k ≤ n`, every hyperedge index `j ∈ Fin m`, and distinct vertices `u ≠ v ∈ Fin n`,
`Pr_{G ~ 𝒢_{k, m}(n)}[u ∈ e(j) ∧ v ∈ e(j)] = k.choose 2 / n.choose 2`. -/
theorem edge_contains_pair_prob {k n m : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (j : Fin m)
    {u v : Fin n} (huv : u ≠ v) :
    (∑ G ∈ Finset.univ.filter
        (fun G : KHypergraph k n m ↦ u ∈ edgeSet (G j) ∧ v ∈ edgeSet (G j)),
      ((randomHypergraphPMF k n m hkn) G).toReal) =
      (Nat.choose k 2 : ℝ) / (Nat.choose n 2 : ℝ) := by
  classical
  let idx : Fin 1 ↪ Fin m := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
  have h := prod_coord_prob_eq hkn idx (fun _ e ↦ u ∈ edgeSet e ∧ v ∈ edgeSet e)
  simp only [Fin.forall_fin_one, Fin.prod_univ_one] at h
  rw [← single_edge_pair_prob hk hkn huv]; exact h

/-- Extract an alternating vertex-edge simple cycle of length `ℓ ≥ 2` from any cycle in the
bipartite incidence graph `B_G`. -/
private lemma exists_alternating_cycle_of_not_cycleFree {k n m : ℕ} {G : KHypergraph k n m}
    (hnot : ¬ IsCycleFree G) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ℓ ≤ n ∧ ℓ ≤ m ∧
      ∃ (v : Fin ℓ ↪ Fin n) (j : Fin ℓ ↪ Fin m),
        ∀ i : Fin ℓ,
          v i ∈ edgeSet (G (j i)) ∧
          v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ ∈ edgeSet (G (j
            i)) := by
  unfold IsCycleFree SimpleGraph.IsAcyclic at hnot
  push Not at hnot
  obtain ⟨a₀, p₀, hp₀⟩ := hnot
  -- Rotate the cycle by one vertex if `a₀` is a right vertex so it starts at a left vertex `u₀`.
  have hex_inl : ∃ (u₀ : Fin n) (p : (incidenceGraph G).Walk (Sum.inl u₀) (Sum.inl u₀)),
      p.IsCycle := by
    cases a₀ with
    | inl u₀ => exact ⟨u₀, p₀, hp₀⟩
    | inr j₀ =>
      have hne : ¬ p₀.Nil := hp₀.not_nil
      cases p₀ with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hne
      | cons hadj rest =>
        rename_i b
        cases b with
        | inr j₁ => exact absurd hadj (incidenceGraph_not_adj_inr G j₀ j₁)
        | inl u₀ =>
          have hmem : Sum.inl u₀ ∈ (SimpleGraph.Walk.cons hadj rest).support :=
            List.mem_cons_of_mem _ rest.start_mem_support
          exact ⟨u₀, _, hp₀.rotate hmem⟩
  obtain ⟨u₀, p, hp⟩ := hex_inl
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  -- Parity of vertices along any walk in `incidenceGraph G` starting at `Sum.inl u₀`.
  have halt : ∀ {b} (w : (incidenceGraph G).Walk (Sum.inl u₀) b) (t : ℕ), t ≤ w.length →
      (Even t → ∃ u : Fin n, w.getVert t = Sum.inl u) ∧
      (Odd t → ∃ j : Fin m, w.getVert t = Sum.inr j) := by
    intro b w t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ ↦ ⟨u₀, SimpleGraph.Walk.getVert_zero w⟩,
        fun h ↦ by obtain ⟨r, hr⟩ := h; omega⟩
    | succ t ih =>
      intro ht
      have hadj_t : (incidenceGraph G).Adj (w.getVert t) (w.getVert (t + 1)) :=
        w.adj_getVert_succ (by omega)
      obtain ⟨he, ho⟩ := ih (by omega)
      refine ⟨fun hEv ↦ ?_, fun hOd ↦ ?_⟩
      · have hOd_t : Odd t := by obtain ⟨r, hr⟩ := hEv; exact ⟨r - 1, by omega⟩
        obtain ⟨j, hj⟩ := ho hOd_t
        rw [hj] at hadj_t
        cases hnext : w.getVert (t + 1) with
        | inl u => exact ⟨u, rfl⟩
        | inr j' => rw [hnext] at hadj_t; exact absurd hadj_t (incidenceGraph_not_adj_inr G j j')
      · have hEv_t : Even t := by obtain ⟨r, hr⟩ := hOd; exact ⟨r, by omega⟩
        obtain ⟨u, hu⟩ := he hEv_t
        rw [hu] at hadj_t
        cases hnext : w.getVert (t + 1) with
        | inr j => exact ⟨j, rfl⟩
        | inl u' =>
          rw [hnext] at hadj_t
          exact absurd hadj_t (incidenceGraph_not_adj_inl G u u')
  have heven_len : Even p.length := by
    by_contra hne
    have hodd : Odd p.length := Nat.not_even_iff_odd.mp hne
    obtain ⟨j, hj⟩ := (halt p p.length le_rfl).2 hodd
    rw [SimpleGraph.Walk.getVert_length] at hj
    cases hj
  obtain ⟨ℓ, hℓ_eq⟩ := heven_len
  have hℓ2 : 2 ≤ ℓ := by omega
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hget_inj : ∀ {s t : ℕ}, 1 ≤ s → s ≤ p.length → 1 ≤ t → t ≤ p.length →
      p.getVert s = p.getVert t → s = t := fun {s t} hs1 hs2 ht1 ht2 hEq ↦ by
    have hlen_supp : p.support.length = p.length + 1 := p.length_support
    have hlen_tail : p.support.tail.length = p.length := by simp [hlen_supp]
    have hgs : p.support.tail[s - 1]'(by omega) = p.getVert s := by
      rw [List.getElem_tail, p.getVert_eq_support_getElem hs2]; congr 1; omega
    have hgt : p.support.tail[t - 1]'(by omega) = p.getVert t := by
      rw [List.getElem_tail, p.getVert_eq_support_getElem ht2]; congr 1; omega
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (hgs.trans (hEq.trans hgt.symm))
    omega
  let vFun (i : Fin ℓ) : Fin n :=
    Classical.choose ((halt p (2 * i.val) (by omega)).1 ⟨i.val, by ring⟩)
  have hv_spec : ∀ i : Fin ℓ, p.getVert (2 * i.val) = Sum.inl (vFun i) := fun i ↦
    Classical.choose_spec ((halt p (2 * i.val) (by omega)).1 ⟨i.val, by ring⟩)
  let jFun (i : Fin ℓ) : Fin m :=
    Classical.choose ((halt p (2 * i.val + 1) (by omega)).2 ⟨i.val, rfl⟩)
  have hj_spec : ∀ i : Fin ℓ, p.getVert (2 * i.val + 1) = Sum.inr (jFun i) := fun i ↦
    Classical.choose_spec ((halt p (2 * i.val + 1) (by omega)).2 ⟨i.val, rfl⟩)
  have hv_inj : Function.Injective vFun := fun i₁ i₂ hEq ↦ Fin.ext <| by
    let s₁ := if i₁.val = 0 then p.length else 2 * i₁.val
    let s₂ := if i₂.val = 0 then p.length else 2 * i₂.val
    have hgs : ∀ i : Fin ℓ,
        p.getVert (if i.val = 0 then p.length else 2 * i.val) = Sum.inl (vFun i) := fun i ↦ by
      split_ifs with h0
      · rw [SimpleGraph.Walk.getVert_length]
        have h := hv_spec i; rw [h0, mul_zero, SimpleGraph.Walk.getVert_zero] at h; exact h
      · exact hv_spec i
    have hs_eq : s₁ = s₂ := hget_inj (by dsimp [s₁]; split_ifs <;> omega)
      (by dsimp [s₁]; split_ifs <;> omega) (by dsimp [s₂]; split_ifs <;> omega)
      (by dsimp [s₂]; split_ifs <;> omega) ((hgs i₁).trans (hEq ▸ (hgs i₂).symm))
    dsimp [s₁, s₂] at hs_eq
    have := i₁.isLt; have := i₂.isLt
    split_ifs at hs_eq <;> omega
  have hj_inj : Function.Injective jFun := fun i₁ i₂ hEq ↦ Fin.ext <| by
    have := hget_inj (s := 2 * i₁.val + 1) (t := 2 * i₂.val + 1)
      (by omega) (by omega) (by omega) (by omega)
      ((hj_spec i₁).trans (hEq ▸ (hj_spec i₂).symm))
    omega
  let vEmb : Fin ℓ ↪ Fin n := ⟨vFun, hv_inj⟩
  let jEmb : Fin ℓ ↪ Fin m := ⟨jFun, hj_inj⟩
  have hℓn : ℓ ≤ n := by simpa using Fintype.card_le_of_embedding vEmb
  have hℓm : ℓ ≤ m := by simpa using Fintype.card_le_of_embedding jEmb
  refine ⟨ℓ, hℓ2, hℓn, hℓm, vEmb, jEmb, fun i ↦ ⟨?_, ?_⟩⟩
  · have hadj1 := SimpleGraph.Walk.adj_getVert_succ p (i := 2 * i.val) (by omega)
    rw [hv_spec i, hj_spec i] at hadj1
    exact (mem_edgeSet_iff _ _).mpr ((incidenceGraph_adj_inl_inr G _ _).mp hadj1)
  · have hadj2 := SimpleGraph.Walk.adj_getVert_succ p (i := 2 * i.val + 1) (by omega)
    rw [hj_spec i] at hadj2
    by_cases hlast : i.val + 1 = ℓ
    · have hlen2 : 2 * i.val + 1 + 1 = p.length := by omega
      have hmod : (i.val + 1) % ℓ = 0 := by rw [hlast, Nat.mod_self]
      have hv0 : p.getVert p.length = Sum.inl (vFun ⟨0, by omega⟩) := by
        rw [SimpleGraph.Walk.getVert_length, ← SimpleGraph.Walk.getVert_zero p]
        exact hv_spec ⟨0, by omega⟩
      rw [hlen2, hv0] at hadj2
      rw [incidenceGraph_adj_inr_inl, ← mem_edgeSet_iff] at hadj2
      have hfeq : (⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ : Fin ℓ) =
        ⟨0, by omega⟩ := Fin.ext hmod
      rwa [hfeq]
    · have hlt : i.val + 1 < ℓ := by omega
      have hmod : (i.val + 1) % ℓ = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hvs := hv_spec ⟨i.val + 1, hlt⟩
      simp only [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by ring] at hvs
      rw [hvs] at hadj2
      rw [incidenceGraph_adj_inr_inl, ← mem_edgeSet_iff] at hadj2
      have hfeq : (⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ : Fin ℓ) =
        ⟨i.val + 1, hlt⟩ := Fin.ext hmod
      rwa [hfeq]

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s.biUnion t, f a) ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith [ih, Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ ↦ hf a]

/-- **Lemma 4.3** (`\label{lemma:cycle-ub}`, `files/04-lb-proof.tex:52–54`; proved in
`files/05-hypergraphs.tex:16–20`): for every `k ≥ 2`, there exist `c_cf > 0` (`c_cf = 2 * k ^ 4`)
and `α₀ ∈ (0, 1)` (`α₀ = 1 / (2 * k ^ 2)`) such that for all `n ≥ k` and `α ∈ (0, α₀)`, letting
`m = ⌊α * n⌋₊`, `Pr_{G ~ 𝒢_{k, α}(n)}[¬ IsCycleFree G] ≤ c_cf * α ^ 2`. -/
theorem not_cycleFree_prob_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ c_cf : ℝ, 0 < c_cf ∧ ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (n : ℕ) (hkn : k ≤ n) (α : ℝ), α ∈ Set.Ioo (0 : ℝ) α₀ →
        (((randomHypergraphPMF k n ⌊α * (n : ℝ)⌋₊ hkn).toOuterMeasure
          {G | ¬ IsCycleFree G}).toReal) ≤ c_cf * α ^ 2 := by
  classical
  simp_rw [pmf_toOuterMeasure_eq_sum_filter]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  refine ⟨2 * (k : ℝ) ^ 4, by positivity, 1 / (2 * (k : ℝ) ^ 2),
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩,
    fun n hkn α hα ↦ ?_⟩
  set m : ℕ := ⌊α * (n : ℝ)⌋₊
  let D := randomHypergraphPMF k n m hkn
  have hn2 : 2 ≤ n := hk.trans hkn
  have hpair_le : (Nat.choose k 2 : ℝ) / (Nat.choose n 2 : ℝ) ≤ ((k : ℝ) / (n : ℝ)) ^ 2 := by
    have hcn : (0 : ℝ) < Nat.choose n 2 := Nat.cast_pos.mpr (Nat.choose_pos hn2)
    have hnr : (0 : ℝ) < n := by positivity
    rw [div_pow, div_le_div_iff₀ hcn (sq_pos_of_pos hnr)]
    have hck_eq : 2 * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have h : 2 * Nat.choose k 2 = k * (k - 1) := by rw [Nat.choose_two_right, mul_comm,
        Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
      have hr : (2 * (Nat.choose k 2 : ℝ)) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h
      rw [hr, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hcn_eq : 2 * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h : 2 * Nat.choose n 2 = n * (n - 1) := by rw [Nat.choose_two_right, mul_comm,
        Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
      have hr : (2 * (Nat.choose n 2 : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
      rw [hr, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hknr : (k : ℝ) ≤ n := by exact_mod_cast hkn
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))
      (sub_nonneg.mpr hknr)]
  let cycAt (ℓ : ℕ) : Finset (KHypergraph k n m) :=
    Finset.univ.filter fun G ↦
      ∃ (v : Fin ℓ ↪ Fin n) (j : Fin ℓ ↪ Fin m),
        ∀ i : Fin ℓ,
          v i ∈ edgeSet (G (j i)) ∧
          v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (max 1 ℓ |> fun _ ↦
            lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_of_lt i.isLt))⟩ ∈ edgeSet (G (j i))
  have hsub : Finset.univ.filter (fun G : KHypergraph k n m ↦ ¬ IsCycleFree G) ⊆
      (Finset.Icc 2 n).biUnion cycAt := fun G hG ↦ by
    obtain ⟨ℓ, hℓ2, hℓn, _, v, j, hvj⟩ :=
      exists_alternating_cycle_of_not_cycleFree (Finset.mem_filter.mp hG).2
    exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ2, hℓn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, j, hvj⟩⟩
  have hper_ℓ : ∀ ℓ ∈ Finset.Icc 2 n,
      (∑ G ∈ cycAt ℓ, (D G).toReal) ≤ ((k : ℝ) ^ 2 * α) ^ ℓ := fun ℓ hℓ ↦ by
    have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    let evt (p : (Fin ℓ ↪ Fin n) × (Fin ℓ ↪ Fin m)) : Finset (KHypergraph k n m) :=
      Finset.univ.filter fun G ↦
        ∀ i : Fin ℓ,
          p.1 i ∈ edgeSet (G (p.2 i)) ∧
          p.1 ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ ∈ edgeSet (G (p.2 i))
    have hcyc_sub : cycAt ℓ ⊆ Finset.univ.biUnion evt := fun G hG ↦ by
      obtain ⟨v, j, hvj⟩ := (Finset.mem_filter.mp hG).2
      exact Finset.mem_biUnion.mpr ⟨(v, j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩⟩
    have hevt_le : ∀ p : (Fin ℓ ↪ Fin n) × (Fin ℓ ↪ Fin m),
        (∑ G ∈ evt p, (D G).toReal) ≤ ((k : ℝ) / (n : ℝ)) ^ (2 * ℓ) := fun ⟨v, j⟩ ↦ by
      rw [show (∑ G ∈ evt (v, j), (D G).toReal) = _ from prod_coord_prob_eq hkn j
        (fun i e ↦ v i ∈ edgeSet e ∧ v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ ∈ edgeSet e)]
      have hfactor : ∀ i : Fin ℓ,
          ((Finset.univ.filter fun e : KHyperedge k n ↦
              v i ∈ edgeSet e ∧
              v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ ∈ edgeSet e).card : ℝ) /
            (Fintype.card (KHyperedge k n) : ℝ) ≤ ((k : ℝ) / (n : ℝ)) ^ 2 := fun i ↦ by
        have hne : v i ≠ v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := fun hEq ↦ by
          have hval : i.val = (i.val + 1) % ℓ := congrArg Fin.val (v.injective hEq)
          by_cases hlast : i.val + 1 = ℓ
          · rw [hlast, Nat.mod_self] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
        rw [single_edge_pair_prob hk hkn hne]
        exact hpair_le
      refine (show _ ≤ ∏ _i : Fin ℓ, ((k : ℝ) / (n : ℝ)) ^ 2 by
        gcongr with i; exact hfactor i).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hcount : (Fintype.card ((Fin ℓ ↪ Fin n) × (Fin ℓ ↪ Fin m)) : ℝ) ≤
        (n : ℝ) ^ ℓ * (α * (n : ℝ)) ^ ℓ := by
      have hnat : Fintype.card ((Fin ℓ ↪ Fin n) × (Fin ℓ ↪ Fin m)) ≤ n ^ ℓ * m ^ ℓ := by
        simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin]
        exact Nat.mul_le_mul (Nat.descFactorial_le_pow n ℓ) (Nat.descFactorial_le_pow m ℓ)
      have hm_le : (m : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (mul_nonneg hα.1.le (Nat.cast_nonneg n))
      calc (Fintype.card ((Fin ℓ ↪ Fin n) × (Fin ℓ ↪ Fin m)) : ℝ)
          ≤ (n : ℝ) ^ ℓ * (m : ℝ) ^ ℓ := by exact_mod_cast hnat
        _ ≤ (n : ℝ) ^ ℓ * (α * (n : ℝ)) ^ ℓ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le ℓ) (by positivity)
    have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ∑ G ∈ cycAt ℓ, (D G).toReal
        ≤ ∑ p : (Fin ℓ ↪ Fin n) × (Fin ℓ ↪ Fin m), ∑ G ∈ evt p, (D G).toReal :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcyc_sub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
            (sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg)
      _ ≤ ∑ _p : (Fin ℓ ↪ Fin n) × (Fin ℓ ↪ Fin m), ((k : ℝ) / (n : ℝ)) ^ (2 * ℓ) :=
          Finset.sum_le_sum fun p _ ↦ hevt_le p
      _ = (Fintype.card ((Fin ℓ ↪ Fin n) × (Fin ℓ ↪ Fin m)) : ℝ) *
            ((k : ℝ) / (n : ℝ)) ^ (2 * ℓ) := by simp
      _ ≤ ((n : ℝ) ^ ℓ * (α * (n : ℝ)) ^ ℓ) * ((k : ℝ) / (n : ℝ)) ^ (2 * ℓ) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = ((k : ℝ) ^ 2 * α) ^ ℓ := by
          have hnℓ : (n : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hnr_ne
          rw [mul_pow, div_pow, pow_mul (k : ℝ) 2 ℓ, pow_mul (n : ℝ) 2 ℓ, sq (n : ℝ),
            mul_pow (n : ℝ) (n : ℝ) ℓ]
          field_simp [hnℓ]; ring
  let x : ℝ := (k : ℝ) ^ 2 * α
  have hx_pos : 0 < x := mul_pos (by positivity) hα.1
  have hx_lt : x < 1 / 2 := by
    have h := mul_lt_mul_of_pos_left hα.2 (show (0 : ℝ) < (k : ℝ) ^ 2 by positivity)
    dsimp [x]; field_simp at h; linarith
  have hgeom : ∑ ℓ ∈ Finset.Icc 2 n, x ^ ℓ ≤ 2 * x ^ 2 := by
    have htel : (1 - x) * ∑ ℓ ∈ Finset.Icc 2 n, x ^ ℓ ≤ x ^ 2 := by
      let emb : ℕ ↪ ℕ := ⟨fun i ↦ i + 2, fun _ _ h ↦ Nat.add_right_cancel h⟩
      have heq : Finset.Icc 2 n = (Finset.range (n - 1)).map emb := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨ℓ - 2, by omega, by change ℓ - 2 + 2 = ℓ; omega⟩,
          fun ⟨i, _, h⟩ ↦ by change i + 2 = ℓ at h; omega⟩
      have hpow : ∑ i ∈ Finset.range (n - 1), x ^ emb i =
          (∑ i ∈ Finset.range (n - 1), x ^ i) * x ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ pow_add x i 2
      rw [heq, Finset.sum_map, hpow, ← mul_assoc]
      have hgs := mul_neg_geom_sum x (n - 1)
      have h1 : (1 - x) * ∑ i ∈ Finset.range (n - 1), x ^ i = 1 - x ^ (n - 1) := by linarith
      rw [h1]
      nlinarith [pow_nonneg hx_pos.le (n - 1), sq_nonneg x]
    nlinarith [htel, Finset.sum_nonneg (s := Finset.Icc 2 n) fun ℓ _ ↦ pow_nonneg hx_pos.le ℓ]
  calc ∑ G ∈ Finset.univ.filter (fun G ↦ ¬ IsCycleFree G), (D G).toReal
      ≤ ∑ ℓ ∈ Finset.Icc 2 n, ∑ G ∈ cycAt ℓ, (D G).toReal :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
          (sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg)
    _ ≤ ∑ ℓ ∈ Finset.Icc 2 n, x ^ ℓ := Finset.sum_le_sum hper_ℓ
    _ ≤ 2 * x ^ 2 := hgeom
    _ = 2 * (k : ℝ) ^ 4 * α ^ 2 := by dsimp [x]; ring

end CycleAnalysis

/-! ### Section 5.2: Connected-Component Partitions, `S_valid`, and `h_{k, α}(ℓ, n)` -/

section ComponentPartitions

/-- Left vertices of `B_G` lying in the connected component of left vertex `u : Fin n`. -/
def leftComp {k n m : ℕ} (G : KHypergraph k n m) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ (incidenceGraph G).Reachable (Sum.inl u) (Sum.inl v)

/-- Right vertices (hyperedge indices) of `B_G` lying in the connected component of `u : Fin n`. -/
def rightComp {k n m : ℕ} (G : KHypergraph k n m) (u : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ (incidenceGraph G).Reachable (Sum.inl u) (Sum.inr j)

/-- `R`-type of the connected component of `B_G` containing left vertex `u`
(`files/05-hypergraphs.tex:47`). -/
def compRType {k n m : ℕ} (G : KHypergraph k n m) (u : Fin n) : ℕ :=
  (rightComp G u).card

lemma mem_leftComp_iff {k n m : ℕ} (G : KHypergraph k n m) (u v : Fin n) :
    v ∈ leftComp G u ↔ (incidenceGraph G).Reachable (Sum.inl u) (Sum.inl v) := by
  classical simp [leftComp]

lemma mem_rightComp_iff {k n m : ℕ} (G : KHypergraph k n m) (u : Fin n) (j : Fin m) :
    j ∈ rightComp G u ↔ (incidenceGraph G).Reachable (Sum.inl u) (Sum.inr j) := by
  classical simp [rightComp]

lemma compRType_eq_card {k n m : ℕ} (G : KHypergraph k n m) (u : Fin n) :
    compRType G u = (rightComp G u).card := by rfl

@[simp]
lemma mem_leftComp_self {k n m : ℕ} (G : KHypergraph k n m) (u : Fin n) :
    u ∈ leftComp G u := by
  classical simp [leftComp]

lemma leftComp_eq_of_mem {k n m : ℕ} (G : KHypergraph k n m) {u v : Fin n}
    (hv : v ∈ leftComp G u) : leftComp G v = leftComp G u := by
  classical
  have huv : (incidenceGraph G).Reachable (Sum.inl u) (Sum.inl v) := (Finset.mem_filter.mp hv).2
  ext w; simp only [leftComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hvw ↦ huv.trans hvw, fun huw ↦ huv.symm.trans huw⟩

lemma rightComp_eq_of_mem {k n m : ℕ} (G : KHypergraph k n m) {u v : Fin n}
    (hv : v ∈ leftComp G u) : rightComp G v = rightComp G u := by
  classical
  have huv : (incidenceGraph G).Reachable (Sum.inl u) (Sum.inl v) := (Finset.mem_filter.mp hv).2
  ext j; simp only [rightComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hvj ↦ huv.trans hvj, fun huj ↦ huv.symm.trans huj⟩

lemma leftComp_disjoint_of_not_mem {k n m : ℕ} (G : KHypergraph k n m) {u v : Fin n}
    (hv : v ∉ leftComp G u) : Disjoint (leftComp G u) (leftComp G v) := by
  classical
  refine Finset.disjoint_left.mpr fun w hwu hwv ↦ hv ?_
  simp only [leftComp, Finset.mem_filter, Finset.mem_univ, true_and] at hwu hwv ⊢
  exact hwu.trans hwv.symm

lemma rightComp_disjoint_of_not_mem {k n m : ℕ} (G : KHypergraph k n m) {u v : Fin n}
    (hv : v ∉ leftComp G u) : Disjoint (rightComp G u) (rightComp G v) := by
  classical
  refine Finset.disjoint_left.mpr fun j hju hjv ↦ hv ?_
  simp only [leftComp, rightComp, Finset.mem_filter, Finset.mem_univ, true_and] at hju hjv ⊢
  exact hju.trans hjv.symm

/-- Every vertex `v ∈ leftComp G u` distinct from `u` belongs to `edgeSet (G j)` for some
`j ∈ rightComp G u`. -/
lemma exists_rightComp_of_mem_leftComp_ne {k n m : ℕ} (G : KHypergraph k n m) {u v : Fin n}
    (hv : v ∈ leftComp G u) (huv : v ≠ u) :
    ∃ j ∈ rightComp G u, v ∈ edgeSet (G j) := by
  classical
  obtain ⟨w⟩ := (Finset.mem_filter.mp hv).2
  let wr := w.reverse
  cases wr with
  | nil => exact absurd rfl huv
  | @cons _ b _ hadj rest =>
    cases b with
    | inl w => exact absurd hadj (incidenceGraph_not_adj_inl G v w)
    | inr j =>
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨rest.reverse⟩⟩,
        (mem_edgeSet_iff _ _).mpr ((incidenceGraph_adj_inl_inr G v j).mp hadj)⟩

/-- When `compRType G u = 0`, `leftComp G u = {u}`; when `1 ≤ compRType G u`,
`(leftComp G u).card ≤ k * compRType G u` (`files/05-hypergraphs.tex:47, 95`). -/
lemma leftComp_eq_singleton_of_compRType_zero {k n m : ℕ} (G : KHypergraph k n m) {u : Fin n}
    (hr : compRType G u = 0) : leftComp G u = {u} := by
  ext v; simp only [Finset.mem_singleton]
  refine ⟨fun hv ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ mem_leftComp_self G u⟩
  obtain ⟨j, hj, _⟩ := exists_rightComp_of_mem_leftComp_ne G hv hne
  have : 0 < compRType G u := Finset.card_pos.mpr ⟨j, hj⟩
  omega

lemma card_leftComp_le_mul_compRType {k n m : ℕ} (G : KHypergraph k n m) {u : Fin n}
    (hr : 1 ≤ compRType G u) : (leftComp G u).card ≤ k * compRType G u := by
  have hsub : leftComp G u ⊆ (rightComp G u).biUnion (fun j ↦ edgeSet (G j)) := fun v hv ↦ by
    by_cases hvu : v = u
    · subst hvu
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hr
      classical
      obtain ⟨w⟩ := (Finset.mem_filter.mp hj₀).2
      cases w with
      | @cons _ b _ hadj rest =>
        cases b with
        | inl w => exact absurd hadj (incidenceGraph_not_adj_inl G v w)
        | inr j =>
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            SimpleGraph.Adj.reachable hadj⟩,
            (mem_edgeSet_iff _ _).mpr ((incidenceGraph_adj_inl_inr G v j).mp hadj)⟩
    · obtain ⟨j, hj, hvj⟩ := exists_rightComp_of_mem_leftComp_ne G hv hvu
      exact Finset.mem_biUnion.mpr ⟨j, hj, hvj⟩
  calc (leftComp G u).card
      ≤ ((rightComp G u).biUnion fun j ↦ edgeSet (G j)).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ rightComp G u, (edgeSet (G j)).card := Finset.card_biUnion_le
    _ = k * compRType G u := by simp [compRType, mul_comm]

/-- A list `parts = [U_1, ..., U_t]` is a **canonical partition** of `U ⊆ Fin n` if each `U_i` is a
subset of `U \ ⋃_{j < i} U_j` containing its least-numbered vertex, and `⋃_i U_i = U`
(`files/05-hypergraphs.tex:45`). -/
@[expose] def IsCanonicalPartition {n : ℕ} (U : Finset (Fin n)) : List (Finset (Fin n)) → Prop
  | [] => U = ∅
  | P :: rest => ∃ hU : U.Nonempty, P ⊆ U ∧ U.min' hU ∈ P ∧ IsCanonicalPartition (U \ P) rest

@[simp]
lemma isCanonicalPartition_nil_iff {n : ℕ} (U : Finset (Fin n)) :
    IsCanonicalPartition U [] ↔ U = ∅ := by rfl

lemma isCanonicalPartition_cons_iff {n : ℕ} (U P : Finset (Fin n)) (rest : List (Finset (Fin n))) :
    IsCanonicalPartition U (P :: rest) ↔
      ∃ hU : U.Nonempty, P ⊆ U ∧ U.min' hU ∈ P ∧ IsCanonicalPartition (U \ P) rest := by rfl

lemma IsCanonicalPartition.sum_card {n : ℕ} {U : Finset (Fin n)} {parts : List (Finset (Fin n))}
    (h : IsCanonicalPartition U parts) : (parts.map Finset.card).sum = U.card := by
  induction parts generalizing U with
  | nil => simp [IsCanonicalPartition] at h; simp [h]
  | cons P rest ih =>
    obtain ⟨_, hPU, _, hrest⟩ := h
    simp only [List.map_cons, List.sum_cons, ih hrest, Finset.card_sdiff_of_subset hPU]
    exact Nat.add_sub_of_le (Finset.card_le_card hPU)

lemma IsCanonicalPartition.nonempty_of_mem {n : ℕ} {U : Finset (Fin n)}
    {parts : List (Finset (Fin n))} (h : IsCanonicalPartition U parts) {P : Finset (Fin n)}
    (hP : P ∈ parts) : P.Nonempty := by
  induction parts generalizing U with
  | nil => cases hP
  | cons Q rest ih =>
    obtain ⟨hU, _, hmin, hrest⟩ := h
    rcases List.mem_cons.mp hP with rfl | hmem
    · exact ⟨U.min' hU, hmin⟩
    · exact ih hrest hmem

/-- **Canonical connected-component partition `cc(B_G, U)`** of `U ⊆ Fin n` induced by `B_G`
(`files/05-hypergraphs.tex:45`): iteratively peels off `U ∩ leftComp G (min U)`. -/
def ccPart {k n m : ℕ} (G : KHypergraph k n m) (U : Finset (Fin n)) : List (Finset (Fin n)) :=
  if hU : U.Nonempty then
    let P : Finset (Fin n) := U ∩ leftComp G (U.min' hU)
    have _hcard_lt : (U \ P).card < U.card :=
      Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_left
        ⟨U.min' hU, Finset.mem_inter.mpr ⟨Finset.min'_mem U hU, mem_leftComp_self G _⟩⟩)
    P :: ccPart G (U \ P)
  else []
termination_by U.card
decreasing_by exact _hcard_lt

lemma ccPart_empty {k n m : ℕ} (G : KHypergraph k n m) : ccPart G ∅ = [] := by
  rw [ccPart]; simp

lemma ccPart_of_nonempty {k n m : ℕ} (G : KHypergraph k n m) {U : Finset (Fin n)}
    (hU : U.Nonempty) :
    ccPart G U = (U ∩ leftComp G (U.min' hU)) :: ccPart G (U \ (U ∩ leftComp G (U.min' hU))) := by
  conv_lhs => rw [ccPart]
  simp [hU]

/-- `ccPart G U` is always a canonical partition of `U`. -/
lemma ccPart_isCanonicalPartition {k n m : ℕ} (G : KHypergraph k n m) (U : Finset (Fin n)) :
    IsCanonicalPartition U (ccPart G U) := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind c ih =>
    by_cases hU : U.Nonempty
    · rw [ccPart_of_nonempty G hU]
      let P := U ∩ leftComp G (U.min' hU)
      have hmin : U.min' hU ∈ P :=
        Finset.mem_inter.mpr ⟨Finset.min'_mem U hU, mem_leftComp_self G _⟩
      have hlt : (U \ P).card < c := hcard ▸
        Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_left ⟨_, hmin⟩)
      exact ⟨hU, Finset.inter_subset_left, hmin, ih _ hlt (U \ P) rfl⟩
    · have h0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      subst h0; rw [ccPart_empty]; rfl

/-- Every part of `ccPart G U` has the form `U ∩ leftComp G u` for some `u ∈ U`, and conversely
every `u ∈ U` belongs to `U ∩ leftComp G u ∈ ccPart G U`. -/
lemma mem_ccPart_iff {k n m : ℕ} (G : KHypergraph k n m) (U : Finset (Fin n))
    (P : Finset (Fin n)) :
    P ∈ ccPart G U ↔ ∃ u ∈ U, P = U ∩ leftComp G u := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind c ih =>
    by_cases hU : U.Nonempty
    · rw [ccPart_of_nonempty G hU, List.mem_cons]
      let u₀ := U.min' hU
      let P₀ := U ∩ leftComp G u₀
      have hlt : (U \ P₀).card < c := hcard ▸ Finset.card_lt_card
        (Finset.sdiff_ssubset Finset.inter_subset_left
          ⟨u₀, Finset.mem_inter.mpr ⟨Finset.min'_mem U hU, mem_leftComp_self G u₀⟩⟩)
      rw [ih _ hlt (U \ P₀) rfl]
      have hsdiff_inter : ∀ u ∈ U \ P₀, (U \ P₀) ∩ leftComp G u = U ∩ leftComp G u :=
        fun u hu ↦ by
          have hnot : u ∉ leftComp G u₀ := fun h ↦
            (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩)
          have hdisj := leftComp_disjoint_of_not_mem G hnot
          ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, P₀]
          exact ⟨fun ⟨⟨hwU, _⟩, hwu⟩ ↦ ⟨hwU, hwu⟩,
            fun ⟨hwU, hwu⟩ ↦ ⟨⟨hwU, fun ⟨_, hw0⟩ ↦ Finset.disjoint_left.mp hdisj hw0 hwu⟩, hwu⟩⟩
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact ⟨u₀, Finset.min'_mem U hU, rfl⟩
        · exact ⟨u, (Finset.mem_sdiff.mp hu).1, hsdiff_inter u hu⟩
      · rintro ⟨u, huU, rfl⟩
        by_cases hu0 : u ∈ leftComp G u₀
        · left; rw [leftComp_eq_of_mem G hu0]
        · right
          have hu' : u ∈ U \ P₀ :=
            Finset.mem_sdiff.mpr ⟨huU, fun h ↦ hu0 (Finset.mem_inter.mp h).2⟩
          exact ⟨u, hu', (hsdiff_inter u hu').symm⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU, ccPart_empty]

/-- A partition `(U_1, ..., U_t)` is **valid** if `|U_i| ≥ 2` for every part `U_i`
(`files/05-hypergraphs.tex:47`). -/
@[expose] def IsValidPartition {n : ℕ} (parts : List (Finset (Fin n))) : Prop :=
  ∀ P ∈ parts, 2 ≤ P.card

/-- Right vertices of `B_G` lying in the connected component(s) touching a subset `P ⊆ Fin n`. -/
def rightTouch {k n m : ℕ} (G : KHypergraph k n m) (P : Finset (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ u ∈ P, (incidenceGraph G).Reachable (Sum.inl u) (Sum.inr j)

/-- `R`-type of a component part `P ⊆ Fin n` in `B_G` (`files/05-hypergraphs.tex:47`). -/
def partRType {k n m : ℕ} (G : KHypergraph k n m) (P : Finset (Fin n)) : ℕ :=
  (rightTouch G P).card

lemma mem_rightTouch_iff {k n m : ℕ} (G : KHypergraph k n m) (P : Finset (Fin n)) (j : Fin m) :
    j ∈ rightTouch G P ↔ ∃ u ∈ P, (incidenceGraph G).Reachable (Sum.inl u) (Sum.inr j) := by
  classical simp [rightTouch]

lemma partRType_eq_card {k n m : ℕ} (G : KHypergraph k n m) (P : Finset (Fin n)) :
    partRType G P = (rightTouch G P).card := by rfl

lemma rightTouch_eq_rightComp {k n m : ℕ} (G : KHypergraph k n m) {P : Finset (Fin n)} {u : Fin n}
    (huP : u ∈ P) (hPsub : P ⊆ leftComp G u) : rightTouch G P = rightComp G u := by
  classical
  ext j; simp only [rightTouch, rightComp, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨v, hvP, hvj⟩ ↦ ((Finset.mem_filter.mp (hPsub hvP)).2).trans hvj,
    fun huj ↦ ⟨u, huP, huj⟩⟩

lemma partRType_eq_compRType {k n m : ℕ} (G : KHypergraph k n m) {P : Finset (Fin n)} {u : Fin n}
    (huP : u ∈ P) (hPsub : P ⊆ leftComp G u) : partRType G P = compRType G u :=
  congrArg Finset.card (rightTouch_eq_rightComp G huP hPsub)

/-- `parts` has `R`-type `rs = [r_1, ..., r_t]` in `B_G` (`files/05-hypergraphs.tex:47`). -/
def HasRType {k n m : ℕ} (G : KHypergraph k n m) (parts : List (Finset (Fin n))) (rs : List ℕ) :
    Prop :=
  parts.map (partRType G) = rs

/-- `cc(B_G, U)` has `R`-total-type `r` if `∑_{i=1}^t r_i = r` (`files/05-hypergraphs.tex:47`). -/
def HasRTotalType {k n m : ℕ} (G : KHypergraph k n m) (U : Finset (Fin n)) (r : ℕ) : Prop :=
  ((ccPart G U).map (partRType G)).sum = r

lemma hasRType_iff {k n m : ℕ} (G : KHypergraph k n m) (parts : List (Finset (Fin n)))
    (rs : List ℕ) : HasRType G parts rs ↔ parts.map (partRType G) = rs := by rfl

lemma hasRTotalType_iff {k n m : ℕ} (G : KHypergraph k n m) (U : Finset (Fin n)) (r : ℕ) :
    HasRTotalType G U r ↔ ((ccPart G U).map (partRType G)).sum = r := by rfl

/-- The `R`-total-type of `cc(B_G, U)` equals the exact cardinality of `rightTouch G U`. -/
lemma sum_partRType_ccPart_eq_card_rightTouch {k n m : ℕ} (G : KHypergraph k n m)
    (U : Finset (Fin n)) :
    ((ccPart G U).map (partRType G)).sum = (rightTouch G U).card := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind c ih =>
    by_cases hU : U.Nonempty
    · rw [ccPart_of_nonempty G hU, List.map_cons, List.sum_cons]
      let u₀ := U.min' hU
      let P₀ := U ∩ leftComp G u₀
      have hu₀P : u₀ ∈ P₀ :=
        Finset.mem_inter.mpr ⟨Finset.min'_mem U hU, mem_leftComp_self G u₀⟩
      have hlt : (U \ P₀).card < c := hcard ▸ Finset.card_lt_card
        (Finset.sdiff_ssubset Finset.inter_subset_left ⟨u₀, hu₀P⟩)
      rw [ih _ hlt (U \ P₀) rfl, partRType]
      have hunion : rightTouch G U = rightTouch G P₀ ∪ rightTouch G (U \ P₀) := by
        classical
        ext j; simp only [rightTouch, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨fun ⟨u, huU, huj⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases huP : u ∈ P₀
          · exact Or.inl ⟨u, huP, huj⟩
          · exact Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨huU, huP⟩, huj⟩
        · rcases h with ⟨u, huP, huj⟩ | ⟨u, huS, huj⟩
          · exact ⟨u, (Finset.mem_inter.mp huP).1, huj⟩
          · exact ⟨u, (Finset.mem_sdiff.mp huS).1, huj⟩
      have hdisj : Disjoint (rightTouch G P₀) (rightTouch G (U \ P₀)) := by
        classical
        rw [rightTouch_eq_rightComp G hu₀P Finset.inter_subset_right]
        refine Finset.disjoint_left.mpr fun j hj0 hjS ↦ ?_
        obtain ⟨v, hvS, hvj⟩ := (Finset.mem_filter.mp hjS).2
        have hreach : (incidenceGraph G).Reachable (Sum.inl u₀) (Sum.inl v) :=
          ((Finset.mem_filter.mp hj0).2).trans hvj.symm
        exact (Finset.mem_sdiff.mp hvS).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hvS).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hreach⟩⟩)
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU, ccPart_empty, rightTouch]

/-- Validity condition `s ∈ S_valid`: no block `s(i) ∈ ℤ_q^k` has Hamming weight `1`
(`files/04-lb-proof.tex:16`). -/
def isValidMask {q k m : ℕ} (s : Fin m → Fin k → ZMod q) : Prop :=
  ∀ i : Fin m, (Finset.univ.filter fun r : Fin k ↦ s i r ≠ 0).card ≠ 1

/-- Finite set `S_valid = {s ∈ (ℤ_q^k)^m : ∀ i, ‖s(i)‖₀ ≠ 1}` (`files/04-lb-proof.tex:16`). -/
def svalidFinset (q k m : ℕ) [NeZero q] : Finset (Fin m → Fin k → ZMod q) := by
  classical
  exact Finset.univ.filter isValidMask

/-- Stacked partial-permutation matrix action `M x ∈ (ℤ_q^k)^m` (`(M x)_{i, r} = x_{M_i(r)}`,
`files/03-gurmd.tex:23, 27`). -/
def hypergraphMul {q k n m : ℕ} (M : KHypergraph k n m) (x : Fin n → ZMod q) :
    Fin m → Fin k → ZMod q :=
  fun i r ↦ x (M i r)

/-- Transpose matrix action `Mᵀ s ∈ ℤ_q^n` (`(Mᵀ s)_u = ∑_{i, r : M_i(r) = u} s_{i, r}`,
`files/04-lb-proof.tex:18, 37`). -/
def hypergraphTransposeMul {q k n m : ℕ} (M : KHypergraph k n m)
    (s : Fin m → Fin k → ZMod q) : Fin n → ZMod q :=
  fun u ↦ ∑ i : Fin m, ∑ r : Fin k, if M i r = u then s i r else 0

/-- Exact inner-product adjointness `s · (M x) = (Mᵀ s) · x` (`files/04-lb-proof.tex:37`). -/
lemma hypergraphMul_adjoint {q k n m : ℕ} (M : KHypergraph k n m)
    (s : Fin m → Fin k → ZMod q) (x : Fin n → ZMod q) :
    (∑ i : Fin m, ∑ r : Fin k, s i r * hypergraphMul M x i r) =
      ∑ u : Fin n, hypergraphTransposeMul M s u * x u := by
  symm
  simp only [hypergraphTransposeMul, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single (M i r)]
  · simp [hypergraphMul]
  · intro u _ hu; simp [hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Support `supp(v) = {u ∈ Fin n | v u ≠ 0}` of `v ∈ ℤ_q^n`. -/
def vecSupport {q n : ℕ} (v : Fin n → ZMod q) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦ v u ≠ 0

/-- Solution set `{s ∈ S_valid : Mᵀ s = v}` (`files/04-lb-proof.tex:18`). -/
def svalidSolutions {q k n m : ℕ} [NeZero q] (M : KHypergraph k n m) (v : Fin n → ZMod q) :
    Finset (Fin m → Fin k → ZMod q) := by
  classical
  exact (svalidFinset q k m).filter fun s ↦ hypergraphTransposeMul M s = v

/-- Expected cycle-free solution count `𝔼_{M ~ 𝒢_{k, m}(n)}[1_{cycle-free(M)} · |{s ∈ S_valid :
Mᵀ s = v}|]` (`files/05-hypergraphs.tex:25`). -/
def combExpect {q k n m : ℕ} [NeZero q] (hkn : k ≤ n) (v : Fin n → ZMod q) : ℝ := by
  classical
  exact ∑ M : KHypergraph k n m,
    ((randomHypergraphPMF k n m hkn) M).toReal *
      if IsCycleFree M then ((svalidSolutions M v).card : ℝ) else 0

/-- Combinatorial hypergraph parameter `h_{k, α}(ℓ, n) = max_{v ∈ ℤ_q^n, ‖v‖₀ = ℓ}
𝔼_{M ~ 𝒢_{k, α}(n)}[1_{cycle-free(M)} · |{s ∈ S_valid : Mᵀ s = v}|]`
(`\label{eqn:h}`, `files/04-lb-proof.tex:18`). -/
def combParam (q k n : ℕ) [NeZero q] (α : ℝ) (ℓ : ℕ) (hkn : k ≤ n) : ℝ :=
  sSup ((combExpect (m := ⌊α * (n : ℝ)⌋₊) hkn) ''
    {v : Fin n → ZMod q | (vecSupport v).card = ℓ})

lemma combExpect_le_combParam {q k n : ℕ} [NeZero q] (α : ℝ) (hkn : k ≤ n) (v : Fin n → ZMod q) :
    combExpect (m := ⌊α * (n : ℝ)⌋₊) hkn v ≤ combParam q k n α (vecSupport v).card hkn :=
  le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨v, rfl, rfl⟩

lemma mem_svalidFinset_iff {q k m : ℕ} [NeZero q] (s : Fin m → Fin k → ZMod q) :
    s ∈ svalidFinset q k m ↔
      ∀ i : Fin m, (Finset.univ.filter fun r : Fin k ↦ s i r ≠ 0).card ≠ 1 :=
  by classical simp [svalidFinset, isValidMask]

lemma hypergraphTransposeMul_apply {q k n m : ℕ} (M : KHypergraph k n m)
    (s : Fin m → Fin k → ZMod q) (u : Fin n) :
    hypergraphTransposeMul M s u =
      ∑ i : Fin m, ∑ r : Fin k, if M i r = u then s i r else 0 := by rfl

@[simp]
lemma hypergraphTransposeMul_zero {q k n m : ℕ} (M : KHypergraph k n m) :
    hypergraphTransposeMul M (0 : Fin m → Fin k → ZMod q) = 0 := by
  ext u; simp [hypergraphTransposeMul]

@[simp]
lemma mem_vecSupport_iff {q n : ℕ} (v : Fin n → ZMod q) (u : Fin n) :
    u ∈ vecSupport v ↔ v u ≠ 0 := by classical simp [vecSupport]

@[simp]
lemma vecSupport_zero {q n : ℕ} : vecSupport (0 : Fin n → ZMod q) = ∅ := by
  ext u; simp

lemma card_vecSupport_eq {q n : ℕ} [DecidableEq (ZMod q)] (v : Fin n → ZMod q) :
    (vecSupport v).card = (Finset.univ.filter fun u : Fin n ↦ v u ≠ 0).card := by
  congr 1; ext u; simp only [mem_vecSupport_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    ne_eq]

lemma mem_svalidSolutions_iff {q k n m : ℕ} [NeZero q] (M : KHypergraph k n m)
    (v : Fin n → ZMod q) (s : Fin m → Fin k → ZMod q) :
    s ∈ svalidSolutions M v ↔ s ∈ svalidFinset q k m ∧ hypergraphTransposeMul M s = v := by
  classical simp [svalidSolutions]

lemma combExpect_eq_sum {q k n m : ℕ} [NeZero q] (hkn : k ≤ n) (v : Fin n → ZMod q)
    [DecidablePred (IsCycleFree (k := k) (n := n) (m := m))] :
    combExpect (m := m) hkn v =
      ∑ M : KHypergraph k n m,
        ((randomHypergraphPMF k n m hkn) M).toReal *
          if IsCycleFree M then ((svalidSolutions M v).card : ℝ) else 0 := by
  unfold combExpect
  congr 1; funext M; congr 1
  by_cases h : IsCycleFree M <;> simp [h]

lemma combParam_le_of_forall {q k n : ℕ} [NeZero q] {α B : ℝ} {ℓ : ℕ} (hkn : k ≤ n) (hB : 0 ≤ B)
    (hall : ∀ v : Fin n → ZMod q, (vecSupport v).card = ℓ →
      combExpect (m := ⌊α * (n : ℝ)⌋₊) hkn v ≤ B) :
    combParam q k n α ℓ hkn ≤ B := by
  unfold combParam
  by_cases hne : ({v : Fin n → ZMod q | (vecSupport v).card = ℓ}).Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hall v hv
  · rwa [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

lemma combParam_nonneg (q k n : ℕ) [NeZero q] (α : ℝ) (ℓ : ℕ) (hkn : k ≤ n) :
    0 ≤ combParam q k n α ℓ hkn := by
  unfold combParam
  by_cases hne : ({v : Fin n → ZMod q | (vecSupport v).card = ℓ}).Nonempty
  · obtain ⟨v, hv⟩ := hne
    refine le_trans ?_ (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨v, hv, rfl⟩)
    exact Finset.sum_nonneg fun M _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (by split_ifs <;> positivity)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-- Finite acyclic graph leaf lemma: in any finite acyclic graph `H`, every vertex `a` of degree at
least `1` lies in a connected component containing two distinct degree-`1` leaves. -/
private lemma exists_two_leaves_of_isAcyclic {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hacyc : H.IsAcyclic) {a : V} (ha : 1 ≤ H.degree a) :
    ∃ x y : V, x ≠ y ∧ H.Reachable a x ∧ H.Reachable a y ∧ H.degree x = 1 ∧ H.degree y = 1 := by
  classical
  have hex_leaf : ∀ u : V, 1 ≤ H.degree u →
      ∃ x : V, x ≠ u ∧ H.Reachable u x ∧ H.degree x = 1 := fun u hu ↦ by
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rwa [H.card_neighborFinset_eq_degree])
    have hadj₁ : H.Adj u u₁ := (H.mem_neighborFinset u u₁).mp hu₁
    let P (d : ℕ) : Prop := ∃ (x : V) (w : H.Walk u x), w.IsPath ∧ w.length = d
    have hP1 : P 1 := ⟨u₁, SimpleGraph.Walk.cons hadj₁ .nil,
      SimpleGraph.Walk.IsPath.cons (by simp) (by simp [hadj₁.ne]), rfl⟩
    have hbdd : ∀ d, P d → d ≤ Fintype.card V := fun d ⟨_, w, hw, hd⟩ ↦ by
      have hle := hw.support_nodup.length_le_card
      rw [w.length_support] at hle; omega
    let S : Finset ℕ := (Finset.Icc 1 (Fintype.card V)).filter P
    have hSne : S.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hbdd 1 hP1⟩, hP1⟩⟩
    let dMax := S.max' hSne
    have hdMax_mem := S.max'_mem hSne
    have hdMax_ge1 : 1 ≤ dMax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdMax_mem).1).1
    obtain ⟨x, w, hw_path, hw_len⟩ := (Finset.mem_filter.mp hdMax_mem).2
    have hxu : x ≠ u := fun h ↦ by
      subst h
      have hnodup := hw_path.support_nodup
      cases w with
      | nil => simp at hw_len; omega
      | cons _ rest =>
        exact (List.nodup_cons.mp hnodup).1 rest.end_mem_support
    -- Examine the last step of `w.reverse` to identify `x`'s unique neighbor `prev`!
    let wr := w.reverse
    have hwr_path : wr.IsPath := hw_path.reverse
    have hwr_len : wr.length = dMax := (w.length_reverse).trans hw_len
    cases hwr_eq : wr with
    | nil => simp [hwr_eq] at hwr_len; omega
    | @cons _ prev _ hadj_xp rest =>
      have huniq : ∀ z : V, H.Adj x z → z = prev := fun z hxz ↦ by
        by_contra hzp
        by_cases hz_mem : z ∈ w.support
        · -- `z ∈ rest.support`, so `cons hxz (rest.takeUntil z ...)` is a cycle!
          have hz_wr : z ∈ (SimpleGraph.Walk.cons hadj_xp rest).support := by
            rw [← hwr_eq]; simpa [wr] using hz_mem
          rcases List.mem_cons.mp hz_wr with rfl | hz_rest
          · exact hxz.ne rfl
          · have hrest_path : rest.IsPath := (hwr_eq ▸ hwr_path).of_cons
            let sub := rest.takeUntil z hz_rest
            have hsub_path : sub.IsPath := hrest_path.takeUntil hz_rest
            have hprev_ne_z : prev ≠ z := Ne.symm hzp
            have hsub_len : 1 ≤ sub.length := by
              cases hsub : sub with
              | nil => exact absurd rfl hprev_ne_z
              | cons _ _ => simp
            let cyc : H.Walk x x :=
              SimpleGraph.Walk.cons hadj_xp (sub.append (SimpleGraph.Walk.cons hxz.symm .nil))
            have hx_not_rest : x ∉ rest.support :=
              (List.nodup_cons.mp (hwr_eq ▸ hwr_path).support_nodup).1
            have hx_not_sub : x ∉ sub.support := fun hx ↦
              hx_not_rest (rest.support_takeUntil_subset_support hz_rest hx)
            have hrot : (SimpleGraph.Walk.cons hxz.symm
                (SimpleGraph.Walk.cons hadj_xp sub)).IsCycle := by
              refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
              · simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
                refine ⟨⟨fun heq ↦ ?_, fun hmem ↦ hx_not_sub
                    (SimpleGraph.Walk.snd_mem_support_of_mem_edges sub hmem)⟩,
                  fun hmem ↦ hx_not_sub
                    (SimpleGraph.Walk.fst_mem_support_of_mem_edges sub hmem),
                  hsub_path.isTrail.edges_nodup⟩
                rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hxz.ne h1.symm
                · exact hzp h1
              · simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                exact List.nodup_cons.mpr ⟨hx_not_sub, hsub_path.support_nodup⟩
            exact absurd hrot (hacyc _)
        · -- Extending `w` by `x ~ z` gives a path of length `dMax + 1`, contradicting `max'`!
          let w' : H.Walk u z := w.append (SimpleGraph.Walk.cons hxz .nil)
          have hw'_path : w'.IsPath := SimpleGraph.Walk.IsPath.mk' <| by
            rw [SimpleGraph.Walk.support_append]
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
              List.nodup_append, List.nodup_singleton, List.mem_singleton]
            exact ⟨hw_path.support_nodup, trivial,
              fun v hv _ hveq hvb ↦ hz_mem (hveq ▸ hvb ▸ hv)⟩
          have hw'_len : w'.length = dMax + 1 := by
            simp [w', SimpleGraph.Walk.length_append, hw_len, dMax]
          have hP' : P (dMax + 1) := ⟨z, w', hw'_path, hw'_len⟩
          have hmem' : dMax + 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hbdd _ hP'⟩, hP'⟩
          have := S.le_max' (dMax + 1) hmem'
          omega
      have hnbhd : H.neighborFinset x = {prev} := by
        ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨huniq z, fun h ↦ h ▸ hadj_xp⟩
      exact ⟨x, hxu, ⟨w⟩, by simp [SimpleGraph.degree, hnbhd]⟩
  obtain ⟨x, _, hax, hdx⟩ := hex_leaf a ha
  obtain ⟨y, hyx, hxy, hdy⟩ := hex_leaf x (by omega)
  exact ⟨x, y, hyx.symm, hax, hax.trans hxy, hdx, hdy⟩

/-- **Proposition 5.2** (`\label{prop:comb-impl}`, `files/05-hypergraphs.tex:51–53`): for any
`v ∈ ℤ_q^n` with support `U = vecSupport v` and any cycle-free `k`-hypergraph `M`:
1. if `svalidSolutions M v` is nonempty, then `ccPart M U` is a valid partition (`|U_i| ≥ 2`);
2. if `ccPart M U` has `R`-total-type `r`, then `(svalidSolutions M v).card ≤ q ^ (k * r)`. -/
theorem cycleFree_svalid_solutions_prop {q k n m : ℕ} [NeZero q] (M : KHypergraph k n m)
    (hcf : IsCycleFree M) (v : Fin n → ZMod q) :
    ((svalidSolutions M v).Nonempty → IsValidPartition (ccPart M (vecSupport v))) ∧
    (∀ r : ℕ, HasRTotalType M (vecSupport v) r → (svalidSolutions M v).card ≤ q ^ (k * r)) := by
  classical
  let U := vecSupport v
  -- Nonzero-edge subgraph `B_≠ ≤ B_M` for a given `s ∈ svalidSolutions M v`.
  let nzGraph (s : Fin m → Fin k → ZMod q) : SimpleGraph (Fin n ⊕ Fin m) :=
    { Adj := fun a b ↦ match a, b with
        | Sum.inl u, Sum.inr i => ∃ r : Fin k, M i r = u ∧ s i r ≠ 0
        | Sum.inr i, Sum.inl u => ∃ r : Fin k, M i r = u ∧ s i r ≠ 0
        | _, _ => False
      symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
      loopless := ⟨fun a h ↦ by cases a <;> exact h⟩ }
  have hnz_le : ∀ s, nzGraph s ≤ incidenceGraph M := fun s a b h ↦ by
    cases a <;> cases b
    · cases h
    · obtain ⟨r, hr, _⟩ := h; exact (incidenceGraph_adj_inl_inr M _ _).mpr ⟨r, hr⟩
    · obtain ⟨r, hr, _⟩ := h; exact (incidenceGraph_adj_inr_inl M _ _).mpr ⟨r, hr⟩
    · cases h
  have hnz_acyc : ∀ s, (nzGraph s).IsAcyclic := fun s _ w hw ↦
    hcf (w.mapLe (hnz_le s))
      (SimpleGraph.Walk.IsCycle.map (f := SimpleGraph.Hom.ofLE (hnz_le s)) (fun _ _ h ↦ h) hw)
  have hno_right_leaf : ∀ s ∈ svalidFinset q k m, ∀ i : Fin m,
      (nzGraph s).degree (Sum.inr i) ≠ 1 := fun s hs i ↦ by
    have hval : (Finset.univ.filter fun r : Fin k ↦ s i r ≠ 0).card ≠ 1 :=
      (Finset.mem_filter.mp hs).2 i
    have hdeg_eq : (nzGraph s).degree (Sum.inr i) =
        (Finset.univ.filter fun r : Fin k ↦ s i r ≠ 0).card := by
      rw [SimpleGraph.degree]
      have hnb : (nzGraph s).neighborFinset (Sum.inr i) =
          (Finset.univ.filter fun r : Fin k ↦ s i r ≠ 0).image (fun r ↦ Sum.inl (M i r)) := by
        ext a; cases a with
        | inl u => simp [SimpleGraph.mem_neighborFinset, nzGraph, and_comm]
        | inr j => simp [SimpleGraph.mem_neighborFinset, nzGraph]
      rw [hnb, Finset.card_image_of_injective _ fun r₁ r₂ h ↦ M i |>.injective (Sum.inl.inj h)]
    rwa [hdeg_eq]
  have hleft_leaf_mem_U : ∀ s, hypergraphTransposeMul M s = v → ∀ u : Fin n,
      (nzGraph s).degree (Sum.inl u) = 1 → u ∈ U := fun s hsv u hdeg ↦ by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by rwa [(nzGraph s).card_neighborFinset_eq_degree])
    have hadj : (nzGraph s).Adj (Sum.inl u) b := by
      have : b ∈ (nzGraph s).neighborFinset (Sum.inl u) := hb ▸ Finset.mem_singleton_self b
      exact SimpleGraph.mem_neighborFinset _ _ _ |>.mp this
    cases b with
    | inl _ => cases hadj
    | inr i₀ =>
      obtain ⟨r₀, hr₀, hs₀⟩ := hadj
      have hvu : v u = s i₀ r₀ := by
        rw [← hsv, hypergraphTransposeMul, Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single r₀]
          · simp [hr₀]
          · intro r _ hne; exact ite_eq_right fun h ↦ hne ((M i₀).injective (h.trans hr₀.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hne
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          split_ifs with hMr
          · by_contra hsr
            have hmem : (Sum.inr i : Fin n ⊕ Fin m) ∈ (nzGraph s).neighborFinset (Sum.inl u) :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨r, hMr, hsr⟩
            rw [hb, Finset.mem_singleton] at hmem
            exact hne (Sum.inr.inj hmem)
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu ▸ hs₀⟩
  have hU_deg_pos : ∀ s, hypergraphTransposeMul M s = v → ∀ u ∈ U,
      1 ≤ (nzGraph s).degree (Sum.inl u) := fun s hsv u hu ↦ by
    have hvu : v u ≠ 0 := (Finset.mem_filter.mp hu).2
    rw [← hsv, hypergraphTransposeMul] at hvu
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvu
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    by_cases hMr : M i r = u
    · rw [ite_eq_left hMr] at hr
      rw [← (nzGraph s).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨Sum.inr i, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨r, hMr, hr⟩⟩
    · exact absurd (ite_eq_right hMr ▸ hr) (not_not.mpr rfl)
  refine ⟨fun ⟨s, hs⟩ P hP ↦ ?_, fun r hr ↦ ?_⟩
  · have hs_val : s ∈ svalidFinset q k m := (Finset.mem_filter.mp hs).1
    have hsv : hypergraphTransposeMul M s = v := (Finset.mem_filter.mp hs).2
    obtain ⟨u, huU, rfl⟩ := (mem_ccPart_iff M U P).mp hP
    obtain ⟨x, y, hxy, hux, huy, hdx, hdy⟩ :=
      exists_two_leaves_of_isAcyclic (nzGraph s) (hnz_acyc s) (hU_deg_pos s hsv u huU)
    cases x with
    | inr i => exact absurd hdx (hno_right_leaf s hs_val i)
    | inl u₁ =>
      cases y with
      | inr j => exact absurd hdy (hno_right_leaf s hs_val j)
      | inl u₂ =>
        have h12 : u₁ ≠ u₂ := fun h ↦ hxy (congrArg Sum.inl h)
        have h1P : u₁ ∈ U ∩ leftComp M u := Finset.mem_inter.mpr
          ⟨hleft_leaf_mem_U s hsv u₁ hdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hux.mono (hnz_le s)⟩⟩
        have h2P : u₂ ∈ U ∩ leftComp M u := Finset.mem_inter.mpr
          ⟨hleft_leaf_mem_U s hsv u₂ hdy, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            huy.mono (hnz_le s)⟩⟩
        exact Finset.one_lt_card.mpr ⟨u₁, h1P, u₂, h2P, h12⟩
  · let R : Finset (Fin m) := rightTouch M U
    have hR_card : R.card = r := by
      rw [← sum_partRType_ccPart_eq_card_rightTouch, hr]
    have hzero_outside : ∀ s ∈ svalidSolutions M v, ∀ i ∉ R, ∀ idx : Fin k, s i idx = 0 :=
      fun s hs i hiR idx ↦ by
        by_contra hnz
        have hs_val := (Finset.mem_filter.mp hs).1
        have hsv := (Finset.mem_filter.mp hs).2
        have hdeg_pos : 1 ≤ (nzGraph s).degree (Sum.inr i) :=
          Finset.card_pos.mpr ⟨Sum.inl (M i idx),
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨idx, rfl, hnz⟩⟩
        obtain ⟨x, _, _, hix, _, hdx, _⟩ :=
          exists_two_leaves_of_isAcyclic (nzGraph s) (hnz_acyc s) hdeg_pos
        cases x with
        | inr j => exact absurd hdx (hno_right_leaf s hs_val j)
        | inl u =>
          exact hiR (Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, u, hleft_leaf_mem_U s hsv u hdx, (SimpleGraph.Reachable.mono
              (hnz_le s) hix).symm⟩)
    let proj : {s // s ∈ svalidSolutions M v} → (↥R × Fin k → ZMod q) :=
      fun s p ↦ s.1 p.1.1 p.2
    have hinj : Function.Injective proj := fun s₁ s₂ hEq ↦ Subtype.ext <|
      funext fun i ↦ funext fun idx ↦ by
        by_cases hi : i ∈ R
        · exact congrFun hEq (⟨i, hi⟩, idx)
        · rw [hzero_outside s₁.1 s₁.2 i hi idx, hzero_outside s₂.1 s₂.2 i hi idx]
    calc (svalidSolutions M v).card
        = Fintype.card {s // s ∈ svalidSolutions M v} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (↥R × Fin k → ZMod q) := Fintype.card_le_of_injective proj hinj
      _ = q ^ (k * r) := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_coe, hR_card,
            Fintype.card_fin, mul_comm]

/-- Immediate corollary of Proposition 5.2 for `v = 0`: when `M` is cycle-free, the only
`s ∈ S_valid` with `Mᵀ s = 0` is `s = 0`. -/
lemma eq_zero_of_cycleFree_of_svalid_transpose_zero {q k n m : ℕ} [NeZero q]
    {M : KHypergraph k n m} (hcf : IsCycleFree M) {s : Fin m → Fin k → ZMod q}
    (hs : s ∈ svalidFinset q k m) (ht : hypergraphTransposeMul M s = 0) : s = 0 := by
  classical
  have hU0 : vecSupport (0 : Fin n → ZMod q) = ∅ := by ext u; simp [vecSupport]
  have hr0 : HasRTotalType M (vecSupport (0 : Fin n → ZMod q)) 0 := by
    simp [HasRTotalType, hU0, ccPart_empty]
  have hle1 : (svalidSolutions M (0 : Fin n → ZMod q)).card ≤ 1 := by
    simpa using (cycleFree_svalid_solutions_prop M hcf 0).2 0 hr0
  have h0_mem : (0 : Fin m → Fin k → ZMod q) ∈ svalidSolutions M 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp⟩, ?_⟩
    ext u; simp [hypergraphTransposeMul]
  have hs_mem : s ∈ svalidSolutions M 0 := Finset.mem_filter.mpr ⟨hs, ht⟩
  exact Finset.card_le_one_iff.mp hle1 hs_mem h0_mem

end ComponentPartitions

end Papers.arxiv_2207_07158

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.ColoredDigraph
public import Papers.arxiv_2204_03367.LinearSubdigraph
public import Papers.arxiv_2204_03367.WordAlgebra
public import Papers.arxiv_2204_03367.WordW1Bridge
public import Papers.arxiv_2204_03367.WordOrderedProducts
public import Papers.arxiv_2204_03367.WordNonComplexPerm
public import Papers.arxiv_2204_03367.WordNonComplexInverse

import Papers.arxiv_2204_03367.Singularity
import Papers.arxiv_2204_03367.InvolutionBasics
import Papers.arxiv_2204_03367.Involution
import Mathlib.Tactic

/-!
# Combinatorial Proof of the Colored Path Determinant Theorem

This module completes the full combinatorial proof of Section 3 of Sudip Bera, *A matrix for
counting paths in acyclic colored digraphs* (`arXiv:2204.03367`,
`GEN_OF_STANLEY_THM_5__R1_7_4_22_.tex`), complementing the algebraic proof in `MainTheorem.lean`
and building on `WordOrderedProducts`, `WordNonComplexPerm`, and `WordNonComplexInverse`:

1. **General non-complex bijection and PIE bridge**: Establishes the bijection between
   non-complex permutations `σ` and pairs `(S, T')` of non-overlapping ascending pairs and gap
   subsets (`sum_not_isComplex_eq_alternating_pieTerm`).
2. **End-to-end combinatorial determinant theorem**: Proves `det_coloredPathMatrix_combinatorial`
   and its `Fin`-indexed specialization `det_coloredPathMatrix_combinatorial_fin`.
-/

namespace Papers.arxiv_2204_03367

namespace ColoredDigraph

public section

open Finset

section GeneralCombinatorialBridge

/-- Full general combinatorial bridge matching non-complex linear subdigraphs with the alternating
inclusion–exclusion sum over `pieTerm G m` (TeX Section 3). -/
theorem sum_not_isComplex_eq_alternating_pieTerm
    {V C R : Type*} [Fintype V] [LinearOrder V] [Fintype C] [CommRing R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    ∑ σ ∈ @Finset.filter (Equiv.Perm V) (fun σ ↦ ¬ LinearSubdigraph.IsComplex σ)
        (Classical.decPred _) Finset.univ,
        (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) *
          LinearSubdigraph.permWeight (G.coloredPathMatrix x) σ =
      ∑ m ∈ Finset.range (Fintype.card V + 1),
        (-1 : R) ^ m * wordEvalHom x (pieTerm G m) := by
  have hfilt :
      @Finset.filter (Equiv.Perm V) (fun σ ↦ ¬ LinearSubdigraph.IsComplex σ)
        (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun σ : Equiv.Perm V ↦ ¬ LinearSubdigraph.IsComplex σ) :=
    @Finset.filter_congr_decidable _ Finset.univ
      (fun σ : Equiv.Perm V ↦ ¬ LinearSubdigraph.IsComplex σ) (Classical.decPred _) _
  rw [hfilt]
  classical
  let validPairs : Finset (Finset (V × V)) := Finset.univ.filter IsValidPairSet
  let pairProd (S : Finset (V × V)) : R :=
    (∏ v ∈ starts S,
      ∑ c ∈ @Finset.filter C (fun c ↦ ¬ (G.ofColor c).Adj v (pairNext S v))
        (Classical.decPred _) Finset.univ, x v c) *
    (∏ v ∈ ends S \ starts S, ∑ c : C, x v c) *
    (∏ v ∈ Finset.univ \ (starts S ∪ ends S ∪ gapSet S), (1 + ∑ c : C, x v c))
  have hLHS :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ ¬ LinearSubdigraph.IsComplex σ),
        (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) *
          LinearSubdigraph.permWeight (G.coloredPathMatrix x) σ) =
      ∑ S ∈ validPairs, (-1 : R) ^ S.card * pairProd S := by
    have hbij :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ ¬ LinearSubdigraph.IsComplex σ),
          (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) *
            LinearSubdigraph.permWeight (G.coloredPathMatrix x) σ) =
        ∑ q ∈ validPairs.sigma (fun S ↦ (gapSet S).powerset),
          if h : IsValidPairSet q.1 ∧ q.2 ⊆ gapSet q.1 then
            (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount (permOfPairs q.1 q.2 h.1 h.2)) *
              LinearSubdigraph.permWeight (G.coloredPathMatrix x) (permOfPairs q.1 q.2 h.1 h.2)
          else 0 := by
      refine Finset.sum_bij' (fun σ _ ↦ ⟨ascPairs σ, descInterior σ⟩)
        (fun q hq ↦ permOfPairs q.1 q.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2
          (Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).2)) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ; rw [Finset.mem_filter] at hσ
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isValidPairSet_ascPairs hσ.2⟩,
          Finset.mem_powerset.mpr (descInterior_subset_gapSet σ)⟩
      · intro q hq; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_isComplex_permOfPairs hq.1.2 hq.2⟩
      · intro σ hσ; rw [Finset.mem_filter] at hσ; exact permOfPairs_ascPairs_descInterior hσ.2
      · intro q hq; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq
        ext1; · exact ascPairs_permOfPairs hq.1.2 hq.2
        · simp only [heq_eq_eq]; exact descInterior_permOfPairs hq.1.2 hq.2
      · intro σ hσ; rw [Finset.mem_filter] at hσ
        have hperm := permOfPairs_ascPairs_descInterior hσ.2
        split_ifs with hd
        · simp only [hperm]
        · exact absurd ⟨isValidPairSet_ascPairs hσ.2, descInterior_subset_gapSet σ⟩ hd
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S hS_mem ↦ ?_
    have hS : IsValidPairSet S := (Finset.mem_filter.mp hS_mem).2
    have hsum :
        ∑ T' ∈ (gapSet S).powerset,
          (if h : IsValidPairSet S ∧ T' ⊆ gapSet S then
            (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount (permOfPairs S T' h.1 h.2)) *
              LinearSubdigraph.permWeight (G.coloredPathMatrix x) (permOfPairs S T' h.1 h.2)
          else 0) =
        ∑ T' ∈ (gapSet S).powerset, ((-1 : R) ^ S.card * pairProd S) *
            ((-1 : R) ^ T'.card * (∏ v ∈ T', ∑ c : C, x v c) *
              ∏ v ∈ gapSet S \ T', (1 + ∑ c : C, x v c)) := by
      refine Finset.sum_congr rfl fun T' hT'_mem ↦ ?_
      have hT' := Finset.mem_powerset.mp hT'_mem
      split_ifs with hd
      · rw [orbitCount_permOfPairs hS hT', Nat.sub_sub_self (by
          have hc := Finset.card_le_card (Finset.subset_univ (starts S ∪ T'))
          rwa [Finset.card_union_of_disjoint ((disjoint_starts_gapSet hS).mono_right hT'),
            card_starts_eq hS, Finset.card_univ] at hc), pow_add, permWeight_permOfPairs G x hS hT']
        dsimp only [pairProd]; ring
      · exact absurd ⟨hS, hT'⟩ hd
    rw [hsum, ← Finset.mul_sum,
      prod_one_add_sub_sum_eq_one (gapSet S) (fun v ↦ ∑ c : C, x v c), mul_one]
  have hRHS :
      (∑ m ∈ Finset.range (Fintype.card V + 1), (-1 : R) ^ m * wordEvalHom x (pieTerm G m)) =
      ∑ S ∈ validPairs, (-1 : R) ^ S.card * pairProd S := by
    have hle : ∀ w ∈ niceWordsFinset V C, (badPositions G w).card ≤ Fintype.card V := fun w hw ↦ by
      have hlen : w.toList.length ≤ Fintype.card V := by
        rw [← List.length_map Prod.fst]
        exact (List.isChain_iff_pairwise.mp
          (isNiceWord_iff.mp (mem_niceWordsFinset.mp hw))).nodup.length_le_card
      exact (Finset.card_le_card fun i hi ↦ Finset.mem_range.mpr
        (by obtain ⟨hlt, _⟩ := mem_badPositions.mp hi; omega)).trans_eq (Finset.card_range _)
    have hpow_sum :
        (∑ m ∈ Finset.range (Fintype.card V + 1), (-1 : R) ^ m * wordEvalHom x (pieTerm G m)) =
        ∑ q ∈ (niceWordsFinset V C).sigma (fun w ↦ (badPositions G w).powerset),
          (-1 : R) ^ q.2.card * (q.1.toList.map fun a ↦ x a.1 a.2).prod := by
      simp_rw [pieTerm_def, map_sum, Finset.mul_sum, wordEvalHom_single_one]
      rw [Finset.sum_comm]
      have hinner : ∀ w ∈ niceWordsFinset V C,
          (∑ m ∈ Finset.range (Fintype.card V + 1),
            ∑ _I ∈ (badPositions G w).powersetCard m,
              (-1 : R) ^ m * (w.toList.map fun a ↦ x a.1 a.2).prod) =
          ∑ I ∈ (badPositions G w).powerset,
            (-1 : R) ^ I.card * (w.toList.map fun a ↦ x a.1 a.2).prod := fun w hw ↦ by
        have hsplit : (badPositions G w).powerset =
            (Finset.range (Fintype.card V + 1)).biUnion (badPositions G w).powersetCard := by
          ext I; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_powersetCard]
          exact ⟨fun hI ↦ ⟨I.card, (Finset.card_le_card hI).trans_lt (Nat.lt_succ_of_le (hle w hw)),
            hI, rfl⟩, fun ⟨_, _, hI, _⟩ ↦ hI⟩
        rw [hsplit, Finset.sum_biUnion]
        · exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun I hI ↦ by
            rw [(Finset.mem_powersetCard.mp hI).2]
        · exact fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun I h1 h2 ↦
            hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [Finset.sum_congr rfl hinner]
      exact Finset.sum_sigma' (s := niceWordsFinset V C)
        (t := fun w ↦ (badPositions G w).powerset)
        (f := fun w I ↦ (-1 : R) ^ I.card * (w.toList.map fun a ↦ x a.1 a.2).prod)
    rw [hpow_sum]
    have hmaps : ∀ q ∈ (niceWordsFinset V C).sigma (fun w ↦ (badPositions G w).powerset),
        pairSetOfWordSubset q.1 q.2 ∈ validPairs := by
      rintro ⟨w, I⟩ hq
      rw [Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_powerset] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidPairSet_pairSetOfWordSubset hq.1 hq.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun S hS_mem ↦ ?_
    have hS : IsValidPairSet S := (Finset.mem_filter.mp hS_mem).2
    have hcard_fib :
        ∀ q ∈ ((niceWordsFinset V C).sigma (fun w ↦ (badPositions G w).powerset)).filter
          (fun q ↦ pairSetOfWordSubset q.1 q.2 = S),
        (-1 : R) ^ q.2.card * (q.1.toList.map fun a ↦ x a.1 a.2).prod =
        (-1 : R) ^ S.card * (q.1.toList.map fun a ↦ x a.1 a.2).prod := by
      rintro ⟨w, I⟩ hq
      rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_powerset] at hq
      rw [← hq.2, card_pairSetOfWordSubset hq.1.1 hq.1.2]
    rw [Finset.sum_congr rfl hcard_fib, ← Finset.mul_sum]; congr 1
    let C_fin : Finset (V → Option C) := Finset.univ.filter fun c : V → Option C ↦
      (∀ v ∈ starts S ∪ ends S, (c v).isSome) ∧ (∀ v ∉ starts S ∪ ends S, c v = none) ∧
      (∀ p ∈ S, ∀ a, c p.1 = some a → ¬ (G.ofColor a).Adj p.1 p.2)
    let gap : V → Prop := fun g ↦ g ∈ gapSet S
    have hdisj : ∀ c ∈ C_fin, ∀ g a, c g = some a → ¬ gap g := fun c hc g a hcg hgap ↦ by
      have hc' := (Finset.mem_filter.mp hc).2
      have hmem : g ∈ starts S ∪ ends S := by
        by_contra hnot; rw [hc'.2.1 g hnot] at hcg; simp at hcg
      exact (Finset.mem_union.mp hmem).elim
        (fun h ↦ Finset.disjoint_left.mp (disjoint_starts_gapSet hS) h hgap)
        (fun h ↦ Finset.disjoint_left.mp (disjoint_ends_gapSet hS) h hgap)
    have hallowed : C_fin = Fintype.piFinset (fun v : V ↦
        if v ∈ starts S then
          (@Finset.filter C (fun a ↦ ¬ (G.ofColor a).Adj v (pairNext S v))
            (Classical.decPred _) Finset.univ).image some
        else if v ∈ ends S then (Finset.univ : Finset C).image some else {none}) := by
      ext c; rw [Fintype.mem_piFinset, Finset.mem_filter]
      refine ⟨fun ⟨_, hc1, hc2, hc3⟩ v ↦ ?_, fun h ↦
        ⟨Finset.mem_univ _, fun v hv ↦ ?_, fun v hv ↦ ?_, fun p hp a ha ↦ ?_⟩⟩
      · by_cases hvs : v ∈ starts S
        · simp only [hvs, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hc1 v (Finset.mem_union_left _ hvs))
          exact ⟨a, hc3 _ (mem_starts_pairNext hS hvs) a ha, ha.symm⟩
        · by_cases hve : v ∈ ends S
          · simp only [hvs, ↓reduceIte, hve, Finset.mem_image, Finset.mem_univ, true_and]
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hc1 v (Finset.mem_union_right _ hve))
            exact ⟨a, ha.symm⟩
          · simp only [hvs, ↓reduceIte, hve, Finset.mem_singleton]; exact hc2 v (by simp [hvs, hve])
      · by_cases hvs : v ∈ starts S
        · have h' := h v; simp only [hvs, ↓reduceIte, Finset.mem_image] at h'
          obtain ⟨a, _, ha⟩ := h'; simp [← ha]
        · have hve : v ∈ ends S := (Finset.mem_union.mp hv).resolve_left hvs
          have h' := h v; simp only [hvs, ↓reduceIte, hve, Finset.mem_image] at h'
          obtain ⟨a, _, ha⟩ := h'; simp [← ha]
      · simp only [Finset.mem_union, not_or] at hv
        have h' := h v; simpa [hv.1, hv.2] using h'
      · have hps : p.1 ∈ starts S := mem_starts.mpr ⟨p.2, hp⟩
        have h' := h p.1; simp only [hps, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at h'
        obtain ⟨b, hb, hba⟩ := h'
        rw [← hba, Option.some.injEq] at ha; rw [← ha, ← pairNext_spec hS hp]; exact hb
    have hprod_rhs :
        (∑ cf ∈ C_fin.sigma (fun c ↦ Fintype.piFinset (constraintFinset c gap)),
          ∏ g : V, optWeight x g (cf.2 g)) = pairProd S := by
      rw [Finset.sum_sigma]
      have hinner : ∀ c ∈ C_fin,
          (∑ f ∈ Fintype.piFinset (constraintFinset c gap), ∏ g : V, optWeight x g (f g)) =
          ∏ g : V, (if g ∈ starts S ∪ ends S then optWeight x g (c g)
            else if g ∈ gapSet S then (1 : R) else 1 + ∑ a : C, x g a) := by
        intro c hc; rw [← Finset.prod_univ_sum]; refine Finset.prod_congr rfl fun g _ ↦ ?_
        have hc' := (Finset.mem_filter.mp hc).2
        by_cases hg : g ∈ starts S ∪ ends S
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hc'.1 g hg)
          simp only [hg, ↓reduceIte, ha, optWeight_some]; exact sum_constraintFinset_some x c gap ha
        · have hcn := hc'.2.1 g hg
          by_cases hgap : g ∈ gapSet S <;>
            simp [hg, hgap, constraintFinset_of_none c gap hcn, gap, Fintype.sum_option]
      rw [Finset.sum_congr rfl hinner, hallowed,
        ← Finset.prod_univ_sum (f := fun g o ↦
          if g ∈ starts S ∪ ends S then optWeight x g o
          else if g ∈ gapSet S then (1 : R) else 1 + ∑ a : C, x g a)]
      have hU : (Finset.univ : Finset V) = (starts S ∪ (ends S \ starts S)) ∪
          (gapSet S ∪ (Finset.univ \ (starts S ∪ ends S ∪ gapSet S))) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_iff]
        by_cases h1 : v ∈ starts S; · exact Or.inl (Or.inl h1)
        · by_cases h2 : v ∈ ends S; · exact Or.inl (Or.inr ⟨h2, h1⟩)
          · by_cases h3 : v ∈ gapSet S; · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr ⟨trivial, by simp [h1, h2, h3]⟩)
      have hd1 : Disjoint (starts S) (ends S \ starts S) := disjoint_sdiff_self_right
      have hd2 : Disjoint (gapSet S) (Finset.univ \ (starts S ∪ ends S ∪ gapSet S)) :=
        Finset.disjoint_left.mpr fun _ hv h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ hv)
      have hd12 : Disjoint (starts S ∪ (ends S \ starts S))
          (gapSet S ∪ (Finset.univ \ (starts S ∪ ends S ∪ gapSet S))) := by
        rw [Finset.union_sdiff_self_eq_union, Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_union_left.mpr
            ⟨disjoint_starts_gapSet hS, disjoint_ends_gapSet hS⟩,
          Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)⟩
      change (∏ v ∈ (Finset.univ : Finset V), _) = _
      rw [hU, Finset.prod_union hd12, Finset.prod_union hd1, Finset.prod_union hd2]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun v hv ↦ ?_
          simp only [hv, ↓reduceIte, Finset.mem_union, true_or]
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]; simp
        · refine Finset.prod_congr rfl fun v hv ↦ ?_
          rw [Finset.mem_sdiff] at hv
          simp only [hv.1, hv.2, ↓reduceIte, Finset.mem_union, or_true]
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]; simp
      · have hg1 : (∏ v ∈ gapSet S, ∑ _o ∈ (if v ∈ starts S then
            (@Finset.filter C (fun a ↦ ¬ (G.ofColor a).Adj v (pairNext S v))
              (Classical.decPred _) Finset.univ).image some
          else if v ∈ ends S then (Finset.univ : Finset C).image some else {none}),
          (if v ∈ starts S ∪ ends S then optWeight x v _o
           else if v ∈ gapSet S then (1 : R) else 1 + ∑ a : C, x v a)) = 1 :=
          Finset.prod_eq_one fun v hv ↦ by
            simp [Finset.disjoint_right.mp (disjoint_starts_gapSet hS) hv,
              Finset.disjoint_right.mp (disjoint_ends_gapSet hS) hv, hv]
        have hg2 : (∏ v ∈ Finset.univ \ (starts S ∪ ends S ∪ gapSet S),
            ∑ _o ∈ (if v ∈ starts S then
              (@Finset.filter C (fun a ↦ ¬ (G.ofColor a).Adj v (pairNext S v))
                (Classical.decPred _) Finset.univ).image some
            else if v ∈ ends S then (Finset.univ : Finset C).image some else {none}),
            (if v ∈ starts S ∪ ends S then optWeight x v _o
             else if v ∈ gapSet S then (1 : R) else 1 + ∑ a : C, x v a)) =
            ∏ v ∈ Finset.univ \ (starts S ∪ ends S ∪ gapSet S), (1 + ∑ a : C, x v a) :=
          Finset.prod_congr rfl fun v hv ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hv
            simp [hv.1.1, hv.1.2, hv.2]
        rw [hg1, hg2, one_mul]
    rw [← hprod_rhs]
    refine sum_wordFiber_eq_sum_sigma x _ C_fin (fun c ↦ c) gap
      (fun u _ v ↦ if v ∈ starts S ∪ ends S then optionMapOfWord u.1 v else none)
      (fun f _ ↦ (Finset.range (wordOfOptionMap f).toList.length).filter fun i ↦
        ∃ _ : i + 1 < (wordOfOptionMap f).toList.length,
          ((wordOfOptionMap f).toList[i].1, (wordOfOptionMap f).toList[i + 1].1) ∈ S)
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro u hu
      exact mem_niceWordsFinset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hu).1).1
    · rintro ⟨w, I⟩ hu
      rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_powerset] at hu
      rcases hu with ⟨⟨hw, hI⟩, hpair⟩
      simp only at hw hI hpair
      have hwo : wordOfOptionMap (optionMapOfWord w) = w := wordOfOptionMap_optionMapOfWord hw
      have hsub : ∀ p ∈ S, ∃ i ∈ I, ∃ hi : i + 1 < w.toList.length,
          w.toList[i].1 = p.1 ∧ w.toList[i + 1].1 = p.2 := fun p hp ↦ by
        rw [← hpair, mem_pairSetOfWordSubset] at hp
        obtain ⟨i, hi, hlt, hp'⟩ := hp
        exact ⟨i, hi, hlt, (Prod.ext_iff.mp hp').1.symm, (Prod.ext_iff.mp hp').2.symm⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_, fun v hv ↦ by simp [hv],
        fun p hp a ha ↦ ?_⟩
      · simp only [hv, ↓reduceIte]
        rcases Finset.mem_union.mp hv with hvs | hve
        · rw [mem_starts] at hvs; obtain ⟨w', hp⟩ := hvs
          obtain ⟨i, _, hi, h1, _⟩ := hsub (v, w') hp
          have h1' : w.toList[i].1 = v := h1
          have hmem : (v, w.toList[i].2) ∈ (wordOfOptionMap (optionMapOfWord w)).toList := by
            rw [hwo, ← h1']; exact List.getElem_mem (Nat.lt_of_succ_lt hi)
          rw [mem_toList_wordOfOptionMap_iff] at hmem; simp [hmem]
        · rw [mem_ends] at hve; obtain ⟨u', hp⟩ := hve
          obtain ⟨i, _, hi, _, h2⟩ := hsub (u', v) hp
          have h2' : w.toList[i + 1].1 = v := h2
          have hmem : (v, w.toList[i + 1].2) ∈ (wordOfOptionMap (optionMapOfWord w)).toList := by
            rw [hwo, ← h2']; exact List.getElem_mem hi
          rw [mem_toList_wordOfOptionMap_iff] at hmem; simp [hmem]
      · obtain ⟨i, hi, hlt, h1, h2⟩ := hsub p hp
        have hbad := (mem_badPositions.mp (hI hi)).2
        have hmem : (p.1, w.toList[i].2) ∈ (wordOfOptionMap (optionMapOfWord w)).toList := by
          rw [hwo, ← h1]; exact List.getElem_mem (Nat.lt_of_succ_lt hlt)
        rw [mem_toList_wordOfOptionMap_iff] at hmem
        have hps : p.1 ∈ starts S := mem_starts.mpr ⟨p.2, hp⟩
        simp only [Finset.mem_union, hps, true_or, ↓reduceIte, hmem, Option.some.injEq] at ha
        subst ha; exact h1 ▸ h2 ▸ (isBadPair_iff.mp hbad).2
    · rintro ⟨w, I⟩ hu
      rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_powerset] at hu
      rcases hu with ⟨⟨hw, hI⟩, hpair⟩
      simp only at hw hI hpair
      have hwo : wordOfOptionMap (optionMapOfWord w) = w := wordOfOptionMap_optionMapOfWord hw
      set c : V → Option C := fun v ↦ if v ∈ starts S ∪ ends S then optionMapOfWord w v else none
      have hc_mem : c ∈ C_fin := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_,
          fun v hv ↦ by simp only [c, hv, ↓reduceIte], fun p hp a ha ↦ ?_⟩
        · rw [← hpair] at hv
          rcases Finset.mem_union.mp hv with hvs | hve
          · rw [mem_starts] at hvs; obtain ⟨w', hp⟩ := hvs
            rw [mem_pairSetOfWordSubset] at hp
            obtain ⟨i, hi, hlt, hp'⟩ := hp
            have h1 : w.toList[i].1 = v := (Prod.ext_iff.mp hp').1.symm
            have hmem : (v, w.toList[i].2) ∈ (wordOfOptionMap (optionMapOfWord w)).toList := by
              rw [hwo, ← h1]; exact List.getElem_mem (Nat.lt_of_succ_lt hlt)
            rw [mem_toList_wordOfOptionMap_iff] at hmem
            have hvs' : v ∈ starts S :=
              hpair ▸ mem_starts.mpr ⟨w', mem_pairSetOfWordSubset.mpr ⟨i, hi, hlt, hp'⟩⟩
            simp only [c, Finset.mem_union, hvs', true_or, ↓reduceIte, hmem, Option.isSome_some]
          · rw [mem_ends] at hve; obtain ⟨u', hp⟩ := hve
            rw [mem_pairSetOfWordSubset] at hp
            obtain ⟨i, hi, hlt, hp'⟩ := hp
            have h2 : w.toList[i + 1].1 = v := (Prod.ext_iff.mp hp').2.symm
            have hmem :
                (v, w.toList[i + 1].2) ∈ (wordOfOptionMap (optionMapOfWord w)).toList := by
              rw [hwo, ← h2]; exact List.getElem_mem hlt
            rw [mem_toList_wordOfOptionMap_iff] at hmem
            have hve' : v ∈ ends S :=
              hpair ▸ mem_ends.mpr ⟨u', mem_pairSetOfWordSubset.mpr ⟨i, hi, hlt, hp'⟩⟩
            simp only [c, Finset.mem_union, hve', or_true, ↓reduceIte, hmem, Option.isSome_some]
        · rw [← hpair, mem_pairSetOfWordSubset] at hp
          obtain ⟨i, hi, hlt, hp'⟩ := hp
          have hbad := (mem_badPositions.mp (hI hi)).2
          have h1 : w.toList[i].1 = p.1 := (Prod.ext_iff.mp hp').1.symm
          have h2 : w.toList[i + 1].1 = p.2 := (Prod.ext_iff.mp hp').2.symm
          have hmem : (p.1, w.toList[i].2) ∈ (wordOfOptionMap (optionMapOfWord w)).toList := by
            rw [hwo, ← h1]; exact List.getElem_mem (Nat.lt_of_succ_lt hlt)
          rw [mem_toList_wordOfOptionMap_iff] at hmem
          have hps : p.1 ∈ starts S :=
            mem_starts.mpr ⟨p.2, hpair ▸ mem_pairSetOfWordSubset.mpr ⟨i, hi, hlt, hp'⟩⟩
          simp only [c, Finset.mem_union, hps, true_or, ↓reduceIte, hmem, Option.some.injEq] at ha
          subst ha; exact h1 ▸ h2 ▸ (isBadPair_iff.mp hbad).2
      refine (mem_piFinset_constraintFinset c gap (hdisj c hc_mem) _).mpr ⟨fun g a hcg ↦ ?_,
        fun g hg ↦ ?_⟩
      · have hg_mem : g ∈ starts S ∪ ends S := by
          by_contra hnot; simp only [c, hnot, ↓reduceIte] at hcg; simp at hcg
        simp only [c, hg_mem, ↓reduceIte] at hcg; exact hcg
      · obtain ⟨p, hp, h1, h2⟩ := mem_gapSet.mp hg
        rw [← hpair, mem_pairSetOfWordSubset] at hp
        obtain ⟨i, _, hlt, hp'⟩ := hp
        have hp1 : p.1 = w.toList[i].1 := (Prod.ext_iff.mp hp').1
        have hp2 : p.2 = w.toList[i + 1].1 := (Prod.ext_iff.mp hp').2
        have hcons := (consecutive_toList_wordOfOptionMap_iff (optionMapOfWord w)
          w.toList[i] w.toList[i + 1]).mp
          ⟨i, by simpa only [hwo] using hlt, by simp only [hwo], by simp only [hwo]⟩
        exact hcons.2.2.2 g (hp1 ▸ h1) (hp2 ▸ h2)
    · rintro ⟨w₁, I₁⟩ ⟨w₂, I₂⟩ hu₁ hu₂ rfl
      rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_powerset] at hu₁ hu₂
      simp only at hu₁ hu₂
      ext i
      have hwo : wordOfOptionMap (optionMapOfWord w₁) = w₁ :=
        wordOfOptionMap_optionMapOfWord hu₁.1.1
      have hmem_I : ∀ {A B : Finset ℕ}, A ⊆ badPositions G w₁ → B ⊆ badPositions G w₁ →
          pairSetOfWordSubset w₁ A = S → pairSetOfWordSubset w₁ B = S →
          ∀ j ∈ A, j ∈ B := fun hA hB hpA hpB j hj ↦ by
        obtain ⟨hlt1, _⟩ := mem_badPositions.mp (hA hj)
        have hp_in : (w₁.toList[j].1, w₁.toList[j + 1].1) ∈ S :=
          hpA ▸ mem_pairSetOfWordSubset.mpr ⟨j, hj, hlt1, rfl⟩
        rw [← hpB, mem_pairSetOfWordSubset] at hp_in
        obtain ⟨k, hk, hlt2, hp_eq⟩ := hp_in
        have hjk := unique_getElem_fst_wordOfOptionMap (optionMapOfWord w₁)
          (by rw [hwo]; exact Nat.lt_of_succ_lt hlt1)
          (by rw [hwo]; exact Nat.lt_of_succ_lt hlt2)
          (by simp only [hwo]; exact (Prod.ext_iff.mp hp_eq).1)
        rwa [← hjk] at hk
      exact ⟨hmem_I hu₁.1.2 hu₂.1.2 hu₁.2 hu₂.2 i, hmem_I hu₂.1.2 hu₁.1.2 hu₂.2 hu₁.2 i⟩
    · rintro c f hc hf
      rw [mem_piFinset_constraintFinset c gap (hdisj c hc)] at hf
      have hc' := (Finset.mem_filter.mp hc).2
      let w := wordOfOptionMap f
      let I := (Finset.range w.toList.length).filter fun i ↦
        ∃ _ : i + 1 < w.toList.length, (w.toList[i].1, w.toList[i + 1].1) ∈ S
      have hI_bad : I ⊆ badPositions G w := fun i hi ↦ by
        rw [Finset.mem_filter] at hi; obtain ⟨_, hlt, hpS⟩ := hi
        have hmem : f w.toList[i].1 = some w.toList[i].2 :=
          mem_toList_wordOfOptionMap_iff.mp (List.getElem_mem (Nat.lt_of_succ_lt hlt))
        have hps : w.toList[i].1 ∈ starts S := mem_starts.mpr ⟨_, hpS⟩
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hc'.1 _ (Finset.mem_union_left _ hps))
        have hfa := hf.1 _ a ha
        rw [hmem, Option.some.injEq] at hfa
        have hlt_v : w.toList[i].1 < w.toList[i + 1].1 := hS.1 _ hpS
        exact mem_badPositions.mpr ⟨hlt, hlt_v, hfa ▸ hc'.2.2 _ hpS a ha⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨mem_niceWordsFinset.mpr (isNiceWord_wordOfOptionMap f), Finset.mem_powerset.mpr hI_bad⟩,
          ?_⟩
      ext p
      rw [mem_pairSetOfWordSubset]
      constructor
      · rintro ⟨i, hi, _, hp'⟩
        rw [Finset.mem_filter] at hi
        exact hp' ▸ hi.2.2
      · intro hpS
        have hp1s : p.1 ∈ starts S := mem_starts.mpr ⟨p.2, hpS⟩
        have hp2e : p.2 ∈ ends S := mem_ends.mpr ⟨p.1, hpS⟩
        obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp (hc'.1 _ (Finset.mem_union_left _ hp1s))
        obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.mp (hc'.1 _ (Finset.mem_union_right _ hp2e))
        let i := chooseConsecutivePos f (p.1, a₁) (p.2, a₂)
        obtain ⟨hi, h1, h2⟩ := chooseConsecutivePos_spec (f := f) (a := (p.1, a₁))
          (b := (p.2, a₂)) (hS.1 p hpS) (hf.1 _ _ ha₁) (hf.1 _ _ ha₂)
          (fun g hg1 hg2 ↦ hf.2 g (mem_gapSet.mpr ⟨p, hpS, hg1, hg2⟩))
        have hi_mem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_succ_lt hi),
          hi, by rw [h1, h2]; exact hpS⟩
        exact ⟨i, hi_mem, hi, by rw [h1, h2]⟩
    · rintro c f hc hf
      rw [mem_piFinset_constraintFinset c gap (hdisj c hc)] at hf
      have hc' := (Finset.mem_filter.mp hc).2
      ext v
      simp only [optionMapOfWord_wordOfOptionMap]
      by_cases hv : v ∈ starts S ∪ ends S
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hc'.1 v hv)
        simp [hv, hf.1 v a ha, ha]
      · simp [hv, hc'.2.1 v hv]
  rw [hLHS, hRHS]

end GeneralCombinatorialBridge

section CombinatorialMainTheorem

/-- End-to-end combinatorial proof of the colored path determinant theorem (TeX Section 3),
chaining complex-subdigraph cancellation (`Involution.lean`), the general non-complex-to-PIE bridge
(`sum_not_isComplex_eq_alternating_pieTerm`), Inclusion–Exclusion, and the best-word-to-path
bijection (`WordAlgebra.lean`). -/
theorem det_coloredPathMatrix_combinatorial
    {V C R : Type*} [Fintype V] [LinearOrder V] [Fintype C] [CommRing R]
    {G : ColoredDigraph V C} (hG : G.IsTopologicallyOrdered) (x : V → C → R) :
    (G.coloredPathMatrix x).det = 1 + ∑ p ∈ G.pathsFinset hG.isAcyclic, G.pathWeight x p := by
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  have hbridge := sum_not_isComplex_eq_alternating_pieTerm G x
  rw [Finset.filter_congr_decidable] at hbridge
  rw [LinearSubdigraph.det_coloredPathMatrix_eq_sum_not_isComplex, hbridge]
  have hpie := congrArg (wordEvalHom x) (sum_bestWords_eq_alternating_pieTerm_succ G)
  have hpie_term : ∀ m : ℕ,
      wordEvalHom x ((-1 : ℤ) ^ m • pieTerm G m) = (-1 : R) ^ m * wordEvalHom x (pieTerm G m) :=
    fun m ↦ by simp
  simp only [map_sum, hpie_term] at hpie
  rw [← hpie, ← map_sum, eval_bestWords_eq_one_add_sum_pathWeight hG x]

/-- Finite `Fin`-indexed specialization of `det_coloredPathMatrix_combinatorial`. -/
theorem det_coloredPathMatrix_combinatorial_fin {n k : ℕ} {R : Type*} [CommRing R]
    {G : ColoredDigraph (Fin n) (Fin k)} (hG : G.IsTopologicallyOrdered)
    (x : Fin n → Fin k → R) :
    (G.coloredPathMatrix x).det = 1 + ∑ p ∈ G.pathsFinset hG.isAcyclic, G.pathWeight x p :=
  det_coloredPathMatrix_combinatorial hG x

end CombinatorialMainTheorem

end

end ColoredDigraph

end Papers.arxiv_2204_03367

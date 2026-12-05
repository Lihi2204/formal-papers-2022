module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith,
   "Extending Grundy domination to $k$-Grundy domination", arXiv:2212.09861,
   https://arxiv.org/abs/2212.09861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.KGrundy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2212_09861.DegreeBounds

/-!
# Relation to $k$-Forcing (Section 3)

Formalization under standard Lean axioms of Section 3 of Rebekah Herrman and Stephen G. Z. Smith,
*Extending Grundy domination to $k$-Grundy domination* (`arXiv:2212.09861`), relating the
$k$-$Z$-Grundy domination number $\gamma_{\mathrm{gr}}^{Z, k}(G)$ and the $k$-forcing number
$F_k(G)$ on finite simple graphs.

## Main declarations

- **Baseline duality at $k = 1$**:
  `Papers.«arxiv-2212.09861».kZGrundyDominationNumber_one_add_kForcingNumber_one`,
  `Papers.«arxiv-2212.09861».kZGrundyDominationNumber_one_eq_natCard_sub_kForcingNumber_one`, and
  `Papers.«arxiv-2212.09861».kZGrundyDominationNumber_one_add_kForcingNumber_one_card`.
- **Reversed-batch $k$-forcing construction**:
  `Papers.«arxiv-2212.09861».isKZGrundySeq_reverse_flatMap_snd`,
  `Papers.«arxiv-2212.09861».isKForcingSeq_of_perm_batches`,
  `Papers.«arxiv-2212.09861».isKZGrundySeq_reverse_flatMap_snd_of_perm`,
  `Papers.«arxiv-2212.09861».exists_isKZGrundySeq_of_isKForcingSet`, and
  `Papers.«arxiv-2212.09861».natCard_sub_ncard_le_kZGrundyDominationNumber_of_isKForcingSet`.
- **Main lower bound (`prop:relationtokforcing`)**:
  `Papers.«arxiv-2212.09861».natCard_sub_kForcingNumber_le_kZGrundyDominationNumber`,
  `Papers.«arxiv-2212.09861».natCard_le_kZGrundyDominationNumber_add_kForcingNumber`,
  `Papers.«arxiv-2212.09861».card_sub_kForcingNumber_le_kZGrundyDominationNumber`,
  `Papers.«arxiv-2212.09861».card_le_kZGrundyDominationNumber_add_kForcingNumber`,
  `Papers.«arxiv-2212.09861».thm_relation_to_kforcing`,
  `Papers.«arxiv-2212.09861».thm_relation_to_kforcing_card`, and
  `Papers.«arxiv-2212.09861».thm_relation_to_kforcing_add`.
- **Equality and strictness witnesses**:
  `Papers.«arxiv-2212.09861».equality_witness_top_fin_four`,
  `Papers.«arxiv-2212.09861».isKForcingSeq_cycleGraph_four`,
  `Papers.«arxiv-2212.09861».isKZGrundySeq_cycleGraph_four`,
  `Papers.«arxiv-2212.09861».equality_witness_cycleGraph_four`,
  `natCard_sub_kForcingNumber_lt_kZGrundyDominationNumber_pathGraph_three`,
  and `Papers.«arxiv-2212.09861».strictness_witness_pathGraph_three`.

## Source correspondence

Formalizes `Main.tex`, Section 3: the $k = 1$ zero forcing duality comparison (Brešar et al.),
the reversed-batch construction with arbitrary within-batch ordering, and Theorem 3.1
($\gamma_{\mathrm{gr}}^{Z, k}(G) \ge |V(G)| - F_k(G)$), together with concrete connected equality
witnesses ($K_4$ and $C_4$ at $k = 2$) and the $P_3$ strictness witness at $k = 2$. Conjecture 3.2
is analyzed separately in `Conjectures.lean`, `Errata.lean`, and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09861

open SimpleGraph

/-! ### 1. Baseline Duality at k = 1 -/

section BaselineDuality

variable {V : Type*}

/-- At $k = 1$, $k$-$Z$-Grundy domination and $k$-forcing satisfy exact duality
$\gamma_{\mathrm{gr}}^{Z, 1}(G) + F_1(G) = |V(G)|$ for every finite graph `G`. -/
theorem kZGrundyDominationNumber_one_add_kForcingNumber_one [Finite V] (G : SimpleGraph V) :
    G.kZGrundyDominationNumber 1 + G.kForcingNumber 1 = Nat.card V := by
  rw [G.kZGrundyDominationNumber_one, G.kForcingNumber_one]
  exact G.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard

/-- Subtraction form of the $k = 1$ duality: for every finite graph `G`,
$\gamma_{\mathrm{gr}}^{Z, 1}(G) = |V(G)| - F_1(G)$. -/
theorem kZGrundyDominationNumber_one_eq_natCard_sub_kForcingNumber_one [Finite V]
    (G : SimpleGraph V) :
    G.kZGrundyDominationNumber 1 = Nat.card V - G.kForcingNumber 1 := by
  have h := kZGrundyDominationNumber_one_add_kForcingNumber_one G
  omega

/-- Cardinality form of the $k = 1$ duality using `Fintype.card V`. -/
theorem kZGrundyDominationNumber_one_add_kForcingNumber_one_card [Fintype V]
    (G : SimpleGraph V) :
    G.kZGrundyDominationNumber 1 + G.kForcingNumber 1 = Fintype.card V := by
  rw [G.kZGrundyDominationNumber_one, G.kForcingNumber_one]
  exact G.zGrundyDominationNumber_add_zeroForcingNumber_eq_card

end BaselineDuality

/-! ### 2. Reversed-Batch Construction and Order Independence -/

section ReversedBatches

variable {V : Type*}

private lemma isKZGrundySeq_append_batch {G : SimpleGraph V} {k : ℕ} {S₀ W : List V} {b : V}
    (hS₀ : G.IsKZGrundySeq k S₀) (hWnd : W.Nodup) (hdisj : ∀ w ∈ W, w ∉ S₀)
    (hadj : ∀ w ∈ W, G.Adj b w)
    (hcnt : ({j : Fin S₀.length | b ∈ G.closedNeighborSet S₀[j]}).ncard + W.length ≤ k) :
    G.IsKZGrundySeq k (S₀ ++ W) := by
  induction W generalizing S₀ with
  | nil => simpa using hS₀
  | cons w W' ih =>
    rw [show S₀ ++ w :: W' = (S₀ ++ [w]) ++ W' by simp]
    have hwS₀ : w ∉ S₀ := hdisj w (by simp)
    have hS₀w : G.IsKZGrundySeq k (S₀ ++ [w]) := (G.isKZGrundySeq_concat_iff k S₀ w).mpr
      ⟨hS₀, hwS₀, b, (hadj w (by simp)).symm, by simp only [List.length_cons] at hcnt; omega⟩
    have hcnt' : ({j : Fin (S₀ ++ [w]).length |
        b ∈ G.closedNeighborSet (S₀ ++ [w])[j]}).ncard + W'.length ≤ k := by
      let A := {j : Fin (S₀ ++ [w]).length | b ∈ G.closedNeighborSet (S₀ ++ [w])[j]}
      let B := {j : Fin S₀.length | b ∈ G.closedNeighborSet S₀[j]}
      have hsub : Fin.val '' A ⊆ insert S₀.length (Fin.val '' B) := by
        rintro _ ⟨j, hj, rfl⟩
        by_cases hjS : j.1 < S₀.length
        · refine Or.inr ⟨⟨j.1, hjS⟩, ?_, rfl⟩
          change b ∈ G.closedNeighborSet (S₀ ++ [w])[j] at hj
          exact show b ∈ G.closedNeighborSet S₀[j.1] by
            simpa [List.getElem_append_left hjS] using hj
        · exact Or.inl (by have := j.2; simp at this; omega)
      have hnot : S₀.length ∉ Fin.val '' B := by rintro ⟨j, -, hj⟩; exact j.2.ne hj
      have hle : A.ncard ≤ B.ncard + 1 := by
        calc
          A.ncard = (Fin.val '' A).ncard := (Set.ncard_image_of_injective A Fin.val_injective).symm
          _ ≤ (insert S₀.length (Fin.val '' B)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = (Fin.val '' B).ncard + 1 := Set.ncard_insert_of_notMem hnot (Set.toFinite _)
          _ = B.ncard + 1 := by rw [Set.ncard_image_of_injective B Fin.val_injective]
      dsimp only [A, B] at hle; simp only [List.length_cons] at hcnt; omega
    refine ih hS₀w hWnd.of_cons (fun u hu hmem ↦ ?_) (fun u hu ↦ hadj u (by simp [hu])) hcnt'
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with huS₀ | rfl
    · exact hdisj u (by simp [hu]) huS₀
    · exact (List.nodup_cons.mp hWnd).1 hu

/-- Reversing the forcing batches of any sequential $k$-forcing chain yields a valid
$k$-$Z$-sequence. -/
theorem isKZGrundySeq_reverse_flatMap_snd {G : SimpleGraph V} {k : ℕ}
    {B : Set V} {L : List (V × List V)} (hL : G.IsKForcingSeq k B L) :
    G.IsKZGrundySeq k (L.reverse.flatMap Prod.snd) := by
  induction L generalizing B with
  | nil => simp
  | cons p L' ih =>
    rcases p with ⟨b, W⟩
    have hL' : G.IsKForcingSeq k (B ∪ {v | v ∈ W}) L' := fun j ↦ by
      have hpref : kForcingPrefix B ((b, W) :: L') (j.1 + 1) =
          kForcingPrefix (B ∪ {v | v ∈ W}) L' j.1 := by
        ext v
        simp only [mem_kForcingPrefix, List.take_succ_cons, List.mem_cons,
          exists_eq_or_imp, Set.mem_union, Set.mem_ofPred_eq]
        tauto
      have hj := hL j.succ
      dsimp only [Fin.val_succ, List.getElem_cons_succ] at hj
      rwa [hpref] at hj
    have hS₀ : G.IsKZGrundySeq k (L'.reverse.flatMap Prod.snd) := ih hL'
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
    have h0 := hL ⟨0, by simp⟩
    dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at h0
    have hdisj : ∀ w ∈ W, w ∉ L'.reverse.flatMap Prod.snd := by
      intro w hwW hwL
      rw [List.mem_flatMap] at hwL
      obtain ⟨q, hq, hwq⟩ := hwL
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hq)
      exact hL.pairwise_disjoint_batches (i := ⟨0, by simp⟩) (j := ⟨r + 1, by simp [hr]⟩)
        (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ r)) hwW hwq
    have hcnt0 : ({j : Fin (L'.reverse.flatMap Prod.snd).length |
        b ∈ G.closedNeighborSet (L'.reverse.flatMap Prod.snd)[j]}).ncard = 0 := by
      refine (Set.ncard_eq_zero (Set.toFinite _)).mpr ?_
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hjmem : (L'.reverse.flatMap Prod.snd)[j] ∈ L'.reverse.flatMap Prod.snd :=
        List.getElem_mem _
      rw [List.mem_flatMap] at hjmem
      obtain ⟨q, hq, hmemq⟩ := hjmem
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hq)
      have hnot := hL.not_mem_closedNeighborSet_of_lt (i := ⟨0, by simp⟩)
        (j := ⟨r + 1, by simp [hr]⟩) (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ r)) hmemq
      apply hnot
      rcases hmem with heq | hadj
      · exact heq ▸ G.self_mem_closedNeighborSet b
      · exact Or.inr hadj.symm
    exact isKZGrundySeq_append_batch hS₀ h0.2.1 hdisj (fun w hw ↦ ((h0.2.2.1 w).mp hw).1)
      (by rw [hcnt0, zero_add]; exact h0.2.2.2.2)

private lemma exists_mem_take_snd_iff :
    ∀ {L₁ L₂ : List (V × List V)},
      List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ p.2.Perm q.2) L₁ L₂ →
      ∀ (r : ℕ) (v : V), (∃ p ∈ L₁.take r, v ∈ p.2) ↔ (∃ q ∈ L₂.take r, v ∈ q.2)
  | _, _, _, 0, _ => by simp only [List.take_zero, List.not_mem_nil, false_and, exists_false]
  | [], [], .nil, _ + 1, _ => by
    simp only [List.take_nil, List.not_mem_nil, false_and, exists_false]
  | _ :: _, _ :: _, .cons hxy hrest, r + 1, v => by
    simp only [List.take_succ_cons, List.mem_cons, exists_eq_or_imp, hxy.2.mem_iff,
      exists_mem_take_snd_iff hrest r v]

private lemma kForcingPrefix_eq_of_forall₂_perm (B : Set V)
    {L L' : List (V × List V)}
    (hperm : List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ p.2.Perm q.2) L L') (r : ℕ) :
    kForcingPrefix B L r = kForcingPrefix B L' r := by
  ext v
  simp only [mem_kForcingPrefix, exists_mem_take_snd_iff hperm r v]

private lemma forall₂_getElem_of_lt {α : Type*} {R : α → α → Prop} :
    ∀ {L₁ L₂ : List α}, List.Forall₂ R L₁ L₂ →
      ∀ (i : ℕ) (h₁ : i < L₁.length) (h₂ : i < L₂.length), R L₁[i] L₂[i]
  | _ :: _, _ :: _, .cons h _, 0, _, _ => h
  | _ :: _, _ :: _, .cons _ hs, i + 1, h₁, h₂ =>
    forall₂_getElem_of_lt hs i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

/-- Permuting the vertices forced within each batch preserves sequential $k$-forcing chains. -/
theorem isKForcingSeq_of_perm_batches {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L L' : List (V × List V)} (hL : G.IsKForcingSeq k B L)
    (hperm : List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ p.2.Perm q.2) L L') :
    G.IsKForcingSeq k B L' := by
  rw [isKForcingSeq_iff] at hL ⊢
  intro i
  have hi : i.1 < L.length := by rw [hperm.length_eq]; exact i.2
  have hspec := hL ⟨i.1, hi⟩
  have hrel := forall₂_getElem_of_lt hperm i.1 hi i.2
  have hpref : kForcingPrefix B L i.1 = kForcingPrefix B L' i.1 :=
    kForcingPrefix_eq_of_forall₂_perm B hperm i.1
  have h1 : L[i.1].1 = L'[i.1].1 := hrel.1
  have h2 : L[i.1].2.Perm L'[i.1].2 := hrel.2
  refine ⟨?_, ?_, fun v ↦ ?_, ?_, ?_⟩
  · simpa only [Fin.getElem_fin, ← h1, ← hpref] using hspec.1
  · exact (h2.nodup_iff).mp hspec.2.1
  · simpa only [Fin.getElem_fin, ← h1, ← hpref, ← h2.mem_iff] using hspec.2.2.1 v
  · simpa only [Fin.getElem_fin, ← h2.length_eq] using hspec.2.2.2.1
  · simpa only [Fin.getElem_fin, ← h2.length_eq] using hspec.2.2.2.2

/-- Reversing the forcing batches of any sequential $k$-forcing chain, with arbitrary vertex
orderings within each batch, yields a valid $k$-$Z$-sequence of length equal to the total number
of forced vertices. -/
theorem isKZGrundySeq_reverse_flatMap_snd_of_perm {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L L' : List (V × List V)} (hL : G.IsKForcingSeq k B L)
    (hperm : List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ p.2.Perm q.2) L L') :
    G.IsKZGrundySeq k (L'.reverse.flatMap Prod.snd) ∧
      (L'.reverse.flatMap Prod.snd).length = (L.flatMap Prod.snd).length := by
  have hL' : G.IsKForcingSeq k B L' := isKForcingSeq_of_perm_batches hL hperm
  refine ⟨isKZGrundySeq_reverse_flatMap_snd hL', ?_⟩
  have hsum : (L'.flatMap Prod.snd).length = (L.flatMap Prod.snd).length := by
    clear hL hL'
    induction hperm with
    | nil => rfl
    | cons hxy _ ih =>
      simp only [List.flatMap_cons, List.length_append, hxy.2.length_eq, ih]
  rw [List.length_flatMap, List.map_reverse, List.sum_reverse, ← List.length_flatMap, hsum]

/-- Every $k$-forcing set `B` in a finite graph admits a $k$-$Z$-sequence enumerating `V \ B` of
length `Nat.card V - B.ncard`. -/
theorem exists_isKZGrundySeq_of_isKForcingSet [Finite V] {G : SimpleGraph V} {k : ℕ}
    {B : Set V} (hB : G.IsKForcingSet k B) :
    ∃ S : List V, G.IsKZGrundySeq k S ∧ S.length = Nat.card V - B.ncard ∧
      {v : V | v ∈ S} = Bᶜ := by
  obtain ⟨L, hL, -, hdisj, huniv, hsum⟩ := G.exists_isKForcingSeq_of_isKForcingSet hB
  refine ⟨L.reverse.flatMap Prod.snd, isKZGrundySeq_reverse_flatMap_snd hL, ?_, ?_⟩
  · have hlen : (L.reverse.flatMap Prod.snd).length = (L.flatMap Prod.snd).length := by
      simp [List.length_flatMap, List.map_reverse, List.sum_reverse]
    omega
  · ext v
    simp only [Set.mem_ofPred_eq, List.mem_flatMap, List.mem_reverse, Set.mem_compl_iff]
    have hmem : (∃ x ∈ L, v ∈ x.2) ↔ v ∈ {w | w ∈ L.flatMap Prod.snd} := by
      simp [List.mem_flatMap]
    rw [hmem]
    refine ⟨fun hv hvB ↦ Set.disjoint_left.mp hdisj hvB hv, fun hvB ↦ ?_⟩
    have hvu : v ∈ B ∪ {w | w ∈ L.flatMap Prod.snd} := huniv ▸ Set.mem_univ v
    exact hvu.resolve_left hvB

/-- Every $k$-forcing set `B` in a finite graph yields the lower bound
$|V(G)| - |B| \le \gamma_{\mathrm{gr}}^{Z, k}(G)$. -/
theorem natCard_sub_ncard_le_kZGrundyDominationNumber_of_isKForcingSet [Finite V]
    {G : SimpleGraph V} {k : ℕ} {B : Set V} (hB : G.IsKForcingSet k B) :
    Nat.card V - B.ncard ≤ G.kZGrundyDominationNumber k := by
  obtain ⟨S, hS, hlen, -⟩ := exists_isKZGrundySeq_of_isKForcingSet hB
  exact hlen ▸ hS.length_le_kZGrundyDominationNumber

end ReversedBatches

/-! ### 3. Main Theorem: k-Forcing Lower Bound on k-Z-Grundy Domination -/

section MainTheorem

variable {V : Type*}

/-- **$k$-Forcing lower bound on $k$-$Z$-Grundy domination**: for every finite graph `G` and every
$k \in \mathbb{N}$, $|V(G)| - F_k(G) \le \gamma_{\mathrm{gr}}^{Z, k}(G)$. -/
theorem natCard_sub_kForcingNumber_le_kZGrundyDominationNumber [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    Nat.card V - G.kForcingNumber k ≤ G.kZGrundyDominationNumber k := by
  obtain ⟨B, hB, hBcard⟩ := G.exists_isKForcingSet_ncard_eq k
  obtain ⟨L, hL, -, -, -, hsum⟩ := exists_isKForcingSeq_of_isKForcingSet hB
  have hS := isKZGrundySeq_reverse_flatMap_snd hL
  have hlen : (L.reverse.flatMap Prod.snd).length = (L.flatMap Prod.snd).length := by
    simp [List.length_flatMap, List.map_reverse, List.sum_reverse]
  have hle := hS.length_le_kZGrundyDominationNumber
  omega

/-- For every finite graph `G` and every $k \in \mathbb{N}$,
$|V(G)| \le \gamma_{\mathrm{gr}}^{Z, k}(G) + F_k(G)$. -/
theorem natCard_le_kZGrundyDominationNumber_add_kForcingNumber [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    Nat.card V ≤ G.kZGrundyDominationNumber k + G.kForcingNumber k := by
  have h := natCard_sub_kForcingNumber_le_kZGrundyDominationNumber G k; omega

/-- `Fintype.card` version of `natCard_sub_kForcingNumber_le_kZGrundyDominationNumber`. -/
theorem card_sub_kForcingNumber_le_kZGrundyDominationNumber [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    Fintype.card V - G.kForcingNumber k ≤ G.kZGrundyDominationNumber k := by
  simpa [Nat.card_eq_fintype_card] using natCard_sub_kForcingNumber_le_kZGrundyDominationNumber G k

/-- `Fintype.card` version of `natCard_le_kZGrundyDominationNumber_add_kForcingNumber`. -/
theorem card_le_kZGrundyDominationNumber_add_kForcingNumber [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    Fintype.card V ≤ G.kZGrundyDominationNumber k + G.kForcingNumber k := by
  simpa [Nat.card_eq_fintype_card] using natCard_le_kZGrundyDominationNumber_add_kForcingNumber G k

/-- For every finite graph `G` and every `k : ℕ`,
$|V(G)| - F_k(G) \le \gamma_{\mathrm{gr}}^{Z, k}(G)$. -/
theorem thm_relation_to_kforcing [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Nat.card V - G.kForcingNumber k ≤ G.kZGrundyDominationNumber k :=
  natCard_sub_kForcingNumber_le_kZGrundyDominationNumber G k

/-- Cardinality form of `thm_relation_to_kforcing` using `Fintype.card V`. -/
theorem thm_relation_to_kforcing_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Fintype.card V - G.kForcingNumber k ≤ G.kZGrundyDominationNumber k :=
  card_sub_kForcingNumber_le_kZGrundyDominationNumber G k

/-- Additive form of `thm_relation_to_kforcing`: for every finite graph `G` and every `k : ℕ`,
$|V(G)| \le \gamma_{\mathrm{gr}}^{Z, k}(G) + F_k(G)$. -/
theorem thm_relation_to_kforcing_add [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Nat.card V ≤ G.kZGrundyDominationNumber k + G.kForcingNumber k :=
  natCard_le_kZGrundyDominationNumber_add_kForcingNumber G k

end MainTheorem

/-! ### 4. Connected Equality Witnesses and Strictness at k = 2 -/

section Witnesses

/-- Concrete connected equality witness with $\delta(G) = 3 \ge 2$: on $K_4$ at $k = 2$,
$F_2(K_4) = 2$ and $\gamma_{\mathrm{gr}}^{Z, 2}(K_4) = 2 = |V(K_4)| - F_2(K_4)$. -/
theorem equality_witness_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      (⊤ : SimpleGraph (Fin 4)).minDegree = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).kForcingNumber 2 = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 =
        Fintype.card (Fin 4) - (⊤ : SimpleGraph (Fin 4)).kForcingNumber 2 := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := SimpleGraph.connected_top
  have hdeg : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by
    rw [minDegree_top, Fintype.card_fin]
  have hkf : (⊤ : SimpleGraph (Fin 4)).kForcingNumber 2 = 2 := by
    rw [kForcingNumber_top (by decide) (by rw [Nat.card_fin]; decide), Nat.card_fin]
  have hkzg_le : (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 ≤ 2 := by
    have hup := kZGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      (⊤ : SimpleGraph (Fin 4)) (k := 2) (by decide) (by rw [hdeg]; decide)
    rw [hdeg, Fintype.card_fin] at hup; omega
  have hkzg_ge : 2 ≤ (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 := by
    have hlow := natCard_sub_kForcingNumber_le_kZGrundyDominationNumber (⊤ : SimpleGraph (Fin 4)) 2
    rw [hkf, Nat.card_fin] at hlow; omega
  have hkzg : (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 = 2 :=
    le_antisymm hkzg_le hkzg_ge
  refine ⟨hconn, hdeg, hkf, hkzg, ?_⟩
  rw [hkzg, hkf, Fintype.card_fin]

/-- Explicit sequential $2$-forcing chain from `{0}` on the $4$-cycle `cycleGraph 4`. -/
theorem isKForcingSeq_cycleGraph_four :
    (cycleGraph 4).IsKForcingSeq 2 ({0} : Set (Fin 4)) [(0, [1, 3]), (1, [2])] := by
  rw [isKForcingSeq_iff]
  intro i
  fin_cases i <;> dsimp
  · refine ⟨by rw [mem_kForcingPrefix]; exact Or.inl (Set.mem_singleton 0), by decide,
      ?_, by decide, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_sdiff, mem_neighborSet,
      cycleGraph_adj, kForcingPrefix_zero, Set.mem_singleton_iff]
    decide
  · refine ⟨by rw [mem_kForcingPrefix]; exact Or.inr ⟨(0, [1, 3]), by decide, by decide⟩,
      by decide, ?_, by decide, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_sdiff, mem_neighborSet,
      cycleGraph_adj, mem_kForcingPrefix, List.take_succ_cons, List.take_zero, exists_eq_left,
      Set.mem_singleton_iff]
    decide

/-- Reversed-batch $2$-$Z$-sequence `[2, 1, 3]` on `cycleGraph 4` produced from
`isKForcingSeq_cycleGraph_four`. -/
theorem isKZGrundySeq_cycleGraph_four :
    (cycleGraph 4).IsKZGrundySeq 2 ([2, 1, 3] : List (Fin 4)) := by
  simpa using isKZGrundySeq_reverse_flatMap_snd isKForcingSeq_cycleGraph_four

/-- Concrete connected $2$-regular equality witness with $\delta(G) = 2$: on `cycleGraph 4` at
$k = 2$, $F_2(C_4) = 1$ and $\gamma_{\mathrm{gr}}^{Z, 2}(C_4) = 3 = |V(C_4)| - F_2(C_4)$. -/
theorem equality_witness_cycleGraph_four :
    (cycleGraph 4).Connected ∧
      (cycleGraph 4).minDegree = 2 ∧
      (cycleGraph 4).kForcingNumber 2 = 1 ∧
      (cycleGraph 4).kZGrundyDominationNumber 2 = 3 ∧
      (cycleGraph 4).kZGrundyDominationNumber 2 =
        Fintype.card (Fin 4) - (cycleGraph 4).kForcingNumber 2 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦
    cycleGraph_degree_three_le (n := 1) (v := v)
  have hdeg : (cycleGraph 4).minDegree = 2 := hreg.minDegree_eq
  have hkf_set : (cycleGraph 4).IsKForcingSet 2 ({0} : Set (Fin 4)) := by
    refine isKForcingSet_of_isKForcingSeq isKForcingSeq_cycleGraph_four ?_
    ext v
    fin_cases v <;> simp
  have hkf : (cycleGraph 4).kForcingNumber 2 = 1 := by
    refine le_antisymm ?_ ((cycleGraph 4).one_le_kForcingNumber 2)
    calc
      (cycleGraph 4).kForcingNumber 2 ≤ ({0} : Set (Fin 4)).ncard :=
        (cycleGraph 4).kForcingNumber_le_of_isKForcingSet hkf_set
      _ = 1 := Set.ncard_singleton 0
  have hkzg_le : (cycleGraph 4).kZGrundyDominationNumber 2 ≤ 3 := by
    have hup := kZGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      (cycleGraph 4) (k := 2) (by decide) (by rw [hdeg])
    rw [Fintype.card_fin, hdeg] at hup
    exact hup
  have hkzg_ge : 3 ≤ (cycleGraph 4).kZGrundyDominationNumber 2 := by
    simpa using isKZGrundySeq_cycleGraph_four.length_le_kZGrundyDominationNumber
  have hkzg : (cycleGraph 4).kZGrundyDominationNumber 2 = 3 := le_antisymm hkzg_le hkzg_ge
  refine ⟨hconn, hdeg, hkf, hkzg, ?_⟩
  rw [hkzg, hkf, Fintype.card_fin]

/-- Explicit sequential $2$-forcing chain from `{1}` on `pathGraph 3` (whose reversed batch is
`[0, 2]` of length `2`, strictly shorter than the $2$-$Z$-sequence `[0, 2, 1]` of length `3`). -/
theorem isKForcingSeq_pathGraph_three :
    (pathGraph 3).IsKForcingSeq 2 ({1} : Set (Fin 3)) [(1, [0, 2])] := by
  rw [isKForcingSeq_iff]
  intro i
  fin_cases i
  refine ⟨by rw [mem_kForcingPrefix]; exact Or.inl (Set.mem_singleton 1), by decide,
    fun v ↦ ?_, by decide, by decide⟩
  fin_cases v <;> simp [pathGraph_adj]

/-- Strictness witness for the $k$-forcing lower bound at $k = 2$:
$\gamma_{\mathrm{gr}}^{Z, 2}(P_3) = 3 > 2 = |V(P_3)| - F_2(P_3)$. -/
theorem natCard_sub_kForcingNumber_lt_kZGrundyDominationNumber_pathGraph_three :
    Nat.card (Fin 3) - (pathGraph 3).kForcingNumber 2 <
      (pathGraph 3).kZGrundyDominationNumber 2 := by
  have hge := isKZGrundySeq_two_pathGraph_three.length_le_kZGrundyDominationNumber
  rw [kForcingNumber_pathGraph (by decide) (by decide), Nat.card_fin] at *
  dsimp at hge; omega

/-- Strictness witness for `thm_relation_to_kforcing` at $k = 2$: `pathGraph 3` is connected
with $\delta(P_3) = 1 < 2$, $F_2(P_3) = 1$, and
$\gamma_{\mathrm{gr}}^{Z, 2}(P_3) = 3 > 2 = |V(P_3)| - F_2(P_3)$. -/
theorem strictness_witness_pathGraph_three :
    (pathGraph 3).Connected ∧
      (pathGraph 3).minDegree = 1 ∧
      (pathGraph 3).kForcingNumber 2 = 1 ∧
      (pathGraph 3).kZGrundyDominationNumber 2 = 3 ∧
      Nat.card (Fin 3) - (pathGraph 3).kForcingNumber 2 <
        (pathGraph 3).kZGrundyDominationNumber 2 := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg : (pathGraph 3).minDegree = 1 := by
    refine le_antisymm (hdeg0 ▸ (pathGraph 3).minDegree_le_degree 0)
      ((pathGraph 3).le_minDegree_of_forall_le_degree 1 fun v ↦ ?_)
    fin_cases v <;> decide
  have hkf : (pathGraph 3).kForcingNumber 2 = 1 := kForcingNumber_pathGraph (by decide) (by decide)
  have hkzg_le : (pathGraph 3).kZGrundyDominationNumber 2 ≤ 3 := by
    simpa [Nat.card_fin] using (pathGraph 3).kZGrundyDominationNumber_le_natCard 2
  have hkzg_ge : 3 ≤ (pathGraph 3).kZGrundyDominationNumber 2 := by
    simpa using isKZGrundySeq_two_pathGraph_three.length_le_kZGrundyDominationNumber
  have hkzg : (pathGraph 3).kZGrundyDominationNumber 2 = 3 := le_antisymm hkzg_le hkzg_ge
  refine ⟨hconn, hdeg, hkf, hkzg, ?_⟩
  exact natCard_sub_kForcingNumber_lt_kZGrundyDominationNumber_pathGraph_three

end Witnesses

end Papers.arxiv_2212_09861

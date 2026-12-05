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
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2212_09861.DegreeBounds

/-!
# Complete Bipartite Graphs (Subsection 4.3)

Formalization under standard Lean axioms of Subsection 4.3 (`subsec:completebipartite`) and the
associated Section 2 tightness remarks from Rebekah Herrman and Stephen G. Z. Smith, *Extending
Grundy domination to $k$-Grundy domination* (`arXiv:2212.09861`), determining the four
$k$-Grundy domination parameters of complete bipartite graphs $K_{m, n}$ under the standing
assumption $1 \le k \le n \le m$.

## Main declarations

- **Degrees and minimum degree**: `instDecidableRelCompleteBipartiteGraphAdj`,
  `degree_completeBipartiteGraph_inl`, `degree_completeBipartiteGraph_inr`, and
  `minDegree_completeBipartiteGraph`.
- **Individual $k$-Grundy domination formulas for $K_{m, n}$**:
  `kGrundyDominationNumber_completeBipartiteGraph`,
  `kLGrundyDominationNumber_completeBipartiteGraph`,
  `kZGrundyDominationNumber_completeBipartiteGraph_of_lt`,
  `kZGrundyDominationNumber_completeBipartiteGraph_self`,
  `kZGrundyDominationNumber_completeBipartiteGraph_of_eq`,
  `kZGrundyDominationNumber_completeBipartiteGraph`, and
  `kTGrundyDominationNumber_completeBipartiteGraph`.
- **Combined complete bipartite theorem**: `thm_complete_bipartite`.
- **Tightness remarks and boundary sanity check**:
  `kZGrundyDominationNumber_completeBipartiteGraph_eq_kTGrundyDominationNumber`,
  `kZGrundyDominationNumber_completeBipartiteGraph_eq_kGrundyDominationNumber`, and
  `completeBipartiteGraph_two_two_kLGrundyDominationNumber_zero`.

## Source correspondence

Formalizes `Main.tex`, Subsection 4.3 (Theorem 4.3) together with the complete-bipartite
tightness remarks in Section 2, under the standing Section 1 hypothesis $1 \le k \le \delta(G)$
and a $k = 0$ boundary check on $K_{2, 2}$.
-/

@[expose] public section

namespace Papers.arxiv_2212_09861

open SimpleGraph

/-! ### 1. Degrees and Minimum Degree of Complete Bipartite Graphs -/

section Degrees

/-- Decidability of adjacency in `completeBipartiteGraph V W`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

private lemma completeBipartiteGraph_adj_iff_isLeft_ne {V W : Type*} (v w : V ⊕ W) :
    (completeBipartiteGraph V W).Adj v w ↔ v.isLeft ≠ w.isLeft := by
  cases v <;> cases w <;> simp [completeBipartiteGraph_adj]

private lemma neighborSet_completeBipartiteGraph_inl (m n : ℕ) (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inl i) = Set.range Sum.inr := by
  ext w
  cases w with
  | inl a => simp [mem_neighborSet, completeBipartiteGraph_adj]
  | inr b => simp [mem_neighborSet, completeBipartiteGraph_adj]

private lemma neighborSet_completeBipartiteGraph_inr (m n : ℕ) (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inr j) = Set.range Sum.inl := by
  ext w
  cases w with
  | inl a => simp [mem_neighborSet, completeBipartiteGraph_adj]
  | inr b => simp [mem_neighborSet, completeBipartiteGraph_adj]

private lemma ncard_neighborSet_completeBipartiteGraph_inl (m n : ℕ) (i : Fin m) :
    ((completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inl i)).ncard = n := by
  rw [neighborSet_completeBipartiteGraph_inl, ← Set.image_univ,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_fin]

private lemma ncard_neighborSet_completeBipartiteGraph_inr (m n : ℕ) (j : Fin n) :
    ((completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inr j)).ncard = m := by
  rw [neighborSet_completeBipartiteGraph_inr, ← Set.image_univ,
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_fin]

/-- Every vertex on the left part of `completeBipartiteGraph (Fin m) (Fin n)` has degree `n`. -/
theorem degree_completeBipartiteGraph_inl {m n : ℕ}
    {_ : DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj} (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i) = n := by
  rw [← ncard_neighborSet, ncard_neighborSet_completeBipartiteGraph_inl]

/-- Every vertex on the right part of `completeBipartiteGraph (Fin m) (Fin n)` has degree `m`. -/
theorem degree_completeBipartiteGraph_inr {m n : ℕ}
    {_ : DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj} (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr j) = m := by
  rw [← ncard_neighborSet, ncard_neighborSet_completeBipartiteGraph_inr]

/-- For $1 \le n \le m$, the complete bipartite graph $K_{m, n}$ has minimum degree
$\delta(K_{m, n}) = n$. -/
theorem minDegree_completeBipartiteGraph {m n : ℕ}
    {_ : DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj}
    (hn : 1 ≤ n) (hnm : n ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin n)).minDegree = n := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · have hle := (completeBipartiteGraph (Fin m) (Fin n)).minDegree_le_degree
      (Sum.inl ⟨0, by omega⟩)
    rwa [degree_completeBipartiteGraph_inl] at hle
  · refine (completeBipartiteGraph (Fin m) (Fin n)).le_minDegree_of_forall_le_degree n fun v ↦ ?_
    cases v with
    | inl i => rw [degree_completeBipartiteGraph_inl]
    | inr j => rw [degree_completeBipartiteGraph_inr]; exact hnm

end Degrees

/-! ### 2. Sequence Constructions and Counting Lemmas -/

section Helpers

private def leftThenRightSeq (m n a b : ℕ) (ha : a ≤ m) (hb : b ≤ n) :
    List (Fin m ⊕ Fin n) :=
  (List.finRange a).map (fun i ↦ Sum.inl ⟨i.1, lt_of_lt_of_le i.2 ha⟩) ++
    (List.finRange b).map (fun j ↦ Sum.inr ⟨j.1, lt_of_lt_of_le j.2 hb⟩)

private lemma leftThenRightSeq_length (m n a b : ℕ) (ha : a ≤ m) (hb : b ≤ n) :
    (leftThenRightSeq m n a b ha hb).length = a + b := by
  simp [leftThenRightSeq]

private lemma leftThenRightSeq_nodup (m n a b : ℕ) (ha : a ≤ m) (hb : b ≤ n) :
    (leftThenRightSeq m n a b ha hb).Nodup := by
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine (List.nodup_finRange a).map fun x y hxy ↦ ?_
    simp only [Sum.inl.injEq, Fin.ext_iff] at hxy
    exact Fin.ext hxy
  · refine (List.nodup_finRange b).map fun x y hxy ↦ ?_
    simp only [Sum.inr.injEq, Fin.ext_iff] at hxy
    exact Fin.ext hxy
  · intro x hx y hy hxy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact Sum.inl_ne_inr hxy

private lemma leftThenRightSeq_getElem_lt {m n a b : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    {i : ℕ} (hi : i < a) :
    (leftThenRightSeq m n a b ha hb)[i]'(by
      rw [leftThenRightSeq_length]; omega) = Sum.inl ⟨i, lt_of_lt_of_le hi ha⟩ := by
  simp only [leftThenRightSeq]
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map, List.getElem_finRange]
  simp

private lemma leftThenRightSeq_getElem_ge {m n a b : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    {i : ℕ} (hia : a ≤ i) (hib : i < a + b) :
    (leftThenRightSeq m n a b ha hb)[i]'(by
      rw [leftThenRightSeq_length]; omega) =
      Sum.inr ⟨i - a, lt_of_lt_of_le (by omega) hb⟩ := by
  simp only [leftThenRightSeq]
  rw [List.getElem_append_right (by simpa using hia), List.getElem_map, List.getElem_finRange]
  simp

private lemma ncard_filter_lt_le {N : ℕ} (P : Fin N → Prop) (i : Fin N) :
    ({j : Fin N | j < i ∧ P j}).ncard ≤ i.1 := by
  have hsub : Fin.val '' {j : Fin N | j < i ∧ P j} ⊆ (Finset.range i.1 : Set ℕ) := by
    rintro _ ⟨j, ⟨hj, _⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj)
  calc
    ({j : Fin N | j < i ∧ P j}).ncard
        = (Fin.val '' {j : Fin N | j < i ∧ P j}).ncard :=
          (Set.ncard_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range i.1 : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = i.1 := by rw [Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_closedNeighborSet_inl_zero_lt {m n a b : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    (h0m : 0 < m) (i : Fin (leftThenRightSeq m n a b ha hb).length) :
    ({j : Fin (leftThenRightSeq m n a b ha hb).length |
      j < i ∧
        (Sum.inl ⟨0, h0m⟩ : Fin m ⊕ Fin n) ∈
          (completeBipartiteGraph (Fin m) (Fin n)).closedNeighborSet
            (leftThenRightSeq m n a b ha hb)[j]}).ncard ≤ (i.1 - a) + 1 := by
  let S := leftThenRightSeq m n a b ha hb
  let A := {j : Fin S.length |
    j < i ∧ (Sum.inl ⟨0, h0m⟩ : Fin m ⊕ Fin n) ∈
      (completeBipartiteGraph (Fin m) (Fin n)).closedNeighborSet S[j]}
  have hsub : Fin.val '' A ⊆ insert 0 (Finset.Ico a i.1 : Set ℕ) := by
    rintro _ ⟨j, ⟨hji, hjmem⟩, rfl⟩
    by_cases hja : j.1 < a
    · have hget : S[j] = Sum.inl ⟨j.1, lt_of_lt_of_le hja ha⟩ :=
        leftThenRightSeq_getElem_lt ha hb hja
      rw [hget, mem_closedNeighborSet, completeBipartiteGraph_adj] at hjmem
      rcases hjmem with heq | hadj
      · left
        simp only [Sum.inl.injEq, Fin.ext_iff] at heq
        exact heq.symm
      · simp at hadj
    · right
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, hji⟩)
  calc
    A.ncard = (Fin.val '' A).ncard := (Set.ncard_image_of_injective A Fin.val_injective).symm
    _ ≤ (insert 0 (Finset.Ico a i.1 : Set ℕ)).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).insert 0)
    _ ≤ (Finset.Ico a i.1 : Set ℕ).ncard + 1 := Set.ncard_insert_le 0 _
    _ = (i.1 - a) + 1 := by rw [Set.ncard_coe_finset, Nat.card_Ico]

private lemma ncard_neighborSet_inl_lt_of_ge {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (h0m : 0 < m) (i : Fin (leftThenRightSeq m n k k hkm hkn).length) :
    ({j : Fin (leftThenRightSeq m n k k hkm hkn).length |
      j < i ∧
        (Sum.inl ⟨0, h0m⟩ : Fin m ⊕ Fin n) ∈
          (completeBipartiteGraph (Fin m) (Fin n)).neighborSet
            (leftThenRightSeq m n k k hkm hkn)[j]}).ncard ≤ i.1 - k := by
  let S := leftThenRightSeq m n k k hkm hkn
  let A := {j : Fin S.length |
    j < i ∧ (Sum.inl ⟨0, h0m⟩ : Fin m ⊕ Fin n) ∈
      (completeBipartiteGraph (Fin m) (Fin n)).neighborSet S[j]}
  have hsub : Fin.val '' A ⊆ (Finset.Ico k i.1 : Set ℕ) := by
    rintro _ ⟨j, ⟨hji, hjmem⟩, rfl⟩
    by_cases hjk : j.1 < k
    · have hget : S[j] = Sum.inl ⟨j.1, lt_of_lt_of_le hjk hkm⟩ :=
        leftThenRightSeq_getElem_lt hkm hkn hjk
      rw [hget, mem_neighborSet, completeBipartiteGraph_adj] at hjmem
      simp at hjmem
    · exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, hji⟩)
  calc
    A.ncard = (Fin.val '' A).ncard := (Set.ncard_image_of_injective A Fin.val_injective).symm
    _ ≤ (Finset.Ico k i.1 : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = i.1 - k := by rw [Set.ncard_coe_finset, Nat.card_Ico]

private lemma ncard_closedNeighborSet_inl_k_lt {m n k : ℕ} (hkm : k < m) (hkn : k ≤ n)
    (i : Fin (leftThenRightSeq m n k k (le_of_lt hkm) hkn).length) :
    ({j : Fin (leftThenRightSeq m n k k (le_of_lt hkm) hkn).length |
      j < i ∧
        (Sum.inl ⟨k, hkm⟩ : Fin m ⊕ Fin n) ∈
          (completeBipartiteGraph (Fin m) (Fin n)).closedNeighborSet
            (leftThenRightSeq m n k k (le_of_lt hkm) hkn)[j]}).ncard ≤ i.1 - k := by
  let S := leftThenRightSeq m n k k (le_of_lt hkm) hkn
  let A := {j : Fin S.length |
    j < i ∧ (Sum.inl ⟨k, hkm⟩ : Fin m ⊕ Fin n) ∈
      (completeBipartiteGraph (Fin m) (Fin n)).closedNeighborSet S[j]}
  have hsub : Fin.val '' A ⊆ (Finset.Ico k i.1 : Set ℕ) := by
    rintro _ ⟨j, ⟨hji, hjmem⟩, rfl⟩
    by_cases hjk : j.1 < k
    · have hget : S[j] = Sum.inl ⟨j.1, lt_of_lt_of_le hjk (le_of_lt hkm)⟩ :=
        leftThenRightSeq_getElem_lt (le_of_lt hkm) hkn hjk
      rw [hget, mem_closedNeighborSet, completeBipartiteGraph_adj] at hjmem
      rcases hjmem with heq | hadj
      · simp only [Sum.inl.injEq, Fin.ext_iff] at heq
        omega
      · simp at hadj
    · exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, hji⟩)
  calc
    A.ncard = (Fin.val '' A).ncard := (Set.ncard_image_of_injective A Fin.val_injective).symm
    _ ≤ (Finset.Ico k i.1 : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = i.1 - k := by rw [Set.ncard_coe_finset, Nat.card_Ico]

private lemma card_filter_isLeft_le_of_isKTGrundySeq {m n k : ℕ} {S : List (Fin m ⊕ Fin n)}
    (hS : (completeBipartiteGraph (Fin m) (Fin n)).IsKTGrundySeq k S) (b : Bool) :
    (Finset.univ.filter fun j : Fin S.length ↦ (S[j]).isLeft = b).card ≤ k := by
  classical
  let F := Finset.univ.filter fun j : Fin S.length ↦ (S[j]).isLeft = b
  change F.card ≤ k
  by_cases hF : F.Nonempty
  · let i := F.max' hF
    have hiF : i ∈ F := F.max'_mem hF
    have hib : (S[i]).isLeft = b := (Finset.mem_filter.mp hiF).2
    rw [isKTGrundySeq_iff] at hS
    obtain ⟨w, hw⟩ := hS.2 i
    rw [mem_kTGrundyFootprint_iff, mem_neighborSet,
      completeBipartiteGraph_adj_iff_isLeft_ne] at hw
    have hw_ne : w.isLeft ≠ b := by
      intro hwb
      exact hw.1 (hib.trans hwb.symm)
    have hsub : (F.erase i : Set (Fin S.length)) ⊆
        {j : Fin S.length |
          j < i ∧ w ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborSet S[j]} := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_erase] at hj
      have hj_le : j ≤ i := F.le_max' j hj.2
      have hjb : (S[j]).isLeft = b := (Finset.mem_filter.mp hj.2).2
      refine ⟨lt_of_le_of_ne hj_le hj.1, ?_⟩
      rw [mem_neighborSet, completeBipartiteGraph_adj_iff_isLeft_ne]
      exact fun hEq ↦ hw_ne (hEq.symm.trans hjb)
    have hcard_erase : (F.erase i).card < k := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt hw.2
    rw [Finset.card_erase_of_mem hiF] at hcard_erase
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
    exact Nat.zero_le k

private lemma kTGrundyDominationNumber_completeBipartiteGraph_le (m n k : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).kTGrundyDominationNumber k ≤ 2 * k := by
  classical
  refine ((completeBipartiteGraph (Fin m) (Fin n)).kTGrundyDominationNumber_le_iff k _).mpr
    fun S hS ↦ ?_
  have hL := card_filter_isLeft_le_of_isKTGrundySeq hS true
  have hR := card_filter_isLeft_le_of_isKTGrundySeq hS false
  have hpart : (Finset.univ.filter fun j : Fin S.length ↦ (S[j]).isLeft = true) ∪
      (Finset.univ.filter fun j : Fin S.length ↦ (S[j]).isLeft = false) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases (S[j]).isLeft <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin S.length ↦ (S[j]).isLeft = true)
      (Finset.univ.filter fun j : Fin S.length ↦ (S[j]).isLeft = false) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    simp_all
  have hcard : S.length =
      (Finset.univ.filter fun j : Fin S.length ↦ (S[j]).isLeft = true).card +
      (Finset.univ.filter fun j : Fin S.length ↦ (S[j]).isLeft = false).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
  omega

private lemma kTGrundyDominationNumber_completeBipartiteGraph_of_le {m n k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).kTGrundyDominationNumber k = 2 * k := by
  refine le_antisymm (kTGrundyDominationNumber_completeBipartiteGraph_le m n k) ?_
  let S := leftThenRightSeq m n k k hkm hkn
  have hlen : S.length = 2 * k := by
    rw [leftThenRightSeq_length]
    omega
  have hseq : (completeBipartiteGraph (Fin m) (Fin n)).IsKTGrundySeq k S := by
    rw [isKTGrundySeq_iff]
    refine ⟨leftThenRightSeq_nodup m n k k hkm hkn, fun i ↦ ?_⟩
    by_cases hik : i.1 < k
    · have hget : S[i] = Sum.inl ⟨i.1, lt_of_lt_of_le hik hkm⟩ :=
        leftThenRightSeq_getElem_lt hkm hkn hik
      refine ⟨Sum.inr ⟨0, by omega⟩, (mem_kTGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_neighborSet, hget, completeBipartiteGraph_adj]
        simp
      · exact (ncard_filter_lt_le _ i).trans_lt hik
    · have hik2 : i.1 < k + k := i.2.trans_eq (leftThenRightSeq_length m n k k hkm hkn)
      have hget : S[i] = Sum.inr ⟨i.1 - k, by omega⟩ :=
        leftThenRightSeq_getElem_ge hkm hkn (by omega) hik2
      refine ⟨Sum.inl ⟨0, by omega⟩, (mem_kTGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_neighborSet, hget, completeBipartiteGraph_adj]
        simp
      · exact (ncard_neighborSet_inl_lt_of_ge hkm hkn (by omega) i).trans_lt (by omega)
  simpa [hlen] using hseq.length_le_kTGrundyDominationNumber

end Helpers

/-! ### 3. Exact $k$-Grundy Domination Numbers of $K_{m, n}$ -/

section CompleteBipartite

/-- For $1 \le k \le n \le m$, the $k$-Grundy domination number of $K_{m, n}$ is
$\gamma_{\mathrm{gr}}^k(K_{m, n}) = m + k - 1$. -/
theorem kGrundyDominationNumber_completeBipartiteGraph {m n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin n)).kGrundyDominationNumber k = m + k - 1 := by
  classical
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hmin : (completeBipartiteGraph (Fin m) (Fin n)).minDegree = n :=
    minDegree_completeBipartiteGraph (hk.trans hkn) hnm
  have hup : (completeBipartiteGraph (Fin m) (Fin n)).kGrundyDominationNumber k ≤ m + k - 1 := by
    have hle := kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      (completeBipartiteGraph (Fin m) (Fin n)) hk (hkn.trans_eq hmin.symm)
    simpa [hmin, Fintype.card_sum, Fintype.card_fin] using hle
  let S := leftThenRightSeq m n m (k - 1) le_rfl (by omega)
  have hlen : S.length = m + k - 1 := by
    rw [leftThenRightSeq_length]
    omega
  have hseq : (completeBipartiteGraph (Fin m) (Fin n)).IsKGrundySeq k S := by
    rw [isKGrundySeq_iff]
    refine ⟨leftThenRightSeq_nodup m n m (k - 1) le_rfl (by omega), fun i ↦ ?_⟩
    by_cases him : i.1 < m
    · have hget : S[i] = Sum.inl ⟨i.1, him⟩ :=
        leftThenRightSeq_getElem_lt le_rfl (by omega) him
      refine ⟨S[i], (mem_kGrundyFootprint_iff ..).mpr
        ⟨(completeBipartiteGraph (Fin m) (Fin n)).self_mem_closedNeighborSet S[i], ?_⟩⟩
      have hemp : {j : Fin S.length |
          j < i ∧ S[i] ∈ (completeBipartiteGraph (Fin m) (Fin n)).closedNeighborSet S[j]} =
          ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hji hjmem
        have hjm : j.1 < m := lt_trans hji him
        have hgetj : S[j] = Sum.inl ⟨j.1, hjm⟩ :=
          leftThenRightSeq_getElem_lt le_rfl (by omega) hjm
        rw [hget, hgetj, mem_closedNeighborSet, completeBipartiteGraph_adj] at hjmem
        rcases hjmem with heq | hadj
        · simp only [Sum.inl.injEq, Fin.ext_iff] at heq
          have hji' : j.1 < i.1 := hji
          omega
        · simp at hadj
      rw [hemp, Set.ncard_empty]
      exact hk
    · have him2 : i.1 < m + (k - 1) :=
        i.2.trans_eq (leftThenRightSeq_length m n m (k - 1) le_rfl (by omega))
      have hget : S[i] = Sum.inr ⟨i.1 - m, by omega⟩ :=
        leftThenRightSeq_getElem_ge le_rfl (by omega) (by omega) him2
      refine ⟨Sum.inl ⟨0, by omega⟩, (mem_kGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_closedNeighborSet, hget, completeBipartiteGraph_adj]
        right
        simp
      · exact (ncard_closedNeighborSet_inl_zero_lt le_rfl (by omega) (by omega) i).trans_lt
          (by omega)
  have hlow : m + k - 1 ≤ (completeBipartiteGraph (Fin m) (Fin n)).kGrundyDominationNumber k := by
    simpa [hlen] using hseq.length_le_kGrundyDominationNumber
  exact le_antisymm hup hlow

/-- For $1 \le k \le n \le m$, the $k$-$L$-Grundy domination number of $K_{m, n}$ is
$\gamma_{\mathrm{gr}}^{L, k}(K_{m, n}) = m + k$. -/
theorem kLGrundyDominationNumber_completeBipartiteGraph {m n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin n)).kLGrundyDominationNumber k = m + k := by
  classical
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hmin : (completeBipartiteGraph (Fin m) (Fin n)).minDegree = n :=
    minDegree_completeBipartiteGraph (hk.trans hkn) hnm
  have hup : (completeBipartiteGraph (Fin m) (Fin n)).kLGrundyDominationNumber k ≤ m + k := by
    have hle := kLGrundyDominationNumber_le_card_sub_minDegree_add
      (completeBipartiteGraph (Fin m) (Fin n)) k
    simpa [hmin, Fintype.card_sum, Fintype.card_fin] using hle
  have hsep := kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber
    (G := completeBipartiteGraph (Fin m) (Fin n)) hk (hkn.trans_eq hmin.symm)
  rw [kGrundyDominationNumber_completeBipartiteGraph hk hkn hnm] at hsep
  omega

/-- For $1 \le k < m$ and $k \le n$, the $k$-$Z$-Grundy domination number of $K_{m, n}$ is
$\gamma_{\mathrm{gr}}^{Z, k}(K_{m, n}) = 2k$. -/
theorem kZGrundyDominationNumber_completeBipartiteGraph_of_lt {m n k : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hkn : k ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).kZGrundyDominationNumber k = 2 * k := by
  have hup : (completeBipartiteGraph (Fin m) (Fin n)).kZGrundyDominationNumber k ≤ 2 * k :=
    ((completeBipartiteGraph (Fin m) (Fin n)).kZGrundyDominationNumber_le_kTGrundyDominationNumber
      k).trans (kTGrundyDominationNumber_completeBipartiteGraph_le m n k)
  let S := leftThenRightSeq m n k k (le_of_lt hkm) hkn
  have hlen : S.length = 2 * k := by
    rw [leftThenRightSeq_length]
    omega
  have hseq : (completeBipartiteGraph (Fin m) (Fin n)).IsKZGrundySeq k S := by
    rw [isKZGrundySeq_iff]
    refine ⟨leftThenRightSeq_nodup m n k k (le_of_lt hkm) hkn, fun i ↦ ?_⟩
    by_cases hik : i.1 < k
    · have hget : S[i] = Sum.inl ⟨i.1, lt_of_lt_of_le hik (le_of_lt hkm)⟩ :=
        leftThenRightSeq_getElem_lt (le_of_lt hkm) hkn hik
      refine ⟨Sum.inr ⟨0, by omega⟩, (mem_kZGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_neighborSet, hget, completeBipartiteGraph_adj]
        simp
      · exact (ncard_filter_lt_le _ i).trans_lt hik
    · have hik2 : i.1 < k + k := i.2.trans_eq (leftThenRightSeq_length m n k k (le_of_lt hkm) hkn)
      have hget : S[i] = Sum.inr ⟨i.1 - k, by omega⟩ :=
        leftThenRightSeq_getElem_ge (le_of_lt hkm) hkn (by omega) hik2
      refine ⟨Sum.inl ⟨k, hkm⟩, (mem_kZGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_neighborSet, hget, completeBipartiteGraph_adj]
        simp
      · exact (ncard_closedNeighborSet_inl_k_lt hkm hkn i).trans_lt (by omega)
  have hlow : 2 * k ≤ (completeBipartiteGraph (Fin m) (Fin n)).kZGrundyDominationNumber k := by
    simpa [hlen] using hseq.length_le_kZGrundyDominationNumber
  exact le_antisymm hup hlow

/-- For $1 \le k$, the $k$-$Z$-Grundy domination number of $K_{k, k}$ is
$\gamma_{\mathrm{gr}}^{Z, k}(K_{k, k}) = 2k - 1$. -/
theorem kZGrundyDominationNumber_completeBipartiteGraph_self {k : ℕ} (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).kZGrundyDominationNumber k = 2 * k - 1 := by
  have hup : (completeBipartiteGraph (Fin k) (Fin k)).kZGrundyDominationNumber k ≤ 2 * k - 1 := by
    have hle :=
      (completeBipartiteGraph (Fin k) (Fin k)).kZGrundyDominationNumber_le_kGrundyDominationNumber k
    rw [kGrundyDominationNumber_completeBipartiteGraph hk le_rfl le_rfl] at hle
    omega
  let S := leftThenRightSeq k k k (k - 1) le_rfl (by omega)
  have hlen : S.length = 2 * k - 1 := by
    rw [leftThenRightSeq_length]
    omega
  have hseq : (completeBipartiteGraph (Fin k) (Fin k)).IsKZGrundySeq k S := by
    rw [isKZGrundySeq_iff]
    refine ⟨leftThenRightSeq_nodup k k k (k - 1) le_rfl (by omega), fun i ↦ ?_⟩
    by_cases hik : i.1 < k
    · have hget : S[i] = Sum.inl ⟨i.1, hik⟩ :=
        leftThenRightSeq_getElem_lt le_rfl (by omega) hik
      refine ⟨Sum.inr ⟨0, by omega⟩, (mem_kZGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_neighborSet, hget, completeBipartiteGraph_adj]
        simp
      · exact (ncard_filter_lt_le _ i).trans_lt hik
    · have hik2 : i.1 < k + (k - 1) :=
        i.2.trans_eq (leftThenRightSeq_length k k k (k - 1) le_rfl (by omega))
      have hget : S[i] = Sum.inr ⟨i.1 - k, by omega⟩ :=
        leftThenRightSeq_getElem_ge le_rfl (by omega) (by omega) hik2
      refine ⟨Sum.inl ⟨0, by omega⟩, (mem_kZGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_neighborSet, hget, completeBipartiteGraph_adj]
        simp
      · exact (ncard_closedNeighborSet_inl_zero_lt le_rfl (by omega) (by omega) i).trans_lt
          (by omega)
  have hlow : 2 * k - 1 ≤ (completeBipartiteGraph (Fin k) (Fin k)).kZGrundyDominationNumber k := by
    simpa [hlen] using hseq.length_le_kZGrundyDominationNumber
  exact le_antisymm hup hlow

/-- When $m = k$, $n = k$, and $1 \le k$, $\gamma_{\mathrm{gr}}^{Z, k}(K_{m, n}) = 2k - 1$. -/
theorem kZGrundyDominationNumber_completeBipartiteGraph_of_eq {m n k : ℕ}
    (hk : 1 ≤ k) (hm : m = k) (hn : n = k) :
    (completeBipartiteGraph (Fin m) (Fin n)).kZGrundyDominationNumber k = 2 * k - 1 := by
  subst hm
  subst hn
  exact kZGrundyDominationNumber_completeBipartiteGraph_self hk

/-- For $1 \le k \le n \le m$, the $k$-$Z$-Grundy domination number of $K_{m, n}$ is $2k$ when
$k < m$ and $2k - 1$ when $m = n = k$. -/
theorem kZGrundyDominationNumber_completeBipartiteGraph {m n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin n)).kZGrundyDominationNumber k =
      if k < m then 2 * k else 2 * k - 1 := by
  split_ifs with hkm
  · exact kZGrundyDominationNumber_completeBipartiteGraph_of_lt hk hkm hkn
  · exact kZGrundyDominationNumber_completeBipartiteGraph_of_eq hk (by omega) (by omega)

/-- For $1 \le k \le n \le m$, the total $k$-Grundy domination number of $K_{m, n}$ is
$\gamma_{\mathrm{gr}}^{t, k}(K_{m, n}) = 2k$. -/
theorem kTGrundyDominationNumber_completeBipartiteGraph {m n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin n)).kTGrundyDominationNumber k = 2 * k :=
  kTGrundyDominationNumber_completeBipartiteGraph_of_le hk (hkn.trans hnm) hkn

/-- Complete bipartite graph evaluation of all four $k$-Grundy domination numbers for
$1 \le k \le n \le m$. -/
theorem thm_complete_bipartite {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin n)).kGrundyDominationNumber k = m + k - 1 ∧
      (completeBipartiteGraph (Fin m) (Fin n)).kLGrundyDominationNumber k = m + k ∧
      (completeBipartiteGraph (Fin m) (Fin n)).kZGrundyDominationNumber k =
        (if k < m then 2 * k else 2 * k - 1) ∧
      (completeBipartiteGraph (Fin m) (Fin n)).kTGrundyDominationNumber k = 2 * k :=
  ⟨kGrundyDominationNumber_completeBipartiteGraph hk hkn hnm,
    kLGrundyDominationNumber_completeBipartiteGraph hk hkn hnm,
    kZGrundyDominationNumber_completeBipartiteGraph hk hkn hnm,
    kTGrundyDominationNumber_completeBipartiteGraph hk hkn hnm⟩

end CompleteBipartite

/-! ### 4. Tightness Remarks and Boundary Sanity Check -/

section TightnessAndBoundary

/-- Tightness of $\gamma_{\mathrm{gr}}^{Z, k}(G) \le \gamma_{\mathrm{gr}}^{t, k}(G)$ on
$K_{m, n}$: when $1 \le k < m$ and $k \le n$,
$\gamma_{\mathrm{gr}}^{Z, k}(K_{m, n}) = \gamma_{\mathrm{gr}}^{t, k}(K_{m, n})$. -/
theorem kZGrundyDominationNumber_completeBipartiteGraph_eq_kTGrundyDominationNumber
    {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hkn : k ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).kZGrundyDominationNumber k =
      (completeBipartiteGraph (Fin m) (Fin n)).kTGrundyDominationNumber k := by
  rw [kZGrundyDominationNumber_completeBipartiteGraph_of_lt hk hkm hkn,
    kTGrundyDominationNumber_completeBipartiteGraph_of_le hk (le_of_lt hkm) hkn]

/-- Tightness of $\gamma_{\mathrm{gr}}^{Z, k}(G) \le \gamma_{\mathrm{gr}}^k(G)$ on $K_{k, k}$:
when $1 \le k$, $\gamma_{\mathrm{gr}}^{Z, k}(K_{k, k}) = \gamma_{\mathrm{gr}}^k(K_{k, k})$. -/
theorem kZGrundyDominationNumber_completeBipartiteGraph_eq_kGrundyDominationNumber
    {k : ℕ} (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).kZGrundyDominationNumber k =
      (completeBipartiteGraph (Fin k) (Fin k)).kGrundyDominationNumber k := by
  rw [kZGrundyDominationNumber_completeBipartiteGraph_self hk,
    kGrundyDominationNumber_completeBipartiteGraph hk le_rfl le_rfl]
  omega

/-- Sanity boundary check at $k = 0$: on $K_{2, 2}$,
$\gamma_{\mathrm{gr}}^{L, 0}(K_{2, 2}) = 0 \ne 2 + 0$, confirming the necessity of $1 \le k$
in the complete-bipartite formula. -/
theorem completeBipartiteGraph_two_two_kLGrundyDominationNumber_zero :
    (completeBipartiteGraph (Fin 2) (Fin 2)).kLGrundyDominationNumber 0 = 0 ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).kLGrundyDominationNumber 0 ≠ 2 + 0 := by
  rw [(completeBipartiteGraph (Fin 2) (Fin 2)).kLGrundyDominationNumber_zero]
  decide

end TightnessAndBoundary

end Papers.arxiv_2212_09861

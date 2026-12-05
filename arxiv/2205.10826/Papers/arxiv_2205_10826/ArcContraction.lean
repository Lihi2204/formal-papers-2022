module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Lewandowski, Joanna Polcyn,
   Christian Reiher, "Two disjoint cycles in digraphs", arXiv:2205.10826,
   https://arxiv.org/abs/2205.10826, DOI: https://doi.org/10.1002/jgt.22972. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10826.Defs

/-!
# Minimal Counterexample Setup and Claims 3.1–3.6 (Arc Contraction)

This module formalizes the minimal-counterexample reduction and the first six claims of Section 3
of Mikołaj Lewandowski, Joanna Polcyn, and Christian Reiher, *Two disjoint cycles in digraphs*
(`arXiv:2205.10826`), under standard Lean axioms on canonical `Digraph` carriers:

1. **Minimal counterexamples**: `IsCounterexample`, `IsMinimalCounterexample`,
   `exists_isMinimalCounterexample`, isomorphism transfer `iso_fin_of_card`, and tail-induced
   subdigraph reduction `induce_tail_counterexample`.
2. **Claim 3.1 and outdegree-sequence properties `(i)`–`(iv)`**:
   `r_eq_one_of_isMinimalCounterexample`, `(i)` (`one_le_outDegreeSeqFin_zero`,
   `s_add_one_le_outDegreeSeqFin`), `(ii)` (`exists_ge_of_outDegreeSeqFin_two_mul_eq`),
   `(iii)` (`outDegreeSeqFin_eq_one_of_lt`), `(iv)` (`outDegreeSeqFin_eq_s_add_one_of_ge`),
   `outDegree_eq_one_or_s_add_one_le`, and `card_outDegree_lt_s_add_one`.
3. **Claim 3.2 and `(3.1)`**:
   `isLoopless_of_isMinimalCounterexample`, `outDegreeSeqFin_lt_n_of_isMinimalCounterexample`, and
   `s_add_two_le_n`.
4. **Claim 3.3**: `exists_dominatesSet_of_isTwoCycle`.
5. **Figure 3.3 and Claim 3.4**:
   `contractArc`, `not_hasCyclePacking_two_contractArc`, outdegree & arc-count tracking,
   `exists_dominatesSet_of_adj_of_not_adj`, and `card_dominatesSet_of_outDegree_eq_one`.
6. **Claim 3.5 and Claim 3.6**:
   `exists_cycle_induce_inNeighborSet` and `exists_isTwoCycle_of_isMinimalCounterexample`.

## Main declarations

- `Papers.arxiv_2205_10826.IsCounterexample`,
  `Papers.arxiv_2205_10826.IsMinimalCounterexample`,
  `Papers.arxiv_2205_10826.exists_isMinimalCounterexample`,
  `Papers.arxiv_2205_10826.iso_fin_of_card`,
  `Papers.arxiv_2205_10826.induce_tail_counterexample`
- `Papers.arxiv_2205_10826.r_eq_one_of_isMinimalCounterexample`,
  `Papers.arxiv_2205_10826.outDegreeSeqFin_eq_one_of_lt`,
  `Papers.arxiv_2205_10826.outDegreeSeqFin_eq_s_add_one_of_ge`,
  `Papers.arxiv_2205_10826.outDegree_eq_one_or_s_add_one_le`,
  `Papers.arxiv_2205_10826.card_outDegree_lt_s_add_one`
- `Papers.arxiv_2205_10826.isLoopless_of_isMinimalCounterexample`,
  `Papers.arxiv_2205_10826.s_add_two_le_n`,
  `Papers.arxiv_2205_10826.exists_dominatesSet_of_isTwoCycle`
- `Papers.arxiv_2205_10826.contractArc`,
  `Papers.arxiv_2205_10826.not_hasCyclePacking_two_contractArc`,
  `Papers.arxiv_2205_10826.exists_dominatesSet_of_adj_of_not_adj`,
  `Papers.arxiv_2205_10826.card_dominatesSet_of_outDegree_eq_one`
- `Papers.arxiv_2205_10826.exists_cycle_induce_inNeighborSet`,
  `Papers.arxiv_2205_10826.exists_isTwoCycle_of_isMinimalCounterexample`

## Source correspondence

- `main.tex` (`arXiv:2205.10826`, lines 439–584):
  - Minimal counterexample setup (lines 439–443): `IsCounterexample`, `IsMinimalCounterexample`,
    `exists_isMinimalCounterexample`.
  - Claim 3.1 (lines 445–455): `r_eq_one_of_isMinimalCounterexample`.
  - Properties `(i)`–`(iv)` (`\label{it:1,it:2,it:3,it:4}`, lines 457–467):
    `one_le_outDegreeSeqFin_zero`, `s_add_one_le_outDegreeSeqFin`,
    `exists_ge_of_outDegreeSeqFin_two_mul_eq`, `outDegreeSeqFin_eq_one_of_lt`,
    `outDegreeSeqFin_eq_s_add_one_of_ge`.
  - Claim 3.2 (`\label{clm:loop}`, lines 469–479) and `(3.1)` (`\label{eq:sn}`, lines 481–485):
    `isLoopless_of_isMinimalCounterexample`, `outDegreeSeqFin_lt_n_of_isMinimalCounterexample`,
    `s_add_two_le_n`.
  - Claim 3.3 (`\label{clm:dom}`, lines 488–496): `exists_dominatesSet_of_isTwoCycle`.
  - Figure 3.3 (`\label{fig:Gstar}`, lines 511–539) & Claim 3.4 (`\label{clm:contract}`, lines
    498–552): `contractArc`, `not_hasCyclePacking_two_contractArc`,
    `exists_dominatesSet_of_adj_of_not_adj`, `card_dominatesSet_of_outDegree_eq_one`.
  - Claim 3.5 (`\label{clm:incycle}`, lines 554–569): `exists_cycle_induce_inNeighborSet`.
  - Claim 3.6 (`\label{clm:2ex}`, lines 571–584): `exists_isTwoCycle_of_isMinimalCounterexample`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2205_10826

/-! ### Section 1: Minimal Counterexample Setup and Transfer Lemmas -/

section MinimalCounterexample

/-- A counterexample to the reverse direction of Theorem 1.4: a digraph `D` on `Fin n` whose
sorted outdegree sequence is `(r, s)`-large while `D` contains no two vertex-disjoint cycles. -/
def IsCounterexample (n r s : ℕ) (D : Digraph (Fin n)) : Prop :=
  IsRSLarge (outDegreeSeqFin D) r s ∧ ¬ D.HasCyclePacking 2

lemma isCounterexample_def (n r s : ℕ) (D : Digraph (Fin n)) :
    IsCounterexample n r s D = (IsRSLarge (outDegreeSeqFin D) r s ∧ ¬ D.HasCyclePacking 2) := by
  rfl

@[simp, grind =] theorem isCounterexample_iff {n r s : ℕ} {D : Digraph (Fin n)} :
    IsCounterexample n r s D ↔ IsRSLarge (outDegreeSeqFin D) r s ∧ ¬ D.HasCyclePacking 2 := by
  rfl

/-- A counterexample `(n, r, s, D)` minimizing `n + D.arcCount + s`. -/
def IsMinimalCounterexample (n r s : ℕ) (D : Digraph (Fin n)) : Prop :=
  IsCounterexample n r s D ∧
    ∀ {n' r' s' : ℕ} {D' : Digraph (Fin n')}, IsCounterexample n' r' s' D' →
      n + D.arcCount + s ≤ n' + D'.arcCount + s'

lemma isMinimalCounterexample_def (n r s : ℕ) (D : Digraph (Fin n)) :
    IsMinimalCounterexample n r s D =
      (IsCounterexample n r s D ∧
        ∀ {n' r' s' : ℕ} {D' : Digraph (Fin n')}, IsCounterexample n' r' s' D' →
          n + D.arcCount + s ≤ n' + D'.arcCount + s') := by
  rfl

@[simp, grind =] theorem isMinimalCounterexample_iff {n r s : ℕ} {D : Digraph (Fin n)} :
    IsMinimalCounterexample n r s D ↔
      IsCounterexample n r s D ∧
        ∀ {n' r' s' : ℕ} {D' : Digraph (Fin n')}, IsCounterexample n' r' s' D' →
          n + D.arcCount + s ≤ n' + D'.arcCount + s' := by
  rfl

/-- Extract `(r, s)`-largeness from `IsMinimalCounterexample`. -/
theorem IsMinimalCounterexample.isRSLarge {n r s : ℕ} {D : Digraph (Fin n)}
    (h : IsMinimalCounterexample n r s D) : IsRSLarge (outDegreeSeqFin D) r s := by
  exact h.1.1

/-- Extract `¬ D.HasCyclePacking 2` from `IsMinimalCounterexample`. -/
theorem IsMinimalCounterexample.not_hasCyclePacking {n r s : ℕ} {D : Digraph (Fin n)}
    (h : IsMinimalCounterexample n r s D) : ¬ D.HasCyclePacking 2 := by
  exact h.1.2

/-- Extract the minimality inequality from `IsMinimalCounterexample`. -/
theorem IsMinimalCounterexample.minimality {n r s : ℕ} {D : Digraph (Fin n)}
    (h : IsMinimalCounterexample n r s D) {n' r' s' : ℕ} {D' : Digraph (Fin n')}
    (hc : IsCounterexample n' r' s' D') : n + D.arcCount + s ≤ n' + D'.arcCount + s' := by
  exact h.2 hc

/-- Existence of a minimal counterexample whenever any counterexample exists. -/
theorem exists_isMinimalCounterexample
    (hex : ∃ (n r s : ℕ) (D : Digraph (Fin n)), IsCounterexample n r s D) :
    ∃ (n r s : ℕ) (D : Digraph (Fin n)), IsMinimalCounterexample n r s D := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ (n r s : ℕ) (D : Digraph (Fin n)),
    IsCounterexample n r s D ∧ n + D.arcCount + s = m
  have hP : ∃ m, P m := by
    obtain ⟨n, r, s, D, hc⟩ := hex
    exact ⟨n + D.arcCount + s, n, r, s, D, hc, rfl⟩
  obtain ⟨n, r, s, D, hc, hm⟩ := Nat.find_spec hP
  refine ⟨n, r, s, D, hc, fun {n' r' s' D'} hc' ↦ ?_⟩
  rw [hm]
  exact Nat.find_min' hP ⟨n', r', s', D', hc', rfl⟩

/-- Transfer any finite digraph `D' : Digraph V` with `Fintype.card V = m` along an equivalence to
`Digraph (Fin m)`, preserving `arcCount`, `HasCyclePacking 2`, and `outDegreeSeqFin`. -/
theorem iso_fin_of_card {V : Type*} [Fintype V] (D' : Digraph V) {m : ℕ}
    (hm : Fintype.card V = m) :
    ∃ E : Digraph (Fin m), E.arcCount = D'.arcCount ∧
      (E.HasCyclePacking 2 ↔ D'.HasCyclePacking 2) ∧
      (∀ i : Fin m, outDegreeSeqFin E i = D'.sortedOutDegreeSeq (i.cast hm.symm)) := by
  let e : V ≃ Fin m := (Fintype.equivFin V).trans (Fin.castOrderIso hm).toEquiv
  let E : Digraph (Fin m) := D'.mapEquiv e
  let φ : D'.Iso E := D'.isoMapEquiv e
  refine ⟨E, φ.arcCount_eq, φ.hasCyclePacking_iff.symm, fun i ↦ ?_⟩
  rw [outDegreeSeqFin_apply]
  simpa using (φ.sortedOutDegreeSeq_eq (i.cast hm.symm)).symm

private lemma card_fin_compl {n : ℕ} (x : Fin n) :
    Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin,
    show Fintype.card {v : Fin n // v = x} = 1 from Fintype.card_unique]

private lemma arcCount_induce_le {V : Type*} [Fintype V] (D : Digraph V) (S : Set V)
    [Fintype S] : (D.induce S).arcCount ≤ D.arcCount := by
  classical
  rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
  refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.2.1))
    (fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Digraph.induce_adj.mp (Finset.mem_filter.mp hp).2⟩)
    (fun p _ q _ hEq ↦ Prod.ext (Subtype.ext (congrArg Prod.fst hEq))
      (Subtype.ext (congrArg Prod.snd hEq)))

private lemma outDegree_induce_compl_eq {V : Type*} (D : Digraph V) (S : Set V)
    [Fintype S] (W : Finset V) [Fintype ↑(W : Set V)ᶜ] (hS : (W : Set V)ᶜ = S) (u : S) :
    (D.induce (W : Set V)ᶜ).outDegree ⟨u.1, hS.symm ▸ u.2⟩ = (D.induce S).outDegree u := by
  rw [Digraph.outDegree_def, Digraph.outDegree_def,
    ← Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_image_of_injective ((D.induce S).outNeighborSet u) Subtype.val_injective]
  congr 1; ext w
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, Subtype.exists]
  exact ⟨fun ⟨a, ha, hwa, heq⟩ ↦ ⟨a, hS ▸ ha, hwa, heq⟩,
    fun ⟨a, ha, hwa, heq⟩ ↦ ⟨a, hS.symm ▸ ha, hwa, heq⟩⟩

private lemma card_map_subtype_lt_le {V : Type*} [Fintype V] {D : Digraph V} {S : Set V}
    [Fintype S] {a b : ℕ}
    (h : ∀ u : S, (D.induce S).outDegree u < a → D.outDegree u.1 < b) :
    #{u : S | (D.induce S).outDegree u < a} ≤ #{v : V | D.outDegree v < b} := by
  classical
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv ⊢
  obtain ⟨u, hu, rfl⟩ := hv
  exact h u hu

/-- Tail-induced subdigraph reduction: deleting the first `k` vertices in an outdegree-sorted
ordering `σ` of `D : Digraph (Fin n)` gives a digraph `D' : Digraph (Fin (n - k))` with
`D'.arcCount ≤ D.arcCount`, `¬ D'.HasCyclePacking 2`, and `d_{i + k} - k ≤ d'_i`. -/
theorem induce_tail_counterexample {n : ℕ} {D : Digraph (Fin n)} (hnot : ¬ D.HasCyclePacking 2)
    {k : ℕ} (hk : k < n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, D.outDegree (σ i) = outDegreeSeqFin D i) :
    ∃ D' : Digraph (Fin (n - k)),
      ¬ D'.HasCyclePacking 2 ∧ D'.arcCount ≤ D.arcCount ∧
      ∀ i : Fin (n - k), outDegreeSeqFin D ⟨i.val + k, by omega⟩ - k ≤ outDegreeSeqFin D' i := by
  classical
  let S : Set (Fin n) := {v : Fin n | ∃ i : Fin n, k ≤ i.val ∧ σ i = v}
  let pref : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < k
  let W : Finset (Fin n) := pref.map σ.toEmbedding
  have hWcard : W.card = k := by
    let f : Fin k ↪ Fin n := ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ by
      have := congrArg Fin.val h; exact Fin.ext (by simpa using this)⟩
    have heq : pref = (Finset.univ : Finset (Fin k)).map f := by
      ext j; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]; exact a.isLt⟩
    have hpref : pref.card = k := by rw [heq, Finset.card_map, Finset.card_fin]
    rw [Finset.card_map, hpref]
  have hScompl : (W : Set (Fin n))ᶜ = S := by
    ext v; simp only [Set.mem_compl_iff, Finset.mem_coe, W, Finset.mem_map, pref,
      Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, S, Set.mem_ofPred_eq]
    constructor
    · intro hnotW; refine ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩
      by_contra hlt; exact hnotW ⟨σ.symm v, by omega, σ.apply_symm_apply v⟩
    · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hEq⟩
      have := σ.injective hEq; omega
  have hScard : Fintype.card S = n - k := by
    have heq : Fintype.card S = Fintype.card {v : Fin n // ¬ v ∈ (W : Set (Fin n))} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp [← hScompl])
    have hsub := Fintype.card_subtype_compl (fun v : Fin n ↦ v ∈ (W : Set (Fin n)))
    have hcoe : Fintype.card {v : Fin n // v ∈ (W : Set (Fin n))} = W.card := Fintype.card_coe W
    rw [Fintype.card_fin] at hsub; omega
  obtain ⟨D', harc, hpack, hseq⟩ := iso_fin_of_card (D.induce S) hScard
  refine ⟨D', fun hc ↦ hnot (hpack.mp hc).mapSubtypeVal,
    harc.trans_le (arcCount_induce_le D S), fun i ↦ ?_⟩
  rw [hseq i, Digraph.le_sortedOutDegreeSeq_iff, Fin.val_cast]
  by_cases hm0 : outDegreeSeqFin D ⟨i.val + k, by omega⟩ - k = 0
  · rw [hm0]; simp
  let m : ℕ := outDegreeSeqFin D ⟨i.val + k, by omega⟩ - k
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let lowS : Finset S := Finset.univ.filter fun u : S ↦ (D.induce S).outDegree u < m
  let tail : Finset (Fin n) := (Finset.Iio (⟨i.val + k, by omega⟩ : Fin n)).map σ.toEmbedding
  have htail_card : tail.card = i.val + k := by rw [Finset.card_map, Fin.card_Iio]
  have hW_sub_tail : W ⊆ tail := by
    intro v hv
    simp only [W, Finset.mem_map, pref, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Iio.mpr (by change j.val < i.val + k; omega), rfl⟩
  have hmap_sub : lowS.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ tail \ W := by
    intro v hv
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hu_lt : (D.induce S).outDegree u < m := (Finset.mem_filter.mp hu).2
    have hdeg := D.outDegree_le_outDegree_induce_compl_add W ⟨u.1, hScompl.symm ▸ u.2⟩
    rw [outDegree_induce_compl_eq D S W hScompl u, hWcard] at hdeg
    have hu_notW : u.1 ∉ W := by simpa [← hScompl] using u.2
    have hD_le : D.outDegree u.1 ≤ (D.induce S).outDegree u + k := hdeg
    have hu_lt_d : D.outDegree u.1 < outDegreeSeqFin D ⟨i.val + k, by omega⟩ := by omega
    have hu_tail : u.1 ∈ tail := by
      refine Finset.mem_map.mpr ⟨σ.symm u.1, Finset.mem_Iio.mpr ?_, σ.apply_symm_apply u.1⟩
      by_contra hge
      rw [Fin.not_lt] at hge
      have h1 := monotone_outDegreeSeqFin D hge
      have h2 := hσ (σ.symm u.1)
      rw [σ.apply_symm_apply] at h2
      omega
    exact Finset.mem_sdiff.mpr ⟨hu_tail, hu_notW⟩
  have hlowS_le : lowS.card ≤ tail.card - W.card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
      ← Finset.card_sdiff_of_subset hW_sub_tail]
    exact Finset.card_le_card hmap_sub
  change lowS.card ≤ i.val
  have hW_le_tail : W.card ≤ tail.card := Finset.card_le_card hW_sub_tail
  omega

end MinimalCounterexample

/-! ### Section 2: Claim 3.1 and Properties `(i)`–`(iv)` -/

section Claim31

/-- **Claim 3.1**: Every minimal counterexample `(n, r, s, D)` satisfies `r = 1`. -/
theorem r_eq_one_of_isMinimalCounterexample {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) : r = 1 := by
  by_contra hr1
  have hr_ge : 2 ≤ r := by have := hmin.isRSLarge.one_le_r; omega
  have hrs := hmin.isRSLarge.r_le_s
  have hsn := hmin.isRSLarge.s_le_n
  obtain ⟨σ, hσ⟩ := (outDegreeSeqFin_eq_iff_exists_perm (monotone_outDegreeSeqFin D)).mp rfl
  obtain ⟨D', hnot', _, hdeg'⟩ :=
    induce_tail_counterexample hmin.not_hasCyclePacking (k := r - 1) (by omega) σ hσ
  have hlarge' : IsRSLarge (outDegreeSeqFin D') 1 (s - r + 1) := by
    rw [isRSLarge_one_iff]
    refine ⟨by omega, by omega, ?_, ?_, fun hlen heq ↦ ?_⟩
    · have h0 := hdeg' ⟨0, by omega⟩
      have hdr := hmin.isRSLarge.r_le_apply
      have hidx : (⟨0 + (r - 1), by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at h0; omega
    · have hs' := hdeg' ⟨(s - r + 1) - 1, by omega⟩
      have hds := hmin.isRSLarge.s_add_one_le_apply
      have hidx : (⟨(s - r + 1) - 1 + (r - 1), by omega⟩ : Fin n) = ⟨s - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at hs'; omega
    · have h2s : outDegreeSeqFin D ⟨2 * s - r + 1, by omega⟩ - (r - 1) ≤
          outDegreeSeqFin D' ⟨2 * (s - r + 1), by omega⟩ := by
        have h := hdeg' ⟨2 * (s - r + 1), by omega⟩
        have hidx : (⟨2 * (s - r + 1) + (r - 1), by omega⟩ : Fin n) =
            ⟨2 * s - r + 1, by omega⟩ := by ext; dsimp; omega
        exact hidx ▸ h
      have hds := hmin.isRSLarge.s_add_one_le_apply
      have hmono := monotone_outDegreeSeqFin D (by simp [Fin.le_iff_val_le_val]; omega :
        (⟨s - 1, by omega⟩ : Fin n) ≤ ⟨2 * s - r + 1, by omega⟩)
      obtain ⟨j, hj, _, hjd⟩ := hmin.isRSLarge.exists_ge_of_eq (by omega) (by omega)
      have hjd' := hdeg' ⟨(j - (r - 1)) - 1, by omega⟩
      have hidx : (⟨(j - (r - 1)) - 1 + (r - 1), by omega⟩ : Fin n) = ⟨j - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at hjd'
      exact ⟨j - (r - 1), by omega, by omega, by omega⟩
  have hmin_le := hmin.minimality ⟨hlarge', hnot'⟩
  omega

section Properties
variable {n r s : ℕ} {D : Digraph (Fin n)}

/-- Property `(i)`, part 1: in a minimal counterexample, `1 ≤ outDegreeSeqFin D ⟨0, _⟩`. -/
theorem one_le_outDegreeSeqFin_zero (hmin : IsMinimalCounterexample n r s D) :
    1 ≤ outDegreeSeqFin D ⟨0, hmin.isRSLarge.one_le_n⟩ := by
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have h1 := hmin.isRSLarge.r_le_apply
  have hrs := hmin.isRSLarge.r_le_s
  have hsn := hmin.isRSLarge.s_le_n
  have hidx : (⟨r - 1, by omega⟩ : Fin n) = ⟨0, hmin.isRSLarge.one_le_n⟩ := by
    ext; dsimp; omega
  rw [hidx] at h1; omega

/-- Property `(i)`, part 2: in a minimal counterexample, `s + 1 ≤ outDegreeSeqFin D ⟨s - 1, _⟩`. -/
theorem s_add_one_le_outDegreeSeqFin (hmin : IsMinimalCounterexample n r s D) :
    s + 1 ≤ outDegreeSeqFin D
      ⟨s - 1, (Nat.sub_lt (hmin.isRSLarge.one_le_r.trans hmin.isRSLarge.r_le_s)
        Nat.one_pos).trans_le hmin.isRSLarge.s_le_n⟩ :=
  hmin.isRSLarge.s_add_one_le_apply

/-- Property `(ii)`: in a minimal counterexample, if `2 * s + 1 ≤ n` and
`outDegreeSeqFin D ⟨2 * s, _⟩ = s + 1`, then some `j ∈ [2s + 2, n]` has `j ≤ d_j`. -/
theorem exists_ge_of_outDegreeSeqFin_two_mul_eq (hmin : IsMinimalCounterexample n r s D)
    (hlen : 2 * s + 1 ≤ n) (heq : outDegreeSeqFin D ⟨2 * s, by omega⟩ = s + 1) :
    ∃ (j : ℕ) (hj : j ≤ n), 2 * s + 2 ≤ j ∧ j ≤ outDegreeSeqFin D ⟨j - 1, by omega⟩ := by
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hr_s := hmin.isRSLarge.r_le_s
  have hidx : (⟨2 * s - r + 1, by omega⟩ : Fin n) = ⟨2 * s, by omega⟩ := by
    ext; dsimp; omega
  obtain ⟨j, hj, hjlo, hjd⟩ := hmin.isRSLarge.exists_ge_of_eq (by omega) (hidx ▸ heq)
  exact ⟨j, hj, by omega, hjd⟩

private lemma deleteArc_outDegreeSeqFin_of_perm {n : ℕ} {D : Digraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, D.outDegree (σ i) = outDegreeSeqFin D i)
    (p : Fin n) (hpos : 0 < outDegreeSeqFin D p)
    (hmin_idx : ∀ q : Fin n, q < p → outDegreeSeqFin D q < outDegreeSeqFin D p) :
    ∃ (D' : Digraph (Fin n)), D' ≤ D ∧ D'.arcCount + 1 = D.arcCount ∧
      ∀ i : Fin n, outDegreeSeqFin D' i =
        if i = p then outDegreeSeqFin D p - 1 else outDegreeSeqFin D i := by
  classical
  obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp (hσ p ▸ hpos)
  let D' : Digraph (Fin n) := ⟨fun u v ↦ D.Adj u v ∧ ¬ (u = σ p ∧ v = w)⟩
  have hle : D' ≤ D := fun _ _ h ↦ h.1
  have harc : D'.arcCount + 1 = D.arcCount := by
    rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
    have heq : Finset.univ.filter (fun q : Fin n × Fin n ↦ D'.Adj q.1 q.2) =
        (Finset.univ.filter (fun q : Fin n × Fin n ↦ D.Adj q.1 q.2)).erase (σ p, w) := by
      ext ⟨u, v⟩; simp [D', and_comm]
    rw [heq, Finset.card_erase_add_one (by simp [hw])]
  have hdeg_self : D'.outDegree (σ p) = D.outDegree (σ p) - 1 := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    have heq : Finset.univ.filter (fun v : Fin n ↦ D'.Adj (σ p) v) =
        (Finset.univ.filter (fun v : Fin n ↦ D.Adj (σ p) v)).erase w := by
      ext v; simp [D', and_comm]
    rw [heq, Finset.card_erase_of_mem (by simp [hw])]
  have hdeg_ne : ∀ u : Fin n, u ≠ σ p → D'.outDegree u = D.outDegree u := fun u hu ↦ by
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    congr 1; ext v; simp [D', hu]
  let d' : Fin n → ℕ := fun i ↦ if i = p then outDegreeSeqFin D p - 1 else outDegreeSeqFin D i
  have hd'_mono : Monotone d' := fun a b hab ↦ by
    dsimp only [d']
    split_ifs with ha hb hb
    · exact le_rfl
    · subst ha; have := monotone_outDegreeSeqFin D hab; omega
    · subst hb; have := hmin_idx a (lt_of_le_of_ne hab ha); omega
    · exact monotone_outDegreeSeqFin D hab
  have hdeg_perm : ∀ i : Fin n, D'.outDegree (σ i) = d' i := fun i ↦ by
    dsimp only [d']
    split_ifs with hi
    · subst hi; rw [hdeg_self, hσ i]
    · rw [hdeg_ne (σ i) (fun hEq ↦ hi (σ.injective hEq)), hσ i]
  exact ⟨D', hle, harc, fun i ↦ congrFun ((outDegreeSeqFin_eq_iff_exists_perm hd'_mono).mpr
    ⟨σ, hdeg_perm⟩) i⟩

private lemma not_minimality_of_deleteArc_lt {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) (p : Fin n) (hp_lt : p.val < 2 * s)
    (hp_ne0 : p.val ≠ 0 → 1 ≤ outDegreeSeqFin D ⟨0, hmin.isRSLarge.one_le_n⟩)
    (hp_nes : p.val ≠ s - 1 → s + 1 ≤ outDegreeSeqFin D
      ⟨s - 1, (Nat.sub_lt (hmin.isRSLarge.one_le_r.trans hmin.isRSLarge.r_le_s)
        Nat.one_pos).trans_le hmin.isRSLarge.s_le_n⟩)
    (hdec : 1 < outDegreeSeqFin D p)
    (hmin_idx : ∀ q : Fin n, q < p → outDegreeSeqFin D q < outDegreeSeqFin D p)
    (hp0_ok : p.val = 0 → 2 ≤ outDegreeSeqFin D p)
    (hps_ok : p.val = s - 1 → s + 2 ≤ outDegreeSeqFin D p) : False := by
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hsn : s ≤ n := hmin.isRSLarge.s_le_n
  obtain ⟨σ, hσ⟩ := (outDegreeSeqFin_eq_iff_exists_perm (monotone_outDegreeSeqFin D)).mp rfl
  obtain ⟨D', hle, harc, hseq⟩ := deleteArc_outDegreeSeqFin_of_perm σ hσ p (by omega) hmin_idx
  have hnot' : ¬ D'.HasCyclePacking 2 := fun h ↦ hmin.not_hasCyclePacking (h.mono hle)
  have hlarge' : IsRSLarge (outDegreeSeqFin D') 1 s := by
    rw [isRSLarge_one_iff]
    refine ⟨hs1, hsn, ?_, ?_, fun hlen heq ↦ ?_⟩
    · rw [hseq ⟨0, hmin.isRSLarge.one_le_n⟩]; split_ifs with h0p
      · have hp0 : p.val = 0 := (congrArg Fin.val h0p).symm
        have := hp0_ok hp0; omega
      · exact hp_ne0 fun h0 ↦ h0p (Fin.ext (by simp [h0]))
    · rw [hseq ⟨s - 1, by omega⟩]; split_ifs with hsp
      · have hps : p.val = s - 1 := (congrArg Fin.val hsp).symm
        have := hps_ok hps; omega
      · exact hp_nes fun hs' ↦ hsp (Fin.ext (by dsimp; exact hs'.symm))
    · have h2s_ne : (⟨2 * s, by omega⟩ : Fin n) ≠ p := fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp at this; omega
      rw [hseq ⟨2 * s, by omega⟩, ite_eq_right_iff.mpr fun h ↦ (h2s_ne h).elim] at heq
      obtain ⟨j, hj, hjlo, hjd⟩ := exists_ge_of_outDegreeSeqFin_two_mul_eq hmin hlen heq
      have hj_ne : (⟨j - 1, by omega⟩ : Fin n) ≠ p := fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp at this; omega
      exact ⟨j, hj, hjlo, by
        rw [hseq ⟨j - 1, by omega⟩, ite_eq_right_iff.mpr fun h ↦ (hj_ne h).elim]; exact hjd⟩
  have hmin_le := hmin.minimality ⟨hlarge', hnot'⟩
  omega

/-- Property `(iii)`: in a minimal counterexample, `outDegreeSeqFin D i = 1` for all `i < s - 1`.
-/
theorem outDegreeSeqFin_eq_one_of_lt (hmin : IsMinimalCounterexample n r s D)
    {i : Fin n} (hi : i.val < s - 1) : outDegreeSeqFin D i = 1 := by
  classical
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have h0 := one_le_outDegreeSeqFin_zero hmin
  have hge1 : 1 ≤ outDegreeSeqFin D i :=
    h0.trans (monotone_outDegreeSeqFin D (by simp [Fin.le_iff_val_le_val]))
  by_contra hne
  let S : Finset (Fin n) := Finset.univ.filter fun q : Fin n ↦ 1 < outDegreeSeqFin D q
  have hSnon : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let p : Fin n := S.min' hSnon
  have hp_mem : 1 < outDegreeSeqFin D p := (Finset.mem_filter.mp (S.min'_mem hSnon)).2
  have hp_le : p ≤ i := S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hp_lt_s : p.val < s - 1 := lt_of_le_of_lt hp_le hi
  exact not_minimality_of_deleteArc_lt hmin p (by omega)
    (fun _ ↦ h0) (fun _ ↦ s_add_one_le_outDegreeSeqFin hmin) hp_mem
    (fun q hqp ↦ by
      have hq_not : q ∉ S := fun hmem ↦ not_lt_of_ge (S.min'_le q hmem) hqp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq_not; omega)
    (fun _ ↦ hp_mem) (fun hsp ↦ by omega)

/-- Property `(iv)`: in a minimal counterexample, `outDegreeSeqFin D i = s + 1` for all
`s - 1 ≤ i.val < min (2 * s) n`. -/
theorem outDegreeSeqFin_eq_s_add_one_of_ge (hmin : IsMinimalCounterexample n r s D)
    {i : Fin n} (hlo : s - 1 ≤ i.val) (hhi : i.val < min (2 * s) n) :
    outDegreeSeqFin D i = s + 1 := by
  classical
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hsn : s ≤ n := hmin.isRSLarge.s_le_n
  have hds := s_add_one_le_outDegreeSeqFin hmin
  have hge : s + 1 ≤ outDegreeSeqFin D i :=
    hds.trans (monotone_outDegreeSeqFin D (by simp [Fin.le_iff_val_le_val]; omega))
  by_contra hne
  let S : Finset (Fin n) := Finset.univ.filter fun q : Fin n ↦ s + 1 < outDegreeSeqFin D q
  have hSnon : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let p : Fin n := S.min' hSnon
  have hp_mem : s + 1 < outDegreeSeqFin D p := (Finset.mem_filter.mp (S.min'_mem hSnon)).2
  have hp_le : p ≤ i := S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hp_lt_2s : p.val < 2 * s := lt_of_le_of_lt hp_le (lt_of_lt_of_le hhi (min_le_left _ _))
  exact not_minimality_of_deleteArc_lt hmin p hp_lt_2s
    (fun _ ↦ one_le_outDegreeSeqFin_zero hmin) (fun _ ↦ hds) (by omega)
    (fun q hqp ↦ by
      have hq_not : q ∉ S := fun hmem ↦ not_lt_of_ge (S.min'_le q hmem) hqp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq_not; omega)
    (fun _ ↦ by omega) (fun _ ↦ hp_mem)

/-- Every vertex in a minimal counterexample has outdegree either `1` or at least `s + 1`. -/
theorem outDegree_eq_one_or_s_add_one_le (hmin : IsMinimalCounterexample n r s D) (v : Fin n) :
    D.outDegree v = 1 ∨ s + 1 ≤ D.outDegree v := by
  obtain ⟨σ, hσ⟩ := (outDegreeSeqFin_eq_iff_exists_perm (monotone_outDegreeSeqFin D)).mp rfl
  have hdeg : D.outDegree v = outDegreeSeqFin D (σ.symm v) := by simpa using hσ (σ.symm v)
  rw [hdeg]
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hsn : s ≤ n := hmin.isRSLarge.s_le_n
  by_cases hi : (σ.symm v).val < s - 1
  · exact .inl (outDegreeSeqFin_eq_one_of_lt hmin hi)
  · exact .inr ((s_add_one_le_outDegreeSeqFin hmin).trans
      (monotone_outDegreeSeqFin D (by simp [Fin.le_iff_val_le_val]; omega)))

/-- In a minimal counterexample, exactly `s - 1` vertices have outdegree strictly less than
`s + 1`. -/
theorem card_outDegree_lt_s_add_one (hmin : IsMinimalCounterexample n r s D) :
    #{v : Fin n | D.outDegree v < s + 1} = s - 1 := by
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hsn : s ≤ n := hmin.isRSLarge.s_le_n
  have hle : #{v : Fin n | D.outDegree v < s + 1} ≤ s - 1 :=
    le_outDegreeSeqFin_iff.mp (s_add_one_le_outDegreeSeqFin hmin)
  have hge : s - 1 ≤ #{v : Fin n | D.outDegree v < s + 1} := by
    by_cases hs : s = 1
    · simp [hs]
    · have hlt : (⟨s - 2, by omega⟩ : Fin n).val < s - 1 := by dsimp; omega
      have h1 := outDegreeSeqFin_eq_one_of_lt hmin (i := ⟨s - 2, by omega⟩) hlt
      have h2 := outDegreeSeqFin_lt_iff.mp (by rw [h1]; omega :
        outDegreeSeqFin D ⟨s - 2, by omega⟩ < s + 1)
      change s - 2 < _ at h2; omega
  omega

end Properties

end Claim31

/-! ### Section 3: Claim 3.2 and `(3.1)` -/

section Claim32
variable {n r s : ℕ} {D : Digraph (Fin n)}

/-- **Claim 3.2**: Every minimal counterexample `D` is loopless. -/
theorem isLoopless_of_isMinimalCounterexample (hmin : IsMinimalCounterexample n r s D) :
    D.IsLoopless := by
  classical
  intro x hx
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hsn : s ≤ n := hmin.isRSLarge.s_le_n
  have hdn : s + 1 ≤ outDegreeSeqFin D ⟨n - 1, by omega⟩ :=
    (s_add_one_le_outDegreeSeqFin hmin).trans
      (monotone_outDegreeSeqFin D (by simp [Fin.le_iff_val_le_val]; omega))
  have hsn_gt : s + 1 ≤ n := hdn.trans (outDegreeSeqFin_le_n D _)
  let S : Set (Fin n) := {v : Fin n | v ≠ x}
  have hScard : Fintype.card S = n - 1 := card_fin_compl x
  have hlow : #{u : S | (D.induce S).outDegree u < s} ≤ s - 1 := by
    have hW : (({x} : Finset (Fin n)) : Set (Fin n))ᶜ = S := by ext v; simp [S]
    refine (card_map_subtype_lt_le fun u hu ↦ ?_).trans (card_outDegree_lt_s_add_one hmin).le
    have hdeg := D.outDegree_le_outDegree_induce_compl_add {x} ⟨u.1, hW.symm ▸ u.2⟩
    have h1 : (D.induce (({x} : Finset (Fin n)) : Set (Fin n))ᶜ).outDegree
        ⟨u.1, hW.symm ▸ u.2⟩ = (D.induce S).outDegree u :=
      outDegree_induce_compl_eq D S {x} hW u
    have h2 : D.outDegree (⟨u.1, hW.symm ▸ u.2⟩ : ↑(({x} : Finset (Fin n)) : Set (Fin n))ᶜ).1 ≤
        (D.induce S).outDegree u + ({x} : Finset (Fin n)).card := h1 ▸ hdeg
    rw [Finset.card_singleton] at h2
    change D.outDegree u.1 ≤ _ at h2
    omega
  obtain ⟨c'⟩ := nonempty_cycle_of_card_outDegree_lt_le hs1 (by omega) hlow
  have hdisj : Disjoint (loopCycle hx).verts (c'.mapSubtypeVal).verts := by
    rw [verts_loopCycle, Set.disjoint_singleton_left]
    exact fun hmem ↦ (c'.verts_mapSubtypeVal_subset hmem) rfl
  exact hmin.not_hasCyclePacking (hasCyclePacking_two_of_disjoint hdisj)

/-- Corollary of Claim 3.2: every entry `outDegreeSeqFin D i` is strictly less than `n`. -/
theorem outDegreeSeqFin_lt_n_of_isMinimalCounterexample (hmin : IsMinimalCounterexample n r s D)
    (i : Fin n) : outDegreeSeqFin D i < n :=
  outDegreeSeqFin_lt_n_of_isLoopless (isLoopless_of_isMinimalCounterexample hmin) i

/-- Inequality `(3.1)`: `s + 2 ≤ n` in any minimal counterexample. -/
theorem s_add_two_le_n (hmin : IsMinimalCounterexample n r s D) : s + 2 ≤ n := by
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hsn : s ≤ n := hmin.isRSLarge.s_le_n
  have h1 := s_add_one_le_outDegreeSeqFin hmin
  have h2 := monotone_outDegreeSeqFin D (by simp [Fin.le_iff_val_le_val]; omega :
    (⟨s - 1, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)
  have h3 := outDegreeSeqFin_lt_n_of_isMinimalCounterexample hmin ⟨n - 1, by omega⟩
  omega

end Claim32

/-! ### Section 4: Claim 3.3 -/

section Claim33

/-- **Claim 3.3**: Every 2-cycle `IsTwoCycle D x y` in a minimal counterexample is dominated by some
vertex `w ∉ {x, y}` of outdegree `s + 1`. -/
theorem exists_dominatesSet_of_isTwoCycle {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) {x y : Fin n} (hxy : IsTwoCycle D x y) :
    ∃ w : Fin n, w ∉ ({x, y} : Set (Fin n)) ∧ D.outDegree w = s + 1 ∧
      DominatesSet D w {x, y} := by
  classical
  by_contra hno
  push Not at hno
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hsn2 : s + 2 ≤ n := s_add_two_le_n hmin
  let S : Set (Fin n) := ({x, y} : Set (Fin n))ᶜ
  have hScard : Fintype.card S = n - 2 := by
    change Fintype.card {v : Fin n // ¬ v ∈ ({x, y} : Set (Fin n))} = n - 2
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_of_subtype ({x, y} : Finset (Fin n)) (fun _ ↦ by simp), Finset.card_pair hxy.ne]
  have hlow : #{u : S | (D.induce S).outDegree u < s} ≤ s - 1 := by
    refine (card_map_subtype_lt_le fun u hu ↦ ?_).trans (card_outDegree_lt_s_add_one hmin).le
    by_contra hge
    rw [not_lt] at hge
    have hind_eq : (D.induce S).outDegree u = (D.outNeighborSet u.1 ∩ S).ncard := by
      rw [Digraph.outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext w
      simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj,
        Subtype.exists, Set.mem_inter_iff]
      exact ⟨fun ⟨a, ha, hwa, heq⟩ ↦ heq ▸ ⟨hwa, ha⟩, fun ⟨hw, hwa⟩ ↦ ⟨w, hwa, hw, rfl⟩⟩
    have hW : (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ = S := by
      ext w; simp [S]
    by_cases hdom : DominatesSet D u.1 {x, y}
    · have hne_eq : D.outDegree u.1 ≠ s + 1 := fun heq ↦ hno u.1 u.2 heq hdom
      have hdeg := D.outDegree_le_outDegree_induce_compl_add {x, y} ⟨u.1, hW.symm ▸ u.2⟩
      rw [outDegree_induce_compl_eq D S {x, y} hW u, Finset.card_pair hxy.ne] at hdeg
      change D.outDegree u.1 ≤ _ at hdeg
      omega
    · have hlt2 : (D.outNeighborSet u.1 ∩ {x, y}).ncard < 2 := by
        have hssub : D.outNeighborSet u.1 ∩ {x, y} ⊂
            (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
          refine ssubset_iff_subset_ne.mpr ⟨fun _ h ↦ by simpa using h.2, fun hEq ↦ hdom ?_⟩
          rw [dominatesSet_iff]; intro w hw
          have : w ∈ D.outNeighborSet u.1 ∩ {x, y} := hEq.symm ▸ by simpa using hw
          exact this.1
        have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_pair hxy.ne] at hlt
        exact hlt
      have hsub_eq : D.outNeighborSet u.1 ⊆
          (D.outNeighborSet u.1 ∩ S) ∪ (D.outNeighborSet u.1 ∩ {x, y}) := fun w hw ↦ by
        by_cases hwxy : w ∈ ({x, y} : Set (Fin n))
        · exact Or.inr ⟨hw, hwxy⟩
        · exact Or.inl ⟨hw, hwxy⟩
      have hsum : D.outDegree u.1 ≤ (D.induce S).outDegree u +
          (D.outNeighborSet u.1 ∩ {x, y}).ncard := by
        rw [Digraph.outDegree_def, hind_eq]
        exact (Set.ncard_le_ncard hsub_eq (Set.toFinite _)).trans
          (Set.ncard_union_le (D.outNeighborSet u.1 ∩ S) (D.outNeighborSet u.1 ∩ {x, y}))
      omega
  obtain ⟨c'⟩ := nonempty_cycle_of_card_outDegree_lt_le hs1 (by omega) hlow
  exact hmin.not_hasCyclePacking (hasCyclePacking_two_of_cycle_and_induce hxy.toCycle (by
    simp [S]) c')

end Claim33

/-! ### Section 5: Figure 3.3 and Claim 3.4 -/

section Claim34

/-- The arc-contraction digraph `D^\star` obtained from `D : Digraph (Fin n)` along `x → y`
by deleting `x` and adding `z → y` for every `z ≠ y` with `z → x` in `D` (Figure 3.3). -/
def contractArc {n : ℕ} (D : Digraph (Fin n)) (x y : Fin n) : Digraph {v : Fin n // v ≠ x} where
  Adj u v := D.Adj u.1 v.1 ∨ (v.1 = y ∧ u.1 ≠ y ∧ D.Adj u.1 x)

lemma contractArc_def {n : ℕ} (D : Digraph (Fin n)) (x y : Fin n) :
    contractArc D x y = ⟨fun u v ↦ D.Adj u.1 v.1 ∨ (v.1 = y ∧ u.1 ≠ y ∧ D.Adj u.1 x)⟩ := by
  rfl

@[simp, grind =] theorem contractArc_adj {n : ℕ} {D : Digraph (Fin n)} {x y : Fin n}
    {u v : {v : Fin n // v ≠ x}} :
    (contractArc D x y).Adj u v ↔
      D.Adj u.1 v.1 ∨ (v.1 = y ∧ u.1 ≠ y ∧ D.Adj u.1 x) := by
  rfl

private lemma exists_mem_head_of_isDirectedCycle {V : Type*} {D : Digraph V}
    {C : List V} (hC : D.IsDirectedCycle C) {a : V} (ha : a ∈ C) :
    ∃ k : ℕ, ∃ (hne : (C.rotate k) ≠ []),
      D.IsDirectedCycle (C.rotate k) ∧ (C.rotate k).head hne = a := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp ha
  have hrot : (s ++ a :: t).rotate s.length = (a :: t) ++ s :=
    List.rotate_append_length_eq s (a :: t)
  refine ⟨s.length, by rw [hrot]; simp, hC.rotate s.length, ?_⟩
  simp [hrot]

private lemma isChain_map_of_not_y {n : ℕ} {D : Digraph (Fin n)} {x y : Fin n}
    (L : List {v : Fin n // v ≠ x}) (hL : L ≠ []) (hch : L.IsChain (contractArc D x y).Adj)
    (hy : ∀ z ∈ L, z.1 ≠ y) : (L.map Subtype.val).IsChain D.Adj := by
  rw [List.isChain_map]
  induction L with
  | nil => exact (hL rfl).elim
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b t' =>
      obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
      have hba : D.Adj a.1 b.1 := by
        rcases hab with h | ⟨hb, _⟩
        · exact h
        · exact (hy b (by simp) hb).elim
      exact List.isChain_cons_cons.mpr ⟨hba,
        ih (List.cons_ne_nil _ _) hbt fun z hz ↦ hy z (by simp [hz])⟩

private lemma lift_cycle_contractArc_of_head {n : ℕ} {D : Digraph (Fin n)} {x y : Fin n}
    (hxy : D.Adj x y) (C : List {v : Fin n // v ≠ x}) (hC : (contractArc D x y).IsDirectedCycle C)
    (hhead : (C.head hC.ne_nil).1 = y) :
    ∃ c : D.Cycle, c.verts ⊆ insert x (Subtype.val '' {v | v ∈ C}) ∧
      (x ∈ c.verts → y ∈ Subtype.val '' {v | v ∈ C}) := by
  cases C with
  | nil => exact (hC.ne_nil rfl).elim
  | cons hd tl =>
    have hhd : hd.1 = y := hhead
    have htl_ne_y : ∀ z ∈ tl, z.1 ≠ y := fun z hz hzy ↦
      (List.nodup_cons.mp hC.nodup).1 (Subtype.ext (hzy.trans hhd.symm) ▸ hz)
    cases tl with
    | nil =>
      have hself := hC.adj_getLast_head
      simp only [List.getLast_singleton, List.head_cons, contractArc_adj] at hself
      have hxx : D.Adj hd.1 hd.1 := hself.elim id fun h ↦ (h.2.1 hhd).elim
      refine ⟨loopCycle hxx, fun v hv ↦ ?_, fun hx ↦ ?_⟩
      · rw [verts_loopCycle, Set.mem_singleton_iff] at hv; subst hv
        exact Set.mem_insert_of_mem x ⟨hd, by simp, rfl⟩
      · rw [verts_loopCycle, Set.mem_singleton_iff] at hx
        exact (hd.2 hx.symm).elim
    | cons a tl' =>
      have hch_tl := isChain_map_of_not_y (a :: tl') (List.cons_ne_nil _ _)
        (List.isChain_cons_cons.mp hC.isChain).2 htl_ne_y
      have hhd_a : D.Adj hd.1 a.1 :=
        (List.isChain_cons_cons.mp hC.isChain).1.elim id fun h ↦ (htl_ne_y a (by simp) h.1).elim
      have hch_all : ((hd :: a :: tl').map Subtype.val).IsChain D.Adj := by
        rw [List.isChain_map] at hch_tl ⊢
        exact List.isChain_cons_cons.mpr ⟨hhd_a, hch_tl⟩
      have hlast_adj := hC.adj_getLast_head
      simp only [List.getLast_cons (List.cons_ne_nil a tl'), List.head_cons, contractArc_adj,
        hhd] at hlast_adj
      rcases hlast_adj with hdirect | ⟨_, _, hto_x⟩
      · have hclose : D.Adj (((hd :: a :: tl').map Subtype.val).getLast (by simp))
            (((hd :: a :: tl').map Subtype.val).head (by simp)) := by
          rw [List.getLast_map, List.head_map, List.getLast_cons (List.cons_ne_nil a tl'),
            List.head_cons, hhd]
          exact hdirect
        have hCL : D.IsDirectedCycle ((hd :: a :: tl').map Subtype.val) :=
          ⟨by simp, hC.nodup.map Subtype.val_injective, hch_all, hclose⟩
        refine ⟨Digraph.Cycle.mk _ hCL, fun v hv ↦ ?_, fun hx ↦ ?_⟩
        · rw [Digraph.Cycle.mem_verts_mk, List.mem_map] at hv
          obtain ⟨z, hz, rfl⟩ := hv
          exact Set.mem_insert_of_mem x ⟨z, hz, rfl⟩
        · rw [Digraph.Cycle.mem_verts_mk, List.mem_map] at hx
          obtain ⟨z, _, hzx⟩ := hx; exact (z.2 hzx).elim
      · let L : List (Fin n) := (hd :: a :: tl').map Subtype.val ++ [x]
        have hx_not : x ∉ (hd :: a :: tl').map Subtype.val := by
          simp only [List.mem_map, not_exists, not_and]; intro z _; exact z.2
        have hnd : L.Nodup := List.nodup_append.mpr
          ⟨hC.nodup.map Subtype.val_injective, List.nodup_singleton x, fun w hw₁ w' hw₂ hEq ↦
            hx_not (by rw [List.mem_singleton.mp hw₂] at hEq; exact hEq ▸ hw₁)⟩
        have hchL : L.IsChain D.Adj := by
          rw [List.isChain_append]
          refine ⟨hch_all, List.isChain_singleton x, fun w hw z hz ↦ ?_⟩
          have hz_eq : z = x := Eq.symm (by simpa using hz)
          subst hz_eq
          have hgl : ((hd :: a :: tl').map Subtype.val).getLast (by simp) =
              ((a :: tl').getLast (List.cons_ne_nil a tl')).1 := by
            rw [List.getLast_map, List.getLast_cons (List.cons_ne_nil a tl')]
          have hw_eq : w = ((a :: tl').getLast (List.cons_ne_nil a tl')).1 := by
            rw [← hgl]
            have hgl' :=
              List.getLast?_eq_some_getLast (by simp : (hd :: a :: tl').map Subtype.val ≠ [])
            rw [hgl'] at hw
            exact (Option.some.inj hw).symm
          exact hw_eq ▸ hto_x
        have hCL : D.IsDirectedCycle L :=
          ⟨by simp [L], hnd, hchL, by
            rw [List.getLast_append_singleton,
              List.head_append_of_ne_nil (by simp : (hd :: a :: tl').map Subtype.val ≠ []),
              List.head_map, List.head_cons, hhd]
            exact hxy⟩
        refine ⟨Digraph.Cycle.mk L hCL, fun v hv ↦ ?_, fun _ ↦ ⟨hd, by simp, hhd⟩⟩
        have hv' : v ∈ L := (Digraph.Cycle.mem_verts_mk L hCL v).mp hv
        rcases List.mem_append.mp hv' with h | h
        · rw [List.mem_map] at h; obtain ⟨z, hz, rfl⟩ := h
          exact Set.mem_insert_of_mem x ⟨z, hz, rfl⟩
        · rw [List.mem_singleton.mp h]; exact Set.mem_insert x _

private lemma lift_cycle_contractArc {n : ℕ} {D : Digraph (Fin n)} {x y : Fin n}
    (hxy : D.Adj x y) (c' : (contractArc D x y).Cycle) :
    ∃ c : D.Cycle, c.verts ⊆ insert x (Subtype.val '' c'.verts) ∧
      (x ∈ c.verts → y ∈ Subtype.val '' c'.verts) := by
  classical
  induction c' using Digraph.Cycle.ind with
  | h C hC =>
    by_cases hy : ∃ u ∈ C, u.1 = y
    · obtain ⟨u, huC, huy⟩ := hy
      obtain ⟨k, _, hC', hhead⟩ := exists_mem_head_of_isDirectedCycle hC huC
      obtain ⟨c, hcsub, hcy⟩ := lift_cycle_contractArc_of_head hxy (C.rotate k) hC'
        (by rw [hhead, huy])
      have hverts : (Digraph.Cycle.mk (C.rotate k) hC').verts = {v | v ∈ C.rotate k} :=
        Digraph.Cycle.verts_mk _ _
      have hrot : Digraph.Cycle.mk C hC = Digraph.Cycle.mk (C.rotate k) hC' :=
        (Digraph.Cycle.mk_rotate C hC k).symm
      rw [hrot, hverts]
      exact ⟨c, hcsub, hcy⟩
    · push Not at hy
      have hlast : D.Adj (C.getLast hC.ne_nil).1 (C.head hC.ne_nil).1 :=
        hC.adj_getLast_head.elim id fun h ↦
          (hy (C.head hC.ne_nil) (List.head_mem hC.ne_nil) h.1).elim
      have hCL : D.IsDirectedCycle (C.map Subtype.val) :=
        ⟨List.map_eq_nil_iff.not.mpr hC.ne_nil, hC.nodup.map Subtype.val_injective,
          isChain_map_of_not_y C hC.ne_nil hC.isChain hy,
          by rw [List.getLast_map, List.head_map]; exact hlast⟩
      refine ⟨Digraph.Cycle.mk (C.map Subtype.val) hCL, fun v hv ↦ ?_, fun hx ↦ ?_⟩
      · rw [Digraph.Cycle.mem_verts_mk, List.mem_map] at hv
        obtain ⟨z, hz, rfl⟩ := hv
        exact Set.mem_insert_of_mem x ⟨z, by simpa using hz, rfl⟩
      · rw [Digraph.Cycle.mem_verts_mk, List.mem_map] at hx
        obtain ⟨z, _, hzx⟩ := hx; exact (z.2 hzx).elim

/-- Contracting an arc `x → y` in `D` cannot create two vertex-disjoint directed cycles if `D`
itself has `¬ D.HasCyclePacking 2`. -/
theorem not_hasCyclePacking_two_contractArc {n : ℕ} {D : Digraph (Fin n)}
    (hnot : ¬ D.HasCyclePacking 2) {x y : Fin n} (hxy : D.Adj x y) :
    ¬ (contractArc D x y).HasCyclePacking 2 := by
  intro hpack
  rw [Digraph.hasCyclePacking_iff_fin] at hpack
  obtain ⟨f, hf⟩ := hpack
  have hdisj : Disjoint (f 0).verts (f 1).verts := hf (by decide)
  obtain ⟨c₀, hc₀sub, hc₀y⟩ := lift_cycle_contractArc hxy (f 0)
  obtain ⟨c₁, hc₁sub, hc₁y⟩ := lift_cycle_contractArc hxy (f 1)
  have hdisj_c : Disjoint c₀.verts c₁.verts := by
    rw [Set.disjoint_left]; intro v hv₀ hv₁
    rcases Set.mem_insert_iff.mp (hc₀sub hv₀) with hvx₀ | ⟨u₀, hu₀, hvu₀⟩ <;>
      rcases Set.mem_insert_iff.mp (hc₁sub hv₁) with hvx₁ | ⟨u₁, hu₁, hvu₁⟩
    · obtain ⟨w₀, hw₀, hwy₀⟩ := hc₀y (hvx₀ ▸ hv₀)
      obtain ⟨w₁, hw₁, hwy₁⟩ := hc₁y (hvx₁ ▸ hv₁)
      exact Set.disjoint_left.mp hdisj hw₀ ((Subtype.ext (hwy₀.trans hwy₁.symm)) ▸ hw₁)
    · exact u₁.2 (hvx₀ ▸ hvu₁)
    · exact u₀.2 (hvx₁ ▸ hvu₀)
    · exact Set.disjoint_left.mp hdisj hu₀ ((Subtype.ext (hvu₀.trans hvu₁.symm)) ▸ hu₁)
  exact hnot (hasCyclePacking_two_of_disjoint hdisj_c)

/-- Contracting `x → y` drops the outdegree of every vertex `u ≠ x` dominating `{x, y}` by
`1`. -/
theorem outDegree_contractArc_of_dominates {n : ℕ} {D : Digraph (Fin n)}
    {x y : Fin n} (u : {v : Fin n // v ≠ x})
    (hdom : DominatesSet D u.1 {x, y}) :
    (contractArc D x y).outDegree u + 1 = D.outDegree u.1 := by
  classical
  have hux : D.Adj u.1 x := (dominatesSet_pair_iff.mp hdom).1
  have huy : D.Adj u.1 y := (dominatesSet_pair_iff.mp hdom).2
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  let A' : Finset {v : Fin n // v ≠ x} :=
    Finset.univ.filter fun v ↦ (contractArc D x y).Adj u v
  let A : Finset (Fin n) := Finset.univ.filter fun v ↦ D.Adj u.1 v
  have hbij : A'.card = (A.erase x).card := Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ by
      simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, contractArc_adj] at hv
      refine Finset.mem_erase.mpr ⟨v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rcases hv with h | ⟨rfl, _⟩ <;> [exact h; exact huy])
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ by
      obtain ⟨hwx, hwa⟩ := Finset.mem_erase.mp hw
      exact ⟨⟨w, hwx⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, .inl (Finset.mem_filter.mp hwa).2⟩, rfl⟩)
  rw [hbij, Finset.card_erase_add_one (by simp [A, hux])]

/-- When `¬ D.Adj y x`, contracting `x → y` preserves the outdegree of every vertex `u ≠ x` not
dominating `{x, y}`. -/
theorem outDegree_contractArc_of_not_dominates {n : ℕ} {D : Digraph (Fin n)}
    {x y : Fin n} (hnot_yx : ¬ D.Adj y x) (u : {v : Fin n // v ≠ x})
    (hndom : ¬ DominatesSet D u.1 {x, y}) :
    (contractArc D x y).outDegree u = D.outDegree u.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  by_cases hux : D.Adj u.1 x
  · have huy : ¬ D.Adj u.1 y := fun h ↦ hndom (dominatesSet_pair_iff.mpr ⟨hux, h⟩)
    have hune_y : u.1 ≠ y := fun hEq ↦ hnot_yx (hEq ▸ hux)
    exact Finset.card_bij (fun v _ ↦ if v.1 = y then x else v.1)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, contractArc_adj] at hv
        split_ifs with hvy
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.elim id fun h ↦ (hvy h.1).elim⟩)
      (fun a _ b _ hEq ↦ by
        split_ifs at hEq with hay hby
        · exact Subtype.ext (hay.trans hby.symm)
        · exact (b.2 hEq.symm).elim
        · exact (a.2 hEq).elim
        · exact Subtype.ext hEq)
      (fun w hw ↦ by
        have hadj := (Finset.mem_filter.mp hw).2
        by_cases hwx : w = x
        · by_cases hxy_eq : x = y
          · have : D.Adj u.1 y := hxy_eq ▸ (hwx ▸ hadj)
            exact (huy this).elim
          · exact ⟨⟨y, fun h ↦ hxy_eq h.symm⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, .inr ⟨rfl, hune_y, hux⟩⟩, by simp [hwx]⟩
        · have hwy : w ≠ y := fun hEq ↦ huy (hEq ▸ hadj)
          exact ⟨⟨w, hwx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl hadj⟩, by simp [hwy]⟩)
  · exact Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, contractArc_adj] at hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.elim id fun h ↦ (hux h.2.2).elim⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ by
        have hadj := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w, fun hEq ↦ hux (hEq ▸ hadj)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl hadj⟩, rfl⟩)

/-- When `¬ D.Adj y x`, contracting `x → y` never increases the total arc count
(`(contractArc D x y).arcCount ≤ D.arcCount`). -/
theorem arcCount_contractArc_le {n : ℕ} {D : Digraph (Fin n)}
    {x y : Fin n} (hnot_yx : ¬ D.Adj y x) : (contractArc D x y).arcCount ≤ D.arcCount := by
  classical
  rw [← Digraph.sum_outDegree_eq_arcCount, ← Digraph.sum_outDegree_eq_arcCount]
  calc ∑ u : {v : Fin n // v ≠ x}, (contractArc D x y).outDegree u
      ≤ ∑ u : {v : Fin n // v ≠ x}, D.outDegree u.1 := Finset.sum_le_sum fun u _ ↦ by
        by_cases hdom : DominatesSet D u.1 {x, y}
        · have := outDegree_contractArc_of_dominates u hdom; omega
        · have := outDegree_contractArc_of_not_dominates hnot_yx u hdom; omega
    _ ≤ ∑ v : Fin n, D.outDegree v := by
        let e : {v : Fin n // v ≠ x} ≃ {v : Fin n // v ∈ Finset.univ.erase x} :=
          Equiv.subtypeEquivRight fun v ↦ by simp
        have hsum : ∑ u : {v : Fin n // v ≠ x}, D.outDegree u.1 =
            ∑ v ∈ Finset.univ.erase x, D.outDegree v := by
          rw [Fintype.sum_equiv e (fun u ↦ D.outDegree u.1)
            (fun (u : {v : Fin n // v ∈ Finset.univ.erase x}) ↦ D.outDegree u.1) fun _ ↦ rfl]
          exact Finset.sum_coe_sort (Finset.univ.erase x) (fun v ↦ D.outDegree v)
        rw [hsum]
        exact Finset.sum_le_sum_of_subset (Finset.erase_subset x Finset.univ)

private lemma not_minimality_deleteTerm_compl {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) (x : Fin n) {E : Digraph {v : Fin n // v ≠ x}}
    (hnotE : ¬ E.HasCyclePacking 2) (harcE : E.arcCount ≤ D.arcCount)
    (hdegE : ∀ u : {v : Fin n // v ≠ x}, E.outDegree u = D.outDegree u.1) : False := by
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hsn : s < n := by have := s_add_two_le_n hmin; omega
  obtain ⟨k, hcard, hseq⟩ := exists_deleteTerm_eq_sortedOutDegreeSeq x hdegE
  obtain ⟨D', harc, hpack, hseq'⟩ := iso_fin_of_card E hcard
  have hnot' : ¬ D'.HasCyclePacking 2 := fun hc ↦ hnotE (hpack.mp hc)
  have hseq_eq : outDegreeSeqFin D' = deleteTerm (outDegreeSeqFin D) k := by
    ext i; rw [hseq' i, ← hseq]
  have hdn := outDegreeSeqFin_lt_n_of_isMinimalCounterexample hmin ⟨n - 1, by omega⟩
  have hlarge : IsRSLarge (outDegreeSeqFin D) 1 s := hr ▸ hmin.isRSLarge
  have hlarge' : IsRSLarge (outDegreeSeqFin D') 1 s :=
    hseq_eq ▸ hlarge.deleteTerm hsn (monotone_outDegreeSeqFin D) hdn k
  have hmin_le := hmin.minimality ⟨hlarge', hnot'⟩
  omega

/-- **Claim 3.4(1)**: If `x → y` is an arc of a minimal counterexample not lying in a 2-cycle, then
some vertex `a ∉ {x, y}` dominates `{x, y}`. -/
theorem exists_dominatesSet_of_adj_of_not_adj {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) {x y : Fin n} (hxy : D.Adj x y)
    (hnot_yx : ¬ D.Adj y x) :
    ∃ a : Fin n, a ≠ x ∧ a ≠ y ∧ DominatesSet D a {x, y} := by
  by_contra hno
  push Not at hno
  refine not_minimality_deleteTerm_compl hmin x
    (not_hasCyclePacking_two_contractArc hmin.not_hasCyclePacking hxy)
    (arcCount_contractArc_le hnot_yx) fun u ↦
      outDegree_contractArc_of_not_dominates hnot_yx u fun hdom ↦
        hno u.1 u.2 (fun hEq ↦ hnot_yx (hEq ▸ (dominatesSet_iff.mp hdom) x (by simp))) hdom

/-- **Claim 3.4(2)**: If `x → y` does not lie in a 2-cycle and `D.outDegree x = 1` in a minimal
counterexample, then `1 < s` and at least `s + 1` vertices `w ≠ y` of outdegree `s + 1` dominate
`{x, y}`. -/
theorem card_dominatesSet_of_outDegree_eq_one {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) {x y : Fin n} (hxy : D.Adj x y)
    (hnot_yx : ¬ D.Adj y x) (hdegx : D.outDegree x = 1) :
    1 < s ∧ s + 1 ≤
      {w : Fin n | w ≠ y ∧ D.outDegree w = s + 1 ∧ DominatesSet D w {x, y}}.ncard := by
  classical
  have hloop := isLoopless_of_isMinimalCounterexample hmin
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hsn2 : s + 2 ≤ n := s_add_two_le_n hmin
  have hn1 : 1 ≤ n := hmin.isRSLarge.one_le_n
  have hdeg_s_gt1 : 1 < s := by
    by_contra hs_le1
    have hs_eq : s = 1 := by omega
    have h1 := s_add_one_le_outDegreeSeqFin hmin
    have hidx : (⟨s - 1, by omega⟩ : Fin n) = ⟨0, hn1⟩ := by ext; simp [hs_eq]
    rw [hidx] at h1
    obtain ⟨σ, hσ⟩ := (outDegreeSeqFin_eq_iff_exists_perm (monotone_outDegreeSeqFin D)).mp rfl
    have hx_deg : D.outDegree x = outDegreeSeqFin D (σ.symm x) := by simpa using hσ (σ.symm x)
    have hle_s := monotone_outDegreeSeqFin D (by simp [Fin.le_iff_val_le_val] : ⟨0, hn1⟩ ≤ σ.symm x)
    omega
  refine ⟨hdeg_s_gt1, ?_⟩
  let Dstar : Digraph {v : Fin n // v ≠ x} := contractArc D x y
  obtain ⟨D', harc, hpack, hseq⟩ := iso_fin_of_card Dstar (card_fin_compl x)
  have hnot' : ¬ D'.HasCyclePacking 2 := fun hc ↦
    not_hasCyclePacking_two_contractArc hmin.not_hasCyclePacking hxy (hpack.mp hc)
  have harc_le : D'.arcCount ≤ D.arcCount := harc ▸ arcCount_contractArc_le hnot_yx
  have h_deg_Dstar : ∀ u : {v : Fin n // v ≠ x},
      (Dstar.outDegree u = 1 ↔ D.outDegree u.1 = 1) := fun u ↦ by
    rcases outDegree_eq_one_or_s_add_one_le hmin u.1 with hu1 | hus
    · have hndom : ¬ DominatesSet D u.1 {x, y} := fun hdom ↦ by
        have hsub : ({x, y} : Finset (Fin n)) ⊆ (D.outNeighborSet u.1).toFinset := fun w hw ↦
          Set.mem_toFinset.mpr ((dominatesSet_iff.mp hdom) w (by simpa using hw))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (hloop.ne_of_adj hxy), ← Set.ncard_eq_toFinset_card',
          ← Digraph.outDegree_def] at hle
        omega
      rw [outDegree_contractArc_of_not_dominates hnot_yx u hndom]
    · by_cases hdom : DominatesSet D u.1 {x, y}
      · have hd := outDegree_contractArc_of_dominates u hdom
        have hdu : s + 1 ≤ D.outDegree u.1 := hus
        have hdstar : s ≤ Dstar.outDegree u := by change s ≤ (contractArc D x y).outDegree u; omega
        constructor <;> intro h <;> omega
      · rw [outDegree_contractArc_of_not_dominates hnot_yx u hdom]
  have h_ge_s : ∀ u : {v : Fin n // v ≠ x},
      D.outDegree u.1 ≠ 1 → s ≤ Dstar.outDegree u := fun u hne1 ↦ by
    have hus := (outDegree_eq_one_or_s_add_one_le hmin u.1).resolve_left hne1
    by_cases hdom : DominatesSet D u.1 {x, y}
    · have hd := outDegree_contractArc_of_dominates u hdom
      change s ≤ (contractArc D x y).outDegree u; omega
    · have hd := outDegree_contractArc_of_not_dominates hnot_yx u hdom
      change s ≤ (contractArc D x y).outDegree u; omega
  have hlows_count : #{u : {v : Fin n // v ≠ x} | Dstar.outDegree u < s} = s - 2 := by
    have hbij : (#{u : {v : Fin n // v ≠ x} | Dstar.outDegree u < s} : ℕ) =
        ((Finset.univ.filter fun v : Fin n ↦ D.outDegree v < s + 1).erase x).card :=
      Finset.card_bij (fun u _ ↦ u.1)
        (fun u hu ↦ by
          have hu' := (Finset.mem_filter.mp hu).2
          have hDu1 : D.outDegree u.1 = 1 := by by_contra hne1; have := h_ge_s u hne1; omega
          exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ by
          obtain ⟨hvx, hvlt⟩ := Finset.mem_erase.mp hv
          have hv1 := (outDegree_eq_one_or_s_add_one_le hmin v).resolve_right
            (by have := (Finset.mem_filter.mp hvlt).2; omega)
          have hstar1 := (h_deg_Dstar ⟨v, hvx⟩).mpr hv1
          exact ⟨⟨v, hvx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩),
      card_outDegree_lt_s_add_one hmin]
    omega
  have h_all_pos : 1 ≤ outDegreeSeqFin D' ⟨0, by omega⟩ := by
    rw [hseq ⟨0, by omega⟩, Digraph.le_sortedOutDegreeSeq_iff, Fin.val_cast]
    have hemp : #{u : {v : Fin n // v ≠ x} | Dstar.outDegree u < 1} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _; simp only [not_lt]
      by_cases hu1 : D.outDegree u.1 = 1
      · rw [(h_deg_Dstar u).mpr hu1]
      · have := h_ge_s u hu1; omega
    rw [hemp]
  have hds'_ge : (s - 1) + 1 ≤ outDegreeSeqFin D' ⟨(s - 1) - 1, by omega⟩ := by
    rw [hseq ⟨(s - 1) - 1, by omega⟩, Digraph.le_sortedOutDegreeSeq_iff, Fin.val_cast]
    have hse : s - 1 + 1 = s := by omega
    rw [hse, hlows_count]; dsimp; omega
  have hfail : ¬ IsRSLarge (outDegreeSeqFin D') 1 (s - 1) := fun hl' ↦ by
    have hmin_le := hmin.minimality ⟨hl', hnot'⟩; omega
  rw [isRSLarge_one_iff] at hfail
  push Not at hfail
  obtain ⟨hlen, heq, _⟩ := hfail (by omega) (by omega) h_all_pos hds'_ge
  have hlt_2s : outDegreeSeqFin D' ⟨2 * (s - 1), by omega⟩ < s + 1 := by
    have : s - 1 + 1 = s := by omega
    omega
  have hcard_le_s : 2 * s - 1 ≤ #{u : {v : Fin n // v ≠ x} | Dstar.outDegree u < s + 1} := by
    rw [hseq ⟨2 * (s - 1), by omega⟩, Digraph.sortedOutDegreeSeq_lt_iff, Fin.val_cast] at hlt_2s
    change 2 * (s - 1) < _ at hlt_2s; omega
  have hpart : (#{u : {v : Fin n // v ≠ x} | Dstar.outDegree u < s + 1} : ℕ) =
      #{u : {v : Fin n // v ≠ x} | Dstar.outDegree u < s} +
      #{u : {v : Fin n // v ≠ x} | Dstar.outDegree u = s} := by
    have hEq : Finset.univ.filter (fun u : {v : Fin n // v ≠ x} ↦ Dstar.outDegree u < s + 1) =
        Finset.univ.filter (fun u : {v : Fin n // v ≠ x} ↦ Dstar.outDegree u < s) ∪
        Finset.univ.filter (fun u : {v : Fin n // v ≠ x} ↦ Dstar.outDegree u = s) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hEq, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega)]
  have hcard_eq_s : s + 1 ≤ #{u : {v : Fin n // v ≠ x} | Dstar.outDegree u = s} := by omega
  let W : Finset (Fin n) :=
    Finset.univ.filter fun w : Fin n ↦ w ≠ y ∧ D.outDegree w = s + 1 ∧ DominatesSet D w {x, y}
  have hW_ncard : {w : Fin n | w ≠ y ∧ D.outDegree w = s + 1 ∧ DominatesSet D w {x, y}}.ncard =
      W.card := by
    rw [← Set.ncard_coe_finset W]; congr 1; ext w; simp [W]
  rw [hW_ncard]
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩] at hcard_eq_s
  refine hcard_eq_s.trans (Finset.card_le_card fun w hw ↦ ?_)
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  have hu_eq : Dstar.outDegree u = s := (Finset.mem_filter.mp hu).2
  have hus1 := (outDegree_eq_one_or_s_add_one_le hmin u.1).resolve_left
    fun h1 ↦ by have := (h_deg_Dstar u).mpr h1; omega
  have hdom : DominatesSet D u.1 {x, y} := by
    by_contra hndom
    have hd := outDegree_contractArc_of_not_dominates hnot_yx u hndom
    have hdu : (contractArc D x y).outDegree u = s := hu_eq
    omega
  have hdu : D.outDegree u.1 = s + 1 := by
    have hd := outDegree_contractArc_of_dominates u hdom
    have hdu' : (contractArc D x y).outDegree u = s := hu_eq
    omega
  have huy : u.1 ≠ y := fun hEq ↦ hnot_yx (hEq ▸ (dominatesSet_iff.mp hdom) x (by simp))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, huy, hdu, hdom⟩

end Claim34

/-! ### Section 6: Claim 3.5 -/

section Claim35

/-- **Claim 3.5**: For every vertex `y` in a minimal counterexample `D`, the induced subdigraph
on `D.inNeighborSet y` contains a directed cycle. -/
theorem exists_cycle_induce_inNeighborSet {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) (y : Fin n) :
    Nonempty (D.induce (D.inNeighborSet y)).Cycle := by
  classical
  have hloop := isLoopless_of_isMinimalCounterexample hmin
  have hne : (D.inNeighborSet y).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    let S : Set (Fin n) := {v : Fin n | v ≠ y}
    have hdeg : ∀ u : S, (D.induce S).outDegree u = D.outDegree u.1 := fun u ↦ by
      rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      exact Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Digraph.induce_adj.mp (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ by
          have hadj := (Finset.mem_filter.mp hw).2
          have hwy : w ≠ y := fun hEq ↦ by
            have hu_in : u.1 ∈ D.inNeighborSet y := hEq ▸ hadj
            rw [hemp] at hu_in; exact hu_in
          exact ⟨⟨w, hwy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Digraph.induce_adj.mpr hadj⟩, rfl⟩)
    exact not_minimality_deleteTerm_compl hmin y
      (fun hc ↦ hmin.not_hasCyclePacking hc.mapSubtypeVal) (arcCount_induce_le D S) hdeg
  have : Nonempty (D.inNeighborSet y) := ⟨hne.some, hne.some_mem⟩
  by_cases hpos : ∀ x : D.inNeighborSet y, 0 < (D.induce (D.inNeighborSet y)).inDegree x
  · exact Digraph.exists_cycle_of_forall_inDegree_pos hpos
  · exfalso
    push Not at hpos
    obtain ⟨x, hx0⟩ := hpos
    have hno_in : ∀ z ∈ D.inNeighborSet y, ¬ D.Adj z x.1 := fun z hz hzx ↦ by
      have hpos' := Digraph.inDegree_pos_iff.mpr ⟨⟨z, hz⟩, Digraph.induce_adj.mpr hzx⟩
      omega
    have hxy : D.Adj x.1 y := x.2
    by_cases hyx : D.Adj y x.1
    · obtain ⟨w, _, _, hdom⟩ :=
        exists_dominatesSet_of_isTwoCycle hmin (isTwoCycle_iff.mpr ⟨hloop.ne_of_adj hxy, hxy, hyx⟩)
      have hdom' := dominatesSet_pair_iff.mp hdom
      exact hno_in w hdom'.2 hdom'.1
    · obtain ⟨a, _, _, hdom⟩ := exists_dominatesSet_of_adj_of_not_adj hmin hxy hyx
      have hdom' := dominatesSet_pair_iff.mp hdom
      exact hno_in a hdom'.2 hdom'.1

end Claim35

/-! ### Section 7: Claim 3.6 -/

section Claim36

/-- **Claim 3.6**: Every minimal counterexample `D` contains at least one directed 2-cycle. -/
theorem exists_isTwoCycle_of_isMinimalCounterexample {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) : ∃ x y : Fin n, IsTwoCycle D x y := by
  classical
  by_contra hno
  push Not at hno
  have hloop := isLoopless_of_isMinimalCounterexample hmin
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  have hin_ge3 : ∀ y : Fin n, 3 ≤ D.inDegree y := fun y ↦ by
    obtain ⟨c⟩ := exists_cycle_induce_inNeighborSet hmin y
    have hind_loop : (D.induce (D.inNeighborSet y)).IsLoopless := hloop.induce _
    have hind_ori : (D.induce (D.inNeighborSet y)).IsOriented := fun a b hab hba ↦
      hno a.1 b.1 (isTwoCycle_iff.mpr
        ⟨hloop.ne_of_adj (Digraph.induce_adj.mp hab),
          Digraph.induce_adj.mp hab, Digraph.induce_adj.mp hba⟩)
    have hlen3 : 3 ≤ c.length := by
      induction c using Digraph.Cycle.ind with
      | h C hC =>
        rw [Digraph.Cycle.length_mk]
        cases C with
        | nil => exact (hC.ne_nil rfl).elim
        | cons a t =>
          cases t with
          | nil => exact (hind_loop a hC.adj_getLast_head).elim
          | cons b t' =>
            cases t' with
            | nil =>
              exact (hind_ori (List.isChain_cons_cons.mp hC.isChain).1
                (by simpa using hC.adj_getLast_head)).elim
            | cons d t'' => simp
    have hsub : c.finset.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (D.inNeighborSet y).toFinset := fun v hv ↦ by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hv
      obtain ⟨u, _, rfl⟩ := hv; exact Set.mem_toFinset.mpr u.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Digraph.Cycle.card_finset_eq_length,
      ← Set.ncard_eq_toFinset_card', ← Digraph.inDegree_def] at hle
    exact hlen3.trans hle
  let v₀ : Fin n := ⟨0, hmin.isRSLarge.one_le_n⟩
  obtain ⟨w₀, hw₀⟩ := Digraph.outDegree_pos_iff.mp
    (by rw [Digraph.outDegree_reverse]; have := hin_ge3 v₀; omega : 0 < D.reverse.outDegree v₀)
  let Dstar : Digraph (Fin n) := ⟨fun u v ↦ D.reverse.Adj u v ∧ ¬ (u = v₀ ∧ v = w₀)⟩
  have harc_star : Dstar.arcCount + 1 = D.arcCount := by
    rw [← Digraph.arcCount_reverse D, Digraph.arcCount_eq_card_filter,
      Digraph.arcCount_eq_card_filter]
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ Dstar.Adj p.1 p.2) =
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ D.reverse.Adj p.1 p.2)).erase
          (v₀, w₀) := by ext ⟨u, v⟩; simp [Dstar, and_comm]
    have hmem : (v₀, w₀) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ D.reverse.Adj p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (v₀, w₀), hw₀⟩
    rw [heq, Finset.card_erase_add_one hmem]
  have hdeg_star : ∀ u : Fin n, 2 ≤ Dstar.outDegree u := fun u ↦ by
    have hrev : 3 ≤ D.reverse.outDegree u := by rw [Digraph.outDegree_reverse]; exact hin_ge3 u
    by_cases huv : u = v₀
    · subst huv
      rw [Digraph.outDegree_eq_card_filter] at hrev
      rw [Digraph.outDegree_eq_card_filter]
      have heq : Finset.univ.filter (fun v : Fin n ↦ Dstar.Adj v₀ v) =
          (Finset.univ.filter (fun v : Fin n ↦ D.reverse.Adj v₀ v)).erase w₀ := by
        ext v; simp [Dstar, and_comm]
      have hmem : w₀ ∈ Finset.univ.filter (fun v : Fin n ↦ D.reverse.Adj v₀ v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀⟩
      have hcard := Finset.card_erase_add_one hmem
      rw [heq]; omega
    · have heq : Dstar.outDegree u = D.reverse.outDegree u := by
        rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
        congr 1; ext v; simp [Dstar, huv]
      omega
  have hdeg_ne : ∀ u : Fin n, u ≠ v₀ → 3 ≤ Dstar.outDegree u := fun u huv ↦ by
    have heq : Dstar.outDegree u = D.reverse.outDegree u := by
      rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      congr 1; ext v; simp [Dstar, huv]
    rw [heq, Digraph.outDegree_reverse]; exact hin_ge3 u
  have hlarge_star : IsRSLarge (outDegreeSeqFin Dstar) 1 1 := by
    have hn3 : 3 ≤ n := by
      have := D.inDegree_lt_card hloop v₀; rw [Fintype.card_fin] at this
      have := hin_ge3 v₀; omega
    rw [isRSLarge_one_iff]
    have h0 : 2 ≤ outDegreeSeqFin Dstar ⟨0, by omega⟩ := by
      rw [le_outDegreeSeqFin_iff]
      have hemp : #{u : Fin n | Dstar.outDegree u < 2} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _; simp only [not_lt]; exact hdeg_star u
      rw [hemp]
    have h1 : 3 ≤ outDegreeSeqFin Dstar ⟨1, by omega⟩ := by
      rw [le_outDegreeSeqFin_iff]
      have hsub : Finset.univ.filter (fun u : Fin n ↦ Dstar.outDegree u < 3) ⊆ {v₀} := by
        intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        by_contra huv; exact absurd (hdeg_ne u (by simpa using huv)) (not_le.mpr hu)
      exact (Finset.card_le_card hsub).trans (by simp)
    refine ⟨le_rfl, by omega, by omega, by omega, fun hlen heq ↦ ?_⟩
    have hmono := monotone_outDegreeSeqFin Dstar (by simp [Fin.le_iff_val_le_val] :
      (⟨1, by omega⟩ : Fin n) ≤ ⟨2, by omega⟩)
    have hge3 : 3 ≤ outDegreeSeqFin Dstar ⟨2, by omega⟩ := h1.trans hmono
    have heq2 : outDegreeSeqFin Dstar ⟨2, by omega⟩ = 2 := heq
    omega
  have hnot_star : ¬ Dstar.HasCyclePacking 2 := by
    intro hstar
    have hle_rev : Dstar ≤ D.reverse := fun _ _ h ↦ h.1
    have hrev_pack : D.reverse.HasCyclePacking 2 := hstar.mono hle_rev
    rw [Digraph.hasCyclePacking_iff_fin] at hrev_pack
    obtain ⟨f, hf⟩ := hrev_pack
    let rev_cycle : D.reverse.Cycle → D.Cycle :=
      Quotient.lift (fun C : {C : List (Fin n) // D.reverse.IsDirectedCycle C} ↦
        Digraph.Cycle.mk C.1.reverse (by
          obtain ⟨hne, hnd, hch, hclose⟩ := C.2
          refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_, ?_⟩
          · rw [List.isChain_reverse]
            exact hch.imp (fun {a b} hab ↦ (D.reverse_adj a b).mp hab)
          · rw [List.getLast_reverse, List.head_reverse]
            exact (D.reverse_adj _ _).mp hclose))
        (fun _ _ hab ↦ (Digraph.Cycle.mk_eq_mk_iff).mpr hab.reverse)
    have hverts_rev : ∀ c : D.reverse.Cycle, (rev_cycle c).verts = c.verts := fun c ↦ by
      induction c using Digraph.Cycle.ind with
      | h C hC =>
        ext v
        change v ∈ (Digraph.Cycle.mk C.reverse _).verts ↔ v ∈ (Digraph.Cycle.mk C hC).verts
        simp
    have hdisj_D : Disjoint (rev_cycle (f 0)).verts (rev_cycle (f 1)).verts := by
      rw [hverts_rev, hverts_rev]; exact hf (by decide)
    exact hmin.not_hasCyclePacking (hasCyclePacking_two_of_disjoint hdisj_D)
  have hmin_le := hmin.minimality ⟨hlarge_star, hnot_star⟩
  omega

end Claim36

end Papers.arxiv_2205_10826

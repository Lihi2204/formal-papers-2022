module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2212_01284.ChromaticIndexMixed
public import Papers.arxiv_2212_01284.CompleteChromaticNumber

import PaperLib.Combinatorics.EdgeColoring.Factorization
import PaperLib.Combinatorics.EdgeColoring.Vizing

/-!
# Chromatic Index Vulnerability of Complete Graphs

Exact formulas for the chromatic index edge, vertex, and mixed removal parameters on the
complete graph `⊤ : SimpleGraph (Fin n)`, together with supporting chromatic-index formulas for
`K_n` built on PaperLib's 1-factorizations and Vizing's theorem, following Grace Mulry,
Mia DeStefano, Mason Nakamura, Rodrigo Rios, and Nathan Shank,
*Graph Coloring as a Measure of Network Vulnerability*, `arXiv:2212.01284v1`
(`GraphColorV1.tex`, §§3.1–3.3).

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- **Line-graph chromatic index helpers for complete graphs**:
  `card_edgeFinset_le_half_mul_of_chromaticNumber_lineGraph_le`,
  `exists_le_top_chromaticNumber_lineGraph_le_and_card_edgeFinset`,
  `chromaticNumber_lineGraph_top_le_one`,
  `chromaticNumber_lineGraph_top_of_even`,
  `chromaticNumber_lineGraph_top_of_odd`.
- **Chromatic index vulnerability on `K_n` (§§3.1–3.3)**:
  `chromaticIndexEdgeRemoval_top`, `chromaticIndexEdgeRemoval_top_eq`,
  `chromaticIndexVertexRemoval_top`, `chromaticIndexMixedRemoval_top`.

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §3.1 (`\label{ciekcompletes}`): `chromaticIndexEdgeRemoval_top`,
  `chromaticIndexEdgeRemoval_top_eq`.
- §3.2 (`\label{cievk K_n}`): `chromaticIndexVertexRemoval_top`.
- §3.3 (`\label{cimkcompletes}`): `chromaticIndexMixedRemoval_top`.

-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

/-! ### Line-Graph Chromatic Index Helpers for Complete Graphs -/

section LineGraphHelpers

/-- Every `k`-edge-colorable simple graph `H` on `Fin n` has at most `(n / 2) * k` edges, since
each color class in a proper edge coloring is a matching of size at most `n / 2`. -/
theorem card_edgeFinset_le_half_mul_of_chromaticNumber_lineGraph_le {n k : ℕ}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hH : H.lineGraph.chromaticNumber ≤ k) :
    H.edgeFinset.card ≤ (n / 2) * k := by
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hH
  have hfiber_le : ∀ i : Fin k,
      (Finset.univ.filter fun e : H.edgeSet ↦ c e = i).card ≤ n / 2 := by
    intro i
    let F : Finset H.edgeSet := Finset.univ.filter fun e ↦ c e = i
    have hdisj : (F : Set H.edgeSet).PairwiseDisjoint fun e ↦ (e.1 : Sym2 (Fin n)).toFinset := by
      intro e₁ he₁ e₂ he₂ hne
      change Disjoint (e₁.1 : Sym2 (Fin n)).toFinset (e₂.1 : Sym2 (Fin n)).toFinset
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Sym2.mem_toFinset] at hv₁ hv₂
      have hadj : H.lineGraph.Adj e₁ e₂ := lineGraph_adj_iff_exists.mpr ⟨hne, v, hv₁, hv₂⟩
      have hc₁ : c e₁ = i := (Finset.mem_filter.mp he₁).2
      have hc₂ : c e₂ = i := (Finset.mem_filter.mp he₂).2
      exact c.valid hadj (hc₁.trans hc₂.symm)
    have hcard2 : ∀ e ∈ F, (e.1 : Sym2 (Fin n)).toFinset.card = 2 := fun e _ ↦
      Sym2.card_toFinset_of_not_isDiag e.1 (H.not_isDiag_of_mem_edgeSet e.2)
    have hbiUnion : (F.biUnion fun e ↦ (e.1 : Sym2 (Fin n)).toFinset).card = F.card * 2 := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]
    have hsub : (F.biUnion fun e ↦ (e.1 : Sym2 (Fin n)).toFinset).card ≤ n := by
      simpa using Finset.card_le_univ (F.biUnion fun e ↦ (e.1 : Sym2 (Fin n)).toFinset)
    change F.card ≤ n / 2
    omega
  have htot : H.edgeFinset.card =
      ∑ i : Fin k, (Finset.univ.filter fun e : H.edgeSet ↦ c e = i).card := by
    rw [← card_edgeSet, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun e _ ↦ Finset.mem_univ (c e))
  calc H.edgeFinset.card
      = ∑ i : Fin k, (Finset.univ.filter fun e : H.edgeSet ↦ c e = i).card := htot
    _ ≤ ∑ _ : Fin k, (n / 2) := Finset.sum_le_sum fun i _ ↦ hfiber_le i
    _ = (n / 2) * k := by simp [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma exists_sup_matching_family {n k : ℕ} (M : Fin k → SimpleGraph (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (M i) (M j))
    (hmatch : ∀ i v w₁ w₂, (M i).Adj v w₁ → (M i).Adj v w₂ → w₁ = w₂)
    (hcard : ∀ i, ∀ [DecidableRel (M i).Adj], (M i).edgeFinset.card = n / 2) :
    ∃ H : SimpleGraph (Fin n), H ≤ ⊤ ∧ H.lineGraph.chromaticNumber ≤ k ∧
      ∀ [DecidableRel H.Adj], H.edgeFinset.card = (n / 2) * k := by
  let H : SimpleGraph (Fin n) := ⨆ i : Fin k, M i
  have hex : ∀ e : H.edgeSet, ∃ i : Fin k, e.1 ∈ (M i).edgeSet := by
    intro ⟨e₀, he₀⟩
    change e₀ ∈ (⨆ i : Fin k, M i).edgeSet at he₀
    rwa [edgeSet_iSup, Set.mem_iUnion] at he₀
  let c : H.lineGraph.Coloring (Fin k) := Coloring.mk (fun e ↦ (hex e).choose) (by
    intro e₁ e₂ hadj heq
    rw [lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
    have h1 : e₁.1 ∈ (M (hex e₁).choose).edgeSet := (hex e₁).choose_spec
    have h2 : e₂.1 ∈ (M (hex e₁).choose).edgeSet := by
      rw [heq]
      exact (hex e₂).choose_spec
    let w₁ := Sym2.Mem.other hv₁
    let w₂ := Sym2.Mem.other hv₂
    have hw₁ : (e₁ : Sym2 (Fin n)) = s(v, w₁) := (Sym2.other_spec hv₁).symm
    have hw₂ : (e₂ : Sym2 (Fin n)) = s(v, w₂) := (Sym2.other_spec hv₂).symm
    have hadj₁ : (M (hex e₁).choose).Adj v w₁ := by rwa [← mem_edgeSet, ← hw₁]
    have hadj₂ : (M (hex e₁).choose).Adj v w₂ := by rwa [← mem_edgeSet, ← hw₂]
    have hw : w₁ = w₂ := hmatch (hex e₁).choose v w₁ w₂ hadj₁ hadj₂
    exact hne (Subtype.ext (hw₁.trans (hw ▸ hw₂.symm))))
  have hcol : H.lineGraph.chromaticNumber ≤ k :=
    (show H.lineGraph.Colorable k from ⟨c⟩).chromaticNumber_le
  refine ⟨H, le_top, hcol, fun [DecidableRel H.Adj] ↦ ?_⟩
  classical
  have hedge_eq : H.edgeFinset = Finset.univ.biUnion fun i : Fin k ↦ (M i).edgeFinset := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    change e ∈ (⨆ i : Fin k, M i).edgeSet ↔ _
    rw [edgeSet_iSup, Set.mem_iUnion]
  have hpdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      fun i ↦ (M i).edgeFinset :=
    fun i _ j _ hij ↦ disjoint_edgeFinset.mpr (hdisj hij)
  rw [hedge_eq, Finset.card_biUnion hpdisj]
  simp_rw [hcard]
  simp [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma odd_roundRobin_adj (m : ℕ) (i x y : ZMod (2 * m + 1)) :
    ((roundRobinFactor m i).comap Option.some).Adj x y ↔ x ≠ i ∧ 2 * i - x = y := by
  rw [comap_adj, roundRobinFactor_adj]
  by_cases hxi : x = i
  · subst hxi
    simp
  · simp [hxi]

private lemma odd_roundRobin_card_edgeFinset (m : ℕ) (i : ZMod (2 * m + 1))
    [DecidableRel ((roundRobinFactor m i).comap Option.some).Adj] :
    ((roundRobinFactor m i).comap Option.some).edgeFinset.card = m := by
  let N := (roundRobinFactor m i).comap Option.some
  have hdeg_self : N.degree i = 0 := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborFinset] at hy
    exact ((odd_roundRobin_adj m i i y).mp hy).1 rfl
  have hdeg_ne : ∀ x : ZMod (2 * m + 1), x ≠ i → N.degree x = 1 := by
    intro x hxi
    rw [← card_neighborFinset_eq_degree]
    have hns : N.neighborFinset x = {2 * i - x} := by
      ext y
      rw [mem_neighborFinset, Finset.mem_singleton, odd_roundRobin_adj]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hxi, h.symm⟩⟩
    rw [hns, Finset.card_singleton]
  have hsum := N.sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdeg_self, zero_add] at hsum
  have hsum_erase : ∑ x ∈ Finset.univ.erase i, N.degree x = 2 * m := by
    rw [Finset.sum_congr rfl fun x hx ↦ hdeg_ne x (Finset.ne_of_mem_erase hx),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      ZMod.card, smul_eq_mul, mul_one]
    omega
  rw [hsum_erase] at hsum
  change N.edgeFinset.card = m
  omega

/-- Whenever `k < n`, the complete graph `⊤ : SimpleGraph (Fin n)` contains a `k`-edge-colorable
spanning subgraph with `(n / 2) * k` edges. -/
theorem exists_le_top_chromaticNumber_lineGraph_le_and_card_edgeFinset {n k : ℕ}
    (hkn : k < n) :
    ∃ H : SimpleGraph (Fin n), H ≤ ⊤ ∧ H.lineGraph.chromaticNumber ≤ k ∧
      ∀ [DecidableRel H.Adj], H.edgeFinset.card = (n / 2) * k := by
  rcases Nat.even_or_odd n with heven | ⟨m, rfl⟩
  · have heven_card : Even (Fintype.card (Fin n)) := by simpa using heven
    obtain ⟨F, hF⟩ := exists_isKFactorization_top_of_even_card (V := Fin n) heven_card
    have hkle : k ≤ Fintype.card (Fin n) - 1 := by simp only [Fintype.card_fin]; omega
    let M : Fin k → SimpleGraph (Fin n) := fun j ↦ F (Fin.castLE hkle j)
    refine exists_sup_matching_family M
      (fun i j hij ↦ hF.pairwise_disjoint ((Fin.castLE_injective hkle).ne hij))
      (fun i v w₁ w₂ h₁ h₂ ↦ ?_) (fun i _ ↦ ?_)
    · exact Set.encard_le_one_iff.mp ((hF.isKFactor _).encard_neighborSet v).le w₁ w₂ h₁ h₂
    · have hdeg : ∀ v : Fin n, (M i).degree v = 1 := fun v ↦ (hF.isKFactor _).degree_eq v
      have hsum := (M i).sum_degrees_eq_twice_card_edges
      simp_rw [hdeg] at hsum
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      obtain ⟨r, rfl⟩ := heven
      omega
  · let e : Fin (2 * m + 1) ≃ ZMod (2 * m + 1) := (ZMod.finEquiv (2 * m + 1)).toEquiv
    let N : ZMod (2 * m + 1) → SimpleGraph (ZMod (2 * m + 1)) :=
      fun i ↦ (roundRobinFactor m i).comap Option.some
    let M₀ : Fin (2 * m + 1) → SimpleGraph (Fin (2 * m + 1)) := fun r ↦ (N (e r)).comap e
    let M : Fin k → SimpleGraph (Fin (2 * m + 1)) := fun j ↦ M₀ (Fin.castLE hkn.le j)
    have hF := isKFactorization_top_option_zmod m
    refine exists_sup_matching_family M (fun i j hij ↦ ?_) (fun i v w₁ w₂ h₁ h₂ ↦ ?_)
      (fun i _ ↦ ?_)
    · change Disjoint (M i) (M j)
      rw [disjoint_left]
      intro u v hiu hjv
      have hne : e (Fin.castLE hkn.le i) ≠ e (Fin.castLE hkn.le j) :=
        e.injective.ne ((Fin.castLE_injective hkn.le).ne hij)
      exact disjoint_left.mp (hF.pairwise_disjoint hne) (some (e u)) (some (e v)) hiu hjv
    · have h₁' := (odd_roundRobin_adj m (e (Fin.castLE hkn.le i)) (e v) (e w₁)).mp h₁
      have h₂' := (odd_roundRobin_adj m (e (Fin.castLE hkn.le i)) (e v) (e w₂)).mp h₂
      exact e.injective (h₁'.2.symm.trans h₂'.2)
    · classical
      let iso : M i ≃g N (e (Fin.castLE hkn.le i)) :=
        { toEquiv := e, map_rel_iff' := Iff.rfl }
      rw [iso.card_edgeFinset_eq, odd_roundRobin_card_edgeFinset]
      omega

/-- For `n ≤ 1`, the complete graph `⊤ : SimpleGraph (Fin n)` is edgeless and has chromatic
index `0`. -/
theorem chromaticNumber_lineGraph_top_le_one {n : ℕ} (hn : n ≤ 1) :
    (⊤ : SimpleGraph (Fin n)).lineGraph.chromaticNumber = 0 := by
  have hsub : Subsingleton (Fin n) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa only [Fintype.card_fin] using hn)
  have hEmpty : IsEmpty (⊤ : SimpleGraph (Fin n)).edgeSet :=
    ⟨fun ⟨e, he⟩ ↦ by induction e with | h a b => exact he (Subsingleton.elim a b)⟩
  exact chromaticNumber_eq_zero_of_isEmpty

private lemma degree_top_fin {n : ℕ} (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin]

/-- For even `n ≥ 2`, the complete graph `⊤ : SimpleGraph (Fin n)` has chromatic index `n - 1`. -/
theorem chromaticNumber_lineGraph_top_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (⊤ : SimpleGraph (Fin n)).lineGraph.chromaticNumber = n - 1 := by
  have hcast : ((n - 1 : ℕ) : ℕ∞) = (n : ℕ∞) - 1 := by
    rw [ENat.natCast_sub, Nat.cast_one]
  rw [← hcast]
  apply le_antisymm
  · have heven_card : Even (Fintype.card (Fin n)) := by simpa using heven
    obtain ⟨H, hH⟩ := exists_isKFactorization_top_of_even_card (V := Fin n) heven_card
    have hfac : (⊤ : SimpleGraph (Fin n)).IsKFactorable 1 (n - 1) :=
      ⟨_, hH.comp_equiv (finCongr (by simp))⟩
    exact hfac.colorable_lineGraph.chromaticNumber_le
  · let v₀ : Fin n := ⟨0, by omega⟩
    simpa [degree_top_fin v₀] using (⊤ : SimpleGraph (Fin n)).degree_le_chromaticNumber_lineGraph v₀

/-- For odd `n ≥ 3`, the complete graph `⊤ : SimpleGraph (Fin n)` has chromatic index `n`. -/
theorem chromaticNumber_lineGraph_top_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (⊤ : SimpleGraph (Fin n)).lineGraph.chromaticNumber = n := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle : (⊤ : SimpleGraph (Fin n)).lineGraph.chromaticNumber ≤ n := by
    have hvizing := chromaticNumber_lineGraph_le_maxDegree_add_one (⊤ : SimpleGraph (Fin n))
    obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin n)).exists_maximal_degree_vertex
    have hdeg := degree_top_fin v
    have hadd : (⊤ : SimpleGraph (Fin n)).maxDegree + 1 = n := by omega
    exact hvizing.trans_eq (by exact_mod_cast hadd)
  refine le_antisymm hle ?_
  have hnot_le : ¬ (⊤ : SimpleGraph (Fin n)).lineGraph.chromaticNumber ≤ (n - 1 : ℕ) := by
    intro hsmall
    have hedge := card_edgeFinset_le_half_mul_of_chromaticNumber_lineGraph_le hsmall
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hedge
    obtain ⟨m, rfl⟩ := hodd
    have hm : 1 ≤ m := by omega
    have hchoose : (2 * m + 1).choose 2 = (2 * m + 1) * m := by
      have hmul : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by grind
      rw [Nat.choose_two_right, hmul, Nat.mul_div_right _ zero_lt_two]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hchoose, hdiv, hsub] at hedge
    have hexpand : (2 * m + 1) * m = m * (2 * m) + m := by ring
    rw [hexpand] at hedge
    omega
  rcases lt_or_ge (⊤ : SimpleGraph (Fin n)).lineGraph.chromaticNumber n with hlt | hge
  · exfalso
    apply hnot_le
    have hlt' : (⊤ : SimpleGraph (Fin n)).lineGraph.chromaticNumber < ((n - 1 + 1 : ℕ) : ℕ∞) := by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact Order.le_of_lt_add_one (by simpa [Nat.cast_add, Nat.cast_one] using hlt')
  · exact hge

private lemma chromaticNumber_lineGraph_top_le_self (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).lineGraph.chromaticNumber ≤ n := by
  rcases le_or_gt n 1 with hn1 | hn1
  · rw [chromaticNumber_lineGraph_top_le_one hn1]
    exact zero_le
  · rcases Nat.even_or_odd n with heven | hodd
    · rw [chromaticNumber_lineGraph_top_of_even hn1 heven]
      exact tsub_le_self
    · have hn3 : 3 ≤ n := by
        obtain ⟨m, rfl⟩ := hodd
        omega
      rw [chromaticNumber_lineGraph_top_of_odd hn3 hodd]

private lemma chromaticNumber_lineGraph_top_le_iff {r k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin r)).lineGraph.chromaticNumber ≤ k ↔ r ≤ k + k % 2 := by
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [chromaticNumber_lineGraph_top_le_one hr1]
    exact ⟨fun _ ↦ by omega, fun _ ↦ zero_le⟩
  · rcases Nat.even_or_odd r with heven | hodd
    · have hcast : (r : ℕ∞) - 1 = ((r - 1 : ℕ) : ℕ∞) := by
        rw [ENat.natCast_sub, Nat.cast_one]
      rw [chromaticNumber_lineGraph_top_of_even hr1 heven, hcast, Nat.cast_le]
      obtain ⟨m, rfl⟩ := heven
      omega
    · have hr3 : 3 ≤ r := by
        obtain ⟨m, rfl⟩ := hodd
        omega
      rw [chromaticNumber_lineGraph_top_of_odd hr3 hodd, Nat.cast_le]
      obtain ⟨m, rfl⟩ := hodd
      omega

end LineGraphHelpers

/-! ### §§3.1–3.3 Chromatic Index Vulnerability of Complete Graphs -/

section ChromaticIndexCompleteGraphs

/-- For `1 ≤ k ≤ n`, `chromaticIndexEdgeRemoval (⊤ : SimpleGraph (Fin n)) k` equals `0` when
`n ≤ k` and `n.choose 2 - (n / 2) * k` when `k < n`. -/
theorem chromaticIndexEdgeRemoval_top {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    chromaticIndexEdgeRemoval (⊤ : SimpleGraph (Fin n)) k =
      if n ≤ k then 0 else n.choose 2 - (n / 2) * k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp only [le_rfl, ↓reduceIte]
    rw [chromaticIndexEdgeRemoval_eq_zero_iff]
    exact (chromaticNumber_lineGraph_top_le_iff hk).mpr (by omega)
  · have hnot : ¬ n ≤ k := not_le.mpr hlt
    simp only [hnot, ↓reduceIte]
    apply le_antisymm
    · classical
      obtain ⟨H, hHtop, hHcol, hHcard⟩ :=
        exists_le_top_chromaticNumber_lineGraph_le_and_card_edgeFinset hlt
      have hle := chromaticIndexEdgeRemoval_le_card_edgeFinset_sub
        (⊤ : SimpleGraph (Fin n)) hHtop hHcol
      rwa [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, hHcard] at hle
    · refine le_chromaticIndexEdgeRemoval_of_forall_le_edgeFinset (⊤ : SimpleGraph (Fin n))
        fun H _ _ hH ↦ ?_
      have hcard := card_edgeFinset_le_half_mul_of_chromaticNumber_lineGraph_le hH
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      omega

/-- Unconditional `k`-chromatic index edge removal formula for `⊤ : SimpleGraph (Fin n)` for all
`1 ≤ k` (including `n < k`). -/
theorem chromaticIndexEdgeRemoval_top_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    chromaticIndexEdgeRemoval (⊤ : SimpleGraph (Fin n)) k =
      if n ≤ k then 0 else n.choose 2 - (n / 2) * k := by
  rcases le_or_gt k n with hkn | hnk
  · exact chromaticIndexEdgeRemoval_top hk hkn
  · have hle : n ≤ k := hnk.le
    simp only [hle, ↓reduceIte]
    rw [chromaticIndexEdgeRemoval_eq_zero_iff]
    exact (chromaticNumber_lineGraph_top_le_self n).trans (by exact_mod_cast hle)

/-- For `1 ≤ k`, `chromaticIndexVertexRemoval (⊤ : SimpleGraph (Fin n)) k` equals `0` when
`n ≤ k` and `n - k - k % 2` when `k < n`. -/
theorem chromaticIndexVertexRemoval_top (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    chromaticIndexVertexRemoval (⊤ : SimpleGraph (Fin n)) k =
      if n ≤ k then 0 else n - k - k % 2 := by
  have hrhs : (if n ≤ k then 0 else n - k - k % 2) = n - (k + k % 2) := by
    split_ifs <;> omega
  rw [hrhs]
  apply le_antisymm
  · have hsub : n - (k + k % 2) ≤ (Set.univ : Set (Fin n)).ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
    obtain ⟨V', _, hV'card⟩ := Set.exists_subset_card_eq hsub
    have hmem : IsChromaticIndexVertexRemovalSet (⊤ : SimpleGraph (Fin n)) k V' := by
      rw [isChromaticIndexVertexRemovalSet_iff,
        chromaticNumber_congr (topInduceComplIso V').lineGraph, hV'card,
        chromaticNumber_lineGraph_top_le_iff hk]
      omega
    exact (chromaticIndexVertexRemoval_le_ncard hmem).trans_eq hV'card
  · refine le_chromaticIndexVertexRemoval_of_forall fun V' hV' ↦ ?_
    rw [isChromaticIndexVertexRemovalSet_iff,
      chromaticNumber_congr (topInduceComplIso V').lineGraph,
      chromaticNumber_lineGraph_top_le_iff hk] at hV'
    omega

/-- For `1 ≤ k` and `j ≤ n / 2`, `chromaticIndexMixedRemoval (⊤ : SimpleGraph (Fin n)) k j`
equals `0` when `n - j ≤ k` and `(n - j).choose 2 - ((n - j) / 2) * k` when `k < n - j`. -/
theorem chromaticIndexMixedRemoval_top {n k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ n / 2) :
    chromaticIndexMixedRemoval (⊤ : SimpleGraph (Fin n)) k j =
      if n - j ≤ k then 0 else (n - j).choose 2 - ((n - j) / 2) * k := by
  have hjn : j ≤ Nat.card (Fin n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hj.trans (Nat.div_le_self n 2)
  have hju : j ≤ (Set.univ : Set (Fin n)).ncard := by rwa [Set.ncard_univ]
  obtain ⟨V₀, _, hV₀card⟩ := Set.exists_subset_card_eq hju
  apply le_antisymm
  · have hub := chromaticIndexMixedRemoval_le_chromaticIndexEdgeRemoval_induce
      (G := (⊤ : SimpleGraph (Fin n))) (k := k) hV₀card
    have heq : chromaticIndexEdgeRemoval ((⊤ : SimpleGraph (Fin n)).induce V₀ᶜ) k =
        chromaticIndexEdgeRemoval (⊤ : SimpleGraph (Fin (n - V₀.ncard))) k :=
      chromaticIndexEdgeRemoval_congr (topInduceComplIso V₀) k
    rw [hV₀card, chromaticIndexEdgeRemoval_top_eq (n - j) hk] at heq
    exact hub.trans_eq heq
  · refine le_chromaticIndexMixedRemoval_of_forall_induce hjn fun V' hV'card ↦ ?_
    have heq : chromaticIndexEdgeRemoval ((⊤ : SimpleGraph (Fin n)).induce V'ᶜ) k =
        chromaticIndexEdgeRemoval (⊤ : SimpleGraph (Fin (n - V'.ncard))) k :=
      chromaticIndexEdgeRemoval_congr (topInduceComplIso V') k
    rw [hV'card, chromaticIndexEdgeRemoval_top_eq (n - j) hk] at heq
    exact heq.symm.le

end ChromaticIndexCompleteGraphs

end Papers.arxiv_2212_01284

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2212_01284.ChromaticNumberMixed

import Mathlib.Tactic.Ring

/-!
# Chromatic Number Vulnerability of Complete Graphs

Exact formulas for the chromatic number edge, vertex, and mixed removal parameters on the
complete graph `⊤ : SimpleGraph (Fin n)`, together with supporting Turán edge-complement
identities, following Grace Mulry, Mia DeStefano, Mason Nakamura, Rodrigo Rios, and Nathan
Shank, *Graph Coloring as a Measure of Network Vulnerability*, `arXiv:2212.01284v1`
(`GraphColorV1.tex`, §§2.1–2.3).

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- **Turán complement and induced complete subgraph helpers**:
  `turanNumber_add_compl_formula`, `card_edgeFinset_compl_turanGraph`, `topInduceComplIso`.
- **Chromatic number vulnerability on `K_n` (§§2.1–2.3)**:
  `chromaticEdgeRemoval_top_eq_ite`, `chromaticEdgeRemoval_top`,
  `chromaticVertexRemoval_top`, `chromaticMixedRemoval_top`,
  `chromaticMixedRemoval_top_of_add_mul`.

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §2.1 (`\label{kChromaticNumberEdgeRemovalCompleteGraphs}`): `turanNumber_add_compl_formula`,
  `chromaticEdgeRemoval_top_eq_ite`, `chromaticEdgeRemoval_top`.
- §2.2 (line 395, complete graph vertex removal): `chromaticVertexRemoval_top`.
- §2.3 (`\label{cnmkcompletes}`): `chromaticMixedRemoval_top`,
  `chromaticMixedRemoval_top_of_add_mul`.

-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

/-! ### Turán Graph Edge-Complement Formula and Induced Complete Subgraphs -/

section TuranHelpers

private lemma card_edgeFinset_congr {V : Type*} {G₁ G₂ : SimpleGraph V}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, h, ← coe_edgeFinset, Set.ncard_coe_finset]

private lemma add_choose_two (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : (a + b + 1).choose 2 = (a + b) + (a + b).choose 2 := by
      simpa using Nat.choose_succ_succ (a + b) 1
    have h2 : (b + 1).choose 2 = b + b.choose 2 := by
      simpa using Nat.choose_succ_succ b 1
    rw [← add_assoc, h1, ih, h2]
    ring

private lemma turanGraph_chromaticNumber_le {n k : ℕ} (hk : 1 ≤ k) :
    (turanGraph n k).chromaticNumber ≤ k := by
  have c : (turanGraph n k).Coloring (Fin k) :=
    Coloring.mk (fun v ↦ ⟨v.val % k, Nat.mod_lt _ hk⟩) fun hadj heq ↦
      hadj (congrArg Fin.val heq)
  exact (show (turanGraph n k).Colorable k from ⟨c⟩).chromaticNumber_le

/-- For `1 ≤ k` and `n = p * k + q` with `q < k`, the number of edges in the Turán graph
`turanGraph n k` plus `q * (p + 1).choose 2 + (k - q) * p.choose 2` equals `n.choose 2`. -/
theorem turanNumber_add_compl_formula {n k p q : ℕ} (hk : 1 ≤ k) (hn : n = p * k + q)
    (hq : q < k) :
    turanNumber n k + (q * (p + 1).choose 2 + (k - q) * p.choose 2) = n.choose 2 := by
  subst hn
  induction p with
  | zero =>
    have htop : turanGraph q k = ⊤ := turanGraph_eq_top.mpr (Or.inr hq.le)
    have hedge : turanNumber q k = q.choose 2 := by
      change (turanGraph q k).edgeFinset.card = q.choose 2
      rw [card_edgeFinset_congr htop, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    simp [hedge]
  | succ p ih =>
    have hn_eq : (p + 1) * k + q = p * k + q + k := by ring
    have hc1 : (p + 2).choose 2 = (p + 1) + (p + 1).choose 2 := by
      simpa using Nat.choose_succ_succ (p + 1) 1
    have hc2 : (p + 1).choose 2 = p + p.choose 2 := by
      simpa using Nat.choose_succ_succ p 1
    rw [hn_eq, turanNumber_add, add_choose_two (p * k + q) k, show p + 1 + 1 = p + 2 from rfl, hc1]
    have hstep : q * ((p + 1) + (p + 1).choose 2) + (k - q) * (p + 1).choose 2 =
        (q * (p + 1).choose 2 + (k - q) * p.choose 2) + (p * k + q) := by
      rw [hc2]
      have hqk : q + (k - q) = k := Nat.add_sub_of_le hq.le
      calc q * ((p + 1) + (p + p.choose 2)) + (k - q) * (p + p.choose 2)
          = (q * (p + p.choose 2) + (k - q) * p.choose 2) + ((q + (k - q)) * p + q) := by ring
        _ = (q * (p + p.choose 2) + (k - q) * p.choose 2) + (p * k + q) := by
            rw [hqk, mul_comm k p]
    have hk_mul : (p * k + q) * (k - 1) + (p * k + q) = (p * k + q) * k := by
      calc (p * k + q) * (k - 1) + (p * k + q)
          = (p * k + q) * (k - 1 + 1) := by ring
        _ = (p * k + q) * k := by rw [Nat.sub_add_cancel hk]
    omega

/-- Exact edge count of the complement `(turanGraph n k)ᶜ` for `1 ≤ k` and `n = p * k + q`
with `q < k`. -/
theorem card_edgeFinset_compl_turanGraph {n k p q : ℕ} (hk : 1 ≤ k) (hn : n = p * k + q)
    (hq : q < k) :
    (turanGraph n k)ᶜ.edgeFinset.card = q * (p + 1).choose 2 + (k - q) * p.choose 2 := by
  have hsum : turanNumber n k + (turanGraph n k)ᶜ.edgeFinset.card = n.choose 2 := by
    change (turanGraph n k).edgeFinset.card + (turanGraph n k)ᶜ.edgeFinset.card = n.choose 2
    rw [← Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right),
      ← edgeFinset_sup, card_edgeFinset_congr sup_compl_eq_top,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hform := turanNumber_add_compl_formula hk hn hq
  omega

/-- Deleting a vertex set `V'` from `⊤ : SimpleGraph (Fin n)` yields an induced subgraph
isomorphic to `⊤ : SimpleGraph (Fin (n - V'.ncard))`. -/
noncomputable def topInduceComplIso {n : ℕ} (V' : Set (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).induce V'ᶜ ≃g (⊤ : SimpleGraph (Fin (n - V'.ncard))) := by
  classical
  have hcard : Fintype.card ↑(V'ᶜ : Set (Fin n)) = Fintype.card (Fin (n - V'.ncard)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_compl V', Nat.card_eq_fintype_card, Fintype.card_fin]
  refine
    { toEquiv := Fintype.equivOfCardEq hcard
      map_rel_iff' := fun {a b} ↦ by simp [Subtype.ext_iff] }

end TuranHelpers

/-! ### §§2.1–2.3 Chromatic Number Vulnerability of Complete Graphs -/

section ChromaticCompleteGraphs

/-- For `1 ≤ k`, `chromaticEdgeRemoval (⊤ : SimpleGraph (Fin n)) k` equals `0` when `n ≤ k`
and `n.choose 2 - turanNumber n k` when `k < n`. -/
theorem chromaticEdgeRemoval_top_eq_ite (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    chromaticEdgeRemoval (⊤ : SimpleGraph (Fin n)) k =
      if n ≤ k then 0 else n.choose 2 - turanNumber n k := by
  split_ifs with hnk
  · refine chromaticEdgeRemoval_eq_zero_of_le ?_
    rw [chromaticNumber_top, Fintype.card_fin]
    exact_mod_cast hnk
  · apply le_antisymm
    · have hle := chromaticEdgeRemoval_le_card_edgeFinset_sub (⊤ : SimpleGraph (Fin n))
        (H := turanGraph n k) le_top (turanGraph_chromaticNumber_le hk)
      rwa [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hle
    · refine le_chromaticEdgeRemoval_of_forall_le_edgeFinset (⊤ : SimpleGraph (Fin n)) hk
        fun H _ _ hH ↦ ?_
      have hlt : H.chromaticNumber < (k + 1 : ℕ) :=
        lt_of_le_of_lt hH (by exact_mod_cast Nat.lt_succ_self k)
      have hcf : H.CliqueFree (k + 1) := cliqueFree_of_chromaticNumber_lt hlt
      have hcard : H.edgeFinset.card ≤ turanNumber n k := by
        simpa [Fintype.card_fin] using hcf.card_edgeFinset_le
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      omega

/-- For `1 ≤ k ≤ n` and `n = p * k + q` with `q < k`,
`chromaticEdgeRemoval (⊤ : SimpleGraph (Fin n)) k` equals
`q * (p + 1).choose 2 + (k - q) * p.choose 2`. -/
theorem chromaticEdgeRemoval_top {n k p q : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hn : n = p * k + q) (hq : q < k) :
    chromaticEdgeRemoval (⊤ : SimpleGraph (Fin n)) k =
      q * (p + 1).choose 2 + (k - q) * p.choose 2 := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · rw [chromaticEdgeRemoval_top_eq_ite k hk]
    simp only [le_rfl, ↓reduceIte]
    have hp1 : p = 1 := by
      rcases p with _ | _ | p'
      · omega
      · rfl
      · have hmul : 2 * k ≤ (p' + 1 + 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
    have hq0 : q = 0 := by subst hp1; omega
    simp [hp1, hq0]
  · have hnot : ¬ n ≤ k := not_le.mpr hlt
    rw [chromaticEdgeRemoval_top_eq_ite n hk]
    simp only [hnot, ↓reduceIte]
    have hform := turanNumber_add_compl_formula hk hn hq
    omega

/-- For `1 ≤ k`, `chromaticVertexRemoval (⊤ : SimpleGraph (Fin n)) k` equals `0` when `n ≤ k`
and `n - k` when `k < n`. -/
theorem chromaticVertexRemoval_top (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    chromaticVertexRemoval (⊤ : SimpleGraph (Fin n)) k = if n ≤ k then 0 else n - k := by
  rcases n with _ | _ | m
  · simp [chromaticVertexRemoval_eq_zero_iff]
  · simp only [hk, ↓reduceIte]
    rw [chromaticVertexRemoval_eq_zero_iff, chromaticNumber_top, Fintype.card_fin]
    exact_mod_cast hk
  · split_ifs with hnk
    · rw [chromaticVertexRemoval_eq_zero_iff, chromaticNumber_top, Fintype.card_fin]
      exact_mod_cast hnk
    · apply le_antisymm
      · have hsub : m + 2 - k ≤ (Set.univ : Set (Fin (m + 2))).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
        obtain ⟨V', _, hV'card⟩ := Set.exists_subset_card_eq hsub
        have hmem : IsChromaticVertexRemovalSet (⊤ : SimpleGraph (Fin (m + 2))) k V' := by
          rw [isChromaticVertexRemovalSet_iff, chromaticNumber_congr (topInduceComplIso V'),
            chromaticNumber_top, Fintype.card_fin, hV'card]
          exact_mod_cast (by omega : m + 2 - (m + 2 - k) ≤ k)
        exact (chromaticVertexRemoval_le_ncard hmem).trans_eq hV'card
      · refine le_chromaticVertexRemoval_of_forall fun V' hV' ↦ ?_
        rw [isChromaticVertexRemovalSet_iff, chromaticNumber_congr (topInduceComplIso V'),
          chromaticNumber_top, Fintype.card_fin, Nat.cast_le] at hV'
        omega

/-- For `1 ≤ k` and `j ≤ n - k`, `chromaticMixedRemoval (⊤ : SimpleGraph (Fin n)) k j` equals
`0` when `n ≤ k` and `(n - j).choose 2 - turanNumber (n - j) k` when `k < n`. -/
theorem chromaticMixedRemoval_top {n k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ n - k) :
    chromaticMixedRemoval (⊤ : SimpleGraph (Fin n)) k j =
      if n ≤ k then 0 else (n - j).choose 2 - turanNumber (n - j) k := by
  have hjn : j ≤ Nat.card (Fin n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hj.trans (Nat.sub_le n k)
  have hju : j ≤ (Set.univ : Set (Fin n)).ncard := by rwa [Set.ncard_univ]
  obtain ⟨V₀, _, hV₀card⟩ := Set.exists_subset_card_eq hju
  have hub₀ : chromaticMixedRemoval (⊤ : SimpleGraph (Fin n)) k j ≤
      chromaticEdgeRemoval (⊤ : SimpleGraph (Fin (n - j))) k := by
    have hub := chromaticMixedRemoval_le_chromaticEdgeRemoval_induce
      (G := (⊤ : SimpleGraph (Fin n))) hk hV₀card
    have heq : chromaticEdgeRemoval ((⊤ : SimpleGraph (Fin n)).induce V₀ᶜ) k =
        chromaticEdgeRemoval (⊤ : SimpleGraph (Fin (n - V₀.ncard))) k :=
      chromaticEdgeRemoval_congr (topInduceComplIso V₀) k
    rw [hV₀card] at heq
    exact hub.trans_eq heq
  split_ifs with hnk
  · have hnjk : n - j ≤ k := by omega
    rw [chromaticEdgeRemoval_top_eq_ite (n - j) hk] at hub₀
    simp only [hnjk, ↓reduceIte] at hub₀
    exact Nat.eq_zero_of_le_zero hub₀
  · apply le_antisymm
    · rw [chromaticEdgeRemoval_top_eq_ite (n - j) hk] at hub₀
      split_ifs at hub₀ with hnjk
      · omega
      · exact hub₀
    · refine le_chromaticMixedRemoval_of_forall_induce hk hjn fun V' hV'card ↦ ?_
      have heq : chromaticEdgeRemoval ((⊤ : SimpleGraph (Fin n)).induce V'ᶜ) k =
          chromaticEdgeRemoval (⊤ : SimpleGraph (Fin (n - V'.ncard))) k :=
        chromaticEdgeRemoval_congr (topInduceComplIso V') k
      rw [hV'card] at heq
      rw [heq, chromaticEdgeRemoval_top_eq_ite (n - j) hk]
      split_ifs with hnjk
      · have htop : turanGraph (n - j) k = ⊤ := turanGraph_eq_top.mpr (Or.inr hnjk)
        have hedge : turanNumber (n - j) k = (n - j).choose 2 := by
          change (turanGraph (n - j) k).edgeFinset.card = _
          rw [card_edgeFinset_congr htop, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
        omega
      · exact le_rfl

/-- Division-remainder form of `chromaticMixedRemoval_top`: when `1 ≤ k`, `j ≤ n - k`, and
`n - j = p * k + q` with `q < k`, `chromaticMixedRemoval (⊤ : SimpleGraph (Fin n)) k j` equals `0`
if `n ≤ k` and `q * (p + 1).choose 2 + (k - q) * p.choose 2` otherwise. -/
theorem chromaticMixedRemoval_top_of_add_mul {n k j p q : ℕ} (hk : 1 ≤ k) (hj : j ≤ n - k)
    (hnj : n - j = p * k + q) (hq : q < k) :
    chromaticMixedRemoval (⊤ : SimpleGraph (Fin n)) k j =
      if n ≤ k then 0 else q * (p + 1).choose 2 + (k - q) * p.choose 2 := by
  rw [chromaticMixedRemoval_top hk hj]
  split_ifs with hnk
  · rfl
  · have hform := turanNumber_add_compl_formula hk hnj hq
    omega

end ChromaticCompleteGraphs

end Papers.arxiv_2212_01284

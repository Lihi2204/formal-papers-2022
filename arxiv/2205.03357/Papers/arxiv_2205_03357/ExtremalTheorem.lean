module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro,
   "Resolution of Yan's conjecture on entropy of graphs", arXiv:2205.03357,
   https://arxiv.org/abs/2205.03357. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03357.ShiftedExtremals

import Mathlib.Tactic.Linarith

/-!
# Resolution of Yan's Conjecture on First Degree-Based Graph Entropy

Unconditional Lean 4 formalization of Subsection `\label{subsec:min_entropy_given(n,m)}` and
Table `\label{tbl:overview}` of `ResolutionYanArxiv.tex`
(`arXiv:2205.03357`): characterizing connected `(n, m)`-graphs (`n - 1 ≤ m`, `m + 3 ≤ 2 * n`)
minimizing `firstDegreeEntropy` via:

1. Exact lower bound `extremalEntropyVal n m ≤ firstDegreeEntropy G`.
2. Universal-vertex decomposition
   (`∃ v, G.IsUniversal v ∧ IsExtremalC1 (m - (n - 1)) (G.induce {v}ᶜ)` and
   `∀ v, G.IsUniversal v → IsExtremalC1 (m - (n - 1)) (G.induce {v}ᶜ)`), plus the
   threshold-graph property `G.IsThresholdGraph`.
3. Descending degree-list characterization `IsExtremalEntropyDegreeList n m (degreeList G)` and
   canonical Table 1 graph-isomorphism characterization `IsYanExtremalTable1Graph`.
4. Concrete non-vacuity and separation witnesses across all Table 1 regimes (`(5, 4)`, `(5, 5)`,
   `(5, 7)`, `(7, 11)` tie, `(8, 13)`, `(10, 17)`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

universe u v

section MinEntropyTheorems

variable {V : Type*}

private lemma exists_table1_minimizer {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n) :
    ∃ (E : SimpleGraph (Fin n)) (_ : DecidableRel E.Adj),
      E.Connected ∧ #E.edgeFinset = m ∧ firstDegreeEntropy E = extremalEntropyVal n m := by
  by_cases hm2 : m = n + 2
  · subst hm2
    exact ⟨yanExtremalK3Graph n, inferInstance,
      connected_yanExtremalK3Graph n (by omega), card_edgeFinset_yanExtremalK3Graph n (by omega),
      firstDegreeEntropy_yanExtremalK3Graph n (by omega)⟩
  · by_cases hm5 : m = n + 5
    · subst hm5
      exact ⟨yanExtremalK4Graph n, inferInstance,
        connected_yanExtremalK4Graph n (by omega), card_edgeFinset_yanExtremalK4Graph n (by omega),
        firstDegreeEntropy_yanExtremalK4Graph n (by omega)⟩
    · exact ⟨yanExtremalStarGraph n m, inferInstance,
        connected_yanExtremalStarGraph n m hn_lo hm_hi,
        card_edgeFinset_yanExtremalStarGraph n m hn_lo hm_hi,
        firstDegreeEntropy_yanExtremalStarGraph n m hn_lo hm_hi hm2 hm5⟩

private lemma degreeLogSum_le_extremal_of_connected {n m : ℕ} (hn_lo : n - 1 ≤ m)
    (hm_hi : m + 3 ≤ 2 * n) :
    ∀ {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → G.Connected → #G.edgeFinset = m →
        degreeLogSum G ≤
          shiftedMulLog 0 ((n - 1 : ℕ) : ℝ) + extremalH1Val (m - (n - 1)) := by
  classical
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let S : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun H : SimpleGraph (Fin n) ↦ H.Connected ∧ #H.edgeFinset = m
  have hS : S.Nonempty := by
    obtain ⟨E, _, hEc, hEm, _⟩ := exists_table1_minimizer hn_lo hm_hi
    refine ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ E, hEc, ?_⟩⟩; convert hEm
  obtain ⟨Gmax, hGmax_mem, hGmax⟩ := Finset.exists_max_image S (fun H ↦ degreeLogSum H) hS
  rw [Finset.mem_filter] at hGmax_mem; obtain ⟨hconn_max, hcard_max⟩ := hGmax_mem.2
  obtain ⟨v, hv_univ⟩ := exists_isUniversal_of_maximizes_connected_degreeLogSum hconn_max
    fun G' d' hconn' hcard' ↦ by
      rw [degreeLogSum_congr_dec G' d' (fun a b ↦ Classical.propDecidable (G'.Adj a b))]
      exact hGmax G'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ G', hconn', by convert hcard'.trans hcard_max⟩)
  have hdeg_max := degreeLogSum_eq_add_shiftedDegreeLogSum_one_of_isUniversal hv_univ
  rw [Fintype.card_fin, ← hn1] at hdeg_max
  have hedge_del : #(Gmax.induce ({v}ᶜ : Set (Fin n))).edgeFinset = m - (n - 1) := by
    rw [isUniversal_card_edgeFinset_induce_compl_singleton hv_univ, hcard_max, Fintype.card_fin]
  have hupper_max := shiftedDegreeLogSum_one_le_extremalH1Val (Gmax.induce ({v}ᶜ : Set (Fin n)))
  rw [hedge_del] at hupper_max
  have hmax_bound : degreeLogSum Gmax ≤
      shiftedMulLog 0 ((n - 1 : ℕ) : ℝ) + extremalH1Val (m - (n - 1)) := by
    linarith
  intro W _ G _ hW hconn hcard
  let eW := Fintype.equivFinOfCardEq hW; let G0 : SimpleGraph (Fin n) := G.comap eW.symm
  have eIso : G ≃g G0 := { toEquiv := eW, map_rel_iff' := fun {_ _} ↦ by simp [G0] }
  have hG0_card : #G0.edgeFinset = m := by rw [← eIso.card_edgeFinset_eq, hcard]
  have hle0 := hGmax G0
    (Finset.mem_filter.mpr ⟨Finset.mem_univ G0, eIso.connected_iff.mp hconn, by convert hG0_card⟩)
  rw [iso_degreeLogSum_eq eIso, degreeLogSum_congr_dec G0 _ (fun a b ↦ Classical.propDecidable _)]
  exact hle0.trans hmax_bound

/-- For `n - 1 ≤ m` and `m + 3 ≤ 2 * n`, every connected `n`-vertex `m`-edge finite simple graph
`G` satisfies `extremalEntropyVal n m ≤ firstDegreeEntropy G`. -/
theorem extremalEntropyVal_le_firstDegreeEntropy [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    extremalEntropyVal n m ≤ firstDegreeEntropy G := by
  have hm_pos : 0 < m := by omega
  have hmG : 0 < #G.edgeFinset := hcard.symm ▸ hm_pos
  have hle := degreeLogSum_le_extremal_of_connected hn_lo hm_hi G hV hconn hcard
  rw [firstDegreeEntropy_eq_log_sub G hmG, hcard, extremalEntropyVal_def]
  have hm_real : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  linarith [(div_le_div_iff_of_pos_right hm_real).mpr hle]

/-- Deleting any universal vertex `v` from an entropy-minimizing connected `(n, m)`-graph yields
a graph satisfying `IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V))`. -/
theorem isExtremalC1_induce_compl_of_firstDegreeEntropy_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hcard : #G.edgeFinset = m)
    (heq : firstDegreeEntropy G = extremalEntropyVal n m) {v : V} (hv : G.IsUniversal v) :
    IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V)) := by
  classical
  have hm_pos : 0 < m := by omega
  have hmG : 0 < #G.edgeFinset := hcard.symm ▸ hm_pos
  have hm_real : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [firstDegreeEntropy_eq_log_sub G hmG, hcard, extremalEntropyVal_def] at heq
  have hdiv : degreeLogSum G / (2 * (m : ℝ)) =
      (shiftedMulLog 0 ((n - 1 : ℕ) : ℝ) + extremalH1Val (m - (n - 1))) / (2 * (m : ℝ)) := by
    linarith
  have hdeg_eq := (div_left_inj₀ hm_real.ne').mp hdiv
  have hsplit := degreeLogSum_eq_add_shiftedDegreeLogSum_one_of_isUniversal hv
  rw [hV, ← hn1] at hsplit
  have hedge : #(G.induce ({v}ᶜ : Set V)).edgeFinset = m - (n - 1) := by
    rw [isUniversal_card_edgeFinset_induce_compl_singleton hv, hcard, hV]
  rw [← hedge]; refine (shiftedDegreeLogSum_one_eq_extremalH1Val_iff _).mp ?_
  rw [hedge]; linarith

/-- For `n - 1 ≤ m` and `m + 3 ≤ 2 * n`, a connected `n`-vertex `m`-edge finite simple graph `G`
achieves `firstDegreeEntropy G = extremalEntropyVal n m` if and only if `G` has a universal vertex
`v` such that `IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V))`. -/
theorem firstDegreeEntropy_eq_extremalEntropyVal_iff_universal [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    firstDegreeEntropy G = extremalEntropyVal n m ↔
      ∃ v : V, G.IsUniversal v ∧ IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V)) := by
  classical
  have hm_pos : 0 < m := by omega
  have hmG : 0 < #G.edgeFinset := hcard.symm ▸ hm_pos
  have hm_real : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  constructor
  · intro heq
    rw [firstDegreeEntropy_eq_log_sub G hmG, hcard, extremalEntropyVal_def] at heq
    have hdiv : degreeLogSum G / (2 * (m : ℝ)) =
        (shiftedMulLog 0 ((n - 1 : ℕ) : ℝ) + extremalH1Val (m - (n - 1))) / (2 * (m : ℝ)) := by
      linarith
    have hdeg_eq := (div_left_inj₀ hm_real.ne').mp hdiv
    obtain ⟨v, hv⟩ := exists_isUniversal_of_maximizes_connected_degreeLogSum hconn
      fun G' _ hconn' hcard' ↦ by
        linarith
          [degreeLogSum_le_extremal_of_connected hn_lo hm_hi G' hV hconn' (hcard'.trans hcard)]
    refine ⟨v, hv, ?_⟩
    have hsplit := degreeLogSum_eq_add_shiftedDegreeLogSum_one_of_isUniversal hv
    rw [hV, ← hn1] at hsplit
    have hedge : #(G.induce ({v}ᶜ : Set V)).edgeFinset = m - (n - 1) := by
      rw [isUniversal_card_edgeFinset_induce_compl_singleton hv, hcard, hV]
    rw [← hedge]; refine (shiftedDegreeLogSum_one_eq_extremalH1Val_iff _).mp ?_
    rw [hedge]; linarith
  · rintro ⟨v, hv, hExt⟩
    have hsplit := degreeLogSum_eq_add_shiftedDegreeLogSum_one_of_isUniversal hv
    rw [hV, ← hn1, isExtremalC1_shiftedDegreeLogSum_one_eq hExt] at hsplit
    rw [firstDegreeEntropy_eq_log_sub G hmG, hcard, hsplit, extremalEntropyVal_def]

private lemma minimizes_iff_eq_extremal [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n) (hV : Fintype.card V = n)
    (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → #H.edgeFinset = m →
        firstDegreeEntropy G ≤ firstDegreeEntropy H) ↔
      firstDegreeEntropy G = extremalEntropyVal n m := by
  constructor
  · intro hmin; obtain ⟨E, _, hEc, hEm, hEent⟩ := exists_table1_minimizer hn_lo hm_hi; classical
    let EU : SimpleGraph (ULift.{v} (Fin n)) := E.comap Equiv.ulift
    have eIso : EU ≃g E := { toEquiv := Equiv.ulift, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hEUc : EU.Connected := eIso.connected_iff.mpr hEc
    have hEUm : #EU.edgeFinset = m := eIso.card_edgeFinset_eq.trans hEm
    have hle := hmin EU (by simp) hEUc hEUm
    rw [iso_firstDegreeEntropy_eq eIso, hEent] at hle
    exact le_antisymm hle (extremalEntropyVal_le_firstDegreeEntropy hn_lo hm_hi hV hconn hcard)
  · intro heq W _ H _ hWn hHc hHm
    rw [heq]; exact extremalEntropyVal_le_firstDegreeEntropy hn_lo hm_hi hWn hHc hHm

/-- For `n - 1 ≤ m` and `m + 3 ≤ 2 * n`, a connected `n`-vertex `m`-edge finite simple graph `G`
minimizes `firstDegreeEntropy` among all connected `n`-vertex `m`-edge graphs if and only if `G`
has a universal vertex `v` such that `IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V))`. -/
theorem minimizes_firstDegreeEntropy_iff_universal {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → #H.edgeFinset = m →
        firstDegreeEntropy G ≤ firstDegreeEntropy H) ↔
      ∃ v : V, G.IsUniversal v ∧ IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V)) :=
  (minimizes_iff_eq_extremal hn_lo hm_hi hV hconn hcard).trans
    (firstDegreeEntropy_eq_extremalEntropyVal_iff_universal hn_lo hm_hi hV hconn hcard)

/-- For any universal vertex `v` of a connected `(n, m)`-graph `G` minimizing `firstDegreeEntropy`,
deleting `v` yields a graph satisfying `IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V))`. -/
theorem isExtremalC1_induce_compl_of_minimizes_firstDegreeEntropy {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m)
    (hmin : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → #H.edgeFinset = m →
        firstDegreeEntropy G ≤ firstDegreeEntropy H)
    {v : V} (hv : G.IsUniversal v) :
    IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V)) :=
  isExtremalC1_induce_compl_of_firstDegreeEntropy_eq hn_lo hm_hi hV hcard
    ((minimizes_iff_eq_extremal hn_lo hm_hi hV hconn hcard).mp hmin) hv

/-- Any connected `(n, m)`-graph (`n - 1 ≤ m`, `m + 3 ≤ 2 * n`) minimizing `firstDegreeEntropy` is
a threshold graph (`Yan [2021, Theorem 4]`). -/
theorem isThresholdGraph_of_minimizes_firstDegreeEntropy {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m)
    (hmin : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → #H.edgeFinset = m →
        firstDegreeEntropy G ≤ firstDegreeEntropy H) :
    G.IsThresholdGraph := by
  classical
  obtain ⟨v, hv, hExt⟩ :=
    (minimizes_firstDegreeEntropy_iff_universal hn_lo hm_hi hV hconn hcard).mp hmin
  by_cases htree : m = n - 1
  · have hbot : G.induce ({v}ᶜ : Set V) = ⊥ := by
      rw [← (G.induce ({v}ᶜ : Set V)).edgeFinset_eq_empty]
      have hedge := isExtremalC1_card_edgeFinset_eq hExt
      rw [htree, Nat.sub_self] at hedge
      exact Finset.card_eq_zero.mp hedge
    have hthresh : (G.induce ({v}ᶜ : Set V)).IsThresholdGraph := hbot ▸ isThresholdGraph_bot
    exact isThresholdGraph_of_isUniversal hv hthresh
  · have ha_pos : 1 ≤ m - (n - 1) := by omega
    exact isThresholdGraph_of_isUniversal hv (isExtremalC1_isThresholdGraph ha_pos hExt)

/-- Specialization of `firstDegreeEntropy_eq_extremalEntropyVal_iff_universal` to `n ≤ m`. -/
theorem firstDegreeEntropy_eq_extremalEntropyVal_iff_universal_of_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hnm : n ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    firstDegreeEntropy G = extremalEntropyVal n m ↔
      ∃ v : V, G.IsUniversal v ∧ IsExtremalC1 (m - n + 1) (G.induce ({v}ᶜ : Set V)) := by
  rw [show m - n + 1 = m - (n - 1) by omega]
  exact firstDegreeEntropy_eq_extremalEntropyVal_iff_universal (by omega) hm_hi hV hconn hcard

/-- Specialization of `minimizes_firstDegreeEntropy_iff_universal` to `n ≤ m`. -/
theorem minimizes_firstDegreeEntropy_iff_universal_of_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ} (hnm : n ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → #H.edgeFinset = m →
        firstDegreeEntropy G ≤ firstDegreeEntropy H) ↔
      ∃ v : V, G.IsUniversal v ∧ IsExtremalC1 (m - n + 1) (G.induce ({v}ᶜ : Set V)) := by
  rw [show m - n + 1 = m - (n - 1) by omega]
  exact minimizes_firstDegreeEntropy_iff_universal (by omega) hm_hi hV hconn hcard

private lemma degreeList_universal_sum_bot [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hV : Fintype.card V = n) {v : V} (hv : G.IsUniversal v)
    {K : SimpleGraph (Fin k)} [DecidableRel K.Adj]
    (hiso : Nonempty ((G.induce ({v}ᶜ : Set V)).induce (G.induce ({v}ᶜ : Set V)).support ≃g K)) :
    degreeList G = (n - 1) :: (degreeList K).map (· + 1) ++ List.replicate (n - 1 - k) 1 := by
  classical
  have hcardH : Fintype.card ({v}ᶜ : Set V) = n - 1 := by rw [card_induce_compl_singleton, hV]
  obtain ⟨eU⟩ := exists_iso_join_top_unit_of_isUniversal hv
  obtain ⟨eS⟩ := exists_iso_sum_bot_of_card_verts_ge hiso
  rw [hcardH, Fintype.card_fin] at eS
  rw [iso_degreeList_eq eU, degreeList_join_top_unit, hcardH, iso_degreeList_eq eS,
    degreeList_sum_bot, List.map_append, List.map_replicate, List.cons_append]

private lemma degreeList_eq_of_isExtremalC1_compl [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m)
    (hm_hi : m + 3 ≤ 2 * n) (hV : Fintype.card V = n) {v : V} (hv : G.IsUniversal v)
    (hExt : IsExtremalC1 (m - (n - 1)) (G.induce ({v}ᶜ : Set V))) :
    IsExtremalEntropyDegreeList n m (degreeList G) := by
  classical
  rw [isExtremalEntropyDegreeList_def]
  by_cases htree : m = n - 1
  · simp only [htree, ↓reduceIte]
    let H := G.induce ({v}ᶜ : Set V)
    have hcardH : Fintype.card ({v}ᶜ : Set V) = n - 1 := by rw [card_induce_compl_singleton, hV]
    obtain ⟨eU⟩ := exists_iso_join_top_unit_of_isUniversal hv
    rw [show m - (n - 1) = 0 by omega] at hExt
    have hbot : H = ⊥ := by
      rw [← H.edgeFinset_eq_empty]
      exact Finset.card_eq_zero.mp (isExtremalC1_card_edgeFinset_eq hExt)
    have hHdeg : degreeList H = List.replicate (n - 1) 0 := by
      refine degreeList_eq_of_perm H _ (List.pairwise_replicate.mpr (Or.inr le_rfl)) ?_
      have hdeg0 : ∀ w : ({v}ᶜ : Set V), H.degree w = 0 := fun w ↦ by
        rw [degree_eq_zero]; intro y hy; rw [hbot] at hy; exact hy
      simp_rw [hdeg0]; rw [Multiset.map_const', Finset.card_val, Finset.card_univ, hcardH,
        Multiset.coe_replicate]
    rw [iso_degreeList_eq eU, degreeList_join_top_unit, hcardH, hHdeg, List.map_replicate]
  · simp only [htree, ↓reduceIte]; have ha_pos : 1 ≤ m - (n - 1) := by omega
    by_cases hm2 : m = n + 2
    · subst hm2; simp only [↓reduceIte]
      rw [show n + 2 - (n - 1) = 3 by omega, isExtremalC1_def] at hExt
      simp only [↓reduceIte] at hExt
      rw [degreeList_universal_sum_bot hV hv hExt, degreeList_top_fin 3,
        show n - 1 - 3 = n - 4 by omega]; simp [List.replicate_succ]
    · by_cases hm4 : m = n + 4
      · subst hm4; simp only [show n + 4 ≠ n + 2 by omega, ↓reduceIte]
        rw [show n + 4 - (n - 1) = 5 by omega, isExtremalC1_def] at hExt
        simp only [Nat.reduceEqDiff, ↓reduceIte] at hExt
        rcases hExt with hDiam | hStar
        · left; rw [degreeList_universal_sum_bot hV hv hDiam, degreeList_diamondGraph,
            show n - 1 - 4 = n - 5 by omega]; simp
        · right; rw [degreeList_universal_sum_bot hV hv hStar, degreeList_starGraph_pos (by omega),
            show n - 1 - 6 = n - 7 by omega]; simp [List.replicate_succ]
      · by_cases hm5 : m = n + 5
        · subst hm5
          simp only [show n + 5 ≠ n + 2 by omega, show n + 5 ≠ n + 4 by omega, ↓reduceIte]
          rw [show n + 5 - (n - 1) = 6 by omega, isExtremalC1_def] at hExt
          simp only [Nat.reduceEqDiff, ↓reduceIte] at hExt
          rw [degreeList_universal_sum_bot hV hv hExt, degreeList_top_fin 4,
            show n - 1 - 4 = n - 5 by omega]; simp [List.replicate_succ]
        · simp only [hm2, hm4, hm5, ↓reduceIte]
          rw [isExtremalC1_iff_of_pos ha_pos] at hExt
          simp only [show m - (n - 1) ≠ 3 by omega, show m - (n - 1) ≠ 5 by omega,
            show m - (n - 1) ≠ 6 by omega, ↓reduceIte] at hExt
          rw [degreeList_universal_sum_bot hV hv hExt, degreeList_starGraph_pos ha_pos,
            show n - 1 - (m - (n - 1) + 1) = 2 * n - m - 3 by omega, List.map_cons,
            List.map_replicate, List.cons_append, show m - (n - 1) + 1 = m - n + 2 by omega,
            show m - (n - 1) = m - n + 1 by omega]; simp

private lemma degreeLogSum_eq_degreeList_map_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeLogSum G = ((degreeList G).map (fun d : ℕ ↦ shiftedMulLog 0 d)).sum := by
  rw [degreeLogSum_def, shiftedDegreeLogSum_def, ← Multiset.sum_coe, ← Multiset.map_coe,
    coe_degreeList, Multiset.map_map]; rfl

private lemma firstDegreeEntropy_eq_of_table1 [Fintype V] {W : Type*} [Fintype W]
    {G : SimpleGraph V} {E : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel E.Adj]
    {n m : ℕ} (hm : 0 < m) (hG : #G.edgeFinset = m) (hE : #E.edgeFinset = m)
    (hlist : degreeList G = degreeList E) (hEnt : firstDegreeEntropy E = extremalEntropyVal n m) :
    firstDegreeEntropy G = extremalEntropyVal n m := by
  have hmG : 0 < #G.edgeFinset := hG.symm ▸ hm
  have hmE : 0 < #E.edgeFinset := hE.symm ▸ hm
  rw [firstDegreeEntropy_eq_log_sub G hmG, hG, ← hEnt, firstDegreeEntropy_eq_log_sub E hmE, hE,
    degreeLogSum_eq_degreeList_map_sum, degreeLogSum_eq_degreeList_map_sum, hlist]

/-- For `n - 1 ≤ m` and `m + 3 ≤ 2 * n`, a connected `n`-vertex `m`-edge finite simple graph `G`
achieves `firstDegreeEntropy G = extremalEntropyVal n m` if and only if
`IsExtremalEntropyDegreeList n m (degreeList G)`. -/
theorem firstDegreeEntropy_eq_extremalEntropyVal_iff_degreeList [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    firstDegreeEntropy G = extremalEntropyVal n m ↔
      IsExtremalEntropyDegreeList n m (degreeList G) := by
  classical
  constructor
  · intro heq; obtain ⟨v, hv, hExt⟩ :=
      (firstDegreeEntropy_eq_extremalEntropyVal_iff_universal hn_lo hm_hi hV hconn hcard).mp heq
    exact degreeList_eq_of_isExtremalC1_compl hn_lo hm_hi hV hv hExt
  · intro hlist; have hm_pos : 0 < m := by omega
    rw [isExtremalEntropyDegreeList_def] at hlist
    by_cases hm2 : m = n + 2
    · subst hm2; simp only [show n + 2 ≠ n - 1 by omega, ↓reduceIte] at hlist
      exact firstDegreeEntropy_eq_of_table1 hm_pos hcard
        (card_edgeFinset_yanExtremalK3Graph n (by omega))
        (hlist.trans (degreeList_yanExtremalK3Graph n (by omega)).symm)
        (firstDegreeEntropy_yanExtremalK3Graph n (by omega))
    · by_cases hm5 : m = n + 5
      · subst hm5; simp only [show n + 5 ≠ n - 1 by omega, hm2, show n + 5 ≠ n + 4 by omega,
          ↓reduceIte] at hlist
        exact firstDegreeEntropy_eq_of_table1 hm_pos hcard
          (card_edgeFinset_yanExtremalK4Graph n (by omega))
          (hlist.trans (degreeList_yanExtremalK4Graph n (by omega)).symm)
          (firstDegreeEntropy_yanExtremalK4Graph n (by omega))
      · by_cases htree : m = n - 1
        · simp only [htree, ↓reduceIte] at hlist
          refine firstDegreeEntropy_eq_of_table1 hm_pos hcard
            (card_edgeFinset_yanExtremalStarGraph n m hn_lo hm_hi) ?_
            (firstDegreeEntropy_yanExtremalStarGraph n m hn_lo hm_hi hm2 hm5)
          rw [degreeList_yanExtremalStarGraph n m hn_lo hm_hi]; simp [htree, hlist]
        · by_cases hm4 : m = n + 4
          · subst hm4
            simp only [htree, hm2, ↓reduceIte] at hlist
            rcases hlist with h1 | h2
            · exact firstDegreeEntropy_eq_of_table1 hm_pos hcard
                (card_edgeFinset_yanExtremalDiamondGraph n (by omega))
                (h1.trans (degreeList_yanExtremalDiamondGraph n (by omega)).symm)
                (firstDegreeEntropy_yanExtremalDiamondGraph n (by omega))
            · refine firstDegreeEntropy_eq_of_table1 hm_pos hcard
                (card_edgeFinset_yanExtremalStarGraph n (n + 4) hn_lo hm_hi) ?_
                (firstDegreeEntropy_yanExtremalStarGraph n (n + 4) hn_lo hm_hi hm2 hm5)
              rw [degreeList_yanExtremalStarGraph n (n + 4) hn_lo hm_hi]
              simp only [htree, ↓reduceIte]
              rw [h2, show n + 4 - n + 2 = 6 by omega, show n + 4 - n + 1 = 5 by omega,
                show 2 * n - (n + 4) - 3 = n - 7 by omega]
          · simp only [htree, hm2, hm4, hm5, ↓reduceIte] at hlist
            refine firstDegreeEntropy_eq_of_table1 hm_pos hcard
              (card_edgeFinset_yanExtremalStarGraph n m hn_lo hm_hi) ?_
              (firstDegreeEntropy_yanExtremalStarGraph n m hn_lo hm_hi hm2 hm5)
            rw [degreeList_yanExtremalStarGraph n m hn_lo hm_hi]; simp [htree, hlist]

/-- For `n - 1 ≤ m` and `m + 3 ≤ 2 * n`, a connected `n`-vertex `m`-edge finite simple graph `G`
minimizes `firstDegreeEntropy` among all connected `n`-vertex `m`-edge graphs if and only if
`IsExtremalEntropyDegreeList n m (degreeList G)` (Subsection `\label{subsec:min_entropy_given(n,m)}`
and Table `\label{tbl:overview}`). -/
theorem minimizes_firstDegreeEntropy_iff_degreeList {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → #H.edgeFinset = m →
        firstDegreeEntropy G ≤ firstDegreeEntropy H) ↔
      IsExtremalEntropyDegreeList n m (degreeList G) :=
  (minimizes_iff_eq_extremal hn_lo hm_hi hV hconn hcard).trans
    (firstDegreeEntropy_eq_extremalEntropyVal_iff_degreeList hn_lo hm_hi hV hconn hcard)

private lemma iso_join_sum_bot_of_universal_compl_iso [Fintype V] {G : SimpleGraph V}
    {n k : ℕ} (hV : Fintype.card V = n) {v : V} (hv : G.IsUniversal v)
    {K : SimpleGraph (Fin k)}
    (hiso : Nonempty ((G.induce ({v}ᶜ : Set V)).induce (G.induce ({v}ᶜ : Set V)).support ≃g K)) :
    Nonempty (G ≃g (⊤ : SimpleGraph Unit).join (K ⊕g (⊥ : SimpleGraph (Fin (n - 1 - k))))) := by
  classical
  have hcardH : Fintype.card ({v}ᶜ : Set V) = n - 1 := by rw [card_induce_compl_singleton, hV]
  obtain ⟨eU⟩ := exists_iso_join_top_unit_of_isUniversal hv
  obtain ⟨eS⟩ := exists_iso_sum_bot_of_card_verts_ge hiso
  rw [hcardH, Fintype.card_fin] at eS
  exact ⟨eU.trans (Iso.joinCongr Iso.refl eS)⟩

private def starGraphCastIso {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    starGraph (0 : Fin a) ≃g starGraph (0 : Fin b) := by
  subst h; exact Iso.refl

private def emptyGraphCastIso {a b : ℕ} (h : a = b) :
    (⊥ : SimpleGraph (Fin a)) ≃g (⊥ : SimpleGraph (Fin b)) := by
  subst h; exact Iso.refl

/-- For `n - 1 ≤ m` and `m + 3 ≤ 2 * n`, a connected `n`-vertex `m`-edge finite simple graph `G`
minimizes `firstDegreeEntropy` if and only if `G` is isomorphic to the canonical Table 1
graph(s) (`IsYanExtremalTable1Graph n m G`). -/
theorem minimizes_firstDegreeEntropy_iff_iso_table1 {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    (hV : Fintype.card V = n) (hconn : G.Connected) (hcard : #G.edgeFinset = m) :
    (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → #H.edgeFinset = m →
        firstDegreeEntropy G ≤ firstDegreeEntropy H) ↔
      IsYanExtremalTable1Graph n m G := by
  classical
  rw [minimizes_firstDegreeEntropy_iff_universal hn_lo hm_hi hV hconn hcard,
    isYanExtremalTable1Graph_def]
  constructor
  · rintro ⟨v, hv, hExt⟩
    by_cases hm2 : m = n + 2
    · subst hm2; simp only [↓reduceIte]
      rw [show n + 2 - (n - 1) = 3 by omega, isExtremalC1_def] at hExt
      simp only [↓reduceIte] at hExt
      obtain ⟨eG⟩ := iso_join_sum_bot_of_universal_compl_iso hV hv hExt
      exact ⟨eG.trans (yanExtremalK3GraphIso n (by omega)).symm⟩
    · by_cases hm4 : m = n + 4
      · subst hm4; simp only [hm2, ↓reduceIte]
        rw [show n + 4 - (n - 1) = 5 by omega, isExtremalC1_def] at hExt
        simp only [Nat.reduceEqDiff, ↓reduceIte] at hExt
        rcases hExt with hDiam | hStar
        · left
          obtain ⟨eG⟩ := iso_join_sum_bot_of_universal_compl_iso hV hv hDiam
          exact ⟨eG.trans (yanExtremalDiamondGraphIso n (by omega)).symm⟩
        · right
          obtain ⟨eG⟩ := iso_join_sum_bot_of_universal_compl_iso hV hv hStar
          have eStar := yanExtremalStarGraphIso n (n + 4) hn_lo hm_hi
          refine ⟨(eG.trans (Iso.joinCongr Iso.refl (Iso.sumCongr
            (starGraphCastIso (by omega)) (emptyGraphCastIso (by omega))))).trans eStar.symm⟩
      · by_cases hm5 : m = n + 5
        · subst hm5; simp only [hm2, hm4, ↓reduceIte]
          rw [show n + 5 - (n - 1) = 6 by omega, isExtremalC1_def] at hExt
          simp only [Nat.reduceEqDiff, ↓reduceIte] at hExt
          obtain ⟨eG⟩ := iso_join_sum_bot_of_universal_compl_iso hV hv hExt
          exact ⟨eG.trans (yanExtremalK4GraphIso n (by omega)).symm⟩
        · simp only [hm2, hm4, hm5, ↓reduceIte]
          by_cases htree : m = n - 1
          · let H := G.induce ({v}ᶜ : Set V)
            have hcardH : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
              rw [card_induce_compl_singleton, hV]
            obtain ⟨eU⟩ := exists_iso_join_top_unit_of_isUniversal hv
            rw [show m - (n - 1) = 0 by omega] at hExt
            have hbot : H = ⊥ := by
              rw [← H.edgeFinset_eq_empty]
              exact Finset.card_eq_zero.mp (isExtremalC1_card_edgeFinset_eq hExt)
            have hbot_star : starGraph (0 : Fin 1) = (⊥ : SimpleGraph (Fin 1)) := by
              ext x y; simp [Subsingleton.elim x y]
            have hcs : Fintype.card (Fin 1 ⊕ Fin (2 * n - m - 3)) =
                Fintype.card ({v}ᶜ : Set V) := by
              rw [hcardH, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
            let eH :
                H ≃g starGraph (0 : Fin 1) ⊕g (⊥ : SimpleGraph (Fin (2 * n - m - 3))) :=
              { toEquiv :=
                  (Fintype.equivFin ({v}ᶜ : Set V)).trans (Fintype.equivFinOfCardEq hcs).symm
                map_rel_iff' := fun {a b} ↦ by
                  rw [hbot, hbot_star, TauCeti.SimpleGraph.sum_bot_bot]; simp }
            have eStar := yanExtremalStarGraphIso n m hn_lo hm_hi
            exact ⟨(eU.trans (Iso.joinCongr Iso.refl
              (eH.trans (Iso.sumCongr (starGraphCastIso (by omega)) Iso.refl)))).trans eStar.symm⟩
          · have ha_pos : 1 ≤ m - (n - 1) := by omega
            rw [isExtremalC1_iff_of_pos ha_pos] at hExt
            simp only [show m - (n - 1) ≠ 3 by omega, show m - (n - 1) ≠ 5 by omega,
              show m - (n - 1) ≠ 6 by omega, ↓reduceIte] at hExt
            obtain ⟨eG⟩ := iso_join_sum_bot_of_universal_compl_iso hV hv hExt
            have eStar := yanExtremalStarGraphIso n m hn_lo hm_hi
            exact ⟨(eG.trans (Iso.joinCongr Iso.refl
              (Iso.sumCongr Iso.refl (emptyGraphCastIso (by omega))))).trans eStar.symm⟩
  · intro hTab
    have hEnt : firstDegreeEntropy G = extremalEntropyVal n m := by
      split_ifs at hTab with hm2 hm4 hm5
      · subst hm2; obtain ⟨e⟩ := hTab
        exact (iso_firstDegreeEntropy_eq e).trans
          (firstDegreeEntropy_yanExtremalK3Graph n (by omega))
      · subst hm4
        rcases hTab with h1 | h2
        · obtain ⟨e⟩ := h1
          exact (iso_firstDegreeEntropy_eq e).trans
            (firstDegreeEntropy_yanExtremalDiamondGraph n (by omega))
        · obtain ⟨e⟩ := h2
          exact (iso_firstDegreeEntropy_eq e).trans
            (firstDegreeEntropy_yanExtremalStarGraph n (n + 4) hn_lo hm_hi (by omega) (by omega))
      · subst hm5; obtain ⟨e⟩ := hTab
        exact (iso_firstDegreeEntropy_eq e).trans
          (firstDegreeEntropy_yanExtremalK4Graph n (by omega))
      · obtain ⟨e⟩ := hTab
        exact (iso_firstDegreeEntropy_eq e).trans
          (firstDegreeEntropy_yanExtremalStarGraph n m hn_lo hm_hi hm2 hm5)
    exact (firstDegreeEntropy_eq_extremalEntropyVal_iff_universal
      hn_lo hm_hi hV hconn hcard).mp hEnt

end MinEntropyTheorems

section ConcreteWitnesses

private lemma entropy_lt_of_iso_join_sum_bot {n m k₁ r₁ k₂ r₂ : ℕ}
    {G S : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel S.Adj]
    {H₁ : SimpleGraph (Fin k₁)} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph (Fin k₂)} [DecidableRel H₂.Adj]
    (hm : 0 < m) (hG : #G.edgeFinset = m) (hS : #S.edgeFinset = m)
    (eG : G ≃g (⊤ : SimpleGraph Unit).join (H₁ ⊕g (⊥ : SimpleGraph (Fin r₁))))
    (eS : S ≃g (⊤ : SimpleGraph Unit).join (H₂ ⊕g (⊥ : SimpleGraph (Fin r₂))))
    (hkr : k₁ + r₁ = k₂ + r₂) (hlt : shiftedDegreeLogSum 1 H₂ < shiftedDegreeLogSum 1 H₁) :
    firstDegreeEntropy G < firstDegreeEntropy S := by
  classical
  rw [firstDegreeEntropy_lt_iff_degreeLogSum_gt hm hG hS, iso_degreeLogSum_eq eG,
    iso_degreeLogSum_eq eS, degreeLogSum_def, degreeLogSum_def, shiftedDegreeLogSum_join_top_unit,
    shiftedDegreeLogSum_join_top_unit, zero_add, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hkr,
    shiftedDegreeLogSum_sum_bot, shiftedDegreeLogSum_sum_bot, Fintype.card_fin, Fintype.card_fin]
  simp [hlt]

private lemma witness_min_of_degreeList {n m : ℕ} (hn_lo : n - 1 ≤ m) (hm_hi : m + 3 ≤ 2 * n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : #G.edgeFinset = m)
    (hlist : IsExtremalEntropyDegreeList n m (degreeList G)) :
    ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → #H.edgeFinset = m →
        firstDegreeEntropy G ≤ firstDegreeEntropy H :=
  (minimizes_firstDegreeEntropy_iff_degreeList hn_lo hm_hi (Fintype.card_fin n) hconn hcard).mpr
    hlist

/-- Concrete witness for `m = n - 1` (`n = 5, m = 4`, star `K_{1,4}`). -/
theorem witness_tree_five_four :
    let G := yanExtremalStarGraph 5 4
    G.Connected ∧ #G.edgeFinset = 4 ∧ degreeList G = [4, 1, 1, 1, 1] ∧
      (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = 5 → H.Connected → #H.edgeFinset = 4 →
          firstDegreeEntropy G ≤ firstDegreeEntropy H) :=
  ⟨connected_yanExtremalStarGraph 5 4 (by decide) (by decide),
    card_edgeFinset_yanExtremalStarGraph 5 4 (by decide) (by decide),
    by rw [degreeList_yanExtremalStarGraph 5 4 (by decide) (by decide)]; decide,
    witness_min_of_degreeList (by decide) (by decide)
      (connected_yanExtremalStarGraph 5 4 (by decide) (by decide))
      (card_edgeFinset_yanExtremalStarGraph 5 4 (by decide) (by decide))
      (isExtremalEntropyDegreeList_yanExtremalStarGraph 5 4
        (by decide) (by decide) (by omega) (by omega))⟩

/-- Concrete witness for `m = n` (`n = 5, m = 5`, unicyclic star-with-edge). -/
theorem witness_unicyclic_five_five :
    let G := yanExtremalStarGraph 5 5
    G.Connected ∧ #G.edgeFinset = 5 ∧ degreeList G = [4, 2, 2, 1, 1] ∧
      (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = 5 → H.Connected → #H.edgeFinset = 5 →
          firstDegreeEntropy G ≤ firstDegreeEntropy H) :=
  ⟨connected_yanExtremalStarGraph 5 5 (by decide) (by decide),
    card_edgeFinset_yanExtremalStarGraph 5 5 (by decide) (by decide),
    by rw [degreeList_yanExtremalStarGraph 5 5 (by decide) (by decide)]; decide,
    witness_min_of_degreeList (by decide) (by decide)
      (connected_yanExtremalStarGraph 5 5 (by decide) (by decide))
      (card_edgeFinset_yanExtremalStarGraph 5 5 (by decide) (by decide))
      (isExtremalEntropyDegreeList_yanExtremalStarGraph 5 5
        (by decide) (by decide) (by omega) (by omega))⟩

/-- Concrete witness for `m = n + 2` (`n = 5, m = 7`), strictly beating
`yanExtremalStarGraph 5 7`. -/
theorem witness_k3_five_seven :
    let G := yanExtremalK3Graph 5
    let S := yanExtremalStarGraph 5 7
    G.Connected ∧ #G.edgeFinset = 7 ∧ degreeList G = [4, 3, 3, 3, 1] ∧
      firstDegreeEntropy G < firstDegreeEntropy S ∧
      (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = 5 → H.Connected → #H.edgeFinset = 7 →
          firstDegreeEntropy G ≤ firstDegreeEntropy H) := by
  refine ⟨connected_yanExtremalK3Graph 5 (by decide),
    card_edgeFinset_yanExtremalK3Graph 5 (by decide),
    by rw [degreeList_yanExtremalK3Graph 5 (by decide)]; rfl, ?_,
    witness_min_of_degreeList (by decide) (by decide)
      (connected_yanExtremalK3Graph 5 (by decide))
      (card_edgeFinset_yanExtremalK3Graph 5 (by decide))
      (isExtremalEntropyDegreeList_yanExtremalK3Graph 5 (by decide))⟩
  refine entropy_lt_of_iso_join_sum_bot (by omega)
    (card_edgeFinset_yanExtremalK3Graph 5 (by decide))
    (card_edgeFinset_yanExtremalStarGraph 5 7 (by decide) (by decide))
    (yanExtremalK3GraphIso 5 (by decide))
    (yanExtremalStarGraphIso 5 7 (by decide) (by decide)) (by omega) ?_
  rw [shiftedDegreeLogSum_top_fin_three, shiftedDegreeLogSum_starGraph]
  norm_num; exact shiftedMulLog_k13_lt_k3

/-- Concrete witness for the `m = n + 4` tie (`n = 7, m = 11`) with two non-isomorphic
minimizers. -/
theorem witness_two_minimizers_seven_eleven :
    let G₁ := yanExtremalDiamondGraph 7
    let G₂ := yanExtremalStarGraph 7 11
    G₁.Connected ∧ G₂.Connected ∧ #G₁.edgeFinset = 11 ∧ #G₂.edgeFinset = 11 ∧
      degreeList G₁ = [6, 4, 4, 3, 3, 1, 1] ∧ degreeList G₂ = [6, 6, 2, 2, 2, 2, 2] ∧
      firstDegreeEntropy G₁ = firstDegreeEntropy G₂ ∧ ¬ Nonempty (G₁ ≃g G₂) ∧
      (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = 7 → H.Connected → #H.edgeFinset = 11 →
          firstDegreeEntropy G₁ ≤ firstDegreeEntropy H) := by
  have hL1 : degreeList (yanExtremalDiamondGraph 7) = [6, 4, 4, 3, 3, 1, 1] := by
    rw [degreeList_yanExtremalDiamondGraph 7 (by decide)]; rfl
  have hL2 : degreeList (yanExtremalStarGraph 7 11) =
      [6, 6, 2, 2, 2, 2, 2] := by
    rw [degreeList_yanExtremalStarGraph 7 11 (by decide) (by decide)]; decide
  refine ⟨connected_yanExtremalDiamondGraph 7 (by decide),
    connected_yanExtremalStarGraph 7 11 (by decide) (by decide),
    card_edgeFinset_yanExtremalDiamondGraph 7 (by decide),
    card_edgeFinset_yanExtremalStarGraph 7 11 (by decide) (by decide),
    hL1, hL2, ?_, ?_,
    witness_min_of_degreeList (by decide) (by decide)
      (connected_yanExtremalDiamondGraph 7 (by decide))
      (card_edgeFinset_yanExtremalDiamondGraph 7 (by decide))
      (isExtremalEntropyDegreeList_yanExtremalDiamondGraph 7 (by decide))⟩
  · rw [firstDegreeEntropy_yanExtremalDiamondGraph 7 (by decide),
      firstDegreeEntropy_yanExtremalStarGraph 7 11 (by decide) (by decide) (by omega) (by omega)]
  · rintro ⟨e⟩; exact absurd (hL1 ▸ hL2 ▸ iso_degreeList_eq e) (by decide)

/-- Concrete witness for `m = n + 5` (`n = 8, m = 13`), strictly beating
`yanExtremalStarGraph 8 13`. -/
theorem witness_k4_eight_thirteen :
    let G := yanExtremalK4Graph 8
    let S := yanExtremalStarGraph 8 13
    G.Connected ∧ #G.edgeFinset = 13 ∧ degreeList G = [7, 4, 4, 4, 4, 1, 1, 1] ∧
      firstDegreeEntropy G < firstDegreeEntropy S ∧
      (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = 8 → H.Connected → #H.edgeFinset = 13 →
          firstDegreeEntropy G ≤ firstDegreeEntropy H) := by
  refine ⟨connected_yanExtremalK4Graph 8 (by decide),
    card_edgeFinset_yanExtremalK4Graph 8 (by decide),
    by rw [degreeList_yanExtremalK4Graph 8 (by decide)]; rfl, ?_,
    witness_min_of_degreeList (by decide) (by decide)
      (connected_yanExtremalK4Graph 8 (by decide))
      (card_edgeFinset_yanExtremalK4Graph 8 (by decide))
      (isExtremalEntropyDegreeList_yanExtremalK4Graph 8 (by decide))⟩
  refine entropy_lt_of_iso_join_sum_bot (by omega)
    (card_edgeFinset_yanExtremalK4Graph 8 (by decide))
    (card_edgeFinset_yanExtremalStarGraph 8 13 (by decide) (by decide))
    (yanExtremalK4GraphIso 8 (by decide))
    (yanExtremalStarGraphIso 8 13 (by decide) (by decide)) (by omega) ?_
  rw [shiftedDegreeLogSum_top_fin_four, shiftedDegreeLogSum_starGraph]
  norm_num; exact shiftedMulLog_k16_lt_k4

/-- Concrete witness for the general regime (`n = 10, m = 17`). -/
theorem witness_star_ten_seventeen :
    let G := yanExtremalStarGraph 10 17
    G.Connected ∧ #G.edgeFinset = 17 ∧ degreeList G = [9, 9, 2, 2, 2, 2, 2, 2, 2, 2] ∧
      (∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = 10 → H.Connected → #H.edgeFinset = 17 →
          firstDegreeEntropy G ≤ firstDegreeEntropy H) :=
  ⟨connected_yanExtremalStarGraph 10 17 (by decide) (by decide),
    card_edgeFinset_yanExtremalStarGraph 10 17 (by decide) (by decide),
    by rw [degreeList_yanExtremalStarGraph 10 17 (by decide) (by decide)]; decide,
    witness_min_of_degreeList (by decide) (by decide)
      (connected_yanExtremalStarGraph 10 17 (by decide) (by decide))
      (card_edgeFinset_yanExtremalStarGraph 10 17 (by decide) (by decide))
      (isExtremalEntropyDegreeList_yanExtremalStarGraph 10 17
        (by decide) (by decide) (by omega) (by omega))⟩

end ConcreteWitnesses

end Papers.arxiv_2205_03357

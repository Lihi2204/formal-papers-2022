module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaella Mulas, Jiaxi Nie, "On Tur\'an
   numbers for disconnected hypergraphs", arXiv:2207.10052, https://arxiv.org/abs/2207.10052,
   DOI: https://doi.org/10.1007/s10474-023-01340-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10052.Defs

/-!
# Connectedness and Component-Count Bounds for Optimal Dual Turán Hypergraphs

This module formalizes Section 4 (, *Number of connected components*)
and Theorem  (with its connectedness corollary at line 120) of Raffaella Mulas
and Jiaxi Nie, *On Turán numbers for disconnected hypergraphs* (`arXiv:2207.10052v2`,
`Turan.tex`), inside `namespace Papers.arxiv_2207_10052`.

For integers `k > r ≥ 2` and `n ≥ k + (k - 2).choose (r - 1)`, we first prove that the complement
`H.compl` of any `K_k^{(r)}`-free `r`-uniform hypergraph `H` achieving `ex(n, K_k^{(r)})` edges
has no isolated vertices, together with the dual-Turán formulation for
optimal `k`-subset edge covers achieving `T(n, K_k^{(r)})`. Combining this non-isolation property
with component additivity of the independence number then bounds the number of connected components
of any realization of `T(n, K_k^{(r)}) = T(n, K_k^{(r)}; m)` by `(k - 1) / (r - 1)`, and proves
that for `k ≤ 2 * r - 2` every optimal solution is connected.

## Main declarations

- **Non-isolation in extremal hypergraphs**:
  `Papers.arxiv_2207_10052.compl_not_isIsolated_of_card_edges_eq_singleTuranNumber`,
  `Papers.arxiv_2207_10052.not_isIsolated_of_card_edges_eq_dualTuranNumber`.
- **Component-count upper bound**:
  `Papers.arxiv_2207_10052.componentCount_le_of_card_edges_eq_dualTuranNumber`,
  `Papers.arxiv_2207_10052.compl_componentCount_le_of_card_edges_eq_singleTuranNumber`,
  `Papers.arxiv_2207_10052.le_div_of_dualTuranNumber_eq_dualTuranComp`.
- **Connectedness corollary (`k ≤ 2 * r - 2`)**:
  `Papers.arxiv_2207_10052.eq_one_of_dualTuranNumber_eq_dualTuranComp`,
  `Papers.arxiv_2207_10052.componentCount_eq_one_of_card_edges_eq_dualTuranNumber_of_fintype`,
  `Papers.arxiv_2207_10052.isConnected_of_card_edges_eq_dualTuranNumber_of_fintype`,
  `Papers.arxiv_2207_10052.componentCount_eq_one_of_card_edges_eq_dualTuranNumber`,
  `Papers.arxiv_2207_10052.isConnected_of_card_edges_eq_dualTuranNumber`,
  `Papers.arxiv_2207_10052.dualTuranNumber_eq_dualTuranComp_one`,
  `Papers.arxiv_2207_10052.dualTuranDensity_eq_dualTuranCompDensity_one`.
- **Intended-domain consistency witness**:
  `Papers.arxiv_2207_10052.dualTuranNumber_three_six_four_witness`.

## Source correspondence

All labels and line numbers below refer to `Turan.tex`
(`arXiv:2207.10052v2`):

-  (, lines 345–361):
  `compl_not_isIsolated_of_card_edges_eq_singleTuranNumber`,
  `not_isIsolated_of_card_edges_eq_dualTuranNumber`.
-  (lines 113–118 and 363–366):
  `componentCount_le_of_card_edges_eq_dualTuranNumber`,
  `compl_componentCount_le_of_card_edges_eq_singleTuranNumber`,
  `le_div_of_dualTuranNumber_eq_dualTuranComp`.
- Connectedness corollary (line 120):
  `eq_one_of_dualTuranNumber_eq_dualTuranComp`,
  `componentCount_eq_one_of_card_edges_eq_dualTuranNumber_of_fintype`,
  `isConnected_of_card_edges_eq_dualTuranNumber_of_fintype`,
  `componentCount_eq_one_of_card_edges_eq_dualTuranNumber`,
  `isConnected_of_card_edges_eq_dualTuranNumber`,
  `dualTuranNumber_eq_dualTuranComp_one`,
  `dualTuranDensity_eq_dualTuranCompDensity_one`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Non-Isolation in Extremal Turán and Dual-Turán Hypergraphs -/

section NonIsolatedExtremal

private lemma exists_kSub_clq_avoiding_of_compl_isIsolated {r k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (hr : 2 ≤ r) (hrk : r < k)
    (hn : k + (k - 2).choose (r - 1) ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hfree : ¬ (complete r (Fin k)).Embeds H)
    (hcard : #H.edges = singleTuranNumber (complete r (Fin k)) (Fintype.card V))
    {u : V} (hu : IsIsolated H.compl u) :
    ∃ (f s' : Finset V), f ∈ H.compl.edges ∧ #s' = k - 1 ∧ u ∉ s' ∧ f ⊆ s' ∧
      ∀ e ∈ s'.powersetCard r, e ≠ f → e ∈ H.edges := by
  have hchoose_pos : 0 < (k - 2).choose (r - 1) := Nat.choose_pos (by omega)
  have herase_ge : k - 1 ≤ #(univ.erase u) := by
    rw [card_erase_of_mem (mem_univ u), card_univ]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq herase_ge
  have huT : u ∉ T := fun h ↦ (mem_erase.mp (hT_sub h)).1 rfl
  have hT_ins : #(insert u T) = k := by
    rw [card_insert_of_notMem huT, hT_card]
    omega
  obtain ⟨f, hf_compl, hf_sub⟩ :=
    (H.not_embeds_complete_iff_forall_card_eq_exists_subset_compl.mp hfree) (insert u T) hT_ins
  have huf : u ∉ f := isIsolated_iff.mp hu f hf_compl
  have hf_r : #f = r := (mem_compl_edges_iff.mp hf_compl).1
  have hf_notH : f ∉ H.edges := (mem_compl_edges_iff.mp hf_compl).2
  let H₁ : UniformHypergraph r V :=
    { edges := insert f H.edges
      edge_card := fun e he ↦ (mem_insert.mp he).elim (fun hEq ↦ hEq ▸ hf_r) (H.edge_card e) }
  have hH₁_card : #H₁.edges = #H.edges + 1 := card_insert_of_notMem hf_notH
  have hemb₁ : (complete r (Fin k)).Embeds H₁ := by
    by_contra hno
    have hle := card_edges_le_singleTuranNumber_of_fintype hno
    omega
  have hclq : ∃ s : Finset V, #s = k ∧ ∀ e ∈ s.powersetCard r, e ∈ H₁.edges := by
    by_contra hno
    push Not at hno
    refine (H₁.not_embeds_complete_iff_forall_card_eq_exists_subset_compl.mpr
      fun s hs ↦ ?_) hemb₁
    obtain ⟨e, he_pow, he_not⟩ := hno s hs
    rcases mem_powersetCard.mp he_pow with ⟨hes, her⟩
    exact ⟨e, mem_compl_edges_iff.mpr ⟨her, he_not⟩, hes⟩
  obtain ⟨s, hs_card, hs_clq⟩ := hclq
  have hfs : f ⊆ s := by
    obtain ⟨e₀, he₀_compl, he₀_sub⟩ :=
      (H.not_embeds_complete_iff_forall_card_eq_exists_subset_compl.mp hfree) s hs_card
    have he₀_pow : e₀ ∈ s.powersetCard r :=
      mem_powersetCard.mpr ⟨he₀_sub, (mem_compl_edges_iff.mp he₀_compl).1⟩
    have he₀_eq : e₀ = f :=
      (mem_insert.mp (hs_clq e₀ he₀_pow)).resolve_right (mem_compl_edges_iff.mp he₀_compl).2
    exact he₀_eq ▸ he₀_sub
  have hs'_ex : ∃ s' : Finset V, #s' = k - 1 ∧ u ∉ s' ∧ f ⊆ s' ∧ s' ⊆ s := by
    by_cases hus : u ∈ s
    · refine ⟨s.erase u, ?_, notMem_erase u s, subset_erase.mpr ⟨hfs, huf⟩, erase_subset u s⟩
      rw [card_erase_of_mem hus, hs_card]
    · have hdiff_pos : 0 < #(s \ f) := by
        rw [card_sdiff_of_subset hfs, hs_card, hf_r]
        omega
      obtain ⟨x, hx⟩ := card_pos.mp hdiff_pos
      rcases mem_sdiff.mp hx with ⟨hxs, hxf⟩
      refine ⟨s.erase x, ?_, fun h ↦ hus (erase_subset x s h), subset_erase.mpr ⟨hfs, hxf⟩,
        erase_subset x s⟩
      rw [card_erase_of_mem hxs, hs_card]
  obtain ⟨s', hs'_card, hus', hfs', hs'_sub⟩ := hs'_ex
  refine ⟨f, s', hf_compl, hs'_card, hus', hfs', fun e he he_ne ↦ ?_⟩
  rcases mem_powersetCard.mp he with ⟨hes', her⟩
  have heH₁ : e ∈ insert f H.edges :=
    hs_clq e (mem_powersetCard.mpr ⟨hes'.trans hs'_sub, her⟩)
  exact (mem_insert.mp heH₁).resolve_left he_ne

private lemma exists_pigeonhole_pair_of_compl_isIsolated {r k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (hr : 2 ≤ r) (hrk : r < k)
    (hn : k + (k - 2).choose (r - 1) ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hfree : ¬ (complete r (Fin k)).Embeds H)
    (hcard : #H.edges = singleTuranNumber (complete r (Fin k)) (Fintype.card V))
    {u : V} (hu : IsIsolated H.compl u) :
    ∃ (U : Finset V) (w₁ w₂ : V),
      #U = r - 1 ∧ u ∉ U ∧ w₁ ≠ w₂ ∧ w₁ ≠ u ∧ w₂ ≠ u ∧ w₁ ∉ U ∧ w₂ ∉ U ∧
        insert w₁ U ∈ H.compl.edges ∧ insert w₂ U ∈ H.compl.edges := by
  obtain ⟨f, s', hf_compl, hs'_card, hus', hfs', hs'_edges⟩ :=
    exists_kSub_clq_avoiding_of_compl_isIsolated hr hrk hn hfree hcard hu
  have hf_r : #f = r := (mem_compl_edges_iff.mp hf_compl).1
  obtain ⟨v₁, hv₁f⟩ := card_pos.mp (by rw [hf_r]; omega : 0 < #f)
  let B : Finset V := s'.erase v₁
  have hv₁s' : v₁ ∈ s' := hfs' hv₁f
  have hB_card : #B = k - 2 := by rw [card_erase_of_mem hv₁s', hs'_card]; omega
  have huB : u ∉ B := fun h ↦ hus' (erase_subset v₁ s' h)
  have hB_no_compl : ∀ e ∈ B.powersetCard r, e ∉ H.compl.edges := by
    intro e he he_compl
    rcases mem_powersetCard.mp he with ⟨heB, her⟩
    have he_ne_f : e ≠ f := fun hEq ↦ notMem_erase v₁ s' (heB (hEq ▸ hv₁f))
    exact (mem_compl_edges_iff.mp he_compl).2
      (hs'_edges e (mem_powersetCard.mpr ⟨heB.trans (erase_subset v₁ s'), her⟩) he_ne_f)
  let W₀ : Finset V := univ \ insert u B
  have hW₀_gt : #(B.powersetCard (r - 1)) < #W₀ := by
    rw [card_powersetCard, hB_card, card_sdiff_of_subset (subset_univ _), card_univ,
      card_insert_of_notMem huB, hB_card]
    omega
  have hex_edge : ∀ w ∈ W₀,
      ∃ e ∈ H.compl.edges, w ∈ e ∧ e.erase w ∈ B.powersetCard (r - 1) := by
    intro w hw
    have hw_not : w ∉ insert u B := (mem_sdiff.mp hw).2
    have hwu : w ≠ u := fun hEq ↦ hw_not (mem_insert.mpr (Or.inl hEq))
    have hwB : w ∉ B := fun h ↦ hw_not (mem_insert.mpr (Or.inr h))
    have hu_not_ins : u ∉ insert w B := fun h ↦ (mem_insert.mp h).elim hwu.symm huB
    have hcard_ins : #(insert u (insert w B)) = k := by
      rw [card_insert_of_notMem hu_not_ins, card_insert_of_notMem hwB, hB_card]
      omega
    obtain ⟨e, he_compl, he_sub⟩ :=
      (H.not_embeds_complete_iff_forall_card_eq_exists_subset_compl.mp hfree)
        (insert u (insert w B)) hcard_ins
    have hue : u ∉ e := isIsolated_iff.mp hu e he_compl
    have he_ins : e ⊆ insert w B := fun z hz ↦
      (mem_insert.mp (he_sub hz)).resolve_left fun hzu ↦ hue (hzu ▸ hz)
    have her : #e = r := (mem_compl_edges_iff.mp he_compl).1
    have he_not_sub_B : ¬ e ⊆ B := fun heB ↦
      hB_no_compl e (mem_powersetCard.mpr ⟨heB, her⟩) he_compl
    obtain ⟨z, hze, hzB⟩ := not_subset.mp he_not_sub_B
    have hzw : z = w := (mem_insert.mp (he_ins hze)).resolve_right hzB
    have hwe : w ∈ e := hzw ▸ hze
    refine ⟨e, he_compl, hwe, mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩⟩
    · rcases mem_erase.mp hx with ⟨hxw, hxe⟩
      exact (mem_insert.mp (he_ins hxe)).resolve_left hxw
    · rw [card_erase_of_mem hwe, her]
  classical
  let g : V → Finset V := fun w ↦ if hw : w ∈ W₀ then (hex_edge w hw).choose.erase w else ∅
  have hmaps : ∀ w ∈ W₀, g w ∈ B.powersetCard (r - 1) := fun w hw ↦ by
    simp only [g, hw, ↓reduceDIte]
    exact (hex_edge w hw).choose_spec.2.2
  obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂, hg_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hW₀_gt hmaps
  let e₁ : Finset V := (hex_edge w₁ hw₁).choose
  let e₂ : Finset V := (hex_edge w₂ hw₂).choose
  have he₁_spec := (hex_edge w₁ hw₁).choose_spec
  have he₂_spec := (hex_edge w₂ hw₂).choose_spec
  let U : Finset V := e₁.erase w₁
  have hU_eq₁ : g w₁ = U := by simp [g, hw₁, U, e₁]
  have hU_eq₂ : U = e₂.erase w₂ := by
    rw [← hU_eq₁, hg_eq]
    simp [g, hw₂, e₂]
  have hUB : U ⊆ B := (mem_powersetCard.mp he₁_spec.2.2).1
  have hU_card : #U = r - 1 := (mem_powersetCard.mp he₁_spec.2.2).2
  have hw₁_not : w₁ ∉ insert u B := (mem_sdiff.mp hw₁).2
  have hw₂_not : w₂ ∉ insert u B := (mem_sdiff.mp hw₂).2
  refine ⟨U, w₁, w₂, hU_card, fun huU ↦ huB (hUB huU), hw₁₂,
    fun hEq ↦ hw₁_not (mem_insert.mpr (Or.inl hEq)),
    fun hEq ↦ hw₂_not (mem_insert.mpr (Or.inl hEq)),
    notMem_erase w₁ e₁, fun h ↦ notMem_erase w₂ e₂ (hU_eq₂ ▸ h), ?_, ?_⟩
  · rw [show insert w₁ U = e₁ from insert_erase he₁_spec.2.1]
    exact he₁_spec.1
  · rw [show insert w₂ U = e₂ from hU_eq₂ ▸ insert_erase he₂_spec.2.1]
    exact he₂_spec.1

private lemma swap_edges_contradiction {r k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hfree : ¬ (complete r (Fin k)).Embeds H)
    (hcard : #H.edges = singleTuranNumber (complete r (Fin k)) (Fintype.card V))
    {u w₁ w₂ : V} {U : Finset V} (hu : IsIsolated H.compl u)
    (hU_card : #U = r - 1) (huU : u ∉ U) (hw₁₂ : w₁ ≠ w₂) (hw₁u : w₁ ≠ u) (hw₂u : w₂ ≠ u)
    (hw₁U : w₁ ∉ U) (hw₂U : w₂ ∉ U)
    (he₁ : insert w₁ U ∈ H.compl.edges) (he₂ : insert w₂ U ∈ H.compl.edges) :
    False := by
  let H'' : UniformHypergraph r V :=
    { edges := insert (insert w₁ U) (insert (insert w₂ U) (H.edges.erase (insert u U)))
      edge_card := fun e he ↦ by
        rcases mem_insert.mp he with rfl | he'
        · exact H.compl.edge_card _ he₁
        · rcases mem_insert.mp he' with rfl | he''
          · exact H.compl.edge_card _ he₂
          · exact H.edge_card e (erase_subset _ _ he'') }
  have huU_r : #(insert u U) = r := by
    rw [card_insert_of_notMem huU, hU_card]
    omega
  have huU_mem : insert u U ∈ H.edges :=
    compl_isIsolated_iff.mp hu _ huU_r (mem_insert_self u U)
  have hw₁_notH : insert w₁ U ∉ H.edges := (mem_compl_edges_iff.mp he₁).2
  have hw₂_notH : insert w₂ U ∉ H.edges := (mem_compl_edges_iff.mp he₂).2
  have hne_12 : insert w₁ U ≠ insert w₂ U := fun hEq ↦ by
    have hmem : w₁ ∈ insert w₂ U := hEq ▸ mem_insert_self w₁ U
    rcases mem_insert.mp hmem with rfl | h
    · exact hw₁₂ rfl
    · exact hw₁U h
  have hH''_card : #H''.edges = #H.edges + 1 := by
    have h1 : insert w₂ U ∉ H.edges.erase (insert u U) :=
      fun h ↦ hw₂_notH (erase_subset _ _ h)
    have h2 : insert w₁ U ∉ insert (insert w₂ U) (H.edges.erase (insert u U)) := by
      simp only [mem_insert, mem_erase, not_or, not_and]
      exact ⟨hne_12, fun _ h ↦ hw₁_notH h⟩
    have her : #(H.edges.erase (insert u U)) = #H.edges - 1 := card_erase_of_mem huU_mem
    have hpos : 0 < #H.edges := card_pos.mpr ⟨insert u U, huU_mem⟩
    change #(insert (insert w₁ U) (insert (insert w₂ U) (H.edges.erase (insert u U)))) =
      #H.edges + 1
    rw [card_insert_of_notMem h2, card_insert_of_notMem h1, her]
    omega
  have hfree'' : ¬ (complete r (Fin k)).Embeds H'' := by
    rw [not_embeds_complete_iff_forall_card_eq_exists_subset_compl]
    intro W hW
    by_cases hUW : U ⊆ W
    · by_cases huW : u ∈ W
      · refine ⟨insert u U, mem_compl_edges_iff.mpr ⟨huU_r, ?_⟩,
          insert_subset huW hUW⟩
        simp only [H'', mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and, or_false,
          not_or]
        refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
        · have hmem : u ∈ insert w₁ U := hEq ▸ mem_insert_self u U
          exact (mem_insert.mp hmem).elim hw₁u.symm huU
        · have hmem : u ∈ insert w₂ U := hEq ▸ mem_insert_self u U
          exact (mem_insert.mp hmem).elim hw₂u.symm huU
      · obtain ⟨v, hvU⟩ := card_pos.mp (by rw [hU_card]; omega : 0 < #U)
        have hvW : v ∈ W := hUW hvU
        have hu_not_er : u ∉ W.erase v := fun h ↦ huW (erase_subset v W h)
        have hW'_card : #(insert u (W.erase v)) = k := by
          have hk_pos : 0 < k := hW ▸ card_pos.mpr ⟨v, hvW⟩
          rw [card_insert_of_notMem hu_not_er, card_erase_of_mem hvW, hW]
          omega
        obtain ⟨e, he_compl, he_sub⟩ :=
          (H.not_embeds_complete_iff_forall_card_eq_exists_subset_compl.mp hfree)
            (insert u (W.erase v)) hW'_card
        have hue : u ∉ e := isIsolated_iff.mp hu e he_compl
        have he_er : e ⊆ W.erase v := fun x hx ↦
          (mem_insert.mp (he_sub hx)).resolve_left fun hxu ↦ hue (hxu ▸ hx)
        have hv_not_e : v ∉ e := fun h ↦ notMem_erase v W (he_er h)
        refine ⟨e, mem_compl_edges_iff.mpr ⟨(mem_compl_edges_iff.mp he_compl).1, ?_⟩,
          he_er.trans (erase_subset v W)⟩
        simp only [H'', mem_insert, mem_erase, not_or, not_and]
        refine ⟨fun hEq ↦ hv_not_e (hEq ▸ mem_insert_of_mem hvU),
          fun hEq ↦ hv_not_e (hEq ▸ mem_insert_of_mem hvU),
          fun _ heH ↦ (mem_compl_edges_iff.mp he_compl).2 heH⟩
    · obtain ⟨e, he_compl, he_sub⟩ :=
        (H.not_embeds_complete_iff_forall_card_eq_exists_subset_compl.mp hfree) W hW
      refine ⟨e, mem_compl_edges_iff.mpr ⟨(mem_compl_edges_iff.mp he_compl).1, ?_⟩, he_sub⟩
      simp only [H'', mem_insert, mem_erase, not_or, not_and]
      refine ⟨fun hEq ↦ hUW (subset_trans (subset_insert w₁ U) (hEq ▸ he_sub)),
        fun hEq ↦ hUW (subset_trans (subset_insert w₂ U) (hEq ▸ he_sub)),
        fun _ heH ↦ (mem_compl_edges_iff.mp he_compl).2 heH⟩
  have hle := card_edges_le_singleTuranNumber_of_fintype hfree''
  omega

/-- **Non-isolation of complements of optimal `K_k^{(r)}`-free hypergraphs (,
primal form).** For `2 ≤ r < k` and `k + (k - 2).choose (r - 1) ≤ Fintype.card V`, if
`H : UniformHypergraph r V` is `K_k^{(r)}`-free and achieves
`singleTuranNumber (complete r (Fin k)) (Fintype.card V)` hyperedges, then `H.compl` has no
isolated vertices. -/
theorem compl_not_isIsolated_of_card_edges_eq_singleTuranNumber {r k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (hr : 2 ≤ r) (hrk : r < k)
    (hn : k + (k - 2).choose (r - 1) ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hfree : ¬ (complete r (Fin k)).Embeds H)
    (hcard : #H.edges = singleTuranNumber (complete r (Fin k)) (Fintype.card V)) :
    ∀ u : V, ¬ IsIsolated H.compl u := by
  intro u hu
  obtain ⟨U, w₁, w₂, hU_card, huU, hw₁₂, hw₁u, hw₂u, hw₁U, hw₂U, he₁, he₂⟩ :=
    exists_pigeonhole_pair_of_compl_isIsolated hr hrk hn hfree hcard hu
  exact swap_edges_contradiction hr hfree hcard hu hU_card huU hw₁₂ hw₁u hw₂u hw₁U hw₂U he₁ he₂

/-- **Non-isolation of optimal dual-Turán hypergraphs (, dual form).** For
`2 ≤ r < k` and `k + (k - 2).choose (r - 1) ≤ Fintype.card V`, if `G : UniformHypergraph r V`
satisfies `IsSubsetEdgeCover k G` and `#G.edges = dualTuranNumber r (Fintype.card V) k`, then
`G` has no isolated vertices. -/
theorem not_isIsolated_of_card_edges_eq_dualTuranNumber {r k : ℕ} {V : Type*}
    [Fintype V] (hr : 2 ≤ r) (hrk : r < k)
    (hn : k + (k - 2).choose (r - 1) ≤ Fintype.card V)
    {G : UniformHypergraph r V} (hcov : IsSubsetEdgeCover k G)
    (hcard : #G.edges = dualTuranNumber r (Fintype.card V) k) :
    ∀ u : V, ¬ IsIsolated G u := by
  classical
  have hfree : ¬ (complete r (Fin k)).Embeds G.compl :=
    isSubsetEdgeCover_iff_not_embeds_complete_compl.mp hcov
  have hsum := G.card_edges_add_card_edges_compl
  have hduality := dualTuranNumber_add_singleTuranNumber (r := r) (n := Fintype.card V)
    (k := k) hrk.le
  have hcompl_card :
      #G.compl.edges = singleTuranNumber (complete r (Fin k)) (Fintype.card V) := by
    omega
  have hcompl_not := compl_not_isIsolated_of_card_edges_eq_singleTuranNumber hr hrk hn hfree
    hcompl_card
  intro u
  have hu := hcompl_not u
  rwa [UniformHypergraph.compl_compl] at hu

end NonIsolatedExtremal

/-! ### Component-Count Upper Bound and Connectedness Corollary -/

section ComponentBound

/-- **Component-count bound for optimal dual-Turán hypergraphs.** For `2 ≤ r < k` and
`k + (k - 2).choose (r - 1) ≤ Fintype.card V`, every `G : UniformHypergraph r V` satisfying
`IsSubsetEdgeCover k G` and `#G.edges = dualTuranNumber r (Fintype.card V) k` has at most
`(k - 1) / (r - 1)` connected components. -/
theorem componentCount_le_of_card_edges_eq_dualTuranNumber {r k : ℕ} {V : Type*}
    [Fintype V] (hr : 2 ≤ r) (hrk : r < k)
    (hn : k + (k - 2).choose (r - 1) ≤ Fintype.card V)
    {G : UniformHypergraph r V} (hcov : IsSubsetEdgeCover k G)
    (hcard : #G.edges = dualTuranNumber r (Fintype.card V) k) :
    componentCount G ≤ (k - 1) / (r - 1) := by
  classical
  have hnoiso := not_isIsolated_of_card_edges_eq_dualTuranNumber hr hrk hn hcov hcard
  have hind_lt : G.indepNum < k := (isSubsetEdgeCover_iff_indepNum_lt (by omega)).mp hcov
  have hind_eq : G.toHypergraph.indepNum = G.indepNum := G.toHypergraph_indepNum (by omega)
  have hV : G.toHypergraph.vertexSet.Finite := Set.toFinite _
  have hne : G.toHypergraph.HasNonemptyEdges :=
    G.isUniform_toHypergraph.hasNonemptyEdges (by omega)
  have hsum := G.toHypergraph.indepNum_eq_sum_components_induce hV hne
  let K := (G.toHypergraph.finite_components hV).toFinset
  have hK_card : #K = componentCount G := by
    rw [componentCount_def, Hypergraph.componentCount_def,
      Set.ncard_eq_toFinset_card _ (G.toHypergraph.finite_components hV)]
  have hC_ge_two : ∀ C ∈ K, 2 ≤ C.ncard := by
    intro C hCK
    have hC : C ∈ G.toHypergraph.components :=
      (G.toHypergraph.finite_components hV).mem_toFinset.mp hCK
    have hC_pos : 1 ≤ C.ncard :=
      (Set.ncard_pos (Set.toFinite C)).mpr (G.toHypergraph.nonempty_of_mem_components hC)
    by_contra hlt2
    have hC1 : C.ncard = 1 := by omega
    obtain ⟨u, rfl⟩ := Set.ncard_eq_one.mp hC1
    exact hnoiso u ((isIsolated_iff_singleton_mem_components (H := G) hr).mpr hC)
  have hmul : componentCount G * (r - 1) ≤ k - 1 := by
    calc
      componentCount G * (r - 1)
        = ∑ _C ∈ K, (r - 1) := by rw [sum_const, smul_eq_mul, hK_card]
      _ ≤ ∑ C ∈ K, (G.toHypergraph.induce C).indepNum :=
          sum_le_sum fun C hCK ↦ G.toHypergraph.sub_one_le_induce_indepNum_of_mem_components hr
            G.isUniform_toHypergraph hV ((G.toHypergraph.finite_components hV).mem_toFinset.mp hCK)
            (hC_ge_two C hCK)
      _ = G.toHypergraph.indepNum := hsum.symm
      _ ≤ k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

/-- **Component-count bound for complements of optimal `K_k^{(r)}`-free hypergraphs.** For
`2 ≤ r < k` and `k + (k - 2).choose (r - 1) ≤ Fintype.card V`, if `H : UniformHypergraph r V` is
`K_k^{(r)}`-free and `#H.edges = singleTuranNumber (complete r (Fin k)) (Fintype.card V)`, then
`componentCount H.compl ≤ (k - 1) / (r - 1)`. -/
theorem compl_componentCount_le_of_card_edges_eq_singleTuranNumber {r k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (hr : 2 ≤ r) (hrk : r < k)
    (hn : k + (k - 2).choose (r - 1) ≤ Fintype.card V)
    {H : UniformHypergraph r V} (hfree : ¬ (complete r (Fin k)).Embeds H)
    (hcard : #H.edges = singleTuranNumber (complete r (Fin k)) (Fintype.card V)) :
    componentCount H.compl ≤ (k - 1) / (r - 1) := by
  have hcov : IsSubsetEdgeCover k H.compl :=
    isSubsetEdgeCover_compl_iff_not_embeds_complete.mpr hfree
  have hsum := H.card_edges_add_card_edges_compl
  have hduality := dualTuranNumber_add_singleTuranNumber (r := r) (n := Fintype.card V)
    (k := k) hrk.le
  have hcompl_card : #H.compl.edges = dualTuranNumber r (Fintype.card V) k := by omega
  exact componentCount_le_of_card_edges_eq_dualTuranNumber hr hrk hn hcov hcompl_card

/-- **Main theorem on connected components.** For integers `2 ≤ r < k` and
`k + (k - 2).choose (r - 1) ≤ n`, if `dualTuranNumber r n k = dualTuranComp r n k m`, then
`m ≤ (k - 1) / (r - 1)`. -/
theorem le_div_of_dualTuranNumber_eq_dualTuranComp {r k n m : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    (hn : k + (k - 2).choose (r - 1) ≤ n)
    (hEq : dualTuranNumber r n k = dualTuranComp r n k m) :
    m ≤ (k - 1) / (r - 1) := by
  have hkn : k ≤ n := by omega
  obtain ⟨G, hm, hcov, hcard⟩ :=
    exists_card_edges_eq_of_dualTuranNumber_eq_dualTuranComp (by omega) hrk hkn hEq
  have hle := componentCount_le_of_card_edges_eq_dualTuranNumber hr hrk
    (by rw [Fintype.card_fin]; exact hn) hcov (by simpa [Fintype.card_fin] using hcard)
  rwa [hm] at hle

/-- **Connectedness corollary (component parameter equality).** For `2 ≤ r < k`, `k ≤ 2 * r - 2`,
and `k + (k - 2).choose (r - 1) ≤ n`, if `dualTuranNumber r n k = dualTuranComp r n k m`, then
`m = 1`. -/
theorem eq_one_of_dualTuranNumber_eq_dualTuranComp {r k n m : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    (hk2r : k ≤ 2 * r - 2) (hn : k + (k - 2).choose (r - 1) ≤ n)
    (hEq : dualTuranNumber r n k = dualTuranComp r n k m) :
    m = 1 := by
  have hkn : k ≤ n := by omega
  obtain ⟨G, hm, _, _⟩ :=
    exists_card_edges_eq_of_dualTuranNumber_eq_dualTuranComp (by omega) hrk hkn hEq
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hm_ge : 1 ≤ m := hm ▸ one_le_componentCount G
  have hm_le : m ≤ (k - 1) / (r - 1) :=
    le_div_of_dualTuranNumber_eq_dualTuranComp hr hrk hn hEq
  have hdiv_lt : (k - 1) / (r - 1) < 2 :=
    Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by omega)
  omega

/-- **Connectedness corollary (component count on `Fintype`).** For `2 ≤ r < k`,
`k ≤ 2 * r - 2`, and `k + (k - 2).choose (r - 1) ≤ Fintype.card V`, every optimal dual-Turán
hypergraph `G : UniformHypergraph r V` satisfies `componentCount G = 1`. -/
theorem componentCount_eq_one_of_card_edges_eq_dualTuranNumber_of_fintype {r k : ℕ} {V : Type*}
    [Fintype V] (hr : 2 ≤ r) (hrk : r < k) (hk2r : k ≤ 2 * r - 2)
    (hn : k + (k - 2).choose (r - 1) ≤ Fintype.card V)
    {G : UniformHypergraph r V} (hcov : IsSubsetEdgeCover k G)
    (hcard : #G.edges = dualTuranNumber r (Fintype.card V) k) :
    componentCount G = 1 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hge : 1 ≤ componentCount G := one_le_componentCount G
  have hle : componentCount G ≤ (k - 1) / (r - 1) :=
    componentCount_le_of_card_edges_eq_dualTuranNumber hr hrk hn hcov hcard
  have hdiv_lt : (k - 1) / (r - 1) < 2 :=
    Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by omega)
  omega

/-- **Connectedness corollary (connectedness on `Fintype`).** For `2 ≤ r < k`, `k ≤ 2 * r - 2`,
and `k + (k - 2).choose (r - 1) ≤ Fintype.card V`, every optimal dual-Turán hypergraph
`G : UniformHypergraph r V` is connected (`IsConnected G`). -/
theorem isConnected_of_card_edges_eq_dualTuranNumber_of_fintype {r k : ℕ} {V : Type*}
    [Fintype V] (hr : 2 ≤ r) (hrk : r < k) (hk2r : k ≤ 2 * r - 2)
    (hn : k + (k - 2).choose (r - 1) ≤ Fintype.card V)
    {G : UniformHypergraph r V} (hcov : IsSubsetEdgeCover k G)
    (hcard : #G.edges = dualTuranNumber r (Fintype.card V) k) :
    IsConnected G :=
  isConnected_iff_componentCount_eq_one.mpr
    (componentCount_eq_one_of_card_edges_eq_dualTuranNumber_of_fintype hr hrk hk2r hn hcov hcard)

/-- **Connectedness corollary (component count on `Fin n`).** For `2 ≤ r < k`, `k ≤ 2 * r - 2`,
and `k + (k - 2).choose (r - 1) ≤ n`, every optimal solution `G : UniformHypergraph r (Fin n)` with
`IsSubsetEdgeCover k G` and `#G.edges = dualTuranNumber r n k` satisfies `componentCount G = 1`. -/
theorem componentCount_eq_one_of_card_edges_eq_dualTuranNumber {r k n : ℕ} (hr : 2 ≤ r)
    (hrk : r < k) (hk2r : k ≤ 2 * r - 2) (hn : k + (k - 2).choose (r - 1) ≤ n)
    {G : UniformHypergraph r (Fin n)} (hcov : IsSubsetEdgeCover k G)
    (hcard : #G.edges = dualTuranNumber r n k) :
    componentCount G = 1 :=
  componentCount_eq_one_of_card_edges_eq_dualTuranNumber_of_fintype hr hrk hk2r
    (by rw [Fintype.card_fin]; exact hn) hcov (by simpa [Fintype.card_fin] using hcard)

/-- **Connectedness corollary (connectedness on `Fin n`).** For `2 ≤ r < k`, `k ≤ 2 * r - 2`,
and `k + (k - 2).choose (r - 1) ≤ n`, every optimal solution `G : UniformHypergraph r (Fin n)` with
`IsSubsetEdgeCover k G` and `#G.edges = dualTuranNumber r n k` is connected (`IsConnected G`). -/
theorem isConnected_of_card_edges_eq_dualTuranNumber {r k n : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    (hk2r : k ≤ 2 * r - 2) (hn : k + (k - 2).choose (r - 1) ≤ n)
    {G : UniformHypergraph r (Fin n)} (hcov : IsSubsetEdgeCover k G)
    (hcard : #G.edges = dualTuranNumber r n k) :
    IsConnected G :=
  isConnected_iff_componentCount_eq_one.mpr
    (componentCount_eq_one_of_card_edges_eq_dualTuranNumber hr hrk hk2r hn hcov hcard)

/-- **Connectedness corollary (dual Turán equality).** For `2 ≤ r < k`, `k ≤ 2 * r - 2`, and
`k + (k - 2).choose (r - 1) ≤ n`, `dualTuranNumber r n k = dualTuranComp r n k 1`. -/
theorem dualTuranNumber_eq_dualTuranComp_one {r k n : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    (hk2r : k ≤ 2 * r - 2) (hn : k + (k - 2).choose (r - 1) ≤ n) :
    dualTuranNumber r n k = dualTuranComp r n k 1 := by
  obtain ⟨G, hcov, hcard⟩ := exists_isSubsetEdgeCover_card_edges_eq_dualTuranNumber hrk.le (n := n)
  have hc : componentCount G = 1 :=
    componentCount_eq_one_of_card_edges_eq_dualTuranNumber hr hrk hk2r hn hcov hcard
  refine le_antisymm (dualTuranNumber_le_dualTuranComp ⟨G, hc, hcov⟩) ?_
  have hle := dualTuranComp_le_card_edges hc hcov
  rwa [Fintype.card_fin, hcard] at hle

/-- **Connectedness corollary (asymptotic dual density).** For `2 ≤ r < k` and `k ≤ 2 * r - 2`,
`dualTuranDensity r k = dualTuranCompDensity r k 1`. -/
theorem dualTuranDensity_eq_dualTuranCompDensity_one {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    (hk2r : k ≤ 2 * r - 2) :
    dualTuranDensity r k = dualTuranCompDensity r k 1 := by
  have hev : (fun n : ℕ ↦ (dualTuranComp r n k 1 : ℝ) / (n.choose r : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ (dualTuranNumber r n k : ℝ) / (n.choose r : ℝ) := by
    filter_upwards [eventually_ge_atTop (k + (k - 2).choose (r - 1))] with n hn
    rw [← dualTuranNumber_eq_dualTuranComp_one hr hrk hk2r hn]
  exact (dualTuranCompDensity_eq_of_tendsto
    ((tendsto_dualTuranNumber_div_choose hrk.le).congr' hev.symm)).symm

end ComponentBound

/-! ### Intended-Domain Consistency Witness -/

section Witness

/-- Concrete intended-domain consistency witness at `r = 3`, `k = 4`, `n = 6`:
`dualTuranNumber 3 6 4 = 6`, `dualTuranComp 3 6 4 1 = 6`, there exists a `6`-edge `3`-graph on
`Fin 6` covering all `4`-subsets, and every such optimal hypergraph is connected without isolated
vertices. -/
theorem dualTuranNumber_three_six_four_witness :
    dualTuranNumber 3 6 4 = 6 ∧ dualTuranComp 3 6 4 1 = 6 ∧
      (∃ G : UniformHypergraph 3 (Fin 6), IsSubsetEdgeCover 4 G ∧ #G.edges = 6) ∧
      ∀ G : UniformHypergraph 3 (Fin 6),
        IsSubsetEdgeCover 4 G → #G.edges = 6 → IsConnected G ∧ ∀ u : Fin 6, ¬ IsIsolated G u := by
  have hT : dualTuranNumber 3 6 4 = 6 := by
    rw [dualTuranNumber_eq_choose_sub_singleTuranNumber (r := 3) (n := 6) (k := 4) (by decide),
      singleTuranNumber_complete_three_four_six]
    decide
  have hT1 : dualTuranComp 3 6 4 1 = 6 := by
    rw [← dualTuranNumber_eq_dualTuranComp_one (r := 3) (k := 4) (n := 6)
      (by decide) (by decide) (by decide) (by decide), hT]
  obtain ⟨G₀, hG₀_cov, hG₀_card⟩ :=
    exists_isSubsetEdgeCover_card_edges_eq_dualTuranNumber (r := 3) (n := 6) (k := 4) (by decide)
  refine ⟨hT, hT1, ⟨G₀, hG₀_cov, hG₀_card.trans hT⟩, fun G hcov hcard ↦ ⟨?_, ?_⟩⟩
  · exact isConnected_of_card_edges_eq_dualTuranNumber (r := 3) (k := 4) (n := 6)
      (by decide) (by decide) (by decide) (by decide) hcov (hcard.trans hT.symm)
  · exact not_isIsolated_of_card_edges_eq_dualTuranNumber (r := 3) (k := 4)
      (by decide) (by decide) (by rw [Fintype.card_fin]; decide) hcov
      (by rw [Fintype.card_fin, hT]; exact hcard)

end Witness

end Papers.arxiv_2207_10052

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Kingsley Nosa Onaiwu, and Deborah Olayide Ajayi, "Hamiltonian Complete Number of
   Some Variants of Caterpillar Graphs", arXiv:2209.04204, https://arxiv.org/abs/2209.04204.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04204.CaterpillarIrregular

/-!
# Deserted Pendants, Discrepancy Witnesses, and Domain Inhabitation

Proves Lemma 4.3 and Corollary 4.1 on deserted pendants, together with compiling counterexamples
and evaluation witnesses for Section 4 of `main.tex` (`arXiv:2209.04204v2`):

- **Corollary 4.1**: `desertedPendantCount p ≤ hamiltonianPathCompleteNumber (caterpillarGraph p)`.
- **Lemma 4.3**: `1 ≤ hamiltonianPathCompleteNumber` whenever a caterpillar (or a consecutive
  subpath caterpillar) contains a deserted pendant.
- **Remark 4.1 evaluations**: evaluations of `Cat(1, 1, 2)` and `Cat(2, 1, 1)`
  ($\lambda_H = 2$, $4$ leaves), `Cat(1, 2, 1)` ($\lambda_H = 3$, $4$ leaves), and `Cat(3, 2, 3)`
  ($\lambda_H = 5$, $8$ leaves).
- **Definition 4.1 boundary-segment discrepancy**: `Cat(0, 2, 2)` has `0` strictly interior
  $0$-leaf runs bounded on both sides by $l \ge 2$, yet $\lambda_H = 3 \ne 2$.
- **Theorem 4.3 summation-limit discrepancy**: `Cat(2, 0, 2, 2)` has $\gamma = 1$, $\tau = 0$,
  and $\lambda_H = 4$, whereas truncating the heavy-claw sum at $i < \gamma$ yields $2 \ne 4$.
- **Nontrivial domain witness**: `Cat(3, 0, 1, 0, 1, 0, 2)` with $\lambda_H = 6$,
  `heavyClawExcess = 3`, $\gamma = 1$, and $\tau = 2$.

## Source correspondence

Corresponds to Section 4 (Remark 4.1, Definition 4.1, Lemma 4.3, Corollary 4.1, and
Theorem 4.3) of `main.tex` (`arXiv:2209.04204v2`).

## Formalization notes

Documents and provides compiling counterexamples for the two Section 4 discrepancies detailed in
`Papers/arxiv_2209_04204/README.md` (`## Formalization Notes`). The legacy
`hamiltonianCompleteNumber_erratum_remark4_1_*` identifier names are retained for compatibility;
in `arXiv:2209.04204v2`, Remark 4.1 already uses `Cat(1, 2, 1)` ($\lambda_H = 3$) and
`Cat(1, 1, 2)` ($\lambda_H = 2$).
-/

public section

namespace Papers.arxiv_2209_04204

open SimpleGraph

/-! ### 1. Deserted Pendant Lower Bounds (Lemma 4.3 and Corollary 4.1) -/

section DesertedBounds

/-- **Corollary 4.1**: for any caterpillar `caterpillarGraph p`, each deserted pendant forces a
distinct omitted edge in any spanning linear forest, so
`desertedPendantCount p ≤ hamiltonianPathCompleteNumber (caterpillarGraph p)`. -/
theorem desertedPendantCount_le_hamiltonianPathCompleteNumber {n : ℕ} (p : Fin n → ℕ) :
    desertedPendantCount p ≤ hamiltonianPathCompleteNumber (caterpillarGraph p) := by
  classical
  by_cases h0 : desertedPendantCount p = 0
  · simp [h0]
  have hpos : 0 < desertedPendantCount p := Nat.pos_of_ne_zero h0
  rw [desertedPendantCount_def, Finset.card_pos] at hpos
  obtain ⟨i₀, hi₀⟩ := hpos
  obtain ⟨hp1_0, h0_0, hlt_0, _, _⟩ := isDesertedPendant_iff.mp (Finset.mem_filter.mp hi₀).2
  have hn1 : 1 ≤ n := by omega
  have hcard : 3 ≤ Fintype.card (Fin n ⊕ (Σ j : Fin n, Fin (p j))) := by
    rw [card_caterpillarGraph_vertex]; omega
  have hnotH : ¬ (caterpillarGraph p).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isAcyclic_caterpillarGraph p) hcard
  rw [hamiltonianPathCompleteNumber_eq_card_sub_one_sub_maxLinearForestEdges hcard hnotH]
  obtain ⟨F, hFG, hF, hFcard⟩ := exists_linearForest_eq_maxLinearForestEdges (caterpillarGraph p)
  rw [← hFcard]
  let D := Finset.univ.filter (fun i : Fin n ↦ IsDesertedPendant p i)
  have omitOf : ∀ i ∈ D, ∃ e ∈ (caterpillarGraph p).edgeSet \ F.edgeSet,
      (Sum.inl i : Fin n ⊕ (Σ j : Fin n, Fin (p j))) ∈ e := by
    intro i hi
    obtain ⟨hp1, h0i, hlti, _, _⟩ := isDesertedPendant_iff.mp (Finset.mem_filter.mp hi).2
    have hdeg3 : ((caterpillarGraph p).neighborSet (.inl i)).ncard = 3 := by
      rw [ncard_neighborSet, degree_caterpillarGraph_inl_of_interior p h0i hlti, hp1]
    have hsub_nb : F.neighborSet (.inl i) ⊆ (caterpillarGraph p).neighborSet (.inl i) :=
      neighborSet_mono hFG (.inl i)
    have hlt_nb : (F.neighborSet (.inl i)).ncard <
        ((caterpillarGraph p).neighborSet (.inl i)).ncard := by
      have := ((isLinearForest_iff_of_finite F).mp hF).2 (.inl i); omega
    have hssub_nb : F.neighborSet (.inl i) ⊂ (caterpillarGraph p).neighborSet (.inl i) :=
      Set.ssubset_iff_subset_ne.mpr ⟨hsub_nb, fun hEq ↦ by rw [hEq] at hlt_nb; exact hlt_nb.false⟩
    obtain ⟨w, hwG, hwF⟩ := Set.exists_of_ssubset hssub_nb
    exact ⟨s(.inl i, w), ⟨hwG, hwF⟩, Sym2.mem_mk_left _ _⟩
  let f : {i : Fin n // i ∈ D} → Sym2 (Fin n ⊕ (Σ j : Fin n, Fin (p j))) :=
    fun i ↦ (omitOf i.1 i.2).choose
  have hf_mem : ∀ i : {i : Fin n // i ∈ D}, f i ∈ (caterpillarGraph p).edgeSet \ F.edgeSet :=
    fun i ↦ (omitOf i.1 i.2).choose_spec.1
  have hf_inc : ∀ i : {i : Fin n // i ∈ D},
      (Sum.inl i.1 : Fin n ⊕ (Σ j : Fin n, Fin (p j))) ∈ f i :=
    fun i ↦ (omitOf i.1 i.2).choose_spec.2
  have hinj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    by_contra hab
    have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
    have ha_inc := hf_inc ⟨a, ha⟩
    have hb_inc := hEq ▸ hf_inc ⟨b, hb⟩
    have hf_edge : f ⟨a, ha⟩ ∈ (caterpillarGraph p).edgeSet := (hf_mem ⟨a, ha⟩).1
    have hadj : (caterpillarGraph p).Adj (.inl a) (.inl b) := by
      have h_e : ∃ e, e = f ⟨a, ha⟩ ∧ e ∈ (caterpillarGraph p).edgeSet ∧
          (Sum.inl a : Fin n ⊕ (Σ j : Fin n, Fin (p j))) ∈ e ∧
          (Sum.inl b : Fin n ⊕ (Σ j : Fin n, Fin (p j))) ∈ e :=
        ⟨f ⟨a, ha⟩, rfl, hf_edge, ha_inc, hb_inc⟩
      obtain ⟨e, _, he_edge, he_a, he_b⟩ := h_e
      induction e using Sym2.ind with | h u v =>
        rw [Sym2.mem_iff] at he_a he_b
        rcases he_a with rfl | rfl <;> rcases he_b with hb' | hb'
        · exact (hab' (Sum.inl.inj hb').symm).elim
        · subst hb'; exact he_edge
        · subst hb'; exact he_edge.symm
        · exact (hab' (Sum.inl.inj hb').symm).elim
    rw [caterpillarGraph_adj_inl_inl, pathGraph_adj] at hadj
    obtain ⟨_, ha0, halt, hpaL, hpaR⟩ := isDesertedPendant_iff.mp (Finset.mem_filter.mp ha).2
    obtain ⟨hpb1, _, _, _, _⟩ := isDesertedPendant_iff.mp (Finset.mem_filter.mp hb).2
    rcases hadj with h1 | h1
    · have hb_eq : b = ⟨a.val + 1, halt⟩ := Fin.ext h1.symm
      rw [hb_eq] at hpb1; omega
    · have ha0' : 0 < a.val := ha0
      have hb_eq : b = ⟨a.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hb_eq] at hpb1; omega
  have hle_diff : D.card ≤ ((caterpillarGraph p).edgeSet \ F.edgeSet).ncard := by
    calc D.card = Fintype.card {i : Fin n // i ∈ D} := (Fintype.card_coe D).symm
      _ = (Set.range f).ncard := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
            Nat.card_eq_fintype_card]
      _ ≤ ((caterpillarGraph p).edgeSet \ F.edgeSet).ncard := by
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro _ ⟨i, rfl⟩
          exact hf_mem i
  have hdiff_add : ((caterpillarGraph p).edgeSet \ F.edgeSet).ncard + F.edgeSet.ncard =
      (caterpillarGraph p).edgeSet.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hFG) (Set.toFinite _)
  have hG_edges : (caterpillarGraph p).edgeSet.ncard =
      Fintype.card (Fin n ⊕ (Σ j : Fin n, Fin (p j))) - 1 := by
    rw [ncard_edgeSet_caterpillarGraph p hn1, card_caterpillarGraph_vertex]; omega
  rw [desertedPendantCount_def]
  change D.card ≤ _
  omega

/-- **Lemma 4.3**: if a caterpillar `caterpillarGraph p` contains a deserted pendant, then
`1 ≤ hamiltonianPathCompleteNumber (caterpillarGraph p)`. -/
theorem one_le_hamiltonianPathCompleteNumber_of_desertedPendant {n : ℕ} {p : Fin n → ℕ}
    (hdes : ∃ i : Fin n, IsDesertedPendant p i) :
    1 ≤ hamiltonianPathCompleteNumber (caterpillarGraph p) := by
  classical
  obtain ⟨i, hi⟩ := hdes
  have hpos : 1 ≤ desertedPendantCount p := by
    rw [desertedPendantCount_def, Finset.one_le_card]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact hpos.trans (desertedPendantCount_le_hamiltonianPathCompleteNumber p)

/-- **Lemma 4.3** (subpath form): any subpath caterpillar on `k` consecutive spine vertices
(`a + k ≤ n`) containing a deserted pendant has Hamiltonian path complete number at least `1`. -/
theorem one_le_hamiltonianPathCompleteNumber_subpath_of_desertedPendant {n a k : ℕ}
    {p : Fin n → ℕ} (ha : a + k ≤ n)
    (hdes : ∃ i : Fin k, IsDesertedPendant (fun j : Fin k ↦ p ⟨a + j.val, by omega⟩) i) :
    1 ≤ hamiltonianPathCompleteNumber
      (caterpillarGraph (fun j : Fin k ↦ p ⟨a + j.val, by omega⟩)) :=
  one_le_hamiltonianPathCompleteNumber_of_desertedPendant hdes

end DesertedBounds

/-! ### 2. Concrete Discrepancy Witnesses and Nontrivial Domain Inhabitation -/

section ErrataWitnesses

/-- Literal two-sided interior $0$-leaf segment count (counting only maximal $0$-leaf runs bounded
on both sides by vertices with `2 ≤ p ·`, matching the first sentence of Definition 4.1). -/
def interiorZeroSegmentCount {n : ℕ} (p : Fin n → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n ↦
    IsZeroSegmentStart p i ∧
    (∃ _h0 : 0 < i.val, 2 ≤ p ⟨i.val - 1, by omega⟩) ∧
    (∃ j : Fin n, i ≤ j ∧ (∀ k : Fin n, i ≤ k → k ≤ j → p k = 0) ∧
      ∃ hlt : j.val + 1 < n, 2 ≤ p ⟨j.val + 1, hlt⟩))).card

lemma interiorZeroSegmentCount_def {n : ℕ} (p : Fin n → ℕ) :
    interiorZeroSegmentCount p =
      (Finset.univ.filter (fun i : Fin n ↦
        IsZeroSegmentStart p i ∧
        (∃ _h0 : 0 < i.val, 2 ≤ p ⟨i.val - 1, by omega⟩) ∧
        (∃ j : Fin n, i ≤ j ∧ (∀ k : Fin n, i ≤ k → k ≤ j → p k = 0) ∧
          ∃ hlt : j.val + 1 < n, 2 ≤ p ⟨j.val + 1, hlt⟩))).card := by
  unfold interiorZeroSegmentCount; rfl

/-- Concrete evaluation on `caterpillarGraph ![3, 2, 3]` (spine length `3`, `8` leaves, `11`
vertices): `hamiltonianCompleteNumber (caterpillarGraph ![3, 2, 3]) = 5` (legacy `_erratum_`
identifier retained from `v1`; in `arXiv:2209.04204v2`, Remark 4.1 uses `Cat(1, 2, 1)` and
`Cat(1, 1, 2)`). -/
theorem hamiltonianCompleteNumber_erratum_remark4_1_Gk :
    hamiltonianCompleteNumber (caterpillarGraph (![3, 2, 3] : Fin 3 → ℕ)) = 5 ∧
      (caterpillarGraph (![3, 2, 3] : Fin 3 → ℕ)).leafSet.ncard = 8 := by
  have h := hamiltonianCompleteNumber_caterpillarGraph_ge_two (n := 3) (by decide)
    (p := ![3, 2, 3]) (fun i ↦ by fin_cases i <;> decide)
  have hleaves := ncard_leafSet_caterpillarGraph (![3, 2, 3] : Fin 3 → ℕ) (by decide)
    (fun _ ↦ by decide) (fun _ ↦ by decide)
  refine ⟨by simpa [Fin.sum_univ_three] using h, by simpa [Fin.sum_univ_three] using hleaves⟩

/-- Concrete evaluation on `caterpillarGraph ![1, 1, 2]` (spine length `3`, `4` leaves, `7`
vertices): `hamiltonianCompleteNumber (caterpillarGraph ![1, 1, 2]) = 2`, matching `G^i_{3(b)}`
in `arXiv:2209.04204v2` Remark 4.1 (legacy `_erratum_` identifier retained from `v1`). -/
theorem hamiltonianCompleteNumber_erratum_remark4_1_Gt :
    hamiltonianCompleteNumber (caterpillarGraph (![1, 1, 2] : Fin 3 → ℕ)) = 2 ∧
      (caterpillarGraph (![1, 1, 2] : Fin 3 → ℕ)).leafSet.ncard = 4 := by
  let p : Fin 3 → ℕ := ![1, 1, 2]
  change hamiltonianCompleteNumber (caterpillarGraph p) = 2 ∧
    (caterpillarGraph p).leafSet.ncard = 4
  have hcard : 3 ≤ Fintype.card (Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))) := by
    rw [card_caterpillarGraph_vertex]; simp [p, Fin.sum_univ_three]
  have hnotH : ¬ (caterpillarGraph p).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isAcyclic_caterpillarGraph p) hcard
  have hsum : ∑ i : Fin 3, p i = 4 := by simp [p, Fin.sum_univ_three]
  have hge : 2 ≤ hamiltonianCompleteNumber (caterpillarGraph p) := by
    have h := ceil_div_two_sum_le_hamiltonianCompleteNumber_caterpillarGraph (n := 3) (by decide)
      (p := p) (fun i ↦ by fin_cases i <;> decide)
    rw [hsum] at h
    exact h
  let s : Fin 3 → Bool := ![true, false, false]
  have hscore : caterpillarLinearForestScore p s = 5 := by
    rw [caterpillarLinearForestScore_def, activeSpineEdges_def]
    simp only [spineAdjCount_def, Fin.sum_univ_three, p, s]
    decide
  have hle_max := hscore ▸ caterpillarLinearForestScore_le_maxLinearForestEdges p s
  have hdual := hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges hcard hnotH
  rw [card_caterpillarGraph_vertex, hsum] at hdual
  have hleaves := ncard_leafSet_caterpillarGraph p (by decide)
    (fun h ↦ by omega) (fun _ ↦ by decide)
  rw [hsum] at hleaves
  exact ⟨by omega, hleaves⟩

/-- Companion evaluation on the reversed caterpillar `![2, 1, 1]` mentioned parenthetically in
`arXiv:2209.04204v2` Remark 4.1: `hamiltonianCompleteNumber (caterpillarGraph ![2, 1, 1]) = 2`
(legacy `_erratum_` identifier retained from `v1`). -/
theorem hamiltonianCompleteNumber_erratum_remark4_1_Gt_alt :
    hamiltonianCompleteNumber (caterpillarGraph (![2, 1, 1] : Fin 3 → ℕ)) = 2 := by
  let p : Fin 3 → ℕ := ![2, 1, 1]
  change hamiltonianCompleteNumber (caterpillarGraph p) = 2
  have hcard : 3 ≤ Fintype.card (Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))) := by
    rw [card_caterpillarGraph_vertex]; simp [p, Fin.sum_univ_three]
  have hnotH : ¬ (caterpillarGraph p).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isAcyclic_caterpillarGraph p) hcard
  have hsum : ∑ i : Fin 3, p i = 4 := by simp [p, Fin.sum_univ_three]
  have hge : 2 ≤ hamiltonianCompleteNumber (caterpillarGraph p) := by
    have h := ceil_div_two_sum_le_hamiltonianCompleteNumber_caterpillarGraph (n := 3) (by decide)
      (p := p) (fun i ↦ by fin_cases i <;> decide)
    rw [hsum] at h
    exact h
  let s : Fin 3 → Bool := ![false, true, false]
  have hscore : caterpillarLinearForestScore p s = 5 := by
    rw [caterpillarLinearForestScore_def, activeSpineEdges_def]
    simp only [spineAdjCount_def, Fin.sum_univ_three, p, s]
    decide
  have hle_max := hscore ▸ caterpillarLinearForestScore_le_maxLinearForestEdges p s
  have hdual := hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges hcard hnotH
  rw [card_caterpillarGraph_vertex, hsum] at hdual
  omega

/-- Concrete evaluation on `caterpillarGraph ![1, 2, 1]` (spine length `3`, `4` leaves, `7`
vertices): `hamiltonianCompleteNumber (caterpillarGraph ![1, 2, 1]) = 3`, showing that leaf
placement changes the Hamiltonian complete number among `4`-leaf caterpillars on `P_3` (`3 ≠ 2`). -/
theorem hamiltonianCompleteNumber_remark4_1_comparison :
    hamiltonianCompleteNumber (caterpillarGraph (![1, 2, 1] : Fin 3 → ℕ)) = 3 ∧
      (caterpillarGraph (![1, 2, 1] : Fin 3 → ℕ)).leafSet.ncard = 4 := by
  let p : Fin 3 → ℕ := ![1, 2, 1]
  change hamiltonianCompleteNumber (caterpillarGraph p) = 3 ∧
    (caterpillarGraph p).leafSet.ncard = 4
  have hcard : 3 ≤ Fintype.card (Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))) := by
    rw [card_caterpillarGraph_vertex]; simp [p, Fin.sum_univ_three]
  have hnotH : ¬ (caterpillarGraph p).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isAcyclic_caterpillarGraph p) hcard
  have hmax_le : maxLinearForestEdges (caterpillarGraph p) ≤ 4 := by
    refine maxLinearForestEdges_caterpillarGraph_le p fun s ↦ ?_
    rw [caterpillarLinearForestScore_def, activeSpineEdges_def]
    simp only [spineAdjCount_def, Fin.sum_univ_three, p]
    cases h0 : s 0 <;> cases h1 : s 1 <;> simp [h0, h1]
  have hmax_ge : 4 ≤ maxLinearForestEdges (caterpillarGraph p) := by
    have hscore : caterpillarLinearForestScore p ![false, false, false] = 4 := by
      rw [caterpillarLinearForestScore_def, activeSpineEdges_def]
      simp only [spineAdjCount_def, Fin.sum_univ_three, p]
      decide
    exact hscore ▸ caterpillarLinearForestScore_le_maxLinearForestEdges p ![false, false, false]
  rw [hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges hcard hnotH,
    card_caterpillarGraph_vertex]
  have hsum : ∑ i : Fin 3, p i = 4 := by simp [p, Fin.sum_univ_three]
  have hleaves := ncard_leafSet_caterpillarGraph p (by decide)
    (fun h ↦ by omega) (fun _ ↦ by decide)
  rw [hsum] at hleaves
  exact ⟨by omega, hleaves⟩

/-- Boundary `0`-leaf segment discrepancy witness on `p = ![0, 2, 2]`:
`hamiltonianCompleteNumber (caterpillarGraph ![0, 2, 2]) = 3`, whereas counting only strictly
interior `0`-leaf segments bounded on both sides by `2 ≤ p ·` gives `0 + 2 = 2 ≠ 3`. -/
theorem hamiltonianCompleteNumber_erratum_thm4_2_boundary :
    hamiltonianCompleteNumber (caterpillarGraph (![0, 2, 2] : Fin 3 → ℕ)) = 3 ∧
      interiorZeroSegmentCount (![0, 2, 2] : Fin 3 → ℕ) +
        heavyClawExcess (![0, 2, 2] : Fin 3 → ℕ) ≠
          hamiltonianCompleteNumber (caterpillarGraph (![0, 2, 2] : Fin 3 → ℕ)) := by
  have h := hamiltonianCompleteNumber_zeroOrGeTwo (n := 3) (p := ![0, 2, 2])
    (by simp [Fin.sum_univ_three]) (fun i ↦ by fin_cases i <;> decide)
  have hP0 : zeroSegmentCount (![0, 2, 2] : Fin 3 → ℕ) = 1 := by
    rw [zeroSegmentCount_def, Finset.card_filter, Fin.sum_univ_three]
    simp [isZeroSegmentStart_iff]
  have hexcess : heavyClawExcess (![0, 2, 2] : Fin 3 → ℕ) = 2 := by
    rw [heavyClawExcess_def, Finset.sum_filter, Fin.sum_univ_three]
    simp
  have hint0 : interiorZeroSegmentCount (![0, 2, 2] : Fin 3 → ℕ) = 0 := by
    rw [interiorZeroSegmentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i _ ⟨hi0, ⟨h0, _⟩, _⟩
    fin_cases i
    · dsimp at h0; omega
    · simp at hi0
    · simp at hi0
  have hval : hamiltonianCompleteNumber (caterpillarGraph (![0, 2, 2] : Fin 3 → ℕ)) = 3 := by
    omega
  exact ⟨hval, by omega⟩

/-- Summation-range discrepancy witness on `p = ![2, 0, 2, 2]`:
`hamiltonianCompleteNumber (caterpillarGraph ![2, 0, 2, 2]) = 4`, whereas truncating the
heavy-claw sum at `i.val < zeroOneSegmentCount p` (`= 1`) yields `2 ≠ 4`. -/
theorem hamiltonianCompleteNumber_erratum_thm4_3_sum_range :
    hamiltonianCompleteNumber (caterpillarGraph (![2, 0, 2, 2] : Fin 4 → ℕ)) = 4 ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦
        i.val < zeroOneSegmentCount (![2, 0, 2, 2] : Fin 4 → ℕ) ∧
          2 ≤ (![2, 0, 2, 2] : Fin 4 → ℕ) i),
          ((![2, 0, 2, 2] : Fin 4 → ℕ) i - 1)) +
        zeroOneSegmentCount (![2, 0, 2, 2] : Fin 4 → ℕ) +
        desertedPendantCount (![2, 0, 2, 2] : Fin 4 → ℕ) ≠
          hamiltonianCompleteNumber (caterpillarGraph (![2, 0, 2, 2] : Fin 4 → ℕ)) := by
  let p : Fin 4 → ℕ := ![2, 0, 2, 2]
  have h := hamiltonianCompleteNumber_desertedSegments (n := 4) (p := p)
    (by simp [p, Fin.sum_univ_four]) (fun i hi ↦ by fin_cases i <;> simp [p] at hi)
  have hgam : zeroOneSegmentCount p = 1 := by
    rw [zeroOneSegmentCount_def]
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ IsZeroOneSegmentStart p i) = {1} := by
      ext i
      fin_cases i <;> simp [p, isZeroOneSegmentStart_iff]
    rw [hfilt, Finset.card_singleton]
  have htau : desertedPendantCount p = 0 := by
    rw [desertedPendantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have hp1 : p i = 1 := (isDesertedPendant_iff.mp hi).1
    fin_cases i <;> simp [p] at hp1
  have hexcess : heavyClawExcess p = 3 := by
    rw [heavyClawExcess_def, Finset.sum_filter, Fin.sum_univ_four]
    simp [p]
  have htrunc : (∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦
      i.val < zeroOneSegmentCount p ∧ 2 ≤ p i), (p i - 1)) = 1 := by
    rw [hgam]
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ i.val < 1 ∧ 2 ≤ p i) = {0} := by
      ext i
      fin_cases i <;> simp [p]
    rw [hfilt, Finset.sum_singleton]
    rfl
  dsimp only [p] at h hgam htau hexcess htrunc
  exact ⟨by omega, by omega⟩

/-- Non-degenerate intended-domain inhabitation witness with both deserted pendants and heavy
claws: `p = ![3, 0, 1, 0, 1, 0, 2]` has `heavyClawExcess p = 3`, `zeroOneSegmentCount p = 1`,
`desertedPendantCount p = 2`, and
`hamiltonianCompleteNumber (caterpillarGraph ![3, 0, 1, 0, 1, 0, 2]) = 6`. -/
theorem hamiltonianCompleteNumber_desertedSegments_nontrivial_witness :
    hamiltonianCompleteNumber (caterpillarGraph (![3, 0, 1, 0, 1, 0, 2] : Fin 7 → ℕ)) = 6 ∧
      heavyClawExcess (![3, 0, 1, 0, 1, 0, 2] : Fin 7 → ℕ) = 3 ∧
      zeroOneSegmentCount (![3, 0, 1, 0, 1, 0, 2] : Fin 7 → ℕ) = 1 ∧
      desertedPendantCount (![3, 0, 1, 0, 1, 0, 2] : Fin 7 → ℕ) = 2 := by
  let p : Fin 7 → ℕ := ![3, 0, 1, 0, 1, 0, 2]
  have h := hamiltonianCompleteNumber_desertedSegments (n := 7) (p := p)
    (by simp [p, Fin.sum_univ_succ]) (fun i hi ↦ by
      fin_cases i <;> simp [p, isDesertedPendant_iff] at hi ⊢)
  have hexcess : heavyClawExcess p = 3 := by
    rw [heavyClawExcess_def, Finset.sum_filter]
    simp [p, Fin.sum_univ_succ]
  have hgam : zeroOneSegmentCount p = 1 := by
    rw [zeroOneSegmentCount_def]
    have hfilt : Finset.univ.filter (fun i : Fin 7 ↦ IsZeroOneSegmentStart p i) = {1} := by
      ext i
      fin_cases i <;> simp [p, isZeroOneSegmentStart_iff]
    rw [hfilt, Finset.card_singleton]
  have htau : desertedPendantCount p = 2 := by
    rw [desertedPendantCount_def]
    have hfilt : Finset.univ.filter (fun i : Fin 7 ↦ IsDesertedPendant p i) = {2, 4} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi
        have hp1 : p i = 1 := (isDesertedPendant_iff.mp hi).1
        fin_cases i <;> simp [p] at hp1 <;> decide
      · rintro (rfl | rfl) <;>
          exact isDesertedPendant_iff.mpr ⟨rfl, by decide, by decide, rfl, rfl⟩
    rw [hfilt, Finset.card_pair (by decide)]
  dsimp only [p] at h hexcess hgam htau
  exact ⟨by omega, hexcess, hgam, htau⟩

end ErrataWitnesses

end Papers.arxiv_2209_04204

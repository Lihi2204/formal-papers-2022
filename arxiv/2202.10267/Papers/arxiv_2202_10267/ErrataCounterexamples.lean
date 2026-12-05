module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Rey, "Greedy approximation
   algorithms for sparse collections", arXiv:2202.10267, https://arxiv.org/abs/2202.10267, DOI:
   https://doi.org/10.5565/publmat6812411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10267.GeneralAlgo
public import Papers.arxiv_2202_10267.Splitting
public import Papers.arxiv_2202_10267.Counterexamples

/-!
# Dimension-1 Dyadic Maximal Inequality, Errata Disproofs, and Non-Vacuity

This module supplements `Papers.arxiv_2202_10267.Counterexamples` and
`Papers.arxiv_2202_10267.Splitting` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **One-dimensional dyadic maximal inequality**: every finite or countable collection of 1D dyadic
   intervals satisfies the restricted weak-type `(η, η⁻¹)` estimate for any Borel measure `μ` on
   `ℝ` and any `η > 0`, and the same holds for dyadic rectangles in `Fin 1 → ℝ`.
2. **Dimension errata disproofs**: disproves the unrestricted-dimension statement of
   `snippet.tex:780-784` at `d = 1` (using `N = 81`, `Λ = 10` via `split_theorem_finset` and the
   1D dyadic maximal inequality) and at `d = 0` (using `N = 3`, `Λ = 3`).
3. **Intended-domain joint non-vacuity**: verifies joint satisfiability of all hypotheses of
   `general_correctness`, `maximal_coro`, `weaktype11`, `split_theorem_finset`,
   `p1_decomposition_finset`, `split_theorem_intro_finset`, `split_theorem`, and
   `split_theorem_intro` on non-trivial dyadic collections under Lebesgue measure `volume` on `ℝ`.

## Main declarations

* `Papers.arxiv_2202_10267.dyadicInterval1D_hasMaximalRWTFinset`,
  `Papers.arxiv_2202_10267.dyadicInterval1D_hasMaximalRWT`,
  `Papers.arxiv_2202_10267.dyadicRectangle_one_hasMaximalRWTFinset`.
* `Papers.arxiv_2202_10267.errata_dyadic_rectangle_d1_false`,
  `Papers.arxiv_2202_10267.errata_dyadic_rectangle_d0_false`.
* `Papers.arxiv_2202_10267.dyadicTriple`,
  `Papers.arxiv_2202_10267.nonvacuity_dyadic_unit_interval_triple`,
  `Papers.arxiv_2202_10267.dyadicNested`,
  `Papers.arxiv_2202_10267.nonvacuity_dyadic_nested_countable`.

## Source correspondence

Corresponds to the dimension omission in `snippet.tex:780-784`
(`arXiv:2202.10267`), Section 4, and verifies non-vacuity of Theorems A and C together with the
Section 2–4 results.

## Formalization Notes

* `snippet.tex:780-784` omits the hypothesis `2 ≤ d` in its theorem statement;
  `errata_dyadic_rectangle_d1_false` and `errata_dyadic_rectangle_d0_false` prove that the
  unrestricted statement fails for `d = 1` and `d = 0`.
-/

public noncomputable section

namespace Papers.arxiv_2202_10267

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped ENNReal

section OneDimDyadicMaximal

private lemma measurableSet_dyadicInterval1D (ℓ a : ℤ) :
    MeasurableSet (dyadicInterval1D ℓ a) := by
  rw [dyadicInterval1D_def]
  exact measurableSet_Ico

private lemma dyadicInterval1D_trichotomy (ℓ₁ ℓ₂ a₁ a₂ : ℤ) :
    dyadicInterval1D ℓ₁ a₁ ⊆ dyadicInterval1D ℓ₂ a₂ ∨
      dyadicInterval1D ℓ₂ a₂ ⊆ dyadicInterval1D ℓ₁ a₁ ∨
      Disjoint (dyadicInterval1D ℓ₁ a₁) (dyadicInterval1D ℓ₂ a₂) := by
  rcases le_total ℓ₁ ℓ₂ with hℓ | hℓ
  · exact (dyadicInterval1D_subset_or_disjoint hℓ).elim (fun h ↦ Or.inr (Or.inl h))
      fun h ↦ Or.inr (Or.inr h.symm)
  · exact (dyadicInterval1D_subset_or_disjoint hℓ).elim Or.inl fun h ↦ Or.inr (Or.inr h)

private lemma exists_maximal_subset_of_finset {α : Type*} (T : Finset (Set α)) {J : Set α}
    (hJ : J ∈ T) :
    ∃ K ∈ T, J ⊆ K ∧ ∀ L ∈ T, K ⊆ L → L = K := by
  classical
  let S : Finset (Set α) := T.filter fun K ↦ J ⊆ K
  have hS : S.Nonempty := ⟨J, Finset.mem_filter.2 ⟨hJ, Subset.rfl⟩⟩
  obtain ⟨K, hKS, hmax⟩ := S.exists_max_image (fun K ↦ (T.filter (· ⊆ K)).card) hS
  have hKT : K ∈ T := (Finset.mem_filter.1 hKS).1
  have hJK : J ⊆ K := (Finset.mem_filter.1 hKS).2
  refine ⟨K, hKT, hJK, fun L hLT hKL ↦ Subset.antisymm ?_ hKL⟩
  by_contra hnot
  have hLS : L ∈ S := Finset.mem_filter.2 ⟨hLT, hJK.trans hKL⟩
  have hsub : T.filter (· ⊆ K) ⊂ T.filter (· ⊆ L) := by
    refine (Finset.ssubset_iff_of_subset fun M hM ↦ ?_).2 ⟨L, ?_, ?_⟩
    · rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, hM.2.trans hKL⟩
    · rw [Finset.mem_filter]; exact ⟨hLT, Subset.rfl⟩
    · rw [Finset.mem_filter]; exact fun h ↦ hnot h.2
  exact (hmax L hLS).not_gt (Finset.card_lt_card hsub)

private lemma lt_div_iff_mul_lt_of_le {a b η : ℝ≥0∞} (hle : a ≤ b) (hη0 : 0 < η) :
    η < a / b ↔ η * b < a := by
  by_cases hb0 : b = 0
  · subst hb0
    have ha0 : a = 0 := le_antisymm hle zero_le
    subst ha0
    simp
  · by_cases hbtop : b = ⊤
    · subst hbtop
      simp [ENNReal.mul_top hη0.ne']
    · exact ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl hbtop)

/-- Any finite collection of 1D dyadic intervals satisfies the maximal restricted weak-type
`(η, η⁻¹)` inequality with respect to any measure `μ` on `ℝ` and any `0 < η`. -/
theorem dyadicInterval1D_hasMaximalRWTFinset {ι : Type*} (μ : Measure ℝ) {R : ι → Set ℝ}
    {s : Finset ι} (hR : ∀ i ∈ s, ∃ ℓ a : ℤ, R i = dyadicInterval1D ℓ a)
    {η : ℝ≥0∞} (hη : 0 < η) :
    HasMaximalRWTFinset μ R s η η⁻¹ := by
  classical
  rw [hasMaximalRWTFinset_iff]
  intro E hE
  by_cases hηtop : η = ⊤
  · subst hηtop
    have hset : {x | (⊤ : ℝ≥0∞) < collectionMaximalFinset μ R s (E.indicator 1) x} = ∅ := by
      ext x; simp
    rw [hset, measure_empty]
    exact zero_le
  let s_good : Finset ι := s.filter fun i ↦ η * μ (R i) < μ (E ∩ R i)
  let T : Finset (Set ℝ) := s_good.image R
  let G : Finset (Set ℝ) := T.filter fun J ↦ ∀ K ∈ T, J ⊆ K → K = J
  have hT_dyad : ∀ J ∈ T, ∃ ℓ a : ℤ, J = dyadicInterval1D ℓ a := fun J hJ ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hJ
    exact hR i (Finset.mem_filter.1 hi).1
  have hG_meas : ∀ J ∈ G, MeasurableSet J := fun J hJ ↦ by
    obtain ⟨ℓ, a, rfl⟩ := hT_dyad J (Finset.mem_filter.1 hJ).1
    exact measurableSet_dyadicInterval1D ℓ a
  have hG_disj : (G : Set (Set ℝ)).PairwiseDisjoint id := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hJ₁ hJ₂
    obtain ⟨ℓ₁, a₁, h1⟩ := hT_dyad J₁ hJ₁.1
    obtain ⟨ℓ₂, a₂, h2⟩ := hT_dyad J₂ hJ₂.1
    rcases dyadicInterval1D_trichotomy ℓ₁ ℓ₂ a₁ a₂ with h12 | h21 | hdisj
    · exact (hne (hJ₁.2 J₂ hJ₂.1 (h1 ▸ h2 ▸ h12)).symm).elim
    · exact (hne (hJ₂.2 J₁ hJ₁.1 (h1 ▸ h2 ▸ h21))).elim
    · exact h1 ▸ h2 ▸ hdisj
  have hG_bound : ∀ J ∈ G, μ J ≤ η⁻¹ * μ (E ∩ J) := fun J hJ ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hJ).1
    have hlt : η * μ (R i) < μ (E ∩ R i) := (Finset.mem_filter.1 hi).2
    calc μ (R i) = η⁻¹ * (η * μ (R i)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hη.ne' hηtop, one_mul]
      _ ≤ η⁻¹ * μ (E ∩ R i) := by gcongr
  have hsub : {x | η < collectionMaximalFinset μ R s (E.indicator 1) x} ⊆ ⋃ J ∈ G, J := by
    intro x hx
    rw [mem_ofPred_eq, collectionMaximalFinset_apply] at hx
    obtain ⟨i, hi⟩ := lt_iSup_iff.1 hx
    obtain ⟨his, hi_lt⟩ := lt_iSup_iff.1 hi
    have hxRi : x ∈ R i := by
      by_contra hnot
      simp [indicator_of_notMem hnot] at hi_lt
    have hint : ∫⁻ y in R i, E.indicator (1 : ℝ → ℝ≥0∞) y ∂μ = μ (E ∩ R i) := by
      rw [setLIntegral_indicator hE]; simp
    have hdiv_lt : η < μ (E ∩ R i) / μ (R i) := by
      simpa [indicator_of_mem hxRi, hint] using hi_lt
    have hlt_good : η * μ (R i) < μ (E ∩ R i) :=
      (lt_div_iff_mul_lt_of_le (measure_mono Set.inter_subset_right) hη).1 hdiv_lt
    have hi_good : i ∈ s_good := Finset.mem_filter.2 ⟨his, hlt_good⟩
    obtain ⟨K, hKT, hsubK, hmaxK⟩ :=
      exists_maximal_subset_of_finset T (Finset.mem_image.2 ⟨i, hi_good, rfl⟩)
    exact mem_iUnion₂.2 ⟨K, Finset.mem_filter.2 ⟨hKT, hmaxK⟩, hsubK hxRi⟩
  have hsum_inter : ∑ J ∈ G, μ (E ∩ J) ≤ μ E := by
    have hdisjE : (G : Set (Set ℝ)).PairwiseDisjoint fun J ↦ E ∩ J :=
      fun J₁ hJ₁ J₂ hJ₂ hne ↦
        (hG_disj hJ₁ hJ₂ hne).mono Set.inter_subset_right Set.inter_subset_right
    calc ∑ J ∈ G, μ (E ∩ J) = μ (⋃ J ∈ G, (E ∩ J)) :=
          (measure_biUnion_finset hdisjE fun J hJ ↦ hE.inter (hG_meas J hJ)).symm
      _ ≤ μ E := measure_mono (iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
  calc μ {x | η < collectionMaximalFinset μ R s (E.indicator 1) x}
      ≤ μ (⋃ J ∈ G, J) := measure_mono hsub
    _ = ∑ J ∈ G, μ J := measure_biUnion_finset hG_disj hG_meas
    _ ≤ ∑ J ∈ G, η⁻¹ * μ (E ∩ J) := Finset.sum_le_sum hG_bound
    _ = η⁻¹ * ∑ J ∈ G, μ (E ∩ J) := (Finset.mul_sum G _ _).symm
    _ ≤ η⁻¹ * μ E := by gcongr

/-- Any countable collection of 1D dyadic intervals satisfies the maximal restricted weak-type
`(η, η⁻¹)` inequality with respect to any measure `μ` on `ℝ` and any `0 < η`. -/
theorem dyadicInterval1D_hasMaximalRWT {ι : Type*} [Countable ι] (μ : Measure ℝ)
    {R : ι → Set ℝ} (hR : ∀ i, ∃ ℓ a : ℤ, R i = dyadicInterval1D ℓ a)
    {η : ℝ≥0∞} (hη : 0 < η) :
    HasMaximalRWT μ R η η⁻¹ := by
  classical
  let enc : Encodable ι := Encodable.ofCountable ι
  let F : ℕ → Finset ι := fun n ↦ (Finset.range n).biUnion fun k ↦ (enc.decode k).toFinset
  have hF_mono : Monotone F :=
    fun _ _ hmn ↦ Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hmn)
  have hF_mem : ∀ i : ι, i ∈ F (enc.encode i + 1) := fun i ↦
    Finset.mem_biUnion.2 ⟨enc.encode i, Finset.mem_range.2 (Nat.lt_succ_self _),
      by simp [enc.encodek i]⟩
  rw [hasMaximalRWT_iff]
  intro E hE
  let U : ℕ → Set ℝ := fun n ↦ {x | η < collectionMaximalFinset μ R (F n) (E.indicator 1) x}
  have hU_mono : Monotone U :=
    fun _ _ hmn _ hx ↦ lt_of_lt_of_le hx (collectionMaximalFinset_mono (hF_mono hmn) _ _)
  have hU_eq : {x | η < collectionMaximal μ R (E.indicator 1) x} = ⋃ n : ℕ, U n := by
    ext x
    simp only [U, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦
      lt_of_lt_of_le hn (collectionMaximalFinset_le_collectionMaximal μ R (F n) _ x)⟩
    rw [collectionMaximal_apply] at hx
    obtain ⟨i, hi⟩ := lt_iSup_iff.1 hx
    refine ⟨enc.encode i + 1, lt_of_lt_of_le hi ?_⟩
    rw [collectionMaximalFinset_apply]
    exact le_biSup (fun j ↦ (R j).indicator 1 x *
      ((∫⁻ y in R j, (E.indicator 1) y ∂μ) / μ (R j))) (hF_mem i)
  rw [hU_eq, hU_mono.measure_iUnion]
  exact iSup_le fun n ↦
    (hasMaximalRWTFinset_iff _ _ _ _ _).1
      (dyadicInterval1D_hasMaximalRWTFinset μ (fun i _ ↦ hR i) hη) E hE

/-- In dimension `1`, any finite collection of dyadic rectangles satisfies the maximal restricted
weak-type `(η, η⁻¹)` inequality with respect to any measure `μ` on `Fin 1 → ℝ` and any `0 < η`. -/
theorem dyadicRectangle_one_hasMaximalRWTFinset {ι : Type*} (μ : Measure (Fin 1 → ℝ))
    {R : ι → Set (Fin 1 → ℝ)} {s : Finset ι} (hR : ∀ i ∈ s, IsDyadicRectangle (R i))
    {η : ℝ≥0∞} (hη : 0 < η) :
    HasMaximalRWTFinset μ R s η η⁻¹ := by
  classical
  let π : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let σ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t
  have hπ_meas : Measurable π := measurable_pi_apply 0
  have hσ_meas : Measurable σ := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hσπ : ∀ x : Fin 1 → ℝ, σ (π x) = x :=
    fun x ↦ funext fun k ↦ congrArg x (Fin.eq_zero k).symm
  have hRa : ∀ i ∈ s, ∃ ℓ a : Fin 1 → ℤ, R i = dyadicRectangle ℓ a :=
    fun i hi ↦ (isDyadicRectangle_iff _).1 (hR i hi)
  let I : ι → Set ℝ := fun i ↦
    if hi : i ∈ s then
      dyadicInterval1D ((hRa i hi).choose 0) ((hRa i hi).choose_spec.choose 0)
    else ∅
  have hI_dyad : ∀ i ∈ s, ∃ ℓ a : ℤ, I i = dyadicInterval1D ℓ a := fun i hi ↦
    ⟨(hRa i hi).choose 0, (hRa i hi).choose_spec.choose 0, by simp [I, hi]⟩
  have hI_pre : ∀ i ∈ s, R i = π ⁻¹' (I i) := fun i hi ↦ by
    have hEq := (hRa i hi).choose_spec.choose_spec
    ext x
    rw [hEq, mem_dyadicRectangle, mem_preimage]
    simp only [I, hi, ↓reduceDIte, π]
    exact ⟨fun h ↦ h 0, fun h k ↦ (Fin.eq_zero k).symm ▸ h⟩
  let ν : Measure ℝ := μ.map π
  have hrwt_ν : HasMaximalRWTFinset ν I s η η⁻¹ := dyadicInterval1D_hasMaximalRWTFinset ν hI_dyad hη
  rw [hasMaximalRWTFinset_iff]
  intro E hE
  by_cases hηtop : η = ⊤
  · subst hηtop
    have hset : {x | (⊤ : ℝ≥0∞) < collectionMaximalFinset μ R s (E.indicator 1) x} = ∅ := by
      ext x; simp
    rw [hset, measure_empty]
    exact zero_le
  let F : Set ℝ := σ ⁻¹' E
  have hF_meas : MeasurableSet F := hE.preimage hσ_meas
  have hF_pre : π ⁻¹' F = E := by
    ext x; simp [F, hσπ x]
  have hν_F : ν F = μ E := by
    rw [Measure.map_apply hπ_meas hF_meas, hF_pre]
  have hterm_eq : ∀ i ∈ s,
      (∫⁻ y in R i, E.indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) y ∂μ) / μ (R i) =
        (∫⁻ z in I i, F.indicator (1 : ℝ → ℝ≥0∞) z ∂ν) / ν (I i) := fun i hi ↦ by
    have hIi_meas : MeasurableSet (I i) := by
      obtain ⟨ℓ, a, hIa⟩ := hI_dyad i hi
      rw [hIa]
      exact measurableSet_dyadicInterval1D ℓ a
    have hnum_μ : ∫⁻ y in R i, E.indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) y ∂μ = μ (E ∩ R i) := by
      rw [setLIntegral_indicator hE]; simp
    have hnum_ν : ∫⁻ z in I i, F.indicator (1 : ℝ → ℝ≥0∞) z ∂ν = ν (F ∩ I i) := by
      rw [setLIntegral_indicator hF_meas]; simp
    have hinter : π ⁻¹' (F ∩ I i) = E ∩ R i := by
      rw [preimage_inter, hF_pre, ← hI_pre i hi]
    rw [hnum_μ, hnum_ν, Measure.map_apply hπ_meas (hF_meas.inter hIi_meas), hinter,
      Measure.map_apply hπ_meas hIi_meas, ← hI_pre i hi]
  let A_set : Set ℝ := {z | η < collectionMaximalFinset ν I s (F.indicator 1) z}
  have hA_eq : A_set = ⋃ i ∈ s,
      if η < (∫⁻ z in I i, F.indicator (1 : ℝ → ℝ≥0∞) z ∂ν) / ν (I i) then I i else ∅ := by
    ext z
    simp only [A_set, mem_ofPred_eq, collectionMaximalFinset_apply, mem_iUnion]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := lt_iSup_iff.1 hz
      obtain ⟨his, hi_lt⟩ := lt_iSup_iff.1 hi
      have hzIi : z ∈ I i := by
        by_contra hnot
        simp [indicator_of_notMem hnot] at hi_lt
      have hdiv : η < (∫⁻ w in I i, F.indicator (1 : ℝ → ℝ≥0∞) w ∂ν) / ν (I i) := by
        simpa [indicator_of_mem hzIi] using hi_lt
      exact ⟨i, his, by simp [hdiv, hzIi]⟩
    · rintro ⟨i, his, hz⟩
      split_ifs at hz with hdiv
      · refine lt_iSup_iff.2 ⟨i, lt_iSup_iff.2 ⟨his, ?_⟩⟩
        simpa [indicator_of_mem hz] using hdiv
      · exact False.elim hz
  have hA_meas : MeasurableSet A_set := by
    rw [hA_eq]
    refine MeasurableSet.biUnion s.countable_toSet fun i hi ↦ ?_
    split_ifs
    · obtain ⟨ℓ, a, hIa⟩ := hI_dyad i hi
      rw [hIa]
      exact measurableSet_dyadicInterval1D ℓ a
    · exact MeasurableSet.empty
  have hpre_A : {x | η < collectionMaximalFinset μ R s (E.indicator 1) x} = π ⁻¹' A_set := by
    ext x
    simp only [A_set, mem_preimage, mem_ofPred_eq, collectionMaximalFinset_apply]
    have hcm : (⨆ i ∈ s, (R i).indicator 1 x *
        ((∫⁻ y in R i, E.indicator 1 y ∂μ) / μ (R i))) =
        ⨆ i ∈ s, (I i).indicator 1 (π x) *
          ((∫⁻ z in I i, F.indicator 1 z ∂ν) / ν (I i)) := by
      refine iSup_congr fun i ↦ iSup_congr fun hi ↦ ?_
      have hind : (R i).indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) x =
          (I i).indicator (1 : ℝ → ℝ≥0∞) (π x) := by
        by_cases hx : x ∈ R i
        · have hx' : π x ∈ I i := by rwa [hI_pre i hi, mem_preimage] at hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx' : π x ∉ I i := by rwa [hI_pre i hi, mem_preimage] at hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      rw [hind, hterm_eq i hi]
    rw [hcm]
  calc μ {x | η < collectionMaximalFinset μ R s (E.indicator 1) x}
      = μ (π ⁻¹' A_set) := by rw [hpre_A]
    _ = ν A_set := (Measure.map_apply hπ_meas hA_meas).symm
    _ ≤ η⁻¹ * ν F := (hasMaximalRWTFinset_iff _ _ _ _ _).1 hrwt_ν F hF_meas
    _ = η⁻¹ * μ E := by rw [hν_F]

end OneDimDyadicMaximal

section DimensionErrataCounterexamples

private lemma carlesonConst_subtype_le_carlesonConstFinset {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (R : ι → Set α) (s : Finset ι) {p : ι → Prop} [DecidablePred p]
    (hp : ∀ i, p i → i ∈ s) :
    carlesonConst μ (fun k : {i : ι // p i} ↦ R k.1) ≤
      carlesonConstFinset μ R (s.filter p) := by
  classical
  rw [carlesonConst_def]
  refine iSup_le fun F ↦ ?_
  let F' : Finset ι := F.image Subtype.val
  have hF's : F' ⊆ s.filter p := fun i hi ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_filter.2 ⟨hp k.1 k.2, k.2⟩
  have hnum : ∑ k ∈ F, μ (R k.1) = ∑ i ∈ F', μ (R i) :=
    (Finset.sum_image (f := fun i ↦ μ (R i)) fun _ _ _ _ hab ↦ Subtype.ext hab).symm
  have hsh : shadow (fun k : {i : ι // p i} ↦ R k.1) (F : Set {i : ι // p i}) =
      shadow R (F' : Set ι) := by
    ext x
    simp only [mem_shadow, Finset.mem_coe, F', Finset.mem_image]
    exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k.1, ⟨k, hk, rfl⟩, hxk⟩,
      fun ⟨_, ⟨k, hk, rfl⟩, hxk⟩ ↦ ⟨k, hk, hxk⟩⟩
  have havg : avgHeight μ (fun k : {i : ι // p i} ↦ R k.1) F = avgHeight μ R F' := by
    rw [avgHeight_def, avgHeight_def, hnum, hsh]
  rw [havg]
  exact avgHeight_le_carlesonConstFinset hF's

/-- Disproof of the unrestricted dimension statement at `snippet.tex:780-784` when `d = 1`:
for every Borel measure `μ` on `ℝ^1`, any finite collection of dyadic rectangles with Carleson
constant at most `Λ = 10` can be partitioned into `N = 81` subcollections each having Carleson
constant at most `4 < 10 / 2`. -/
theorem errata_dyadic_rectangle_d1_false :
    ¬ ∃ μ : Measure (Fin 1 → ℝ), ∀ N Λ : ℕ, 1 ≤ N → 2 ≤ Λ →
      ∃ M : ℕ, 1 ≤ M ∧ ∃ R : Fin M → Set (Fin 1 → ℝ),
        (∀ m, IsDyadicRectangle (R m)) ∧ (∀ m, μ (R m) ≠ ⊤) ∧
        carlesonConst μ R ≤ (Λ : ℝ≥0∞) ∧
        ∀ c : Fin M → Fin N,
          ∃ i : Fin N, ((Λ : ℝ≥0∞) / 2) ≤
            carlesonConst μ (fun k : {m : Fin M // c m = i} ↦ R k.1) := by
  classical
  rintro ⟨μ, h⟩
  obtain ⟨M, _, R, hrect, hfin, hcar, hpart⟩ := h 81 10 (by omega) (by omega)
  have hR_meas : ∀ m ∈ (Finset.univ : Finset (Fin M)), MeasurableSet (R m) :=
    fun m _ ↦ (hrect m).measurableSet
  have hrwt : HasMaximalRWTFinset μ R Finset.univ 2⁻¹ 2 := by
    simpa only [inv_inv] using
      dyadicRectangle_one_hasMaximalRWTFinset μ (fun m _ ↦ hrect m) (by norm_num : (0 : ℝ≥0∞) < 2⁻¹)
  have h1sub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
  have h2_eq : (2⁻¹ : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ * 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
  have h1sub4 : (2⁻¹ : ℝ≥0∞) - 1 / 4 = 1 / 4 := by
    rw [one_div]
    refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
    rw [← two_mul, mul_comm 2, h2_eq]
  have hγ0 : (0 : ℝ≥0∞) < 1 / 4 := by norm_num
  have hγ : (1 / 4 : ℝ≥0∞) < 1 - 2⁻¹ := by
    rw [h1sub, one_div]
    exact ENNReal.inv_lt_inv.2 (by norm_num)
  obtain ⟨N', _, hN'_le, c', hc'⟩ :=
    split_theorem_finset hR_meas (fun m _ ↦ hfin m) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hrwt hγ0 hγ
  have hratio_eq : (2 * 2 * (1 - (2⁻¹ : ℝ≥0∞)) / (1 - 2⁻¹ - 1 / 4)) = 8 := by
    rw [h1sub, h1sub4]
    calc 2 * 2 * (2⁻¹ : ℝ≥0∞) / (1 / 4 : ℝ≥0∞)
        = 2 * (2 * 2⁻¹) * 4 := by rw [one_div, div_eq_mul_inv, inv_inv, mul_assoc 2 2]
      _ = 2 * 1 * 4 := by rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
      _ = 8 := by norm_num
  have hN'_le_81 : N' ≤ 81 := by
    have hle : (N' : ℝ≥0∞) ≤ (81 : ℕ) := by
      calc (N' : ℝ≥0∞)
          ≤ 1 + (2 * 2 * (1 - (2⁻¹ : ℝ≥0∞)) / (1 - 2⁻¹ - 1 / 4)) *
              carlesonConstFinset μ R Finset.univ := hN'_le
        _ = 1 + 8 * carlesonConst μ R := by rw [hratio_eq, carlesonConstFinset_univ]
        _ ≤ 1 + 8 * (10 : ℝ≥0∞) := by gcongr; simpa using hcar
        _ = (81 : ℕ) := by norm_num
    exact Nat.cast_le.1 hle
  let c : Fin M → Fin 81 := fun m ↦ Fin.castLE hN'_le_81 (c' m)
  obtain ⟨i, hi_lb⟩ := hpart c
  have hcar_sub_le : carlesonConst μ (fun k : {m : Fin M // c m = i} ↦ R k.1) ≤ 4 := by
    by_cases hi : i.1 < N'
    · let b : Fin N' := ⟨i.1, hi⟩
      have hflt_eq : (Finset.univ.filter fun m : Fin M ↦ c m = i) =
          (Finset.univ.filter fun m : Fin M ↦ c' m = b) := by
        ext m
        simp [c, b, Fin.ext_iff]
      have hsp : IsSparseFinset μ R (Finset.univ.filter fun m : Fin M ↦ c m = i) (1 / 4) := by
        rw [hflt_eq]; exact (hc' b).1
      have hfin_le := carlesonConstFinset_le_inv_of_isSparseFinset
        (fun m _ ↦ (hrect m).measurableSet) (fun m _ ↦ hfin m) hγ0.ne' (by norm_num) hsp
      have hinv4 : ((1 / 4 : ℝ≥0∞))⁻¹ = 4 := by rw [one_div, inv_inv]
      calc carlesonConst μ (fun k : {m : Fin M // c m = i} ↦ R k.1)
          ≤ carlesonConstFinset μ R (Finset.univ.filter fun m : Fin M ↦ c m = i) :=
            carlesonConst_subtype_le_carlesonConstFinset μ R Finset.univ fun _ _ ↦ Finset.mem_univ _
        _ ≤ 4 := hinv4 ▸ hfin_le
    · have hempty : IsEmpty {m : Fin M // c m = i} := ⟨fun k ↦ by
        have hk : (c k.1).1 = i.1 := congrArg Fin.val k.2
        have hlt : (c' k.1).1 < N' := (c' k.1).2
        have hk' : (c k.1).1 = (c' k.1).1 := rfl
        omega⟩
      have h0 : carlesonConst μ (fun k : {m : Fin M // c m = i} ↦ R k.1) = 0 := by
        rw [carlesonConst_def]
        exact le_antisymm (iSup_le fun F ↦ by
          have hFe : F = ∅ := Finset.eq_empty_of_forall_notMem fun k _ ↦ hempty.false k
          subst hFe; simp) zero_le
      rw [h0]; exact zero_le
  have h5_le_4 : (5 : ℝ≥0∞) ≤ 4 := by
    have h10 : ((10 : ℕ) : ℝ≥0∞) / 2 = 5 := by
      rw [ENNReal.div_eq_inv_mul, show ((10 : ℕ) : ℝ≥0∞) = 2 * 5 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
    exact h10 ▸ hi_lb.trans hcar_sub_le
  have h4_lt_5 : (4 : ℝ≥0∞) < 5 := by norm_num
  exact h4_lt_5.not_ge h5_le_4

/-- Disproof of the unrestricted dimension statement at `snippet.tex:780-784` when `d = 0`:
for `N = 3` and `Λ = 3`, every dyadic rectangle in `ℝ^0` equals `Set.univ`, so `carlesonConst ≤ 3`
forces either `μ Set.univ = 0` or `M ≤ 3`, allowing an injective partition into `3` subcollections
of size `≤ 1` and Carleson constant `≤ 1 < 3 / 2`. -/
theorem errata_dyadic_rectangle_d0_false :
    ¬ ∃ μ : Measure (Fin 0 → ℝ), ∀ N Λ : ℕ, 1 ≤ N → 2 ≤ Λ →
      ∃ M : ℕ, 1 ≤ M ∧ ∃ R : Fin M → Set (Fin 0 → ℝ),
        (∀ m, IsDyadicRectangle (R m)) ∧ (∀ m, μ (R m) ≠ ⊤) ∧
        carlesonConst μ R ≤ (Λ : ℝ≥0∞) ∧
        ∀ c : Fin M → Fin N,
          ∃ i : Fin N, ((Λ : ℝ≥0∞) / 2) ≤
            carlesonConst μ (fun k : {m : Fin M // c m = i} ↦ R k.1) := by
  classical
  rintro ⟨μ, h⟩
  obtain ⟨M, hM, R, hrect, hfin, hcar, hpart⟩ := h 3 3 (by omega) (by omega)
  have hRuniv : ∀ m : Fin M, R m = Set.univ := fun m ↦ by
    obtain ⟨ℓ, a, hEq⟩ := (isDyadicRectangle_iff _).1 (hrect m)
    ext x
    simp only [hEq, mem_dyadicRectangle, mem_univ, iff_true]
    intro k
    exact k.elim0
  have hμ_top : μ Set.univ ≠ ⊤ := by
    have hm0 := hfin ⟨0, hM⟩
    rwa [hRuniv ⟨0, hM⟩] at hm0
  by_cases hμ0 : μ Set.univ = 0
  · let c : Fin M → Fin 3 := fun _ ↦ 0
    obtain ⟨i, hi_lb⟩ := hpart c
    have hzero : carlesonConst μ (fun k : {m : Fin M // c m = i} ↦ R k.1) = 0 := by
      rw [carlesonConst_def]
      refine le_antisymm (iSup_le fun F ↦ ?_) zero_le
      have hnum0 : ∑ k ∈ F, μ (R k.1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hRuniv k.1, hμ0]
      simp [avgHeight_def, hnum0]
    rw [hzero] at hi_lb
    have hpos : (0 : ℝ≥0∞) < ((3 : ℕ) : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (by norm_num) (by norm_num)
    exact hpos.not_ge hi_lb
  · have hM_le_3 : M ≤ 3 := by
      have havg : avgHeight μ R Finset.univ = (M : ℝ≥0∞) := by
        have hnum : ∑ m : Fin M, μ (R m) = (M : ℝ≥0∞) * μ Set.univ := by
          simp_rw [hRuniv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsh : shadow R (Finset.univ : Finset (Fin M)) = Set.univ := by
          ext x
          simp only [mem_shadow, Finset.mem_coe, Finset.mem_univ, true_and, hRuniv, mem_univ,
            iff_true]
          exact ⟨⟨0, hM⟩, trivial⟩
        rw [avgHeight_def, hnum, hsh, ENNReal.mul_div_cancel_right hμ0 hμ_top]
      have hM_enn : (M : ℝ≥0∞) ≤ (3 : ℕ) :=
        havg ▸ (avgHeight_le_carlesonConst μ R Finset.univ).trans hcar
      exact Nat.cast_le.1 hM_enn
    let c : Fin M → Fin 3 := fun m ↦ ⟨m.1, lt_of_lt_of_le m.2 hM_le_3⟩
    obtain ⟨i, hi_lb⟩ := hpart c
    have hsub : Subsingleton {m : Fin M // c m = i} := ⟨fun a b ↦ by
      have ha : a.1.1 = i.1 := congrArg Fin.val a.2
      have hb : b.1.1 = i.1 := congrArg Fin.val b.2
      exact Subtype.ext (Fin.ext (ha.trans hb.symm))⟩
    have hle1 : carlesonConst μ (fun k : {m : Fin M // c m = i} ↦ R k.1) ≤ 1 := by
      rw [carlesonConst_def]
      refine iSup_le fun F ↦ avgHeight_le_card.trans ?_
      have hcard : F.card ≤ 1 :=
        F.card_le_univ.trans (Fintype.card_le_one_iff_subsingleton.2 hsub)
      exact_mod_cast hcard
    have h3_le_2 : ((3 : ℕ) : ℝ≥0∞) ≤ 2 := by
      have hdiv : ((3 : ℕ) : ℝ≥0∞) / 2 ≤ 1 := hi_lb.trans hle1
      rw [ENNReal.div_le_iff (by norm_num) ENNReal.ofNat_ne_top, one_mul] at hdiv
      exact hdiv
    have h2_lt_3 : (2 : ℝ≥0∞) < ((3 : ℕ) : ℝ≥0∞) := by norm_num
    exact h2_lt_3.not_ge h3_le_2

end DimensionErrataCounterexamples

section Nonvacuity

/-- Concrete non-trivial dyadic triple `{[0, 1), [0, 1/2), [1/2, 1)}` on `ℝ`. -/
def dyadicTriple : Fin 3 → Set ℝ
  | ⟨0, _⟩ => dyadicInterval1D 0 0
  | ⟨1, _⟩ => dyadicInterval1D 1 0
  | ⟨2, _⟩ => dyadicInterval1D 1 1

theorem dyadicTriple_def (i : Fin 3) :
    dyadicTriple i = match i with
      | ⟨0, _⟩ => dyadicInterval1D 0 0
      | ⟨1, _⟩ => dyadicInterval1D 1 0
      | ⟨2, _⟩ => dyadicInterval1D 1 1 := by
  fin_cases i <;> rfl

theorem dyadicTriple_isDyadic (i : Fin 3) :
    ∃ ℓ a : ℤ, dyadicTriple i = dyadicInterval1D ℓ a := by
  fin_cases i
  · exact ⟨0, 0, rfl⟩
  · exact ⟨1, 0, rfl⟩
  · exact ⟨1, 1, rfl⟩

@[measurability]
theorem dyadicTriple_measurable (i : Fin 3) : MeasurableSet (dyadicTriple i) := by
  obtain ⟨ℓ, a, h⟩ := dyadicTriple_isDyadic i
  rw [h]
  exact measurableSet_dyadicInterval1D ℓ a

@[simp]
theorem dyadicTriple_zero : dyadicTriple 0 = Set.Ico (0 : ℝ) 1 := by
  simp [dyadicTriple, dyadicInterval1D_def]

@[simp]
theorem dyadicTriple_one : dyadicTriple 1 = Set.Ico (0 : ℝ) (1 / 2) := by
  simp only [dyadicTriple, dyadicInterval1D_def, Int.cast_zero, zero_mul, zero_add, one_mul]
  norm_num

@[simp]
theorem dyadicTriple_two : dyadicTriple 2 = Set.Ico (1 / 2 : ℝ) 1 := by
  simp only [dyadicTriple, dyadicInterval1D_def, Int.cast_one, one_mul]
  norm_num

theorem volume_dyadicTriple_zero : volume (dyadicTriple 0) = 1 := by
  rw [dyadicTriple_zero, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

theorem volume_dyadicTriple_one : volume (dyadicTriple 1) = 2⁻¹ := by
  rw [dyadicTriple_one, Real.volume_Ico, sub_zero, one_div,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem volume_dyadicTriple_two : volume (dyadicTriple 2) = 2⁻¹ := by
  rw [dyadicTriple_two, Real.volume_Ico, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

private lemma dyadicTriple_subset_Ico (i : Fin 3) : dyadicTriple i ⊆ Set.Ico (0 : ℝ) 1 := by
  fin_cases i
  · change dyadicTriple 0 ⊆ _; rw [dyadicTriple_zero]
  · change dyadicTriple 1 ⊆ _; rw [dyadicTriple_one]; exact Set.Ico_subset_Ico_right (by norm_num)
  · change dyadicTriple 2 ⊆ _; rw [dyadicTriple_two]; exact Set.Ico_subset_Ico_left (by norm_num)

private lemma dyadicTriple_disjoint_one_two : Disjoint (dyadicTriple 1) (dyadicTriple 2) := by
  rw [dyadicTriple_one, dyadicTriple_two, Set.disjoint_left]
  intro x h1 h2
  linarith [h1.2, h2.1]

theorem dyadicTriple_carlesonConstFinset :
    carlesonConstFinset volume dyadicTriple Finset.univ = 2 := by
  refine le_antisymm ?_ ?_
  · rw [carlesonConstFinset_le_iff fun i _ ↦ by
      fin_cases i
      · change volume (dyadicTriple 0) ≠ ⊤; rw [volume_dyadicTriple_zero]; simp
      · change volume (dyadicTriple 1) ≠ ⊤; rw [volume_dyadicTriple_one]; simp
      · change volume (dyadicTriple 2) ≠ ⊤; rw [volume_dyadicTriple_two]; simp]
    intro F _
    by_cases h0 : (0 : Fin 3) ∈ F
    · have hsh_eq : shadow dyadicTriple (F : Set (Fin 3)) = Set.Ico (0 : ℝ) 1 := by
        rw [shadow_def]
        refine Subset.antisymm (iUnion₂_subset fun i _ ↦ dyadicTriple_subset_Ico i) ?_
        rw [← dyadicTriple_zero]
        exact Set.subset_biUnion_of_mem h0
      have hsum_le : ∑ i ∈ F, volume (dyadicTriple i) ≤ 2 := by
        calc ∑ i ∈ F, volume (dyadicTriple i)
            ≤ ∑ i : Fin 3, volume (dyadicTriple i) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ F)
          _ = volume (dyadicTriple 0) + volume (dyadicTriple 1) + volume (dyadicTriple 2) := by
              rw [Fin.sum_univ_three, add_assoc]
          _ = 2 := by
              rw [volume_dyadicTriple_zero, volume_dyadicTriple_one, volume_dyadicTriple_two,
                add_assoc, ENNReal.inv_two_add_inv_two, one_add_one_eq_two]
      rw [hsh_eq, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]
      exact hsum_le
    · have hF_disj : (F : Set (Fin 3)).PairwiseDisjoint dyadicTriple := by
        intro a ha b hb hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact False.elim (h0 ha)
        · exact False.elim (h0 ha)
        · exact False.elim (h0 hb)
        · exact (hab rfl).elim
        · exact dyadicTriple_disjoint_one_two
        · exact False.elim (h0 hb)
        · exact dyadicTriple_disjoint_one_two.symm
        · exact (hab rfl).elim
      have heq :
          ∑ i ∈ F, volume (dyadicTriple i) = volume (shadow dyadicTriple (F : Set (Fin 3))) := by
        rw [shadow_def]
        exact (measure_biUnion_finset hF_disj fun i _ ↦ dyadicTriple_measurable i).symm
      rw [heq]
      exact le_mul_of_one_le_left zero_le one_le_two
  · have hsh_univ : shadow dyadicTriple ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) =
        Set.Ico (0 : ℝ) 1 := by
      rw [shadow_def]
      refine Subset.antisymm (iUnion₂_subset fun i _ ↦ dyadicTriple_subset_Ico i) ?_
      rw [← dyadicTriple_zero]
      exact Set.subset_biUnion_of_mem (Finset.mem_univ (0 : Fin 3))
    have havg : avgHeight volume dyadicTriple Finset.univ = 2 := by
      rw [avgHeight_def, hsh_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, div_one,
        Fin.sum_univ_three, volume_dyadicTriple_zero, volume_dyadicTriple_one,
        volume_dyadicTriple_two, add_assoc, ENNReal.inv_two_add_inv_two, one_add_one_eq_two]
    exact havg ▸ avgHeight_le_carlesonConstFinset Subset.rfl

private lemma half_lt_one_sub_quarter : (2⁻¹ : ℝ≥0∞) < 1 - 1 / 4 := by
  have h34 : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
    refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hhalf_eq : (2⁻¹ : ℝ≥0∞) = 2 / 4 := by
    rw [ENNReal.div_eq_inv_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
  rw [h34, hhalf_eq, div_eq_mul_inv, div_eq_mul_inv]
  exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity and intended-domain joint satisfiability on `{[0, 1), [0, 1/2), [1/2, 1)}`
under `volume` on `ℝ`, verifying every hypothesis of `general_correctness`, `maximal_coro`,
`weaktype11`, `split_theorem_finset`, `p1_decomposition_finset`, and
`split_theorem_intro_finset`. -/
theorem nonvacuity_dyadic_unit_interval_triple :
    carlesonConstFinset volume dyadicTriple Finset.univ = 2 ∧
      HasMaximalRWTFinset volume dyadicTriple Finset.univ (1 / 2) 2 ∧
      HasMaximalRWTFinset volume dyadicTriple Finset.univ (1 / 4) 4 ∧
      (approxCarlesonConst volume dyadicTriple Finset.univ ≤
          carlesonConstFinset volume dyadicTriple Finset.univ ∧
        carlesonConstFinset volume dyadicTriple Finset.univ ≤
          4 * approxCarlesonConst volume dyadicTriple Finset.univ *
            ENNReal.ofReal (Real.log (Real.exp 1 +
              (approxCarlesonConst volume dyadicTriple Finset.univ).toReal))) ∧
      (approxCarlesonImprovedConst volume dyadicTriple Finset.univ (1 / 4) ≤
          carlesonConstFinset volume dyadicTriple Finset.univ ∧
        carlesonConstFinset volume dyadicTriple Finset.univ ≤
          2 * (1 - (1 / 4 : ℝ≥0∞))⁻¹ *
            maximalRWTConstFinset volume dyadicTriple Finset.univ (1 / 4) *
            approxCarlesonImprovedConst volume dyadicTriple Finset.univ (1 / 4)) ∧
      carlesonConstFinset volume dyadicTriple Finset.univ ≤
        2 * (1 - (1 / 4 : ℝ≥0∞))⁻¹ * 4 *
          (⨆ F ∈ (Finset.univ : Finset (Fin 3)).powerset,
            weakL1HeightRatio volume dyadicTriple F) ∧
      (∃ N : ℕ, 1 ≤ N ∧
        (N : ℝ≥0∞) ≤
          1 + (2 * 4 * (1 - (1 / 4 : ℝ≥0∞)) / (1 - 1 / 4 - 1 / 2)) *
            carlesonConstFinset volume dyadicTriple Finset.univ ∧
        ∃ c : Fin 3 → Fin N, ∀ b : Fin N,
          IsSparseFinset volume dyadicTriple (Finset.univ.filter fun i ↦ c i = b) (1 / 2) ∧
          (1 / 2 : ℝ≥0∞) ≤
            sparseConstFinset volume dyadicTriple (Finset.univ.filter fun i ↦ c i = b)) ∧
      (∃ N : ℕ, 1 ≤ N ∧
        (N : ℝ≥0∞) ≤
          1 + (2 * 4 * (1 - (1 / 4 : ℝ≥0∞)) / (1 - 1 / 4 - 2⁻¹)) *
            carlesonConstFinset volume dyadicTriple Finset.univ ∧
        ∃ B : Fin N → List (Fin 3),
          (∀ b, (∀ i ∈ B b, i ∈ (Finset.univ : Finset (Fin 3))) ∧
            IsP1List volume dyadicTriple (B b)) ∧
          (∀ i ∈ (Finset.univ : Finset (Fin 3)), ∃! b : Fin N, i ∈ B b)) ∧
      (∃ N : ℕ, 1 ≤ N ∧
        (N : ℝ≥0∞) ≤ 1 + 4 * 4 * carlesonConstFinset volume dyadicTriple Finset.univ ∧
        ∃ c : Fin 3 → Fin N, ∀ b : Fin N,
          carlesonConstFinset volume dyadicTriple (Finset.univ.filter fun i ↦ c i = b) ≤
            2 * (1 - (1 / 4 : ℝ≥0∞))⁻¹) := by
  have hR : ∀ i ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (dyadicTriple i) :=
    fun i _ ↦ dyadicTriple_measurable i
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin 3)), volume (dyadicTriple i) ≠ ⊤ := fun i _ ↦ by
    fin_cases i
    · change volume (dyadicTriple 0) ≠ ⊤; rw [volume_dyadicTriple_zero]; simp
    · change volume (dyadicTriple 1) ≠ ⊤; rw [volume_dyadicTriple_one]; simp
    · change volume (dyadicTriple 2) ≠ ⊤; rw [volume_dyadicTriple_two]; simp
  have hpos : ∃ i ∈ (Finset.univ : Finset (Fin 3)), 0 < volume (dyadicTriple i) :=
    ⟨0, Finset.mem_univ 0, by rw [volume_dyadicTriple_zero]; simp⟩
  have hrwt2 : HasMaximalRWTFinset volume dyadicTriple Finset.univ (1 / 2) 2 := by
    simpa only [one_div, inv_inv] using
      dyadicInterval1D_hasMaximalRWTFinset volume (fun i _ ↦ dyadicTriple_isDyadic i)
        (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
  have hrwt4 : HasMaximalRWTFinset volume dyadicTriple Finset.univ (1 / 4) 4 := by
    simpa only [one_div, inv_inv] using
      dyadicInterval1D_hasMaximalRWTFinset volume (fun i _ ↦ dyadicTriple_isDyadic i)
        (by norm_num : (0 : ℝ≥0∞) < 1 / 4)
  have hM_opt : maximalRWTConstFinset volume dyadicTriple Finset.univ (1 / 4) ≠ ⊤ :=
    (lt_of_le_of_lt (maximalRWTConstFinset_le hrwt4) (by norm_num : (4 : ℝ≥0∞) < ⊤)).ne
  have hη1 : (1 / 4 : ℝ≥0∞) < 1 := by
    rw [one_div]
    exact ENNReal.inv_lt_one.2 (by norm_num)
  have hγ_lt : (1 / 2 : ℝ≥0∞) < 1 - 1 / 4 := by simpa only [one_div] using half_lt_one_sub_quarter
  refine ⟨dyadicTriple_carlesonConstFinset, hrwt2, hrwt4,
    general_correctness hR hfin hpos,
    maximal_coro hη1 hR hfin hM_opt hpos,
    weaktype11 hη1 (by norm_num) hR hfin hrwt4,
    split_theorem_finset hR hfin (by norm_num) hrwt4 (by norm_num) hγ_lt,
    p1_decomposition_finset hR hfin (by norm_num) hrwt4 half_lt_one_sub_quarter,
    split_theorem_intro_finset hη1 hR hfin (by norm_num) hrwt4⟩

/-- Countable nested dyadic family `I_n = [0, 2^{-n})` on `ℝ` (`n : ℕ`). -/
def dyadicNested (n : ℕ) : Set ℝ := dyadicInterval1D (n : ℤ) 0

theorem dyadicNested_def (n : ℕ) : dyadicNested n = dyadicInterval1D (n : ℤ) 0 := by rfl

@[measurability]
theorem dyadicNested_measurable (n : ℕ) : MeasurableSet (dyadicNested n) := by
  rw [dyadicNested_def]
  exact measurableSet_dyadicInterval1D (n : ℤ) 0

theorem dyadicNested_eq_Ico (n : ℕ) :
    dyadicNested n = Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-(n : ℤ))) := by
  simp [dyadicNested, dyadicInterval1D_def]

theorem volume_dyadicNested (n : ℕ) : volume (dyadicNested n) = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [dyadicNested, volume_dyadicInterval1D, zpow_neg, zpow_natCast, ← inv_pow,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

private lemma sum_inv_two_pow_add_eq_two (L : ℕ) :
    ∑ k ∈ Finset.range L, (2⁻¹ : ℝ≥0∞) ^ k + (2⁻¹ : ℝ≥0∞) ^ L * 2 = 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have htail : (2⁻¹ : ℝ≥0∞) ^ L + (2⁻¹ : ℝ≥0∞) ^ (L + 1) * 2 = (2⁻¹ : ℝ≥0∞) ^ L * 2 := by
      rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one,
        ← two_mul, mul_comm 2]
    rw [htail, ih]

theorem dyadicNested_carlesonConst_le : carlesonConst volume dyadicNested ≤ 2 := by
  have hfin : ∀ n : ℕ, volume (dyadicNested n) ≠ ⊤ := fun n ↦ by
    rw [volume_dyadicNested]
    exact ENNReal.pow_ne_top (by norm_num)
  rw [carlesonConst_le_iff hfin]
  intro F
  by_cases hF : F.Nonempty
  · set m : ℕ := F.min' hF
    set M : ℕ := F.sup id
    have hm_le : ∀ n ∈ F, m ≤ n := fun n hn ↦ F.min'_le n hn
    have hsub_m : ∀ n ∈ F, dyadicNested n ⊆ dyadicNested m := fun n hn ↦ by
      have hmn : m ≤ n := hm_le n hn
      rw [dyadicNested_eq_Ico, dyadicNested_eq_Ico]
      exact Set.Ico_subset_Ico_right (zpow_le_zpow_right₀ one_le_two (by omega))
    have hsh_eq : shadow dyadicNested (F : Set ℕ) = dyadicNested m := by
      rw [shadow_def]
      refine Subset.antisymm (iUnion₂_subset fun n hn ↦ hsub_m n hn) ?_
      exact Set.subset_biUnion_of_mem (F.min'_mem hF)
    have hF_sub : F ⊆ Finset.Ico m (M + 1) := fun n hn ↦
      Finset.mem_Ico.2 ⟨hm_le n hn, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
    have hsum_range : ∑ k ∈ Finset.range (M + 1 - m), (2⁻¹ : ℝ≥0∞) ^ k ≤ 2 :=
      le_self_add.trans_eq (sum_inv_two_pow_add_eq_two (M + 1 - m))
    calc ∑ n ∈ F, volume (dyadicNested n)
        = ∑ n ∈ F, (2⁻¹ : ℝ≥0∞) ^ n := Finset.sum_congr rfl fun n _ ↦ volume_dyadicNested n
      _ ≤ ∑ n ∈ Finset.Ico m (M + 1), (2⁻¹ : ℝ≥0∞) ^ n := Finset.sum_le_sum_of_subset hF_sub
      _ = ∑ k ∈ Finset.range (M + 1 - m), (2⁻¹ : ℝ≥0∞) ^ (m + k) := by
          rw [Finset.sum_Ico_eq_sum_range]
      _ = (2⁻¹ : ℝ≥0∞) ^ m * ∑ k ∈ Finset.range (M + 1 - m), (2⁻¹ : ℝ≥0∞) ^ k := by
          simp_rw [pow_add, Finset.mul_sum]
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ m * 2 := by gcongr
      _ = 2 * volume (shadow dyadicNested (F : Set ℕ)) := by
          rw [hsh_eq, volume_dyadicNested, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    simp

theorem dyadicNested_carlesonConst_ge : (3 / 2 : ℝ≥0∞) ≤ carlesonConst volume dyadicNested := by
  let F : Finset ℕ := {0, 1}
  have hsh : shadow dyadicNested (F : Set ℕ) = dyadicNested 0 := by
    rw [shadow_def]
    refine Subset.antisymm (iUnion₂_subset fun n hn ↦ ?_) (Set.subset_biUnion_of_mem (by simp [F]))
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Subset.rfl
    · rw [dyadicNested_eq_Ico, dyadicNested_eq_Ico]
      exact Set.Ico_subset_Ico_right (zpow_le_zpow_right₀ one_le_two (by omega))
  have hnum : ∑ n ∈ F, volume (dyadicNested n) = 3 / 2 := by
    have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by simp
    simp only [F, Finset.sum_insert h01, Finset.sum_singleton, volume_dyadicNested, pow_zero,
      pow_one]
    rw [show (1 : ℝ≥0∞) + 2⁻¹ = (2 + 1) / 2 by
      rw [ENNReal.add_div, ENNReal.div_self (by norm_num) (by norm_num), one_div]]
    norm_num
  have havg : avgHeight volume dyadicNested F = 3 / 2 := by
    rw [avgHeight_def, hnum, hsh, volume_dyadicNested, pow_zero, div_one]
  exact havg ▸ avgHeight_le_carlesonConst volume dyadicNested F

/-- Non-vacuity and intended-domain joint satisfiability on the countable nested dyadic family
`dyadicNested n = [0, 2^{-n})` (`n : ℕ`) under `volume` on `ℝ`, verifying every hypothesis of
`split_theorem` and `split_theorem_intro`. -/
theorem nonvacuity_dyadic_nested_countable :
    (3 / 2 : ℝ≥0∞) ≤ carlesonConst volume dyadicNested ∧
      carlesonConst volume dyadicNested ≤ 2 ∧
      HasMaximalRWT volume dyadicNested (1 / 4) 4 ∧
      (∃ N : ℕ, 1 ≤ N ∧
        (N : ℝ≥0∞) ≤
          1 + (2 * 4 * (1 - (1 / 4 : ℝ≥0∞)) / (1 - 1 / 4 - 1 / 2)) *
            carlesonConst volume dyadicNested ∧
        ∃ c : ℕ → Fin N, ∀ b : Fin N,
          IsSparse volume (fun k : {i : ℕ // c i = b} ↦ dyadicNested k.1) (1 / 2) ∧
          (1 / 2 : ℝ≥0∞) ≤ sparseConst volume (fun k : {i : ℕ // c i = b} ↦ dyadicNested k.1)) ∧
      (∃ N : ℕ, 1 ≤ N ∧
        (N : ℝ≥0∞) ≤ 1 + 4 * 4 * carlesonConst volume dyadicNested ∧
        ∃ c : ℕ → Fin N, ∀ b : Fin N,
          carlesonConst volume (fun k : {i : ℕ // c i = b} ↦ dyadicNested k.1) ≤
            2 * (1 - (1 / 4 : ℝ≥0∞))⁻¹) := by
  have hfin : ∀ n : ℕ, volume (dyadicNested n) ≠ ⊤ := fun n ↦ by
    rw [volume_dyadicNested]
    exact ENNReal.pow_ne_top (by norm_num)
  have hcar_top : carlesonConst volume dyadicNested ≠ ⊤ :=
    (lt_of_le_of_lt dyadicNested_carlesonConst_le (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  have hrwt : HasMaximalRWT volume dyadicNested (1 / 4) 4 := by
    simpa only [one_div, inv_inv] using
      dyadicInterval1D_hasMaximalRWT (R := dyadicNested) volume
        (fun n ↦ ⟨(n : ℤ), 0, dyadicNested_def n⟩) (by norm_num : (0 : ℝ≥0∞) < 1 / 4)
  have hη1 : (1 / 4 : ℝ≥0∞) < 1 := by
    rw [one_div]
    exact ENNReal.inv_lt_one.2 (by norm_num)
  have hγ_lt : (1 / 2 : ℝ≥0∞) < 1 - 1 / 4 := by simpa only [one_div] using half_lt_one_sub_quarter
  refine ⟨dyadicNested_carlesonConst_ge, dyadicNested_carlesonConst_le, hrwt,
    split_theorem dyadicNested_measurable hfin hcar_top (by norm_num) hrwt (by norm_num) hγ_lt,
    split_theorem_intro hη1 dyadicNested_measurable hfin hcar_top (by norm_num) hrwt⟩

end Nonvacuity

end Papers.arxiv_2202_10267

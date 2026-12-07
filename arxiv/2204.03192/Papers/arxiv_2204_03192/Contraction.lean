module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Li, Chuan-Shi Dong, Dong-Hui Du, Fu-Wen
   Shu, "Improved proof-by-contraction method and relative homologous entropy inequalities",
   arXiv:2204.03192 (v2), https://arxiv.org/abs/2204.03192, DOI:
   https://doi.org/10.1007/JHEP06(2022)153. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03192.Defs

/-!
# Contraction Inequality, Non-Crossing Lemma, and Empty Bulk Piece Exclusion

This module proves the cut-and-paste area decomposition for relative homologous entropy (RHE),
the sufficiency of weighted Hamming contraction maps, the uncrossing / non-crossing lemma for
non-overlapping subsystems, and the exclusion theorem for empty bulk pieces.

## Main declarations

* `eArea_inter_surfaceFragment_eq_zero`: distinct unordered bitstring pairs yield
  `μH[d]`-disjoint surface fragments under pairwise null intersections of minimal surfaces.
* `eArea_interiorFrontier_eq_sum_surfaceFragment`, `relHomEntropy_eq_half_sum_surfaceFragment`:
  exact area decomposition (Eq. (3.8)) of minimal RH surfaces into surface fragments.
* `relHomEntropy_le_half_sum_pasted`: area upper bound (Eq. (3.16)) on pasted open cuts.
* `contraction_inequality`: sufficiency of weighted Hamming contraction (Eq. (3.20)) for
  RHE inequalities.
* `exclusionMap`, `admissibleBitstrings`: Definition 1 (`g(x)`) and the admissible supset `B`.
* `area_uncrossing_le`, `exists_disjoint_min_cuts_of_disjoint`,
  `disjoint_of_disjoint_subsystems`: uncrossing inequality and Lemma 1 (non-crossing bulk
  regions of disjoint boundary subsystems).
* `empty_bulkPiece_of_exclusionMap_ne_ones`: Theorem 1 (`g(x) ≠ {1}^{L^2} → σ(x) = ∅`).

## Source correspondence

* `RHE_revised.tex` Section 3.2 (Eq. (3.8), `RHE_revised.tex:459-464`):
  `eArea_interiorFrontier_eq_sum_surfaceFragment`, `relHomEntropy_eq_half_sum_surfaceFragment`.
* `RHE_revised.tex` Section 3.3 (Eq. (3.16), `RHE_revised.tex:583-588`):
  `relHomEntropy_le_half_sum_pasted`.
* `RHE_revised.tex` Section 3.4 (Eq. (3.20), `RHE_revised.tex:619-624`):
  `contraction_inequality`.
* `RHE_revised.tex` Section 4.1 Definition 1 (`RHE_revised.tex:677-690`): `exclusionMap`,
  `admissibleBitstrings`.
* `RHE_revised.tex` Section 4.1 Lemma 1 (`RHE_revised.tex:691-695`): `area_uncrossing_le`,
  `disjoint_of_disjoint_subsystems`.
* `RHE_revised.tex` Section 4.1 Theorem 1 (`RHE_revised.tex:722-726`):
  `empty_bulkPiece_of_exclusionMap_ne_ones`.

-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2204_03192

/-! ### Measure-Theoretic Surface Decomposition and Contraction Equivalence -/

section MeasureDecomposition

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

lemma eArea_biUnion_eq_sum_of_null_inter {ι : Type*} (d : ℝ) (s : Finset ι)
    (f : ι → Set M) (hf : ∀ i ∈ s, MeasurableSet (f i))
    (hnull : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → eArea d (f i ∩ f j) = 0) :
    eArea d (⋃ i ∈ s, f i) = ∑ i ∈ s, eArea d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eArea_def]
  | @insert a s ha ih =>
    have hfa : MeasurableSet (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : MeasurableSet (⋃ i ∈ s, f i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hinter : eArea d (f a ∩ ⋃ i ∈ s, f i) = 0 := by
      rw [inter_iUnion₂]
      refine le_antisymm ?_ bot_le
      refine (eArea_iUnion_finset_le d s (fun i ↦ f a ∩ f i)).trans ?_
      rw [Finset.sum_eq_zero]
      intro i hi
      exact hnull a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    have hadd : eArea d (f a ∪ ⋃ i ∈ s, f i) + eArea d (f a ∩ ⋃ i ∈ s, f i) =
        eArea d (f a) + eArea d (⋃ i ∈ s, f i) := by
      simp only [eArea_def]
      exact measure_union_add_inter (f a) hfs
    rw [hinter, add_zero] at hadd
    rw [Finset.set_biUnion_insert, hadd, Finset.sum_insert ha]
    congr 1
    exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦
        hnull i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)

omit [MeasurableSpace M] [BorelSpace M] in
lemma surfaceFragment_inter_subset_offDiag {L : ℕ} {M' : Set M}
    {σ : Fin L → Set M} (hσ : ∀ l, IsOpen (σ l)) {x₁ x₁' x₂ x₂' : Bitstring L}
    (hne₁ : x₁ ≠ x₁') (hne₂ : x₂ ≠ x₂') (hSym : s(x₁, x₁') ≠ s(x₂, x₂')) :
    surfaceFragment M' σ x₁ x₁' ∩ surfaceFragment M' σ x₂ x₂' ⊆
      ⋃ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 ≠ p.2),
        interiorFrontier M' (σ p.1) ∩ interiorFrontier M' (σ p.2) := by
  intro p ⟨hp₁, hp₂⟩
  have hdiff₁ : ∃ i, x₁ i ≠ x₁' i := by
    by_contra h; push Not at h; exact hne₁ (funext h)
  have hdiff₂ : ∃ j, x₂ j ≠ x₂' j := by
    by_contra h; push Not at h; exact hne₂ (funext h)
  rcases hdiff₁ with ⟨i₁, hi₁⟩
  rcases hdiff₂ with ⟨i₂, hi₂⟩
  by_cases hi : i₁ ≠ i₂
  · exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hi⟩)
      ⟨surfaceFragment_subset_interiorFrontier hσ hi₁ hp₁,
        surfaceFragment_subset_interiorFrontier hσ hi₂ hp₂⟩
  · push Not at hi
    subst hi
    by_cases heq₁ : ∃ j, j ≠ i₁ ∧ x₁ j ≠ x₁' j
    · rcases heq₁ with ⟨j, hj, hxj⟩
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, j), hj.symm⟩)
        ⟨surfaceFragment_subset_interiorFrontier hσ hi₁ hp₁,
          surfaceFragment_subset_interiorFrontier hσ hxj hp₁⟩
    · by_cases heq₂ : ∃ j, j ≠ i₁ ∧ x₂ j ≠ x₂' j
      · rcases heq₂ with ⟨j, hj, hxj⟩
        exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, j), hj.symm⟩)
          ⟨surfaceFragment_subset_interiorFrontier hσ hi₂ hp₂,
            surfaceFragment_subset_interiorFrontier hσ hxj hp₂⟩
      · push Not at heq₁ heq₂
        have hpair : ∃ j, j ≠ i₁ ∧ x₁ j = x₁' j ∧ x₂ j = x₂' j ∧ x₁ j ≠ x₂ j := by
          by_contra hnone
          push Not at hnone
          have hagree : ∀ j, j ≠ i₁ → x₁ j = x₂ j :=
            fun j hj ↦ hnone j hj (heq₁ j hj) (heq₂ j hj)
          have hbool_opp : ∀ a b c d : Bool, a ≠ b → c ≠ d →
              (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide
          rcases hbool_opp (x₁ i₁) (x₁' i₁) (x₂ i₁) (x₂' i₁) hi₁ hi₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have h12 : x₁ = x₂ := funext fun j ↦
              if hj : j = i₁ then hj ▸ ha else hagree j hj
            have h12' : x₁' = x₂' := funext fun j ↦
              if hj : j = i₁ then hj ▸ hb else
                (heq₁ j hj).symm.trans ((hagree j hj).trans (heq₂ j hj))
            exact hSym (by subst h12 h12'; rfl)
          · have h12 : x₁ = x₂' := funext fun j ↦
              if hj : j = i₁ then hj ▸ ha else (hagree j hj).trans (heq₂ j hj)
            have h12' : x₁' = x₂ := funext fun j ↦
              if hj : j = i₁ then hj ▸ hb else (heq₁ j hj).symm.trans (hagree j hj)
            exact hSym (by subst h12 h12'; exact Sym2.eq_swap)
        rcases hpair with ⟨j, hj, -, -, hj_ne⟩
        refine mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, j), hj.symm⟩) ?_
        refine ⟨surfaceFragment_subset_interiorFrontier hσ hi₁ hp₁, ?_⟩
        rcases mem_surfaceFragment.mp hp₁ with ⟨hpM', hp₁_cl, _⟩
        rcases mem_surfaceFragment.mp hp₂ with ⟨_, hp₂_cl, _⟩
        refine mem_interiorFrontier.mpr ⟨hpM', ?_⟩
        rw [(hσ j).frontier_eq]
        have helper_bool : ∀ (a b : Bitstring L), a j = true → b j = false →
            p ∈ closure (bulkPiece M' σ a) → p ∈ closure (bulkPiece M' σ b) →
            p ∈ closure (σ j) ∧ p ∉ σ j := by
          intro a b ha hb hca hcb
          have ha_sub : bulkPiece M' σ a ⊆ σ j := by
            simpa [ha] using bulkPiece_subset_signedCut M' σ a j
          have hb_sub : bulkPiece M' σ b ⊆ (σ j)ᶜ := by
            intro q hq hqσ
            have hq' := bulkPiece_subset_signedCut M' σ b j hq
            simp only [hb, signedCut_false, mem_sdiff] at hq'
            exact hq'.2 (subset_closure hqσ)
          exact ⟨closure_mono ha_sub hca,
            (isClosed_compl_iff.mpr (hσ j)).closure_subset_iff.mpr hb_sub hcb⟩
        cases h1j : x₁ j <;> cases h2j : x₂ j
        · exact absurd (h1j.trans h2j.symm) hj_ne
        · exact helper_bool x₂ x₁ h2j h1j hp₂_cl hp₁_cl
        · exact helper_bool x₁ x₂ h1j h2j hp₁_cl hp₂_cl
        · exact absurd (h1j.trans h2j.symm) hj_ne

lemma eArea_inter_surfaceFragment_eq_zero {L : ℕ} {M' : Set M}
    {σ : Fin L → Set M} (hσ : ∀ l, IsOpen (σ l)) (d : ℝ)
    (hnull : ∀ i j : Fin L, i ≠ j →
      eArea d (interiorFrontier M' (σ i) ∩ interiorFrontier M' (σ j)) = 0)
    {x₁ x₁' x₂ x₂' : Bitstring L} (hne₁ : x₁ ≠ x₁') (hne₂ : x₂ ≠ x₂')
    (hSym : s(x₁, x₁') ≠ s(x₂, x₂')) :
    eArea d (surfaceFragment M' σ x₁ x₁' ∩ surfaceFragment M' σ x₂ x₂') = 0 := by
  refine le_antisymm ?_ bot_le
  refine (eArea_mono (surfaceFragment_inter_subset_offDiag hσ hne₁ hne₂ hSym)).trans ?_
  refine (eArea_iUnion_finset_le d _ _).trans ?_
  rw [Finset.sum_eq_zero]
  intro p hp
  exact hnull p.1 p.2 (Finset.mem_filter.mp hp).2

omit [MeasurableSpace M] [BorelSpace M] in
lemma interiorFrontier_subset_biUnion_surfaceFragment {L : ℕ} {M' : Set M} (hM' : IsOpen M')
    {σ : Fin L → Set M} (hσ : ∀ l, IsOpen (σ l)) (hreg : ∀ l, IsRegularIn M' (σ l))
    (l : Fin L) :
    interiorFrontier M' (σ l) ⊆
      (⋃ p ∈ Finset.univ.filter (fun p : Bitstring L × Bitstring L ↦ p.1 l && !p.2 l),
        surfaceFragment M' σ p.1 p.2) ∪
      (⋃ j ∈ Finset.univ.filter (fun j : Fin L ↦ j ≠ l),
        interiorFrontier M' (σ l) ∩ interiorFrontier M' (σ j)) := by
  intro p hp
  by_cases h_inter : ∃ j, j ≠ l ∧ p ∈ interiorFrontier M' (σ j)
  · rcases h_inter with ⟨j, hj, hpj⟩
    exact Or.inr (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) ⟨hp, hpj⟩)
  · push Not at h_inter
    refine Or.inl ?_
    rcases mem_interiorFrontier.mp hp with ⟨hpM', hpfr⟩
    rw [(hσ l).frontier_eq] at hpfr
    classical
    let x₀ : Bitstring L := fun j ↦ if j = l then true else decide (p ∈ σ j)
    let x₁ : Bitstring L := fun j ↦ if j = l then false else decide (p ∈ σ j)
    let U_off : Set M := M' ∩
      (⋂ j ∈ Finset.univ.filter (fun j : Fin L ↦ j ≠ l ∧ p ∈ σ j), σ j) ∩
      (⋂ j ∈ Finset.univ.filter (fun j : Fin L ↦ j ≠ l ∧ p ∉ σ j), (closure (σ j))ᶜ)
    have hU_open : IsOpen U_off := by
      refine (hM'.inter (isOpen_biInter_finset fun j _ ↦ hσ j)).inter ?_
      exact isOpen_biInter_finset fun j _ ↦ isClosed_closure.isOpen_compl
    have hpU : p ∈ U_off := by
      refine ⟨⟨hpM', ?_⟩, ?_⟩
      · exact mem_iInter₂.mpr fun j hj ↦ (Finset.mem_filter.mp hj).2.2
      · refine mem_iInter₂.mpr fun j hj hpcl ↦ ?_
        have hjl := (Finset.mem_filter.mp hj).2.1
        have hp_not := (Finset.mem_filter.mp hj).2.2
        have hfr : p ∈ interiorFrontier M' (σ j) := by
          refine mem_interiorFrontier.mpr ⟨hpM', ?_⟩
          rw [(hσ j).frontier_eq]
          exact ⟨hpcl, hp_not⟩
        exact h_inter j hjl hfr
    have hx₀_cl : p ∈ closure (bulkPiece M' σ x₀) := by
      rw [mem_closure_iff]
      intro V hV_open hpV
      have hV_nhds : V ∩ U_off ∈ nhds p := (IsOpen.inter hV_open hU_open).mem_nhds ⟨hpV, hpU⟩
      obtain ⟨q, hq⟩ := (mem_closure_iff_nhds.mp hpfr.1) (V ∩ U_off) hV_nhds
      refine ⟨q, hq.1.1, mem_bulkPiece.mpr ⟨hq.1.2.1.1, fun j ↦ ?_⟩⟩
      by_cases hjl : j = l
      · subst hjl
        simp [x₀, hq.2]
      · simp only [x₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hjl)]
        by_cases hpj : p ∈ σ j
        · simp only [decide_eq_true_eq.mpr hpj, signedCut_true]
          exact mem_iInter₂.mp hq.1.2.1.2 j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjl, hpj⟩)
        · simp only [decide_eq_false hpj, signedCut_false]
          have hqcl := mem_iInter₂.mp hq.1.2.2 j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjl, hpj⟩)
          exact ⟨hq.1.2.1.1, hqcl⟩
    have hx₁_cl : p ∈ closure (bulkPiece M' σ x₁) := by
      rw [mem_closure_iff]
      intro V hV_open hpV
      have hnot_int : p ∉ interior (closure (σ l)) := fun h ↦
        hpfr.2 ((isRegularIn_def M' (σ l)).mp (hreg l) ⟨hpM', h⟩)
      rw [mem_interior] at hnot_int
      push Not at hnot_int
      have hnot_sub : ¬(V ∩ U_off ⊆ closure (σ l)) := fun hsub ↦
        hnot_int (V ∩ U_off) hsub (IsOpen.inter hV_open hU_open) ⟨hpV, hpU⟩
      rw [not_subset] at hnot_sub
      rcases hnot_sub with ⟨q, hqVU, hq_not_cl⟩
      refine ⟨q, hqVU.1, mem_bulkPiece.mpr ⟨hqVU.2.1.1, fun j ↦ ?_⟩⟩
      by_cases hjl : j = l
      · subst hjl
        simp [x₁, hqVU.2.1.1, hq_not_cl]
      · simp only [x₁, ite_eq_right_iff.mpr (fun h ↦ absurd h hjl)]
        by_cases hpj : p ∈ σ j
        · simp only [decide_eq_true_eq.mpr hpj, signedCut_true]
          exact mem_iInter₂.mp hqVU.2.1.2 j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjl, hpj⟩)
        · simp only [decide_eq_false hpj, signedCut_false]
          have hqcl := mem_iInter₂.mp hqVU.2.2 j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjl, hpj⟩)
          exact ⟨hqVU.2.1.1, hqcl⟩
    refine mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (x₀, x₁), ?_⟩) ?_
    · simp [x₀, x₁]
    · exact mem_surfaceFragment.mpr ⟨hpM', hx₀_cl, hx₁_cl⟩

private lemma ne_of_bit_true_false {L : ℕ} {a b : Bitstring L} {l : Fin L}
    (h : a l = true ∧ b l = false) : a ≠ b := by
  intro he
  rw [he] at h
  exact Bool.noConfusion (h.1.symm.trans h.2)

/-- Exact area decomposition (Eq. (3.8), `RHE_revised.tex:459-464`) in `ℝ≥0∞` of
`interiorFrontier M' (σ l)` into surface fragments `(x, x')` with `x_l = true`, `x'_l = false`. -/
theorem eArea_interiorFrontier_eq_sum_surfaceFragment {L : ℕ} {M' : Set M} (hM' : IsOpen M')
    {σ : Fin L → Set M} (hσ : ∀ l, IsOpen (σ l)) (hreg : ∀ l, IsRegularIn M' (σ l))
    (d : ℝ) (hnull : ∀ i j : Fin L, i ≠ j →
      eArea d (interiorFrontier M' (σ i) ∩ interiorFrontier M' (σ j)) = 0) (l : Fin L) :
    eArea d (interiorFrontier M' (σ l)) =
      ∑ p ∈ Finset.univ.filter (fun p : Bitstring L × Bitstring L ↦ p.1 l && !p.2 l),
        eArea d (surfaceFragment M' σ p.1 p.2) := by
  classical
  let F := Finset.univ.filter (fun p : Bitstring L × Bitstring L ↦ p.1 l && !p.2 l)
  have hsum : eArea d (⋃ p ∈ F, surfaceFragment M' σ p.1 p.2) =
      ∑ p ∈ F, eArea d (surfaceFragment M' σ p.1 p.2) := by
    refine eArea_biUnion_eq_sum_of_null_inter d F
      (fun p ↦ surfaceFragment M' σ p.1 p.2)
      (fun p _ ↦ measurableSet_surfaceFragment hM' σ p.1 p.2) ?_
    intro p₁ hp₁ p₂ hp₂ hpne
    have hp₁' := (Finset.mem_filter.mp hp₁).2
    have hp₂' := (Finset.mem_filter.mp hp₂).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp₁' hp₂'
    have hne₁ : p₁.1 ≠ p₁.2 := ne_of_bit_true_false hp₁'
    have hne₂ : p₂.1 ≠ p₂.2 := ne_of_bit_true_false hp₂'
    have hSym : s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpne (Prod.ext h1 h2)
      · have := h1 ▸ hp₁'.1
        simp [hp₂'.2] at this
    exact eArea_inter_surfaceFragment_eq_zero hσ d hnull hne₁ hne₂ hSym
  rw [← hsum]
  refine le_antisymm ?_ ?_
  · refine (eArea_mono (interiorFrontier_subset_biUnion_surfaceFragment hM' hσ hreg l)).trans ?_
    refine (eArea_union_le d _ _).trans ?_
    have hnull_rem : eArea d (⋃ j ∈ Finset.univ.filter (fun j : Fin L ↦ j ≠ l),
        interiorFrontier M' (σ l) ∩ interiorFrontier M' (σ j)) = 0 := by
      refine le_antisymm ?_ bot_le
      refine (eArea_iUnion_finset_le d _ _).trans ?_
      rw [Finset.sum_eq_zero]
      intro j hj
      exact hnull l j (Finset.mem_filter.mp hj).2.symm
    rw [hnull_rem, add_zero]
  · refine eArea_mono (iUnion₂_subset fun p hp ↦ ?_)
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp'
    have hdiff : p.1 l ≠ p.2 l := by simp [hp'.1, hp'.2]
    exact surfaceFragment_subset_interiorFrontier hσ hdiff

lemma half_sum_abs_sub_mul_eq_sum_filter {L : ℕ} (u : Bitstring L → Bool)
    (a : Bitstring L → Bitstring L → ℝ) (ha : ∀ x x', a x x' = a x' x) :
    (1 / 2 : ℝ) * ∑ x : Bitstring L, ∑ x' : Bitstring L,
        |bitToReal (u x) - bitToReal (u x')| * a x x' =
      ∑ p ∈ Finset.univ.filter (fun p : Bitstring L × Bitstring L ↦ u p.1 && !u p.2),
        a p.1 p.2 := by
  classical
  have h1 : ∀ x x' : Bitstring L, |bitToReal (u x) - bitToReal (u x')| * a x x' =
      (if u x && !u x' then a x x' else 0) + (if u x' && !u x then a x x' else 0) := by
    intro x x'
    cases hux : u x <;> cases hux' : u x' <;> norm_num [bitToReal_def]
  simp_rw [h1, Finset.sum_add_distrib]
  have hswap : (∑ x : Bitstring L, ∑ x' : Bitstring L, if u x' && !u x then a x x' else 0) =
      ∑ x : Bitstring L, ∑ x' : Bitstring L, if u x && !u x' then a x x' else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [ha x' x]
  rw [hswap]
  have hprod : (∑ x : Bitstring L, ∑ x' : Bitstring L, if u x && !u x' then a x x' else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Bitstring L × Bitstring L ↦ u p.1 && !u p.2),
        a p.1 p.2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_filter]
  rw [hprod]
  ring

private lemma eArea_surfaceFragment_ne_top {L : ℕ} {M' : Set M} {σ : Fin L → Set M}
    (hσ : ∀ l, IsOpen (σ l)) {d : ℝ} (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    {x x' : Bitstring L} (hne : x ≠ x') :
    eArea d (surfaceFragment M' σ x x') ≠ ⊤ := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ x' l := by
    by_contra h; push Not at h; exact hne (funext h)
  exact ne_top_of_le_ne_top (hfin l) (eArea_mono (surfaceFragment_subset_interiorFrontier hσ hl))

/-- Real-valued area decomposition (Eq. (3.8), `RHE_revised.tex:459-464`) of minimal RH
surfaces into surface fragments. -/
theorem relHomEntropy_eq_half_sum_surfaceFragment {n L : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} {I : Fin L → Finset (Fin n)} {σ : Fin L → Set M}
    (hCut : ∀ l, IsRelHomCut M' W (I l) (σ l)) {d : ℝ}
    (hmin : ∀ l, relHomEEntropy M' W d (I l) = eArea d (interiorFrontier M' (σ l)))
    (hreg : ∀ l, IsRegularIn M' (σ l)) (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    (hnull : ∀ i j : Fin L, i ≠ j →
      eArea d (interiorFrontier M' (σ i) ∩ interiorFrontier M' (σ j)) = 0)
    (l : Fin L) :
    relHomEntropy M' W d (I l) =
      (1 / 2 : ℝ) * ∑ x : Bitstring L, ∑ x' : Bitstring L,
        |bitToReal (x l) - bitToReal (x' l)| *
          (eArea d (surfaceFragment M' σ x x')).toReal := by
  have hσ : ∀ j, IsOpen (σ j) := fun j ↦ (hCut j).isOpen
  rw [relHomEntropy_def, hmin l,
    eArea_interiorFrontier_eq_sum_surfaceFragment hM' hσ hreg d hnull l, ENNReal.toReal_sum]
  · symm
    exact half_sum_abs_sub_mul_eq_sum_filter (fun x ↦ x l)
      (fun x x' ↦ (eArea d (surfaceFragment M' σ x x')).toReal)
      (fun x x' ↦ by rw [surfaceFragment_comm])
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp'
    exact eArea_surfaceFragment_ne_top hσ hfin (ne_of_bit_true_false hp')

/-- Upper bound (Eq. (3.16), `RHE_revised.tex:583-588`) on the RHE of `J_r` via the pasted open
cut `pastedOpenCut`. -/
theorem relHomEntropy_le_half_sum_pasted {n L R : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {I : Fin L → Finset (Fin n)}
    {J : Fin R → Finset (Fin n)} {σ : Fin L → Set M} (hCut : ∀ l, IsRelHomCut M' W (I l) (σ l))
    {d : ℝ} (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    {f : Bitstring L → Bitstring R} (hf : ∀ i r, f (charBitstring I i) r = decide (i ∈ J r))
    (r : Fin R) :
    relHomEntropy M' W d (J r) ≤
      (1 / 2 : ℝ) * ∑ x : Bitstring L, ∑ x' : Bitstring L,
        |bitToReal (f x r) - bitToReal (f x' r)| *
          (eArea d (surfaceFragment M' σ x x')).toReal := by
  classical
  have hσ : ∀ j, IsOpen (σ j) := fun j ↦ (hCut j).isOpen
  let F := Finset.univ.filter (fun p : Bitstring L × Bitstring L ↦ f p.1 r && !f p.2 r)
  have hsub : interiorFrontier M' (pastedOpenCut M' σ f r) ⊆
      ⋃ p ∈ F, surfaceFragment M' σ p.1 p.2 := by
    intro q hq
    have hps := interiorFrontier_pastedOpenCut_subset hM' hσ f r hq
    rw [pastedSurface_def] at hps
    rcases mem_iUnion₂.mp hps with ⟨x, hx, hps'⟩
    rcases mem_iUnion₂.mp hps' with ⟨x', hx', hqx⟩
    refine mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, x'), ?_⟩) hqx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    simp [hx, hx']
  have hfin_sum : (∑ p ∈ F, eArea d (surfaceFragment M' σ p.1 p.2)) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp'
    have hne : p.1 ≠ p.2 := fun h ↦ by
      rw [h] at hp'; exact Bool.noConfusion (hp'.1.symm.trans hp'.2)
    exact eArea_surfaceFragment_ne_top hσ hfin hne
  have he_le : relHomEEntropy M' W d (J r) ≤
      ∑ p ∈ F, eArea d (surfaceFragment M' σ p.1 p.2) :=
    (relHomEEntropy_le (isRelHomCut_pastedOpenCut hM' hW hCut hf r)).trans
      ((eArea_mono hsub).trans (eArea_iUnion_finset_le d F _))
  rw [relHomEntropy_def]
  have hr_le := (ENNReal.toReal_mono hfin_sum he_le).trans_eq (ENNReal.toReal_sum fun p hp ↦ by
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp'
    have hne : p.1 ≠ p.2 := fun h ↦ by
      rw [h] at hp'; exact Bool.noConfusion (hp'.1.symm.trans hp'.2)
    exact eArea_surfaceFragment_ne_top hσ hfin hne)
  calc
    (relHomEEntropy M' W d (J r)).toReal
      ≤ ∑ p ∈ F, (eArea d (surfaceFragment M' σ p.1 p.2)).toReal := hr_le
    _ = (1 / 2 : ℝ) * ∑ x : Bitstring L, ∑ x' : Bitstring L,
        |bitToReal (f x r) - bitToReal (f x' r)| *
          (eArea d (surfaceFragment M' σ x x')).toReal := by
        symm
        exact half_sum_abs_sub_mul_eq_sum_filter (fun x ↦ f x r)
          (fun x x' ↦ (eArea d (surfaceFragment M' σ x x')).toReal)
          (fun x x' ↦ by rw [surfaceFragment_comm])

private lemma sum_weighted_abs_swap {K m : ℕ} (w : Fin m → ℝ) (y : Bitstring K → Bitstring m)
    (a : Bitstring K → Bitstring K → ℝ) :
    ∑ r : Fin m, w r * ((1 / 2 : ℝ) * ∑ x : Bitstring K, ∑ x' : Bitstring K,
        |bitToReal (y x r) - bitToReal (y x' r)| * a x x') =
      (1 / 2 : ℝ) * ∑ x : Bitstring K, ∑ x' : Bitstring K,
        weightedHammingDist w (y x) (y x') * a x x' := by
  have h1 : ∀ r : Fin m, w r * ((1 / 2 : ℝ) * ∑ x : Bitstring K, ∑ x' : Bitstring K,
      |bitToReal (y x r) - bitToReal (y x' r)| * a x x') =
      (1 / 2 : ℝ) * ∑ x : Bitstring K, ∑ x' : Bitstring K,
        w r * |bitToReal (y x r) - bitToReal (y x' r)| * a x x' := by
    intro r
    rw [← mul_assoc, mul_comm (w r) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ by ring
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [weightedHammingDist_eq_sum_abs, Finset.sum_mul]

/-- Weighted Hamming contraction equivalence (Eq. (3.20), `RHE_revised.tex:619-624`): if `f`
respects the boundary conditions `f(x^{(i)})_r = decide (i ∈ J_r)` and contracts weighted Hamming
distances on every pair `(x, x')` whose surface fragment has nonzero area, then the RHE
inequality `∑ β_r S~_{J_r} ≤ ∑ α_l S~_{I_l}` holds. -/
theorem contraction_inequality {n L R : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {I : Fin L → Finset (Fin n)}
    {J : Fin R → Finset (Fin n)} {σ : Fin L → Set M} (hCut : ∀ l, IsRelHomCut M' W (I l) (σ l))
    {d : ℝ} (hmin : ∀ l, relHomEEntropy M' W d (I l) = eArea d (interiorFrontier M' (σ l)))
    (hreg : ∀ l, IsRegularIn M' (σ l)) (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    (hnull : ∀ i j : Fin L, i ≠ j →
      eArea d (interiorFrontier M' (σ i) ∩ interiorFrontier M' (σ j)) = 0)
    {α : Fin L → ℝ} {β : Fin R → ℝ} (hβ : ∀ r, 0 ≤ β r)
    {f : Bitstring L → Bitstring R} (hf_bd : ∀ i r, f (charBitstring I i) r = decide (i ∈ J r))
    (hf_contr : ∀ x x' : Bitstring L, eArea d (surfaceFragment M' σ x x') ≠ 0 →
      weightedHammingDist β (f x) (f x') ≤ weightedHammingDist α x x') :
    ∑ r : Fin R, β r * relHomEntropy M' W d (J r) ≤
      ∑ l : Fin L, α l * relHomEntropy M' W d (I l) := by
  let a : Bitstring L → Bitstring L → ℝ := fun x x' ↦
    (eArea d (surfaceFragment M' σ x x')).toReal
  have hrhs : ∑ r : Fin R, β r * relHomEntropy M' W d (J r) ≤
      (1 / 2 : ℝ) * ∑ x : Bitstring L, ∑ x' : Bitstring L,
        weightedHammingDist β (f x) (f x') * a x x' := by
    rw [← sum_weighted_abs_swap β f a]
    refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      (relHomEntropy_le_half_sum_pasted hM' hW hCut hfin hf_bd r) (hβ r)
  have hlhs : ∑ l : Fin L, α l * relHomEntropy M' W d (I l) =
      (1 / 2 : ℝ) * ∑ x : Bitstring L, ∑ x' : Bitstring L,
        weightedHammingDist α x x' * a x x' := by
    have heq : ∀ l : Fin L, α l * relHomEntropy M' W d (I l) =
        α l * ((1 / 2 : ℝ) * ∑ x : Bitstring L, ∑ x' : Bitstring L,
          |bitToReal (x l) - bitToReal (x' l)| * a x x') :=
      fun l ↦ by rw [relHomEntropy_eq_half_sum_surfaceFragment hM' hCut hmin hreg hfin hnull l]
    simp_rw [heq]
    exact sum_weighted_abs_swap α id a
  rw [hlhs]
  refine hrhs.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ ?_
  by_cases hzero : eArea d (surfaceFragment M' σ x x') = 0
  · simp [a, hzero]
  · refine mul_le_mul_of_nonneg_right (hf_contr x x' hzero) ENNReal.toReal_nonneg

end MeasureDecomposition

/-! ### Exclusion Map `g(x)`, Uncrossing Lemma, and Empty Bulk Piece Theorem -/

/-- Signed subset `I_l^b`: `I_l` if `b = true`, and `[n] \ I_l` if `b = false`. -/
@[nolint defsWithUnderscore]
def regionSigned {n : ℕ} (S : Finset (Fin n)) (b : Bool) : Finset (Fin n) :=
  if b then S else Finset.univ \ S

lemma regionSigned_def {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    regionSigned S b = if b then S else Finset.univ \ S := by rfl

@[simp]
lemma regionSigned_true {n : ℕ} (S : Finset (Fin n)) :
    regionSigned S true = S := by rfl

@[simp]
lemma regionSigned_false {n : ℕ} (S : Finset (Fin n)) :
    regionSigned S false = Finset.univ \ S := by rfl

/-- Definition 1 (Eq. (4.1), `RHE_revised.tex:677-690`): exclusion map
`g : {0, 1}^L → {0, 1}^{L × L}` sending `x` to the matrix testing `I_l^{x_l} ∩ I_{l'}^{x_{l'}}`. -/
@[nolint defsWithUnderscore]
def exclusionMap {n L : ℕ} (I : Fin L → Finset (Fin n)) (x : Bitstring L)
    (p : Fin L × Fin L) : Bool :=
  decide ¬Disjoint (regionSigned (I p.1) (x p.1)) (regionSigned (I p.2) (x p.2))

lemma exclusionMap_def {n L : ℕ} (I : Fin L → Finset (Fin n)) (x : Bitstring L)
    (p : Fin L × Fin L) :
    exclusionMap I x p =
      decide ¬Disjoint (regionSigned (I p.1) (x p.1)) (regionSigned (I p.2) (x p.2)) := by rfl

@[simp]
lemma exclusionMap_eq_true_iff {n L : ℕ} (I : Fin L → Finset (Fin n)) (x : Bitstring L)
    (p : Fin L × Fin L) :
    exclusionMap I x p = true ↔
      ¬Disjoint (regionSigned (I p.1) (x p.1)) (regionSigned (I p.2) (x p.2)) := by
  simp [exclusionMap_def]

@[simp]
lemma exclusionMap_eq_false_iff {n L : ℕ} (I : Fin L → Finset (Fin n)) (x : Bitstring L)
    (p : Fin L × Fin L) :
    exclusionMap I x p = false ↔
      Disjoint (regionSigned (I p.1) (x p.1)) (regionSigned (I p.2) (x p.2)) := by
  simp [exclusionMap_def]

/-- Admissible supset `B = {x ∈ {0, 1}^L | g(x) = {1}^{L^2}}` of candidate bitstrings for
nonempty bulk pieces. -/
@[nolint defsWithUnderscore]
def admissibleBitstrings {n L : ℕ} (I : Fin L → Finset (Fin n)) : Finset (Bitstring L) :=
  Finset.univ.filter (fun x ↦ ∀ p, exclusionMap I x p = true)

lemma admissibleBitstrings_def {n L : ℕ} (I : Fin L → Finset (Fin n)) :
    admissibleBitstrings I =
      Finset.univ.filter (fun x ↦ ∀ p, exclusionMap I x p = true) := by rfl

@[simp]
lemma mem_admissibleBitstrings {n L : ℕ} {I : Fin L → Finset (Fin n)} {x : Bitstring L} :
    x ∈ admissibleBitstrings I ↔ ∀ p : Fin L × Fin L, exclusionMap I x p = true := by
  simp [admissibleBitstrings_def]

lemma charBitstring_mem_admissibleBitstrings {n L : ℕ} (I : Fin L → Finset (Fin n))
    (i : Fin n) : charBitstring I i ∈ admissibleBitstrings I := by
  rw [mem_admissibleBitstrings]
  intro ⟨l, l'⟩
  rw [exclusionMap_eq_true_iff, Finset.not_disjoint_iff]
  refine ⟨i, ?_, ?_⟩
  · cases h : charBitstring I i l
    · simp only [charBitstring_apply, decide_eq_false_iff_not] at h; simp [h]
    · simp only [charBitstring_apply, decide_eq_true_eq] at h; simp [h]
  · cases h : charBitstring I i l'
    · simp only [charBitstring_apply, decide_eq_false_iff_not] at h; simp [h]
    · simp only [charBitstring_apply, decide_eq_true_eq] at h; simp [h]

section Uncrossing

lemma isRelHomCut_sdiff_closure {M : Type*} [TopologicalSpace M] {n : ℕ} {M' : Set M}
    (hM' : IsOpen M') {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) {U₁ U₂ : Set M} (hU₁ : IsRelHomCut M' W S₁ U₁)
    (hU₂ : IsRelHomCut M' W S₂ U₂) :
    IsRelHomCut M' W S₁ (U₁ \ closure U₂) where
  isOpen := hU₁.isOpen.sdiff isClosed_closure
  subset := sdiff_subset.trans hU₁.subset
  contains_collar i hi := by
    have hi₂ : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi
    have hWM_open : IsOpen (W i ∩ M') := IsOpen.inter (hW i) hM'
    have hcl : Disjoint (W i ∩ M') (closure U₂) :=
      (hU₂.disjoint_collar i hi₂).closure_right hWM_open
    exact fun x hx ↦ ⟨hU₁.contains_collar i hi hx, hcl.notMem_of_mem_left hx⟩
  disjoint_collar i hi := (hU₁.disjoint_collar i hi).mono_right sdiff_subset

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
private lemma interiorFrontier_sdiff_closure_subset {M' : Set M} (U₁ U₂ : Set M)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) :
    interiorFrontier M' (U₁ \ closure U₂) ⊆
      (interiorFrontier M' U₁ \ closure U₂) ∪
      (U₁ ∩ interiorFrontier M' U₂) ∪
      (interiorFrontier M' U₁ ∩ interiorFrontier M' U₂) := by
  intro p hp
  rcases mem_interiorFrontier.mp hp with ⟨hpM', hpfr⟩
  rw [(hU₁.sdiff isClosed_closure).frontier_eq] at hpfr
  have hpcl₁ : p ∈ closure U₁ := closure_mono sdiff_subset hpfr.1
  have hp_not_U₂ : p ∉ U₂ := by
    have hdisj : Disjoint U₂ (U₁ \ closure U₂) :=
      disjoint_iff_inter_eq_empty.mpr (by
        ext q
        simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
        intro hq _
        exact subset_closure hq)
    exact fun h ↦ (hdisj.closure_right hU₂).notMem_of_mem_left h hpfr.1
  by_cases hpcl₂ : p ∈ closure U₂
  · have hpF₂ : p ∈ interiorFrontier M' U₂ :=
      mem_interiorFrontier.mpr ⟨hpM', by rw [hU₂.frontier_eq]; exact ⟨hpcl₂, hp_not_U₂⟩⟩
    by_cases hpU₁ : p ∈ U₁
    · exact Or.inl (Or.inr ⟨hpU₁, hpF₂⟩)
    · exact Or.inr ⟨mem_interiorFrontier.mpr ⟨hpM', by rw [hU₁.frontier_eq]; exact ⟨hpcl₁, hpU₁⟩⟩,
        hpF₂⟩
  · have hpU₁ : p ∉ U₁ := fun hpU₁ ↦ hpfr.2 ⟨hpU₁, hpcl₂⟩
    exact Or.inl (Or.inl ⟨mem_interiorFrontier.mpr
      ⟨hpM', by rw [hU₁.frontier_eq]; exact ⟨hpcl₁, hpU₁⟩⟩, hpcl₂⟩)

private lemma eArea_sdiff_closure_le {M' : Set M} (d : ℝ) {U₁ U₂ : Set M}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) :
    eArea d (interiorFrontier M' (U₁ \ closure U₂)) ≤
      eArea d (interiorFrontier M' U₁ \ closure U₂) +
      eArea d (U₁ ∩ interiorFrontier M' U₂) +
      eArea d (interiorFrontier M' U₁ ∩ interiorFrontier M' U₂) := by
  refine (eArea_mono (interiorFrontier_sdiff_closure_subset U₁ U₂ hU₁ hU₂)).trans ?_
  refine (eArea_union_le d _ _).trans ?_
  exact add_le_add (eArea_union_le (M := M) d _ _) le_rfl

private lemma eArea_partition_three_le {M' : Set M} (hM' : IsOpen M') (d : ℝ)
    (U₁ : Set M) {U₂ : Set M} (hU₂ : IsOpen U₂) :
    eArea d (interiorFrontier M' U₁ \ closure U₂) +
      eArea d (U₂ ∩ interiorFrontier M' U₁) +
      eArea d (interiorFrontier M' U₁ ∩ interiorFrontier M' U₂) ≤
      eArea d (interiorFrontier M' U₁) := by
  let S₁ := interiorFrontier M' U₁ \ closure U₂
  let S₂ := U₂ ∩ interiorFrontier M' U₁
  let S₃ := interiorFrontier M' U₁ ∩ interiorFrontier M' U₂
  have hm₂ : MeasurableSet S₂ :=
    hU₂.measurableSet.inter (measurableSet_interiorFrontier hM' U₁)
  have hm₃ : MeasurableSet S₃ :=
    (measurableSet_interiorFrontier hM' U₁).inter (measurableSet_interiorFrontier hM' U₂)
  have hd₁₂ : Disjoint S₁ S₂ := by
    rw [disjoint_iff_inter_eq_empty]
    ext q
    simp only [S₁, S₂, mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    intro hq hqU₂ _
    exact hq.2 (subset_closure hqU₂)
  have hd₁₃ : Disjoint S₁ S₃ := by
    rw [disjoint_iff_inter_eq_empty]
    ext q
    simp only [S₁, S₃, mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    intro hq _ hqF₂
    have hcl := (mem_interiorFrontier.mp hqF₂).2
    rw [hU₂.frontier_eq] at hcl
    exact hq.2 hcl.1
  have hd₂₃ : Disjoint S₂ S₃ := by
    rw [disjoint_iff_inter_eq_empty]
    ext q
    simp only [S₂, S₃, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hq _ hqF₂
    have hcl := (mem_interiorFrontier.mp hqF₂).2
    rw [hU₂.frontier_eq] at hcl
    exact hcl.2 hq.1
  have hunion : S₁ ∪ S₂ ∪ S₃ ⊆ interiorFrontier M' U₁ := by
    rintro q ((hq | hq) | hq)
    · exact hq.1
    · exact hq.2
    · exact hq.1
  have hdisj₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ := hd₁₃.union_left hd₂₃
  have hadd₁₂ : eArea d (S₁ ∪ S₂) = eArea d S₁ + eArea d S₂ := by
    simp only [eArea_def]
    exact measure_union hd₁₂ hm₂
  have hadd₁₂₃ : eArea d ((S₁ ∪ S₂) ∪ S₃) = eArea d (S₁ ∪ S₂) + eArea d S₃ := by
    simp only [eArea_def]
    exact measure_union hdisj₁₂₃ hm₃
  rw [← hadd₁₂, ← hadd₁₂₃]
  exact eArea_mono hunion

/-- Uncrossing area inequality for any two open cuts `U₁, U₂` in an open bulk `M'`. -/
theorem area_uncrossing_le {M' : Set M} (hM' : IsOpen M') (d : ℝ) {U₁ U₂ : Set M}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) :
    eArea d (interiorFrontier M' (U₁ \ closure U₂)) +
      eArea d (interiorFrontier M' (U₂ \ closure U₁)) ≤
      eArea d (interiorFrontier M' U₁) + eArea d (interiorFrontier M' U₂) := by
  have h1 := eArea_sdiff_closure_le (M' := M') d hU₁ hU₂
  have h2 := eArea_sdiff_closure_le (M' := M') d hU₂ hU₁
  have hp1 := eArea_partition_three_le hM' d U₁ hU₂
  have hp2 := eArea_partition_three_le hM' d U₂ hU₁
  calc
    eArea d (interiorFrontier M' (U₁ \ closure U₂)) +
        eArea d (interiorFrontier M' (U₂ \ closure U₁))
      ≤ (eArea d (interiorFrontier M' U₁ \ closure U₂) +
          eArea d (U₁ ∩ interiorFrontier M' U₂) +
          eArea d (interiorFrontier M' U₁ ∩ interiorFrontier M' U₂)) +
        (eArea d (interiorFrontier M' U₂ \ closure U₁) +
          eArea d (U₂ ∩ interiorFrontier M' U₁) +
          eArea d (interiorFrontier M' U₂ ∩ interiorFrontier M' U₁)) :=
        add_le_add h1 h2
    _ = (eArea d (interiorFrontier M' U₁ \ closure U₂) +
          eArea d (U₂ ∩ interiorFrontier M' U₁) +
          eArea d (interiorFrontier M' U₁ ∩ interiorFrontier M' U₂)) +
        (eArea d (interiorFrontier M' U₂ \ closure U₁) +
          eArea d (U₁ ∩ interiorFrontier M' U₂) +
          eArea d (interiorFrontier M' U₂ ∩ interiorFrontier M' U₁)) := by
        abel
    _ ≤ eArea d (interiorFrontier M' U₁) + eArea d (interiorFrontier M' U₂) :=
        add_le_add hp1 hp2

/-- Unconditional existence of disjoint minimal RH cuts for disjoint boundary subsystems
`S₁` and `S₂`. -/
theorem exists_disjoint_min_cuts_of_disjoint {n : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {d : ℝ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) {U₁ U₂ : Set M} (hU₁ : IsRelHomCut M' W S₁ U₁)
    (hmin₁ : relHomEEntropy M' W d S₁ = eArea d (interiorFrontier M' U₁))
    (hfin₁ : eArea d (interiorFrontier M' U₁) ≠ ⊤) (hU₂ : IsRelHomCut M' W S₂ U₂)
    (hmin₂ : relHomEEntropy M' W d S₂ = eArea d (interiorFrontier M' U₂))
    (hfin₂ : eArea d (interiorFrontier M' U₂) ≠ ⊤) :
    ∃ U₁' U₂' : Set M, IsRelHomCut M' W S₁ U₁' ∧ IsRelHomCut M' W S₂ U₂' ∧
      eArea d (interiorFrontier M' U₁') = relHomEEntropy M' W d S₁ ∧
      eArea d (interiorFrontier M' U₂') = relHomEEntropy M' W d S₂ ∧ Disjoint U₁' U₂' := by
  let U₁' := U₁ \ closure U₂
  let U₂' := U₂ \ closure U₁
  have hCut₁' : IsRelHomCut M' W S₁ U₁' := isRelHomCut_sdiff_closure hM' hW hdisj hU₁ hU₂
  have hCut₂' : IsRelHomCut M' W S₂ U₂' := isRelHomCut_sdiff_closure hM' hW hdisj.symm hU₂ hU₁
  have hle₁ : eArea d (interiorFrontier M' U₁) ≤ eArea d (interiorFrontier M' U₁') := by
    rw [← hmin₁]; exact relHomEEntropy_le hCut₁'
  have hle₂ : eArea d (interiorFrontier M' U₂) ≤ eArea d (interiorFrontier M' U₂') := by
    rw [← hmin₂]; exact relHomEEntropy_le hCut₂'
  have hsum := area_uncrossing_le hM' d hU₁.isOpen hU₂.isOpen
  have heq₁ : eArea d (interiorFrontier M' U₁') = eArea d (interiorFrontier M' U₁) := by
    refine le_antisymm ?_ hle₁
    by_contra hlt
    push Not at hlt
    have hstrict := ENNReal.add_lt_add_of_lt_of_le (by finiteness) hlt hle₂
    exact hstrict.not_ge hsum
  have heq₂ : eArea d (interiorFrontier M' U₂') = eArea d (interiorFrontier M' U₂) := by
    refine le_antisymm ?_ hle₂
    by_contra hlt
    push Not at hlt
    have hstrict := ENNReal.add_lt_add_of_le_of_lt (by finiteness) hle₁ hlt
    exact hstrict.not_ge hsum
  refine ⟨U₁', U₂', hCut₁', hCut₂', heq₁.trans hmin₁.symm, heq₂.trans hmin₂.symm, ?_⟩
  rw [disjoint_iff_inter_eq_empty]
  ext q
  simp only [U₁', U₂', mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
  intro hq₁ hq_not hq₂
  exact hq₁.2 (subset_closure hq_not)

/-- Uniqueness condition on minimal RH cuts up to their regular open core `interior (closure U)`.
-/
@[nolint defsWithUnderscore]
def IsUniqueMinCut {n : ℕ} (M' : Set M) (W : Fin n → Set M) (d : ℝ) : Prop :=
  ∀ S : Finset (Fin n), ∀ U₁ U₂ : Set M,
    IsRelHomCut M' W S U₁ → eArea d (interiorFrontier M' U₁) = relHomEEntropy M' W d S →
    IsRelHomCut M' W S U₂ → eArea d (interiorFrontier M' U₂) = relHomEEntropy M' W d S →
    interior (closure U₁) = interior (closure U₂)

lemma isUniqueMinCut_def {n : ℕ} (M' : Set M) (W : Fin n → Set M) (d : ℝ) :
    IsUniqueMinCut M' W d ↔ ∀ S : Finset (Fin n), ∀ U₁ U₂ : Set M,
      IsRelHomCut M' W S U₁ → eArea d (interiorFrontier M' U₁) = relHomEEntropy M' W d S →
      IsRelHomCut M' W S U₂ → eArea d (interiorFrontier M' U₂) = relHomEEntropy M' W d S →
      interior (closure U₁) = interior (closure U₂) := by rfl

/-- Lemma 1 (`RHE_revised.tex:691-695`): under uniqueness of minimal RH cuts, the minimal
open RH bulk regions `U₁, U₂` of two non-overlapping subsystems `S₁, S₂` are disjoint. -/
theorem disjoint_of_disjoint_subsystems {n : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {d : ℝ} (huniq : IsUniqueMinCut M' W d)
    {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂) {U₁ U₂ : Set M}
    (hU₁ : IsRelHomCut M' W S₁ U₁)
    (hmin₁ : relHomEEntropy M' W d S₁ = eArea d (interiorFrontier M' U₁))
    (hU₂ : IsRelHomCut M' W S₂ U₂)
    (hmin₂ : relHomEEntropy M' W d S₂ = eArea d (interiorFrontier M' U₂))
    (hfin₂ : eArea d (interiorFrontier M' U₂) ≠ ⊤) :
    Disjoint U₁ U₂ := by
  have hCut₁' : IsRelHomCut M' W S₁ (U₁ \ closure U₂) :=
    isRelHomCut_sdiff_closure hM' hW hdisj hU₁ hU₂
  have hCut₂' : IsRelHomCut M' W S₂ (U₂ \ closure U₁) :=
    isRelHomCut_sdiff_closure hM' hW hdisj.symm hU₂ hU₁
  have hle₁ : eArea d (interiorFrontier M' U₁) ≤
      eArea d (interiorFrontier M' (U₁ \ closure U₂)) := by
    rw [← hmin₁]; exact relHomEEntropy_le hCut₁'
  have hle₂ : eArea d (interiorFrontier M' U₂) ≤
      eArea d (interiorFrontier M' (U₂ \ closure U₁)) := by
    rw [← hmin₂]; exact relHomEEntropy_le hCut₂'
  have heq₁' : eArea d (interiorFrontier M' (U₁ \ closure U₂)) = relHomEEntropy M' W d S₁ := by
    rw [hmin₁]
    refine le_antisymm ?_ hle₁
    by_contra hlt
    push Not at hlt
    have hstrict := ENNReal.add_lt_add_of_lt_of_le (by finiteness) hlt hle₂
    exact hstrict.not_ge (area_uncrossing_le hM' d hU₁.isOpen hU₂.isOpen)
  have hcore : interior (closure (U₁ \ closure U₂)) = interior (closure U₁) :=
    huniq S₁ (U₁ \ closure U₂) U₁ hCut₁' heq₁' hU₁ hmin₁.symm
  rw [disjoint_iff_inter_eq_empty]
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hp₁ hp₂
  have hp_int₁ : p ∈ interior (closure U₁) := hU₁.isOpen.subset_interior_closure hp₁
  rw [← hcore, mem_interior] at hp_int₁
  rcases hp_int₁ with ⟨V, hV_sub, hV_open, hpV⟩
  have hp_mem : p ∈ (V ∩ U₁ ∩ U₂) := ⟨⟨hpV, hp₁⟩, hp₂⟩
  have hnot : p ∉ closure (U₁ \ closure U₂) := by
    rw [mem_closure_iff]
    push Not
    refine ⟨V ∩ U₁ ∩ U₂, (hV_open.inter hU₁.isOpen).inter hU₂.isOpen, hp_mem, ?_⟩
    rw [inter_comm _ (U₁ \ closure U₂)]
    ext q
    simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    intro hq₁ _ hq₂
    exact hq₁.2 (subset_closure hq₂)
  exact hnot (hV_sub hpV)

/-- Theorem 1 (`RHE_revised.tex:722-726`): if `g(x) ≠ {1}^{L^2}`, then the bulk piece `σ(x)` is
empty. -/
theorem empty_bulkPiece_of_exclusionMap_ne_ones {n L : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {I : Fin L → Finset (Fin n)}
    {σ : Fin L → Set M} (hCut : ∀ l, IsRelHomCut M' W (I l) (σ l))
    {d : ℝ} (huniq : IsUniqueMinCut M' W d)
    (hmin : ∀ l, relHomEEntropy M' W d (I l) = eArea d (interiorFrontier M' (σ l)))
    (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    {x : Bitstring L} (hx : x ∉ admissibleBitstrings I) :
    bulkPiece M' σ x = ∅ := by
  rw [mem_admissibleBitstrings] at hx
  push Not at hx
  rcases hx with ⟨⟨l, l'⟩, hll'⟩
  have hll'f : exclusionMap I x (l, l') = false := Bool.eq_false_iff.mpr hll'
  rw [exclusionMap_eq_false_iff] at hll'f
  have hcut_signed : ∀ k : Fin L,
      IsRelHomCut M' W (regionSigned (I k) (x k)) (signedCut M' (σ k) (x k)) ∧
      relHomEEntropy M' W d (regionSigned (I k) (x k)) =
        eArea d (interiorFrontier M' (signedCut M' (σ k) (x k))) ∧
      eArea d (interiorFrontier M' (signedCut M' (σ k) (x k))) ≠ ⊤ := by
    intro k
    cases hxk : x k
    · simp only [regionSigned_false, signedCut_false]
      rw [← complCut_def]
      have hCut_c := isRelHomCut_complCut hM' hW (hCut k)
      have hmin_c : relHomEEntropy M' W d (Finset.univ \ I k) =
          eArea d (interiorFrontier M' (complCut M' (σ k))) := by
        refine le_antisymm (relHomEEntropy_le hCut_c) ?_
        rw [relHomEEntropy_compl hM' hW d (I k), hmin k]
        exact eArea_mono (interiorFrontier_complCut_subset hM' (hCut k).isOpen)
      have hfin_c : eArea d (interiorFrontier M' (complCut M' (σ k))) ≠ ⊤ :=
        ne_top_of_le_ne_top (hfin k)
          (eArea_mono (interiorFrontier_complCut_subset hM' (hCut k).isOpen))
      exact ⟨hCut_c, hmin_c, hfin_c⟩
    · simp only [regionSigned_true, signedCut_true]
      exact ⟨hCut k, hmin k, hfin k⟩
  obtain ⟨hCut₁, hmin₁, hfin₁⟩ := hcut_signed l
  obtain ⟨hCut₂, hmin₂, hfin₂⟩ := hcut_signed l'
  have hdisj :=
    disjoint_of_disjoint_subsystems hM' hW huniq hll'f hCut₁ hmin₁ hCut₂ hmin₂ hfin₂
  exact eq_empty_of_subset_empty fun p hp ↦
    hdisj.notMem_of_mem_left (bulkPiece_subset_signedCut M' σ x l hp)
      (bulkPiece_subset_signedCut M' σ x l' hp)

end Uncrossing

end Papers.arxiv_2204_03192

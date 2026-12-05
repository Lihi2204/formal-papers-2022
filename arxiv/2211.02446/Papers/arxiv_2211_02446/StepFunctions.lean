module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Half-Open Intervals, Step Functions, and Analytic Classes `\Lambda(k)` and `\Lambda^\delta(k)`

This module provides the interval calculus on `\mathbb{R}_+`, right-continuous finite step
functions, the analytic step-function classes `\Lambda(k)` and `\Lambda^\delta(k)`, and their
supremum functionals for Stanisław Cichomski and Adam Osękowski, *"Contradictory predictions with
multiple agents"* (`arXiv:2211.02446v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».HalfOpenInterval`: nonempty half-open interval `[lo, hi)` in `[0, ∞)`,
  together with set-difference decomposition `diffInterval`, `diffFinset`, and exact-measure
  subinterval selection `selectMeasure`.
- `Papers.«arxiv-2211.02446».IsRightContStepFun`: right-continuous step functions with finitely
  many steps on `[0, ∞)`, grid refinement, common grids, and interval updates.
- `Papers.«arxiv-2211.02446».IsLambdaPair`, `Papers.«arxiv-2211.02446».IsLambdaDeltaPair`:
  analytic step-function classes `\Lambda(k)` and `\Lambda^\delta(k)`.
- `Papers.«arxiv-2211.02446».lambdaProbSup`, `Papers.«arxiv-2211.02446».lambdaDeltaProbSup`,
  `Papers.«arxiv-2211.02446».centreRatioSup`: analytic supremum functionals and non-vacuity checks.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`):
  - Section 2 (`\Lambda(k)`, `\Lambda^\delta(k)`, `\phi`): `IsRightContStepFun`,
    `IsLambdaPair`, `IsLambdaDeltaPair`, `lambdaProbSup`, `lambdaDeltaProbSup`,
    `centreRatioSup`.
  - Section 3 (interval decomposition on `\mathbb{R}_+`): `HalfOpenInterval`.
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Half-Open Intervals on `\mathbb{R}_+` -/

section Intervals

/-- A nonempty left-closed, right-open interval `[lo, hi)` contained in `[0, ∞)`. -/
@[ext]
structure HalfOpenInterval where
  /-- Left endpoint `lo ≥ 0`. -/
  lo : ℝ
  /-- Right endpoint `hi > lo`. -/
  hi : ℝ
  /-- Nonnegativity of the left endpoint. -/
  nonneg : 0 ≤ lo
  /-- Strict inequality ensuring nonemptiness of `[lo, hi)`. -/
  lt : lo < hi

/-- Underlying subset `Set.Ico I.lo I.hi` of `ℝ`. -/
@[expose] def HalfOpenInterval.toSet (I : HalfOpenInterval) : Set ℝ :=
  Set.Ico I.lo I.hi

/-- Length `I.hi - I.lo` of a `HalfOpenInterval`. -/
@[expose] def HalfOpenInterval.len (I : HalfOpenInterval) : ℝ :=
  I.hi - I.lo

lemma HalfOpenInterval.toSet_def (I : HalfOpenInterval) :
    I.toSet = Set.Ico I.lo I.hi :=
  rfl

lemma HalfOpenInterval.len_def (I : HalfOpenInterval) :
    I.len = I.hi - I.lo :=
  rfl

@[simp]
lemma HalfOpenInterval.len_pos (I : HalfOpenInterval) : 0 < I.len :=
  sub_pos.mpr I.lt

lemma HalfOpenInterval.len_nonneg (I : HalfOpenInterval) : 0 ≤ I.len :=
  I.len_pos.le

lemma HalfOpenInterval.measurableSet (I : HalfOpenInterval) : MeasurableSet I.toSet :=
  measurableSet_Ico

lemma HalfOpenInterval.toSet_subset_Ici (I : HalfOpenInterval) : I.toSet ⊆ Set.Ici 0 :=
  fun _ hx ↦ I.nonneg.trans hx.1

@[simp]
lemma HalfOpenInterval.volume_toSet (I : HalfOpenInterval) :
    volume I.toSet = ENNReal.ofReal I.len :=
  Real.volume_Ico

@[simp]
lemma HalfOpenInterval.volume_real_toSet (I : HalfOpenInterval) :
    volume.real I.toSet = I.len := by
  rw [measureReal_def, I.volume_toSet, ENNReal.toReal_ofReal I.len_nonneg]

lemma HalfOpenInterval.disjoint_toSet_iff (I J : HalfOpenInterval) :
    Disjoint I.toSet J.toSet ↔ I.hi ≤ J.lo ∨ J.hi ≤ I.lo := by
  simp only [HalfOpenInterval.toSet, Set.disjoint_left, Set.mem_Ico, not_and, not_lt]
  constructor
  · intro h
    by_contra! hlt
    have h1 : I.lo ≤ max I.lo J.lo := le_max_left _ _
    have h2 : max I.lo J.lo < I.hi := max_lt I.lt hlt.1
    have h3 : J.lo ≤ max I.lo J.lo := le_max_right _ _
    exact (max_lt hlt.2 J.lt).not_ge (h ⟨h1, h2⟩ h3)
  · rintro (h | h) x ⟨hx1, hx2⟩ hx3
    · linarith
    · linarith

/-- Set difference `I.toSet \ J.toSet` decomposed into at most two pairwise disjoint
subintervals of `I`. -/
noncomputable def HalfOpenInterval.diffInterval
    (I J : HalfOpenInterval) : Finset HalfOpenInterval := by
  classical
  exact
    (if h : I.lo < min I.hi J.lo then {⟨I.lo, min I.hi J.lo, I.nonneg, h⟩} else ∅) ∪
    (if h : max I.lo J.hi < I.hi then
      {⟨max I.lo J.hi, I.hi, I.nonneg.trans (le_max_left _ _), h⟩}
    else ∅)

lemma HalfOpenInterval.mem_diffInterval_subset {I J K : HalfOpenInterval}
    (hK : K ∈ I.diffInterval J) :
    K.toSet ⊆ I.toSet := by
  classical
  simp only [HalfOpenInterval.diffInterval, Finset.mem_union] at hK
  rcases hK with hK | hK
  · split_ifs at hK with h
    · rw [Finset.mem_singleton.mp hK]
      exact Set.Ico_subset_Ico_right (min_le_left _ _)
    · simp at hK
  · split_ifs at hK with h
    · rw [Finset.mem_singleton.mp hK]
      exact Set.Ico_subset_Ico_left (le_max_left _ _)
    · simp at hK

lemma HalfOpenInterval.mem_diffInterval_disjoint {I J K : HalfOpenInterval}
    (hK : K ∈ I.diffInterval J) :
    Disjoint K.toSet J.toSet := by
  classical
  simp only [HalfOpenInterval.diffInterval, Finset.mem_union] at hK
  rcases hK with hK | hK
  · split_ifs at hK with h
    · rw [Finset.mem_singleton.mp hK, HalfOpenInterval.disjoint_toSet_iff]
      exact Or.inl (min_le_right _ _)
    · simp at hK
  · split_ifs at hK with h
    · rw [Finset.mem_singleton.mp hK, HalfOpenInterval.disjoint_toSet_iff]
      exact Or.inr (le_max_right _ _)
    · simp at hK

lemma HalfOpenInterval.pairwiseDisjoint_diffInterval (I J : HalfOpenInterval) :
    Set.Pairwise (I.diffInterval J : Set HalfOpenInterval)
      (fun A B ↦ Disjoint A.toSet B.toSet) := by
  classical
  intro A hA B hB hne
  simp only [Finset.mem_coe, HalfOpenInterval.diffInterval, Finset.mem_union] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · split_ifs at hA hB <;> simp_all
  · split_ifs at hA with h1 <;> [rw [Finset.mem_singleton.mp hA]; simp at hA]
    split_ifs at hB with h2 <;> [rw [Finset.mem_singleton.mp hB]; simp at hB]
    rw [HalfOpenInterval.disjoint_toSet_iff]
    exact Or.inl ((min_le_right _ _).trans (J.lt.le.trans (le_max_right _ _)))
  · split_ifs at hA with h1 <;> [rw [Finset.mem_singleton.mp hA]; simp at hA]
    split_ifs at hB with h2 <;> [rw [Finset.mem_singleton.mp hB]; simp at hB]
    rw [HalfOpenInterval.disjoint_toSet_iff]
    exact Or.inr ((min_le_right _ _).trans (J.lt.le.trans (le_max_right _ _)))
  · split_ifs at hA hB <;> simp_all

lemma HalfOpenInterval.biUnion_diffInterval (I J : HalfOpenInterval) :
    (⋃ K ∈ I.diffInterval J, K.toSet) = I.toSet \ J.toSet := by
  classical
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_sdiff, HalfOpenInterval.toSet, Set.mem_Ico]
  constructor
  · rintro ⟨K, hK, hx⟩
    exact ⟨I.mem_diffInterval_subset hK hx,
      Set.disjoint_left.mp (I.mem_diffInterval_disjoint hK) hx⟩
  · rintro ⟨⟨hx1, hx2⟩, hxJ⟩
    rw [not_and, not_lt] at hxJ
    by_cases hlt : x < J.lo
    · have h : I.lo < min I.hi J.lo := lt_min I.lt (hx1.trans_lt hlt)
      refine ⟨⟨I.lo, min I.hi J.lo, I.nonneg, h⟩, ?_, hx1, lt_min hx2 hlt⟩
      simp [HalfOpenInterval.diffInterval, h]
    · have hle : J.hi ≤ x := hxJ (not_lt.mp hlt)
      have h : max I.lo J.hi < I.hi := max_lt I.lt (hle.trans_lt hx2)
      refine ⟨⟨max I.lo J.hi, I.hi, I.nonneg.trans (le_max_left _ _), h⟩, ?_,
        max_le hx1 hle, hx2⟩
      simp [HalfOpenInterval.diffInterval, h]

end Intervals

section IntervalOperations

private noncomputable def diffList
    (I : HalfOpenInterval) : List HalfOpenInterval → Finset HalfOpenInterval
  | [] => {I}
  | J :: Js => by
      classical
      exact (diffList I Js).biUnion (fun K ↦ K.diffInterval J)

private lemma mem_diffList_subset {I K : HalfOpenInterval} {Js : List HalfOpenInterval}
    (hK : K ∈ diffList I Js) :
    K.toSet ⊆ I.toSet := by
  classical
  induction Js generalizing K with
  | nil =>
      rw [diffList, Finset.mem_singleton] at hK
      rw [hK]
  | cons J Js ih =>
      rw [diffList, Finset.mem_biUnion] at hK
      obtain ⟨M, hM, hKM⟩ := hK
      exact (M.mem_diffInterval_subset hKM).trans (ih hM)

private lemma pairwiseDisjoint_diffList (I : HalfOpenInterval) (Js : List HalfOpenInterval) :
    Set.Pairwise (diffList I Js : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet) := by
  classical
  induction Js with
  | nil =>
      simp [diffList]
  | cons J Js ih =>
      intro A hA B hB hne
      simp only [Finset.mem_coe, diffList, Finset.mem_biUnion] at hA hB
      obtain ⟨MA, hMA, hAMA⟩ := hA
      obtain ⟨MB, hMB, hBMB⟩ := hB
      by_cases hM : MA = MB
      · subst hM
        exact HalfOpenInterval.pairwiseDisjoint_diffInterval MA J hAMA hBMB hne
      · exact Disjoint.mono (MA.mem_diffInterval_subset hAMA) (MB.mem_diffInterval_subset hBMB)
          (ih hMA hMB hM)

private lemma biUnion_diffList (I : HalfOpenInterval) (Js : List HalfOpenInterval) :
    (⋃ K ∈ diffList I Js, K.toSet) = I.toSet \ (⋃ J ∈ Js, J.toSet) := by
  classical
  induction Js with
  | nil =>
      simp [diffList]
  | cons J Js ih =>
      have h1 : (⋃ K ∈ diffList I (J :: Js), K.toSet) =
          ⋃ M ∈ diffList I Js, ⋃ K ∈ M.diffInterval J, K.toSet := by
        ext x
        simp only [diffList, Set.mem_iUnion, Finset.mem_biUnion, exists_prop]
        constructor
        · rintro ⟨K, ⟨M, hM, hKM⟩, hx⟩
          exact ⟨M, hM, K, hKM, hx⟩
        · rintro ⟨M, hM, K, hKM, hx⟩
          exact ⟨K, ⟨M, hM, hKM⟩, hx⟩
      rw [h1]
      simp_rw [HalfOpenInterval.biUnion_diffInterval]
      have h2 : (⋃ M ∈ diffList I Js, M.toSet \ J.toSet) =
          (⋃ M ∈ diffList I Js, M.toSet) \ J.toSet := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_sdiff, exists_prop]
        constructor
        · rintro ⟨M, hM, hxM, hxJ⟩
          exact ⟨⟨M, hM, hxM⟩, hxJ⟩
        · rintro ⟨⟨M, hM, hxM⟩, hxJ⟩
          exact ⟨M, hM, hxM, hxJ⟩
      rw [h2, ih]
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, List.mem_cons]
      constructor
      · rintro ⟨⟨hxI, hJs⟩, hxJ⟩
        refine ⟨hxI, ?_⟩
        rintro ⟨K, rfl | hK, hxK⟩
        · exact hxJ hxK
        · exact hJs ⟨K, hK, hxK⟩
      · rintro ⟨hxI, hall⟩
        refine ⟨⟨hxI, ?_⟩, fun hxJ ↦ hall ⟨J, Or.inl rfl, hxJ⟩⟩
        rintro ⟨K, hK, hxK⟩
        exact hall ⟨K, Or.inr hK, hxK⟩

private lemma mem_diffList_of_prefix {K : HalfOpenInterval} {Js : List HalfOpenInterval}
    {a : ℝ} (ha1 : K.lo ≤ a) (ha2 : a < K.hi)
    (hJ : ∀ J ∈ Js, Disjoint J.toSet K.toSet ∨ J.toSet ⊆ Set.Ico K.lo a) :
    ∃ M ∈ diffList K Js, K.lo ≤ M.lo ∧ M.lo ≤ a ∧ M.hi = K.hi := by
  classical
  induction Js with
  | nil =>
      exact ⟨K, Finset.mem_singleton.mpr rfl, le_rfl, ha1, rfl⟩
  | cons J Js ih =>
      obtain ⟨M, hM, hKM, hMa, hMhi⟩ := ih (fun J' hJ' ↦ hJ J' (List.mem_cons_of_mem J hJ'))
      have right_step : J.hi ≤ a →
          ∃ M' ∈ diffList K (J :: Js), K.lo ≤ M'.lo ∧ M'.lo ≤ a ∧ M'.hi = K.hi := fun hJa ↦ by
        have hlt : max M.lo J.hi < M.hi := max_lt M.lt (by linarith)
        exact ⟨⟨max M.lo J.hi, M.hi, M.nonneg.trans (le_max_left _ _), hlt⟩,
          Finset.mem_biUnion.mpr ⟨M, hM, by simp [HalfOpenInterval.diffInterval, hlt]⟩,
          hKM.trans (le_max_left _ _), max_le hMa hJa, hMhi⟩
      rcases hJ J List.mem_cons_self with hdisj | hsub
      · rw [HalfOpenInterval.disjoint_toSet_iff] at hdisj
        rcases hdisj with hle | hle
        · exact right_step (hle.trans ha1)
        · have hlt : M.lo < min M.hi J.lo := lt_min M.lt (by linarith)
          have hhi : (⟨M.lo, min M.hi J.lo, M.nonneg, hlt⟩ : HalfOpenInterval).hi = K.hi := by
            simp [hMhi, min_eq_left hle]
          exact ⟨⟨M.lo, min M.hi J.lo, M.nonneg, hlt⟩,
            Finset.mem_biUnion.mpr ⟨M, hM, by simp [HalfOpenInterval.diffInterval, hlt]⟩,
            hKM, hMa, hhi⟩
      · refine right_step (by_contra fun hlt ↦ ?_)
        push Not at hlt
        have h2 : a < min J.hi (a + 1) := lt_min hlt (by linarith)
        have hlo_mem : J.lo ∈ J.toSet := Set.left_mem_Ico.mpr J.lt
        have hmid : (a + min J.hi (a + 1)) / 2 ∈ J.toSet := by
          rw [HalfOpenInterval.toSet_def, Set.mem_Ico]
          constructor <;> linarith [min_le_left J.hi (a + 1), (hsub hlo_mem).2]
        linarith [(hsub hmid).2, h2]

/-- Set difference of two finite collections `S` and `T` of half-open intervals, decomposed into
pairwise disjoint subintervals of elements of `S`. -/
noncomputable def HalfOpenInterval.diffFinset
    (S T : Finset HalfOpenInterval) : Finset HalfOpenInterval := by
  classical
  exact S.biUnion (fun I ↦ diffList I T.toList)

/-- Prefix preservation for `HalfOpenInterval.diffFinset`: if `K ∈ S` and every interval in `T`
is either disjoint from `K` or contained in `[K.lo, a)` for `K.lo ≤ a < K.hi`, then
`HalfOpenInterval.diffFinset S T` contains a subinterval `[M.lo, K.hi)` with
`K.lo ≤ M.lo ≤ a`. -/
lemma HalfOpenInterval.mem_diffFinset_of_prefix {S T : Finset HalfOpenInterval}
    {K : HalfOpenInterval} (hK : K ∈ S) {a : ℝ} (ha1 : K.lo ≤ a) (ha2 : a < K.hi)
    (hT : ∀ J ∈ T, Disjoint J.toSet K.toSet ∨ J.toSet ⊆ Set.Ico K.lo a) :
    ∃ M ∈ HalfOpenInterval.diffFinset S T, K.lo ≤ M.lo ∧ M.lo ≤ a ∧ M.hi = K.hi := by
  classical
  obtain ⟨M, hM, hKM, hMa, hMhi⟩ :=
    mem_diffList_of_prefix ha1 ha2 (fun J hJ ↦ hT J (Finset.mem_toList.mp hJ))
  exact ⟨M, Finset.mem_biUnion.mpr ⟨K, hK, hM⟩, hKM, hMa, hMhi⟩

lemma HalfOpenInterval.mem_diffFinset_subset {S T : Finset HalfOpenInterval} {K : HalfOpenInterval}
    (hK : K ∈ HalfOpenInterval.diffFinset S T) :
    ∃ I ∈ S, K.toSet ⊆ I.toSet := by
  classical
  rw [HalfOpenInterval.diffFinset, Finset.mem_biUnion] at hK
  obtain ⟨I, hI, hKI⟩ := hK
  exact ⟨I, hI, mem_diffList_subset hKI⟩

lemma HalfOpenInterval.pairwiseDisjoint_diffFinset {S T : Finset HalfOpenInterval}
    (hS : Set.Pairwise (S : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet)) :
    Set.Pairwise (HalfOpenInterval.diffFinset S T : Set HalfOpenInterval)
      (fun A B ↦ Disjoint A.toSet B.toSet) := by
  classical
  intro A hA B hB hne
  simp only [Finset.mem_coe, HalfOpenInterval.diffFinset, Finset.mem_biUnion] at hA hB
  obtain ⟨IA, hIA, hAIA⟩ := hA
  obtain ⟨IB, hIB, hBIB⟩ := hB
  by_cases hI : IA = IB
  · subst hI
    exact pairwiseDisjoint_diffList IA T.toList hAIA hBIB hne
  · exact Disjoint.mono (mem_diffList_subset hAIA) (mem_diffList_subset hBIB) (hS hIA hIB hI)

lemma HalfOpenInterval.biUnion_diffFinset (S T : Finset HalfOpenInterval) :
    (⋃ K ∈ HalfOpenInterval.diffFinset S T, K.toSet) =
      (⋃ I ∈ S, I.toSet) \ (⋃ J ∈ T, J.toSet) := by
  classical
  have h1 : (⋃ K ∈ HalfOpenInterval.diffFinset S T, K.toSet) =
      ⋃ I ∈ S, ⋃ K ∈ diffList I T.toList, K.toSet := by
    ext x
    simp only [HalfOpenInterval.diffFinset, Set.mem_iUnion, Finset.mem_biUnion, exists_prop]
    constructor
    · rintro ⟨K, ⟨I, hI, hKI⟩, hx⟩
      exact ⟨I, hI, K, hKI, hx⟩
    · rintro ⟨I, hI, K, hKI, hx⟩
      exact ⟨K, ⟨I, hI, hKI⟩, hx⟩
  rw [h1]
  simp_rw [biUnion_diffList]
  ext x
  simp only [Set.mem_iUnion, Set.mem_sdiff, exists_prop, Finset.mem_toList]
  constructor
  · rintro ⟨I, hI, hxI, hT⟩
    exact ⟨⟨I, hI, hxI⟩, hT⟩
  · rintro ⟨⟨I, hI, hxI⟩, hT⟩
    exact ⟨I, hI, hxI, hT⟩

private noncomputable def selectAux : ℕ → Finset HalfOpenInterval → ℝ → Finset HalfOpenInterval
  | 0, _, _ => ∅
  | n + 1, S, M => by
      classical
      exact
        if hne : S.Nonempty then
          let I := hne.choose
          if h0 : M ≤ 0 then ∅
          else if M ≤ I.len then
            {⟨I.lo, I.lo + M, I.nonneg, lt_add_of_pos_right I.lo (not_le.mp h0)⟩}
          else
            insert I (selectAux n (S.erase I) (M - I.len))
        else ∅

private lemma selectAux_spec (n : ℕ) (S : Finset HalfOpenInterval) (hcard : S.card ≤ n)
    (hS : Set.Pairwise (S : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet))
    (M : ℝ) (hM0 : 0 ≤ M) (hMS : M ≤ ∑ I ∈ S, I.len) :
    (∀ K ∈ selectAux n S M, ∃ I ∈ S, K.toSet ⊆ I.toSet) ∧
      Set.Pairwise (selectAux n S M : Set HalfOpenInterval)
        (fun A B ↦ Disjoint A.toSet B.toSet) ∧
      ∑ K ∈ selectAux n S M, K.len = M := by
  classical
  induction n generalizing S M with
  | zero =>
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hS0
      simp only [Finset.sum_empty] at hMS
      have hM : M = 0 := le_antisymm hMS hM0
      simp [selectAux, hM]
  | succ n ih =>
      by_cases hne : S.Nonempty
      · let I := hne.choose
        have hIS : I ∈ S := hne.choose_spec
        by_cases hMle0 : M ≤ 0
        · have hM : M = 0 := le_antisymm hMle0 hM0
          have hsel : selectAux (n + 1) S M = ∅ := by
            dsimp only [selectAux]
            split_ifs; rfl
          rw [hsel, hM]
          simp
        · have hMpos : 0 < M := not_le.mp hMle0
          by_cases hMI : M ≤ I.len
          · let K : HalfOpenInterval :=
              ⟨I.lo, I.lo + M, I.nonneg, lt_add_of_pos_right I.lo hMpos⟩
            have hsel : selectAux (n + 1) S M = {K} := by
              dsimp only [selectAux]
              split_ifs; rfl
            rw [hsel]
            refine ⟨fun K' hK' ↦ ?_, by simp, ?_⟩
            · rw [Finset.mem_singleton.mp hK']
              exact ⟨I, hIS, Set.Ico_subset_Ico_right (by linarith [I.len_def])⟩
            · simp [HalfOpenInterval.len, K]
          · have hIM : I.len < M := not_le.mp hMI
            have hsel : selectAux (n + 1) S M = insert I (selectAux n (S.erase I) (M - I.len)) := by
              dsimp only [selectAux]
              split_ifs; rfl
            have hcard' : (S.erase I).card ≤ n := by
              have h1 := Finset.card_erase_lt_of_mem hIS
              omega
            have hS' : Set.Pairwise ((S.erase I : Finset HalfOpenInterval) : Set HalfOpenInterval)
                (fun A B ↦ Disjoint A.toSet B.toSet) :=
              hS.mono (Finset.coe_subset.mpr (Finset.erase_subset I S))
            have hsum' : M - I.len ≤ ∑ J ∈ S.erase I, J.len := by
              have hadd := Finset.add_sum_erase S HalfOpenInterval.len hIS
              linarith
            obtain ⟨ih_sub, ih_disj, ih_sum⟩ :=
              ih (S.erase I) hcard' hS' (M - I.len) (sub_nonneg.mpr hIM.le) hsum'
            have hInot : I ∉ selectAux n (S.erase I) (M - I.len) := by
              intro hmem
              obtain ⟨J, hJ, hIJ⟩ := ih_sub I hmem
              obtain ⟨hJI_ne, hJS⟩ := Finset.mem_erase.mp hJ
              have hdisj := hS hIS hJS hJI_ne.symm
              exact Set.not_disjoint_iff.mpr
                ⟨I.lo, Set.left_mem_Ico.mpr I.lt, hIJ (Set.left_mem_Ico.mpr I.lt)⟩ hdisj
            rw [hsel]
            refine ⟨fun K hK ↦ ?_, ?_, ?_⟩
            · rcases Finset.mem_insert.mp hK with rfl | hK
              · exact ⟨I, hIS, Set.Subset.rfl⟩
              · obtain ⟨J, hJ, hKJ⟩ := ih_sub K hK
                exact ⟨J, Finset.erase_subset I S hJ, hKJ⟩
            · rw [Finset.coe_insert, Set.pairwise_insert]
              refine ⟨ih_disj, fun K hK _ ↦ ?_⟩
              obtain ⟨J, hJ, hKJ⟩ := ih_sub K hK
              obtain ⟨hJI_ne, hJS⟩ := Finset.mem_erase.mp hJ
              have hdisj := (hS hIS hJS hJI_ne.symm).mono_right hKJ
              exact ⟨hdisj, hdisj.symm⟩
            · rw [Finset.sum_insert hInot, ih_sum]
              ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp only [Finset.sum_empty] at hMS
        have hM : M = 0 := le_antisymm hMS hM0
        simp [selectAux, hM]

private lemma selectAux_prefix (n : ℕ) (S : Finset HalfOpenInterval) (hcard : S.card ≤ n)
    (hS : Set.Pairwise (S : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet))
    (M : ℝ) (hM0 : 0 ≤ M) (hMS : M ≤ ∑ I ∈ S, I.len) :
    ∀ I ∈ S, (∀ K ∈ selectAux n S M, Disjoint K.toSet I.toSet) ∨
      (∃ K ∈ selectAux n S M, K.lo = I.lo ∧ K.hi ≤ I.hi ∧
        (⋃ K' ∈ selectAux n S M, K'.toSet) ∩ I.toSet = K.toSet) := by
  classical
  induction n generalizing S M with
  | zero =>
      obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      simp
  | succ n ih =>
      intro I hI
      by_cases hne : S.Nonempty
      · let I₀ := hne.choose
        have hI₀S : I₀ ∈ S := hne.choose_spec
        by_cases hMle0 : M ≤ 0
        · have hsel : selectAux (n + 1) S M = ∅ := by
            dsimp [selectAux]
            split_ifs
            rfl
          rw [hsel]
          simp
        · have hMpos : 0 < M := not_le.mp hMle0
          by_cases hMI : M ≤ I₀.len
          · let K₀ : HalfOpenInterval :=
              ⟨I₀.lo, I₀.lo + M, I₀.nonneg, lt_add_of_pos_right I₀.lo hMpos⟩
            have hsel : selectAux (n + 1) S M = {K₀} := by
              dsimp [selectAux]
              split_ifs
              rfl
            rw [hsel]
            have hK₀_hi : K₀.hi ≤ I₀.hi := by
              have := I₀.len_def
              change I₀.lo + M ≤ I₀.hi
              linarith
            have hK₀_sub : K₀.toSet ⊆ I₀.toSet := by
              rw [HalfOpenInterval.toSet_def, HalfOpenInterval.toSet_def]
              exact Set.Ico_subset_Ico_right hK₀_hi
            by_cases hII₀ : I = I₀
            · obtain rfl := hII₀
              exact Or.inr ⟨K₀, Finset.mem_singleton.mpr rfl, rfl, hK₀_hi,
                by simpa using Set.inter_eq_right.mpr hK₀_sub⟩
            · exact Or.inl fun K hK ↦ (Finset.mem_singleton.mp hK) ▸
                (hS hI₀S hI (Ne.symm hII₀)).mono_left hK₀_sub
          · have hIM : I₀.len < M := not_le.mp hMI
            have hsel : selectAux (n + 1) S M =
                insert I₀ (selectAux n (S.erase I₀) (M - I₀.len)) := by
              dsimp [selectAux]
              split_ifs
              rfl
            have ih' := ih (S.erase I₀) (by have := Finset.card_erase_lt_of_mem hI₀S; omega)
              (hS.mono (Finset.coe_subset.mpr (Finset.erase_subset I₀ S)))
              (M - I₀.len) (sub_nonneg.mpr hIM.le)
              (by have := Finset.add_sum_erase S HalfOpenInterval.len hI₀S; linarith)
            rw [hsel]
            by_cases hII₀ : I = I₀
            · obtain rfl := hII₀
              refine Or.inr ⟨I₀, Finset.mem_insert_self I₀ _, rfl, le_rfl, ?_⟩
              ext x
              simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert, exists_prop]
              exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨I₀, Or.inl rfl, hx⟩, hx⟩⟩
            · have hdisj₀ : Disjoint I₀.toSet I.toSet := hS hI₀S hI (Ne.symm hII₀)
              rcases ih' I (Finset.mem_erase.mpr ⟨hII₀, hI⟩) with hdisj | ⟨K, hK, hlo, hhi, hinter⟩
              · exact Or.inl fun K hK ↦ (Finset.mem_insert.mp hK).elim (· ▸ hdisj₀) (hdisj K)
              · refine Or.inr ⟨K, Finset.mem_insert_of_mem hK, hlo, hhi, ?_⟩
                have heq : (⋃ K' ∈ insert I₀ (selectAux n (S.erase I₀) (M - I₀.len)),
                    K'.toSet) ∩ I.toSet =
                    (⋃ K' ∈ selectAux n (S.erase I₀) (M - I₀.len), K'.toSet) ∩ I.toSet := by
                  ext x
                  simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert, exists_prop]
                  exact ⟨fun ⟨⟨K', hK', hxK'⟩, hxI⟩ ↦
                    ⟨⟨K', hK'.elim (fun h ↦ absurd hxI (Set.disjoint_left.mp hdisj₀ (h ▸ hxK'))) id,
                      hxK'⟩, hxI⟩,
                    fun ⟨⟨K', hK', hxK'⟩, hxI⟩ ↦ ⟨⟨K', Or.inr hK', hxK'⟩, hxI⟩⟩
                rw [heq, hinter]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hI
        simp at hI

/-- Selects a pairwise disjoint subcollection `T` of subintervals of `S` whose total length equals
`M`, whenever `0 ≤ M ≤ ∑ I ∈ S, I.len`. -/
noncomputable def HalfOpenInterval.selectMeasure
    (S : Finset HalfOpenInterval) (M : ℝ) : Finset HalfOpenInterval :=
  selectAux S.card S M

lemma HalfOpenInterval.selectMeasure_spec {S : Finset HalfOpenInterval}
    (hS : Set.Pairwise (S : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet))
    {M : ℝ} (hM0 : 0 ≤ M) (hMS : M ≤ ∑ I ∈ S, I.len) :
    (∀ K ∈ HalfOpenInterval.selectMeasure S M, ∃ I ∈ S, K.toSet ⊆ I.toSet) ∧
      Set.Pairwise (HalfOpenInterval.selectMeasure S M : Set HalfOpenInterval)
        (fun A B ↦ Disjoint A.toSet B.toSet) ∧
      ∑ K ∈ HalfOpenInterval.selectMeasure S M, K.len = M :=
  selectAux_spec S.card S le_rfl hS M hM0 hMS

/-- Prefix property of `HalfOpenInterval.selectMeasure`: each element `I ∈ S` is either
disjoint from all selected intervals or intersects the union of selected intervals in a left
subinterval `[I.lo, K.hi)` for a unique `K` in the selection. -/
lemma HalfOpenInterval.selectMeasure_prefix {S : Finset HalfOpenInterval}
    (hS : Set.Pairwise (S : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet))
    (M : ℝ) (hM0 : 0 ≤ M) (hMS : M ≤ ∑ I ∈ S, I.len) :
    ∀ I ∈ S, (∀ K ∈ HalfOpenInterval.selectMeasure S M, Disjoint K.toSet I.toSet) ∨
      (∃ K ∈ HalfOpenInterval.selectMeasure S M, K.lo = I.lo ∧ K.hi ≤ I.hi ∧
        (⋃ K' ∈ HalfOpenInterval.selectMeasure S M, K'.toSet) ∩ I.toSet = K.toSet) :=
  selectAux_prefix S.card S le_rfl hS M hM0 hMS

/-- Lebesgue measure of a finite disjoint union of `HalfOpenInterval`s. -/
lemma volume_biUnion_halfOpenInterval {ι : Type*} (s : Finset ι) (f : ι → HalfOpenInterval)
    (hs : Set.Pairwise (s : Set ι) (fun i j ↦ Disjoint (f i).toSet (f j).toSet)) :
    volume (⋃ i ∈ s, (f i).toSet) = ∑ i ∈ s, ENNReal.ofReal (f i).len := by
  rw [measure_biUnion_finset hs (fun i _ ↦ (f i).measurableSet)]
  exact Finset.sum_congr rfl fun i _ ↦ (f i).volume_toSet

/-- Real Lebesgue measure of a finite disjoint union of `HalfOpenInterval`s. -/
lemma volume_real_biUnion_halfOpenInterval {ι : Type*} (s : Finset ι) (f : ι → HalfOpenInterval)
    (hs : Set.Pairwise (s : Set ι) (fun i j ↦ Disjoint (f i).toSet (f j).toSet)) :
    volume.real (⋃ i ∈ s, (f i).toSet) = ∑ i ∈ s, (f i).len := by
  rw [measureReal_def, volume_biUnion_halfOpenInterval s f hs,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (f i).len_nonneg

end IntervalOperations

/-! ### Right-Continuous Step Functions on `\mathbb{R}_+` -/

section StepFunctions

/-- A function `f : ℝ → ℝ` is a right-continuous step function on `\mathbb{R}_+` with finitely
many steps if there exists a strictly increasing finite grid `0 = t_0 < t_1 < ... < t_m` such
that `f` is constant on each `[t_r, t_{r+1})` and constant on `[t_m, ∞)`. -/
@[expose] def IsRightContStepFun (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧
    (∀ r : Fin m, ∃ c, ∀ x ∈ Set.Ico (t r.castSucc) (t r.succ), f x = c) ∧
    (∃ c, ∀ x ∈ Set.Ici (t (Fin.last m)), f x = c)

lemma isRightContStepFun_def (f : ℝ → ℝ) :
    IsRightContStepFun f ↔
      ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧
        (∀ r : Fin m, ∃ c, ∀ x ∈ Set.Ico (t r.castSucc) (t r.succ), f x = c) ∧
        (∃ c, ∀ x ∈ Set.Ici (t (Fin.last m)), f x = c) :=
  Iff.rfl

/-- Constant functions are right-continuous step functions. -/
lemma isRightContStepFun_const (c : ℝ) : IsRightContStepFun (fun _ ↦ c) :=
  ⟨0, fun _ ↦ 0, fun i j hij ↦ absurd hij (by omega), rfl,
    fun r ↦ Fin.elim0 r, ⟨c, fun _ _ ↦ rfl⟩⟩

private lemma grid_point_trichotomy {m : ℕ} (t : Fin (m + 1) → ℝ) (ht0 : t 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    (∃ r : Fin m, x ∈ Set.Ico (t r.castSucc) (t r.succ)) ∨ x ∈ Set.Ici (t (Fin.last m)) := by
  classical
  by_cases hlast : t (Fin.last m) ≤ x
  · exact Or.inr hlast
  · push Not at hlast
    have hex : ∃ k : ℕ, ∃ hk : k < m + 1, x < t ⟨k, hk⟩ := ⟨m, Nat.lt_succ_self m, hlast⟩
    let k := Nat.find hex
    obtain ⟨hk_lt, hk_x⟩ := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra! hk0
      have hk0' : k = 0 := by omega
      have hk_eq : (⟨k, hk_lt⟩ : Fin (m + 1)) = 0 := Fin.ext hk0'
      rw [hk_eq, ht0] at hk_x
      linarith
    let r : Fin m := ⟨k - 1, by omega⟩
    have hr_succ : r.succ = ⟨k, hk_lt⟩ := Fin.ext (by simp [r]; omega)
    have hle : t r.castSucc ≤ x := by
      by_contra! hgt
      exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, hgt⟩
    exact Or.inl ⟨r, hle, hr_succ ▸ hk_x⟩

/-- A right-continuous step function on `[0, ∞)` is right-continuous at every `x ≥ 0`. -/
lemma IsRightContStepFun.continuousWithinAt {f : ℝ → ℝ} (hf : IsRightContStepFun f)
    {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt f (Set.Ici x) x := by
  obtain ⟨m, t, _, ht0, hstep, c_inf, htail⟩ := hf
  rcases grid_point_trichotomy t ht0 hx with ⟨r, hxr⟩ | hxt
  · obtain ⟨c, hc⟩ := hstep r
    have hnhds : Set.Ico x (t r.succ) ∈ nhdsWithin x (Set.Ici x) :=
      Ico_mem_nhdsGE hxr.2
    refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const
      (Filter.eventually_of_mem hnhds fun y hy ↦ ?_) (hc x hxr)
    exact hc y ⟨hxr.1.trans hy.1, hy.2⟩
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_) (htail x hxt)
    exact htail y (hxt.trans hy)

/-- Every level or predicate sublevel `{x ≥ 0 | P (f x)}` of a right-continuous step function is
Lebesgue measurable, for any predicate `P : ℝ → Prop`. -/
lemma IsRightContStepFun.measurableSet_setOf {f : ℝ → ℝ} (hf : IsRightContStepFun f)
    (P : ℝ → Prop) :
    MeasurableSet {x : ℝ | 0 ≤ x ∧ P (f x)} := by
  classical
  obtain ⟨m, t, ht_mono, ht0, hstep, c_inf, htail⟩ := hf
  choose c hc using hstep
  have h_eq : {x : ℝ | 0 ≤ x ∧ P (f x)} =
      (⋃ r ∈ Finset.univ.filter (fun r : Fin m ↦ P (c r)),
        Set.Ico (t r.castSucc) (t r.succ)) ∪
      (if P c_inf then Set.Ici (t (Fin.last m)) else ∅) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hPx⟩
      rcases grid_point_trichotomy t ht0 hx with ⟨r, hxr⟩ | hxt
      · refine Or.inl ⟨r, ?_, hxr⟩
        rwa [← hc r x hxr]
      · refine Or.inr ?_
        rw [htail x hxt] at hPx
        simp [hPx, hxt]
    · rintro (⟨r, hPr, hxr⟩ | hxt)
      · have hx0 : 0 ≤ x := (ht0 ▸ ht_mono.monotone (Fin.zero_le r.castSucc)).trans hxr.1
        exact ⟨hx0, (hc r x hxr).symm ▸ hPr⟩
      · split_ifs at hxt with hP
        · have hx0 : 0 ≤ x := (ht0 ▸ ht_mono.monotone (Fin.zero_le (Fin.last m))).trans hxt
          exact ⟨hx0, (htail x hxt).symm ▸ hP⟩
        · simp at hxt
  rw [h_eq]
  refine MeasurableSet.union
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico) ?_
  split_ifs
  · exact measurableSet_Ici
  · exact MeasurableSet.empty

/-- A right-continuous step function takes only finitely many values on `[0, ∞)`. -/
lemma IsRightContStepFun.finite_range_on_Ici {f : ℝ → ℝ} (hf : IsRightContStepFun f) :
    ∃ S : Finset ℝ, ∀ x, 0 ≤ x → f x ∈ S := by
  classical
  obtain ⟨m, t, _, ht0, hstep, c_inf, htail⟩ := hf
  choose c hc using hstep
  refine ⟨insert c_inf (Finset.univ.image c), fun x hx ↦ ?_⟩
  rcases grid_point_trichotomy t ht0 hx with ⟨r, hxr⟩ | hxt
  · rw [hc r x hxr]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ r))
  · rw [htail x hxt]
    exact Finset.mem_insert_self _ _

/-- Inserting finitely many nonnegative breakpoints into the grid of a right-continuous step
function produces a refined grid for the same function. -/
lemma IsRightContStepFun.exists_grid_inserting {f : ℝ → ℝ} (hf : IsRightContStepFun f)
    (P : Finset ℝ) (hP : ∀ x ∈ P, 0 ≤ x) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧
      (∀ p ∈ P, ∃ k : Fin (m + 1), t k = p) ∧
      (∀ r : Fin m, ∃ c, ∀ x ∈ Set.Ico (t r.castSucc) (t r.succ), f x = c) ∧
      (∃ c, ∀ x ∈ Set.Ici (t (Fin.last m)), f x = c) := by
  classical
  obtain ⟨m₀, t₀, ht₀_mono, ht₀_zero, hstep₀, c_inf, htail₀⟩ := hf
  let S : Finset ℝ := (Finset.univ.image t₀) ∪ P
  have hS_nonneg : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact ht₀_zero ▸ ht₀_mono.monotone (Fin.zero_le k)
    · exact hP x hx
  have h0S : (0 : ℝ) ∈ S :=
    Finset.mem_union_left P (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ht₀_zero⟩)
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  let m : ℕ := S.card - 1
  have hm : S.card = m + 1 := (Nat.succ_pred_eq_of_pos hcard).symm
  let e : Fin (m + 1) ≃o S := S.orderIsoOfFin hm
  let t : Fin (m + 1) → ℝ := fun k ↦ (e k).1
  have ht_mono : StrictMono t := fun a b hab ↦ e.strictMono hab
  have ht_zero : t 0 = 0 := by
    apply le_antisymm _ (hS_nonneg (t 0) (e 0).2)
    obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), t k = 0 := by
      refine ⟨e.symm ⟨0, h0S⟩, ?_⟩
      simp [t]
    rw [← hk]
    exact ht_mono.monotone (Fin.zero_le k)
  refine ⟨m, t, ht_mono, ht_zero, fun p hp ↦ ?_, fun r ↦ ?_, c_inf, fun x hx ↦ ?_⟩
  · refine ⟨e.symm ⟨p, Finset.mem_union_right _ hp⟩, ?_⟩
    simp [t]
  · have htr_nonneg : 0 ≤ t r.castSucc := ht_zero ▸ ht_mono.monotone (Fin.zero_le r.castSucc)
    rcases grid_point_trichotomy t₀ ht₀_zero htr_nonneg with ⟨r₀, htr_mem⟩ | htr_tail
    · obtain ⟨c, hc⟩ := hstep₀ r₀
      have hsucc_le : t r.succ ≤ t₀ r₀.succ := by
        by_contra! hgt
        obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), t k = t₀ r₀.succ := by
          refine ⟨e.symm ⟨t₀ r₀.succ, Finset.mem_union_left P
            (Finset.mem_image_of_mem t₀ (Finset.mem_univ _))⟩, ?_⟩
          simp [t]
        have hk1 : (r.castSucc : ℕ) < (k : ℕ) := ht_mono.lt_iff_lt.mp (hk ▸ htr_mem.2)
        have hk2 : (k : ℕ) < (r.succ : ℕ) := ht_mono.lt_iff_lt.mp (hk ▸ hgt)
        simp only [Fin.val_castSucc, Fin.val_succ] at hk1 hk2
        omega
      exact ⟨c, fun x hx ↦ hc x ⟨htr_mem.1.trans hx.1, hx.2.trans_le hsucc_le⟩⟩
    · exact ⟨c_inf, fun x hx ↦ htail₀ x (htr_tail.trans hx.1)⟩
  · have hlast_ge : t₀ (Fin.last m₀) ≤ t (Fin.last m) := by
      obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), t k = t₀ (Fin.last m₀) := by
        refine ⟨e.symm ⟨t₀ (Fin.last m₀), Finset.mem_union_left P
          (Finset.mem_image_of_mem t₀ (Finset.mem_univ _))⟩, ?_⟩
        simp [t]
      rw [← hk]
      exact ht_mono.monotone (Fin.le_last k)
    exact htail₀ x (hlast_ge.trans hx)

/-- Two right-continuous step functions on `[0, ∞)` admit a common sorted grid
`0 = t_0 < t_1 < ... < t_m` on each interval of which both are constant. -/
lemma IsRightContStepFun.exists_common_grid {f g : ℝ → ℝ}
    (hf : IsRightContStepFun f) (hg : IsRightContStepFun g) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧
      (∀ r : Fin m, ∃ cf cg,
        ∀ x ∈ Set.Ico (t r.castSucc) (t r.succ), f x = cf ∧ g x = cg) ∧
      (∃ cf cg, ∀ x ∈ Set.Ici (t (Fin.last m)), f x = cf ∧ g x = cg) := by
  obtain ⟨m₁, t₁, ht₁_mono, ht₁_zero, _, _, _⟩ := id hf
  have ht₁_nonneg : ∀ x ∈ Finset.univ.image t₁, 0 ≤ x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact ht₁_zero ▸ ht₁_mono.monotone (Fin.zero_le k)
  obtain ⟨m, t, ht_mono, ht_zero, _, hg_step, cg_inf, hg_tail⟩ :=
    IsRightContStepFun.exists_grid_inserting hg (Finset.univ.image t₁) ht₁_nonneg
  have ht_nonneg : ∀ x ∈ Finset.univ.image t, 0 ≤ x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact ht_zero ▸ ht_mono.monotone (Fin.zero_le k)
  obtain ⟨m', t', ht'_mono, ht'_zero, hmem', hf_step, cf_inf, hf_tail⟩ :=
    IsRightContStepFun.exists_grid_inserting hf (Finset.univ.image t) ht_nonneg
  refine ⟨m', t', ht'_mono, ht'_zero, fun r ↦ ?_, ⟨cf_inf, cg_inf, fun x hx ↦ ?_⟩⟩
  · obtain ⟨cf, hcf⟩ := hf_step r
    have htr_nonneg : 0 ≤ t' r.castSucc := ht'_zero ▸ ht'_mono.monotone (Fin.zero_le r.castSucc)
    obtain ⟨cg, hcg⟩ : ∃ cg, ∀ x ∈ Set.Ico (t' r.castSucc) (t' r.succ), g x = cg := by
      rcases grid_point_trichotomy t ht_zero htr_nonneg with ⟨r₀, htr_mem⟩ | htr_tail
      · obtain ⟨cg, hcg⟩ := hg_step r₀
        have hsucc_le : t' r.succ ≤ t r₀.succ := by
          by_contra! hgt
          obtain ⟨k, hk⟩ := hmem' (t r₀.succ) (Finset.mem_image_of_mem t (Finset.mem_univ _))
          have hk1 : (r.castSucc : ℕ) < (k : ℕ) := ht'_mono.lt_iff_lt.mp (hk ▸ htr_mem.2)
          have hk2 : (k : ℕ) < (r.succ : ℕ) := ht'_mono.lt_iff_lt.mp (hk ▸ hgt)
          simp only [Fin.val_castSucc, Fin.val_succ] at hk1 hk2
          omega
        exact ⟨cg, fun x hx ↦ hcg x ⟨htr_mem.1.trans hx.1, hx.2.trans_le hsucc_le⟩⟩
      · exact ⟨cg_inf, fun x hx ↦ hg_tail x (htr_tail.trans hx.1)⟩
    exact ⟨cf, cg, fun x hx ↦ ⟨hcf x hx, hcg x hx⟩⟩
  · have hlast_ge : t (Fin.last m) ≤ t' (Fin.last m') := by
      obtain ⟨k, hk⟩ := hmem' (t (Fin.last m)) (Finset.mem_image_of_mem t (Finset.mem_univ _))
      rw [← hk]
      exact ht'_mono.monotone (Fin.le_last k)
    exact ⟨hf_tail x hx, hg_tail x (hlast_ge.trans hx)⟩

/-- Modifying a right-continuous step function on `[a, b)` (`0 ≤ a ≤ b`) preserves
`IsRightContStepFun`. -/
lemma IsRightContStepFun.update_Ico {f : ℝ → ℝ} (hf : IsRightContStepFun f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (v : ℝ) :
    IsRightContStepFun (fun x ↦ if x ∈ Set.Ico a b then v else f x) := by
  have hP : ∀ x ∈ ({a, b} : Finset ℝ), 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.mp hx]
      exact ha.trans hab
  obtain ⟨m, t, ht_mono, ht_zero, hmem, hstep, c_inf, htail⟩ := hf.exists_grid_inserting {a, b} hP
  obtain ⟨ka, hka⟩ := hmem a (Finset.mem_insert_self a {b})
  obtain ⟨kb, hkb⟩ := hmem b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  refine ⟨m, t, ht_mono, ht_zero, fun r ↦ ?_, ⟨c_inf, fun x hx ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := hstep r
    by_cases hr : ka ≤ r.castSucc ∧ r.succ ≤ kb
    · refine ⟨v, fun x hx ↦ ?_⟩
      have hxab : x ∈ Set.Ico a b :=
        ⟨hka ▸ (ht_mono.monotone hr.1).trans hx.1, hx.2.trans_le (hkb ▸ ht_mono.monotone hr.2)⟩
      simp [hxab]
    · refine ⟨c, fun x hx ↦ ?_⟩
      have hxab : x ∉ Set.Ico a b := by
        rintro ⟨hax, hxb⟩
        have h1 : ka ≤ r.castSucc := by
          by_contra! hlt
          have hlt' : r.succ ≤ ka := hlt
          exact (hx.2.trans_le (hka ▸ ht_mono.monotone hlt')).not_ge hax
        have h2 : r.succ ≤ kb := by
          by_contra! hlt
          have hlt' : kb ≤ r.castSucc := Fin.le_castSucc_iff.mpr hlt
          exact (hxb.trans_le (hkb ▸ ht_mono.monotone hlt')).not_ge hx.1
        exact hr ⟨h1, h2⟩
      simp [hxab, hc x hx]
  · have hxab : x ∉ Set.Ico a b := by
      rintro ⟨_, hxb⟩
      have hle : b ≤ x := (hkb ▸ ht_mono.monotone (Fin.le_last kb)).trans hx
      exact hxb.not_ge hle
    simp [hxab, htail x hx]

/-- Modifying a right-continuous step function on a finite union of `HalfOpenInterval`s
preserves `IsRightContStepFun`. -/
lemma IsRightContStepFun.update_finset_Ico {f : ℝ → ℝ} (hf : IsRightContStepFun f)
    (T : Finset HalfOpenInterval) (v : ℝ) :
    IsRightContStepFun (fun x ↦
      @ite ℝ (x ∈ ⋃ I ∈ T, I.toSet) (Classical.propDecidable _) v (f x)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simpa using hf
  | @insert I T _ ih =>
      have h_eq : (fun x ↦ @ite ℝ (x ∈ ⋃ J ∈ insert I T, J.toSet)
            (Classical.propDecidable _) v (f x)) =
          (fun x ↦ if x ∈ I.toSet then v else
            @ite ℝ (x ∈ ⋃ J ∈ T, J.toSet) (Classical.propDecidable _) v (f x)) := by
        ext x
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_union]
        by_cases hxI : x ∈ I.toSet <;> by_cases hxT : x ∈ ⋃ J ∈ T, J.toSet <;>
          simp [hxI, hxT]
      rw [h_eq]
      simpa [HalfOpenInterval.toSet] using ih.update_Ico I.nonneg I.lt.le v

/-- Modifying a right-continuous step function on `{x | P (f x)}` to a constant `v` preserves
`IsRightContStepFun`. -/
lemma IsRightContStepFun.update_pred {f : ℝ → ℝ} (hf : IsRightContStepFun f)
    (P : ℝ → Prop) [DecidablePred P] (v : ℝ) :
    IsRightContStepFun (fun x ↦ if P (f x) then v else f x) := by
  obtain ⟨m, t, ht_mono, ht_zero, hstep, c_inf, htail⟩ := hf
  refine ⟨m, t, ht_mono, ht_zero, fun r ↦ ?_,
    ⟨if P c_inf then v else c_inf, fun x hx ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := hstep r
    refine ⟨if P c then v else c, fun x hx ↦ ?_⟩
    dsimp only
    rw [hc x hx]
  · dsimp only
    rw [htail x hx]

/-- If a right-continuous step function differs from `c₀` on a set of finite Lebesgue measure on
`[0, ∞)`, its unbounded tail value must equal `c₀`. -/
lemma IsRightContStepFun.tail_eq_of_volume_ne_top {f : ℝ → ℝ} (hf : IsRightContStepFun f)
    {c₀ : ℝ} (hfin : volume {x : ℝ | 0 ≤ x ∧ f x ≠ c₀} ≠ ⊤) :
    ∃ M ≥ 0, ∀ x ≥ M, f x = c₀ := by
  obtain ⟨m, t, ht_mono, ht_zero, _, c_inf, htail⟩ := hf
  have hM0 : 0 ≤ t (Fin.last m) := ht_zero ▸ ht_mono.monotone (Fin.zero_le (Fin.last m))
  refine ⟨t (Fin.last m), hM0, fun x hx ↦ ?_⟩
  rw [htail x hx]
  by_contra hne
  have hsub : Set.Ici (t (Fin.last m)) ⊆ {x : ℝ | 0 ≤ x ∧ f x ≠ c₀} :=
    fun y hy ↦ ⟨hM0.trans hy, (htail y hy).symm ▸ hne⟩
  have htop : volume {x : ℝ | 0 ≤ x ∧ f x ≠ c₀} = ⊤ :=
    top_unique (Real.volume_Ici (a := t (Fin.last m)) ▸ measure_mono hsub)
  exact hfin htop

end StepFunctions

/-! ### Step-Function Classes `\Lambda(k)` and `\Lambda^\delta(k)` -/

section LambdaClasses

/-- A pair `(H, L) : ℝ → ℝ` belongs to `\Lambda(k)` if for all `x ≥ 0`, `0 ≤ L x ≤ 1/2 ≤ H x ≤ 1`,
`H` and `L` are right-continuous step functions with finitely many steps,
`\lambda(H > 1/2) + \lambda(L < 1/2) ≤ k / 2`, and
`((1 - y)/y)(\lambda(H = y) + \lambda(L = y)) = \lambda(H = 1 - y) + \lambda(L = 1 - y)`
for all `y ∈ (0, 1]`. -/
@[expose] def IsLambdaPair (k : ℕ) (H L : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ x → 0 ≤ L x ∧ L x ≤ 1 / 2 ∧ 1 / 2 ≤ H x ∧ H x ≤ 1) ∧
  IsRightContStepFun H ∧ IsRightContStepFun L ∧
  volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} + volume {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ≤
    (k : ℝ≥0∞) / 2 ∧
  ∀ y ∈ Set.Ioc (0 : ℝ) 1,
    ((1 - y) / y) *
        (volume.real {x : ℝ | 0 ≤ x ∧ H x = y} + volume.real {x : ℝ | 0 ≤ x ∧ L x = y}) =
      volume.real {x : ℝ | 0 ≤ x ∧ H x = 1 - y} + volume.real {x : ℝ | 0 ≤ x ∧ L x = 1 - y}

/-- Unfolding formula for `Papers.«arxiv-2211.02446».IsLambdaPair`. -/
lemma isLambdaPair_def (k : ℕ) (H L : ℝ → ℝ) :
    IsLambdaPair k H L ↔
      (∀ x, 0 ≤ x → 0 ≤ L x ∧ L x ≤ 1 / 2 ∧ 1 / 2 ≤ H x ∧ H x ≤ 1) ∧
      IsRightContStepFun H ∧ IsRightContStepFun L ∧
      volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} + volume {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ≤
        (k : ℝ≥0∞) / 2 ∧
      ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        ((1 - y) / y) *
            (volume.real {x : ℝ | 0 ≤ x ∧ H x = y} + volume.real {x : ℝ | 0 ≤ x ∧ L x = y}) =
          volume.real {x : ℝ | 0 ≤ x ∧ H x = 1 - y} + volume.real {x : ℝ | 0 ≤ x ∧ L x = 1 - y} :=
  Iff.rfl

/-- A pair `(H, L)` belongs to `\Lambda^\delta(k)` if `(H, L) ∈ \Lambda(k)`,
`{H ∈ (1/2, δ)} ∪ {L ∈ (1 - δ, 1/2)} = ∅` on `\mathbb{R}_+`, and `{H ≥ L + δ} = {L < 1/2}`
on `\mathbb{R}_+`. -/
@[expose] def IsLambdaDeltaPair (δ : ℝ) (k : ℕ) (H L : ℝ → ℝ) : Prop :=
  IsLambdaPair k H L ∧
  (∀ x, 0 ≤ x → ¬ (1 / 2 < H x ∧ H x < δ)) ∧
  (∀ x, 0 ≤ x → ¬ (1 - δ < L x ∧ L x < 1 / 2)) ∧
  {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} = {x : ℝ | 0 ≤ x ∧ L x < 1 / 2}

/-- Unfolding formula for `Papers.«arxiv-2211.02446».IsLambdaDeltaPair`. -/
lemma isLambdaDeltaPair_def (δ : ℝ) (k : ℕ) (H L : ℝ → ℝ) :
    IsLambdaDeltaPair δ k H L ↔
      IsLambdaPair k H L ∧
      (∀ x, 0 ≤ x → ¬ (1 / 2 < H x ∧ H x < δ)) ∧
      (∀ x, 0 ≤ x → ¬ (1 - δ < L x ∧ L x < 1 / 2)) ∧
      {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} = {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} :=
  Iff.rfl

lemma IsLambdaPair.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {H L : ℝ → ℝ} (h : IsLambdaPair k₁ H L) :
    IsLambdaPair k₂ H L := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans ?_, h.2.2.2.2⟩
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hk) 2

lemma IsLambdaDeltaPair.mono {δ : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {H L : ℝ → ℝ}
    (h : IsLambdaDeltaPair δ k₁ H L) :
    IsLambdaDeltaPair δ k₂ H L :=
  ⟨h.1.mono hk, h.2.1, h.2.2.1, h.2.2.2⟩

lemma IsLambdaPair.volume_H_gt_ne_top {k : ℕ} {H L : ℝ → ℝ} (h : IsLambdaPair k H L) :
    volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} ≠ ⊤ := by
  have hlt : volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} ≤ (k : ℝ≥0∞) / 2 :=
    (le_add_right le_rfl).trans h.2.2.2.1
  exact ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top k) two_ne_zero) hlt

lemma IsLambdaPair.volume_L_lt_ne_top {k : ℕ} {H L : ℝ → ℝ} (h : IsLambdaPair k H L) :
    volume {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ≠ ⊤ := by
  have hlt : volume {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ≤ (k : ℝ≥0∞) / 2 :=
    (le_add_left le_rfl).trans h.2.2.2.1
  exact ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top k) two_ne_zero) hlt

lemma IsLambdaPair.volume_real_sum_le {k : ℕ} {H L : ℝ → ℝ} (h : IsLambdaPair k H L) :
    volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} + volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} ≤
      (k : ℝ) / 2 := by
  rw [measureReal_def, measureReal_def,
    ← ENNReal.toReal_add h.volume_H_gt_ne_top h.volume_L_lt_ne_top]
  have htoReal : ((k : ℝ≥0∞) / 2).toReal = (k : ℝ) / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  rw [← htoReal]
  exact ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top k) two_ne_zero) h.2.2.2.1

/-- Grid decomposition of `(H, L) ∈ \Lambda(k)`: there exists a pairwise disjoint finite family `S`
of `HalfOpenInterval`s covering `[0, M)` on each of which `H` and `L` are constant, while
`H = 1/2` and `L = 1/2` on `[M, ∞)`. -/
lemma IsLambdaPair.exists_interval_partition {k : ℕ} {H L : ℝ → ℝ} (h : IsLambdaPair k H L) :
    ∃ (S : Finset HalfOpenInterval) (M : ℝ), 0 ≤ M ∧
      Set.Pairwise (S : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet) ∧
      (⋃ I ∈ S, I.toSet) = Set.Ico 0 M ∧
      (∀ I ∈ S, ∃ cH cL, ∀ x ∈ I.toSet, H x = cH ∧ L x = cL) ∧
      (∀ x ≥ M, H x = 1 / 2 ∧ L x = 1 / 2) := by
  classical
  obtain ⟨m, t, ht_mono, ht_zero, hstep, cH_inf, cL_inf, htail⟩ :=
    h.2.1.exists_common_grid h.2.2.1
  have hM0 : 0 ≤ t (Fin.last m) := ht_zero ▸ ht_mono.monotone (Fin.zero_le (Fin.last m))
  have htailH : cH_inf = 1 / 2 := by
    have hne_eq : {x : ℝ | 0 ≤ x ∧ H x ≠ 1 / 2} = {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := by
      ext x
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hx
      exact ⟨fun hne ↦ lt_of_le_of_ne (h.1 x hx).2.2.1 hne.symm, ne_of_gt⟩
    obtain ⟨M₁, _, hM₁⟩ := h.2.1.tail_eq_of_volume_ne_top (hne_eq ▸ h.volume_H_gt_ne_top)
    let x := max (t (Fin.last m)) M₁
    have h1 := (htail x (le_max_left _ _)).1
    have h2 := hM₁ x (le_max_right _ _)
    linarith
  have htailL : cL_inf = 1 / 2 := by
    have hne_eq : {x : ℝ | 0 ≤ x ∧ L x ≠ 1 / 2} = {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} := by
      ext x
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hx
      exact ⟨fun hne ↦ lt_of_le_of_ne (h.1 x hx).2.1 hne, ne_of_lt⟩
    obtain ⟨M₂, _, hM₂⟩ := h.2.2.1.tail_eq_of_volume_ne_top (hne_eq ▸ h.volume_L_lt_ne_top)
    let x := max (t (Fin.last m)) M₂
    have h1 := (htail x (le_max_left _ _)).2
    have h2 := hM₂ x (le_max_right _ _)
    linarith
  let mkI : Fin m → HalfOpenInterval := fun r ↦
    ⟨t r.castSucc, t r.succ, ht_zero ▸ ht_mono.monotone (Fin.zero_le r.castSucc),
      ht_mono (by simp [Fin.lt_def])⟩
  have hmkI_inj : Function.Injective mkI := by
    intro r₁ r₂ heq
    have hlo : t r₁.castSucc = t r₂.castSucc := congrArg HalfOpenInterval.lo heq
    have hfin := ht_mono.injective hlo
    exact Fin.ext (by simpa [Fin.ext_iff] using hfin)
  refine ⟨Finset.univ.image mkI, t (Fin.last m), hM0, ?_, ?_, ?_, ?_⟩
  · intro I hI J hJ hIJ
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hJ
    have hr : r₁ ≠ r₂ := fun heq ↦ hIJ (congrArg mkI heq)
    rw [HalfOpenInterval.disjoint_toSet_iff]
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact Or.inl (ht_mono.monotone (by simp [Fin.le_def]; omega))
    · exact Or.inr (ht_mono.monotone (by simp [Fin.le_def]; omega))
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop,
      exists_exists_eq_and, HalfOpenInterval.toSet, Set.mem_Ico, mkI]
    constructor
    · rintro ⟨r, hx1, hx2⟩
      exact ⟨(ht_zero ▸ ht_mono.monotone (Fin.zero_le r.castSucc)).trans hx1,
        hx2.trans_le (ht_mono.monotone (Fin.le_last r.succ))⟩
    · rintro ⟨hx0, hxm⟩
      rcases grid_point_trichotomy t ht_zero hx0 with ⟨r, hxr⟩ | hxt
      · exact ⟨r, hxr⟩
      · exact absurd hxt (not_le.mpr hxm)
  · intro I hI
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hI
    exact hstep r
  · intro x hx
    rw [(htail x hx).1, (htail x hx).2, htailH, htailL]
    exact ⟨rfl, rfl⟩

/-- Supremum of `\lambda(H \ge L + \delta)` over `(H, L) \in \Lambda(n)`. -/
@[expose] noncomputable def lambdaProbSup (n : ℕ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ H L : ℝ → ℝ, IsLambdaPair n H L ∧
    r = volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} }

/-- Supremum of `\lambda(H \ge L + \delta)` over `(H, L) \in \Lambda^\delta(n)`. -/
@[expose] noncomputable def lambdaDeltaProbSup (n : ℕ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ H L : ℝ → ℝ, IsLambdaDeltaPair δ n H L ∧
    r = volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} }

/-- Supremum `\phi = \sup \frac{\lambda(L < 1/2)}{\lambda(H > 1/2) - \lambda(L < 1/2)}` over
`k ≥ 1` and `(H, L) \in \Lambda^\delta(k)` with `\lambda(H > 1/2) > 0`. -/
@[expose] noncomputable def centreRatioSup (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (H L : ℝ → ℝ),
    0 < k ∧ IsLambdaDeltaPair δ k H L ∧
    0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} ∧
    r = volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} /
      (volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} -
        volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2}) }

lemma lambdaProbSup_def (n : ℕ) (δ : ℝ) :
    lambdaProbSup n δ =
      sSup { r : ℝ | ∃ H L : ℝ → ℝ, IsLambdaPair n H L ∧
        r = volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} } := by
  rfl

lemma lambdaDeltaProbSup_def (n : ℕ) (δ : ℝ) :
    lambdaDeltaProbSup n δ =
      sSup { r : ℝ | ∃ H L : ℝ → ℝ, IsLambdaDeltaPair δ n H L ∧
        r = volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} } := by
  rfl

lemma centreRatioSup_def (δ : ℝ) :
    centreRatioSup δ =
      sSup { r : ℝ | ∃ (k : ℕ) (H L : ℝ → ℝ),
        0 < k ∧ IsLambdaDeltaPair δ k H L ∧
        0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} ∧
        r = volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} /
          (volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} -
            volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2}) } := by
  rfl

private lemma isLambdaPair_half (n : ℕ) :
    IsLambdaPair n (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) := by
  refine ⟨fun _ _ ↦ by norm_num, isRightContStepFun_const _, isRightContStepFun_const _,
    ?_, fun y _ ↦ ?_⟩
  · have h1 : {x : ℝ | 0 ≤ x ∧ (1 / 2 : ℝ) < 1 / 2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ lt_irrefl _ hx.2
    rw [h1]
    simp
  · by_cases hy : y = 1 / 2
    · subst hy
      norm_num
    · have hne1 : (1 / 2 : ℝ) ≠ y := Ne.symm hy
      have hne2 : (1 / 2 : ℝ) ≠ 1 - y := fun h ↦ hy (by linarith)
      have hA : {x : ℝ | 0 ≤ x ∧ (1 / 2 : ℝ) = y} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hne1 hx.2
      have hB : {x : ℝ | 0 ≤ x ∧ (1 / 2 : ℝ) = 1 - y} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hne2 hx.2
      rw [hA, hB]
      simp [measureReal_def]

lemma lambdaProbSup_nonempty (n : ℕ) (δ : ℝ) :
    { r : ℝ | ∃ H L : ℝ → ℝ, IsLambdaPair n H L ∧
      r = volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} }.Nonempty :=
  ⟨_, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, isLambdaPair_half n, rfl⟩

lemma lambdaDeltaProbSup_nonempty (n : ℕ) {δ : ℝ} (hδ : 1 / 2 < δ) :
    { r : ℝ | ∃ H L : ℝ → ℝ, IsLambdaDeltaPair δ n H L ∧
      r = volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} }.Nonempty := by
  refine ⟨_, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, ⟨isLambdaPair_half n,
    fun _ _ h ↦ by linarith [h.1], fun _ _ h ↦ by linarith [h.2], ?_⟩, rfl⟩
  ext x
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor <;> intro h <;> linarith

lemma lambdaProbSup_bddAbove (n : ℕ) {δ : ℝ} (hδ : 1 / 2 < δ) :
    BddAbove { r : ℝ | ∃ H L : ℝ → ℝ, IsLambdaPair n H L ∧
      r = volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} } := by
  refine ⟨(n : ℝ) / 2, ?_⟩
  rintro r ⟨H, L, hHL, rfl⟩
  have hsub : {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} ⊆ {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := by
    intro x ⟨hx0, hx⟩
    exact ⟨hx0, by linarith [(hHL.1 x hx0).1]⟩
  have hmono : volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} ≤
      volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} :=
    ENNReal.toReal_mono hHL.volume_H_gt_ne_top (measure_mono hsub)
  calc volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x}
      ≤ volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := hmono
    _ ≤ volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} + volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} :=
        le_add_of_nonneg_right ENNReal.toReal_nonneg
    _ ≤ (n : ℝ) / 2 := hHL.volume_real_sum_le

lemma lambdaDeltaProbSup_bddAbove (n : ℕ) {δ : ℝ} (hδ : 1 / 2 < δ) :
    BddAbove { r : ℝ | ∃ H L : ℝ → ℝ, IsLambdaDeltaPair δ n H L ∧
      r = volume.real {x : ℝ | 0 ≤ x ∧ L x + δ ≤ H x} } := by
  obtain ⟨M, hM⟩ := lambdaProbSup_bddAbove n hδ
  exact ⟨M, by rintro r ⟨H, L, hHL, rfl⟩; exact hM ⟨H, L, hHL.1, rfl⟩⟩

end LambdaClasses

end Papers.arxiv_2211_02446

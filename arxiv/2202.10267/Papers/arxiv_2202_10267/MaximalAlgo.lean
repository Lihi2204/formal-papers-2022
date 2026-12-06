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

public import Papers.arxiv_2202_10267.Defs

/-!
# Maximal-Operator Greedy Algorithm and Weak-$L^1$ Characterization

This module formalizes Section 3 and Theorem C
from Guillermo Rey, *Greedy approximation algorithms for sparse collections* (`arXiv:2202.10267`).

## Main declarations

* `Papers.arxiv_2202_10267.measure_height_gt_le_avgHeight_mul` (Eq. `(3.4)`).
* `Papers.arxiv_2202_10267.maximal_selection_lemma`.
* `Papers.arxiv_2202_10267.approxCarlesonImprovedOrder`,
  `Papers.arxiv_2202_10267.approxCarlesonImprovedTail`,
  `Papers.arxiv_2202_10267.approxCarlesonImprovedConst`,
  `Papers.arxiv_2202_10267.approxCarlesonImprovedSet`,
  `Papers.arxiv_2202_10267.approxCarlesonImproved_key_ineq`.
* `Papers.arxiv_2202_10267.maximal_general_thm_sparse`,
  `Papers.arxiv_2202_10267.maximal_general_thm`.
* `Papers.arxiv_2202_10267.maximal_coro_upper`, `Papers.arxiv_2202_10267.maximal_coro`.
* `Papers.arxiv_2202_10267.weaktype11`, `Papers.arxiv_2202_10267.weaktype11_collection`.

## Source correspondence

Corresponds to Theorem C (`snippet.tex:312-319`) and Section 3 (`snippet.tex:478-645`).

## Formalization Notes

* The weak-`L¹` ratio in Theorem C (`snippet.tex:316, 641`) uses `μ(sh(ℱ))` as defined in
  `Defs.lean`.
* In `maximal_coro` (Corollary 3.3, `snippet.tex:626-631`), `hpos : ∃ i ∈ s, 0 < μ (R i)` is
  required for the lower bound `A ≤ carlesonConstFinset μ R s` because Algorithm 2 initializes
  `A = 1` (`snippet.tex:562`), whereas `carlesonConstFinset μ R s = 0` when `s = ∅` or every set
  has measure zero; `maximal_coro_upper` holds unconditionally without `hpos`.
-/

public noncomputable section

namespace Papers.arxiv_2202_10267

open Filter MeasureTheory Set
open scoped ENNReal

section SelectionLemma

variable {α ι : Type*} [MeasurableSpace α]

private lemma measure_sep_le_add_gt {μ : Measure α} {A : Set α} (hA : MeasurableSet A)
    {f : α → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    μ {x ∈ A | f x ≤ c} + μ {x ∈ A | c < f x} = μ A := by
  have hdisj : Disjoint {x ∈ A | f x ≤ c} {x ∈ A | c < f x} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      rw [mem_sep_iff] at h1 h2; exact h2.2.not_ge h1.2
  rw [← measure_union hdisj (hA.inter (measurableSet_lt measurable_const hf))]
  congr 1; ext y; simp only [mem_union, mem_sep_iff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hy ↦ (le_or_gt _ _).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)⟩

/-- Equation `(3.4)` (`snippet.tex:543`): Markov's inequality bounds the distribution function of
`height R s` in terms of `avgHeight μ R s` and `μ (shadow R (s : Set ι))`. -/
theorem measure_height_gt_le_avgHeight_mul {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < height R s x} ≤
      avgHeight μ R s * μ (shadow R (s : Set ι)) :=
  (measure_lt_height_le_weakL1HeightRatio_mul hR hfin hlam).trans
    (mul_le_mul_left (weakL1HeightRatio_le_avgHeight μ hR) _)

/-- Lemma 3.1 (`snippet.tex:503-512`): under a restricted weak-type bound `M` for the
maximal operator and a weak-$L^1$ bound `Λ` for the height function, some set `R i` (`i ∈ s`)
keeps at least `(1 - η) μ(R i)` measure where `height R s ≤ 2 * Λ * M`. -/
theorem maximal_selection_lemma {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hs : s.Nonempty) (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    {η M Λ : ℝ≥0∞} (hη1 : η < 1) (hM : M ≠ ⊤) (hΛ : Λ ≠ ⊤)
    (hrwt : HasMaximalRWTFinset μ R s η M)
    (hwt : ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < height R s x} ≤
        Λ * μ (shadow R (s : Set ι))) :
    ∃ i ∈ s, (1 - η) * μ (R i) ≤ μ {x ∈ R i | height R s x ≤ 2 * Λ * M} := by
  by_cases hzero : μ (shadow R (s : Set ι)) = 0
  · obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, by simp [le_antisymm ((measure_mono (subset_shadow hi)).trans hzero.le) zero_le]⟩
  have hsh_top : μ (shadow R (s : Set ι)) ≠ ⊤ := (measure_shadow_lt_top hfin).ne
  have hpos_i : ∃ i ∈ s, 0 < μ (R i) ∧ μ (R i) ≠ ⊤ := by
    by_contra! hnone
    have hsum0 : ∑ i ∈ s, μ (R i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      by_contra hnz; exact hfin i hi (hnone i hi (pos_iff_ne_zero.2 hnz))
    exact hzero (le_antisymm ((measure_shadow_le_sum μ s).trans hsum0.le) zero_le)
  have h1M : 1 ≤ M :=
    (one_le_maximalRWTConstFinset hη1 hR hpos_i).trans (maximalRWTConstFinset_le hrwt)
  have hΛpos : 0 < Λ := by
    have hsub : shadow R (s : Set ι) ⊆ {x | ENNReal.ofReal (1 / 2) < height R s x} :=
      fun _ hx ↦ lt_of_lt_of_le (ENNReal.ofReal_lt_one.2 (by norm_num)) (one_le_height_iff.2 hx)
    have hle := (mul_le_mul_right (measure_mono hsub) _).trans (hwt (1 / 2) (by norm_num))
    by_contra! hΛ0; rw [le_antisymm hΛ0 zero_le, zero_mul] at hle
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne' hzero).not_ge hle
  by_contra! hfail
  set B : Set α := {x ∈ shadow R (s : Set ι) | 2 * Λ * M < height R s x}
  have hB_meas : MeasurableSet B := (measurableSet_shadow_finset s hR).inter
    (measurableSet_lt measurable_const (measurable_height hR))
  have hsub_sh :
      shadow R (s : Set ι) ⊆ {x | η < collectionMaximalFinset μ R s (B.indicator 1) x} := by
    intro x hx; rw [mem_shadow] at hx; rcases hx with ⟨i, hi, hxi⟩
    set A_i : Set α := {y ∈ R i | height R s y ≤ 2 * Λ * M}
    set B_i : Set α := {y ∈ R i | 2 * Λ * M < height R s y}
    have hμ_add : μ A_i + μ B_i = μ (R i) :=
      measure_sep_le_add_gt (hR i hi) (measurable_height hR) (2 * Λ * M)
    have hμA_lt : μ A_i < (1 - η) * μ (R i) := hfail i hi
    have hμRi_pos : 0 < μ (R i) := by
      by_contra! h0; rw [le_antisymm h0 zero_le, mul_zero] at hμA_lt; exact not_lt_zero hμA_lt
    have hμ_gt : η * μ (R i) < μ B_i := by
      by_contra! hle
      have hBi_top : μ B_i ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono fun _ hy ↦ by rw [mem_sep_iff] at hy; exact hy.1)
          (hfin i hi).lt_top).ne
      have hsum_lt := ENNReal.add_lt_add_of_lt_of_le hBi_top hμA_lt hle
      rw [hμ_add, ← add_mul, tsub_add_cancel_of_le hη1.le, one_mul] at hsum_lt
      exact hsum_lt.false
    have hBi_eq : B ∩ R i = B_i := by
      ext y; simp only [B, B_i, mem_inter_iff, mem_sep_iff]
      exact ⟨fun ⟨⟨_, h2⟩, hy⟩ ↦ ⟨hy, h2⟩, fun ⟨hy, h2⟩ ↦ ⟨⟨subset_shadow hi hy, h2⟩, hy⟩⟩
    have hdiv_lt : η < μ (B ∩ R i) / μ (R i) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hμRi_pos.ne') (Or.inl (hfin i hi)), hBi_eq]; exact hμ_gt
    have hint_eq : ∫⁻ y in R i, B.indicator (1 : α → ℝ≥0∞) y ∂μ = μ (B ∩ R i) := by
      rw [setLIntegral_indicator hB_meas]; simp [Set.inter_comm]
    refine lt_of_lt_of_le hdiv_lt ?_; rw [← hint_eq]
    exact div_le_collectionMaximalFinset hi (B.indicator 1) hxi
  have hrwtB : μ (shadow R (s : Set ι)) ≤ M * μ B :=
    (measure_mono hsub_sh).trans ((hasMaximalRWTFinset_iff _ _ _ _ _).1 hrwt B hB_meas)
  have h2ΛM_pos : 0 < 2 * Λ * M := ENNReal.mul_pos
    (ENNReal.mul_pos (by norm_num) hΛpos.ne').ne' (lt_of_lt_of_le zero_lt_one h1M).ne'
  have h2ΛM_top : 2 * Λ * M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hΛ) hM
  have hB_wt : (2 * Λ * M) * μ B ≤ Λ * μ (shadow R (s : Set ι)) := by
    calc (2 * Λ * M) * μ B
        ≤ (2 * Λ * M) * μ {x | 2 * Λ * M < height R s x} :=
          mul_le_mul_right (measure_mono fun _ hx ↦ by rw [mem_sep_iff] at hx; exact hx.2) _
      _ = ENNReal.ofReal (2 * Λ * M).toReal *
            μ {x | ENNReal.ofReal (2 * Λ * M).toReal < height R s x} := by
          rw [ENNReal.ofReal_toReal h2ΛM_top]
      _ ≤ Λ * μ (shadow R (s : Set ι)) := hwt _ (ENNReal.toReal_pos h2ΛM_pos.ne' h2ΛM_top)
  set S : ℝ≥0∞ := Λ * μ (shadow R (s : Set ι))
  have h2S : S + S ≤ S := calc
    S + S = 2 * Λ * μ (shadow R (s : Set ι)) := by rw [← two_mul]; ring
      _ ≤ 2 * Λ * (M * μ B) := mul_le_mul_right hrwtB _
      _ = (2 * Λ * M) * μ B := by ring
      _ ≤ S := hB_wt
  exact (lt_of_lt_of_le (ENNReal.lt_add_right (ENNReal.mul_ne_top hΛ hsh_top)
    (ENNReal.mul_pos hΛpos.ne' hzero).ne') h2S).false

end SelectionLemma

section Algorithm

variable {α ι : Type*} [MeasurableSpace α]

private def GoodState (μ : Measure α) (R : ι → Set α) (s : Finset ι) (η : ℝ≥0∞) : Prop :=
  s.Nonempty ∧ η < 1 ∧ (∀ j ∈ s, MeasurableSet (R j)) ∧
    (∀ j ∈ s, μ (R j) ≠ ⊤) ∧ maximalRWTConstFinset μ R s η ≠ ⊤

private lemma exists_good_step {μ : Measure α} {R : ι → Set α} {s : Finset ι} {η : ℝ≥0∞}
    (h : GoodState μ R s η) :
    ∃ i ∈ s, (1 - η) * μ (R i) ≤
      μ {x ∈ R i | height R s x ≤ 2 * maximalRWTConstFinset μ R s η * weakL1HeightRatio μ R s} := by
  rcases h with ⟨hs, hη1, hR, hfin, hM⟩
  simpa [mul_comm (weakL1HeightRatio μ R s) (maximalRWTConstFinset μ R s η), mul_assoc] using
    maximal_selection_lemma hs hR hfin hη1 hM (weakL1HeightRatio_ne_top μ hR)
      (hasMaximalRWTFinset_maximalRWTConstFinset hη1 hR hfin hM)
      (fun _ hlam ↦ measure_lt_height_le_weakL1HeightRatio_mul hR hfin hlam)

private def pickStep (μ : Measure α) (R : ι → Set α) (s : Finset ι) (η : ℝ≥0∞)
    (h : GoodState μ R s η) : ι := (exists_good_step h).choose

private lemma pickStep_mem {μ : Measure α} {R : ι → Set α} {s : Finset ι} {η : ℝ≥0∞}
    (h : GoodState μ R s η) : pickStep μ R s η h ∈ s := (exists_good_step h).choose_spec.1

private lemma pickStep_spec {μ : Measure α} {R : ι → Set α} {s : Finset ι} {η : ℝ≥0∞}
    (h : GoodState μ R s η) :
    (1 - η) * μ (R (pickStep μ R s η h)) ≤ μ {x ∈ R (pickStep μ R s η h) |
      height R s x ≤ 2 * maximalRWTConstFinset μ R s η * weakL1HeightRatio μ R s} :=
  (exists_good_step h).choose_spec.2

private def eraseClassical (s : Finset ι) (i : ι) : Finset ι := by classical exact s.erase i

private lemma eraseClassical_subset (s : Finset ι) (i : ι) : eraseClassical s i ⊆ s := by
  classical exact Finset.erase_subset i s

private lemma mem_eraseClassical {s : Finset ι} {i j : ι} :
    j ∈ eraseClassical s i ↔ j ≠ i ∧ j ∈ s := by classical exact Finset.mem_erase

private lemma card_eraseClassical_lt {s : Finset ι} {i : ι} (hi : i ∈ s) :
    (eraseClassical s i).card < s.card := by classical exact Finset.card_erase_lt_of_mem hi

private def approxCarlesonImprovedPair (μ : Measure α) (R : ι → Set α)
    (s : Finset ι) (η : ℝ≥0∞) : List ι × ℝ≥0∞ :=
  @dite _ (GoodState μ R s η) (Classical.propDecidable _)
    (fun h ↦ let i := pickStep μ R s η h
      let rest := approxCarlesonImprovedPair μ R (eraseClassical s i) η
      (i :: rest.1, max (weakL1HeightRatio μ R s) rest.2))
    (fun _ ↦ ([], 1))
termination_by s.card
decreasing_by exact card_eraseClassical_lt (pickStep_mem h)

private lemma approxCarlesonImprovedPair_of_good {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} {η : ℝ≥0∞} (h : GoodState μ R s η) :
    approxCarlesonImprovedPair μ R s η =
      (pickStep μ R s η h ::
          (approxCarlesonImprovedPair μ R (eraseClassical s (pickStep μ R s η h)) η).1,
        max (weakL1HeightRatio μ R s)
          (approxCarlesonImprovedPair μ R (eraseClassical s (pickStep μ R s η h)) η).2) := by
  rw [approxCarlesonImprovedPair]; split_ifs; rfl

private lemma approxCarlesonImprovedPair_of_not_good {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} {η : ℝ≥0∞} (h : ¬ GoodState μ R s η) :
    approxCarlesonImprovedPair μ R s η = ([], 1) := by
  rw [approxCarlesonImprovedPair]; split_ifs; rfl

private def listTailFrom (i : ι) : List ι → Finset ι
  | [] => ∅
  | j :: rest => by classical exact if j = i then (j :: rest).toFinset else listTailFrom i rest

private lemma listTailFrom_cons_eq (i : ι) (rest : List ι) :
    listTailFrom i (i :: rest) = by classical exact (i :: rest).toFinset := by
  classical simp [listTailFrom]

private lemma listTailFrom_cons_ne {i j : ι} (hij : j ≠ i) (rest : List ι) :
    listTailFrom i (j :: rest) = listTailFrom i rest := by
  classical simp [listTailFrom, hij]

private lemma listTailFrom_subset (i : ι) (l : List ι) : ∀ x, x ∈ listTailFrom i l → x ∈ l := by
  induction l with
  | nil => simp [listTailFrom]
  | cons j rest ih =>
    intro x hx; classical
    by_cases hji : j = i
    · subst hji; rw [listTailFrom_cons_eq, List.mem_toFinset] at hx; exact hx
    · rw [listTailFrom_cons_ne hji] at hx; exact List.mem_cons_of_mem j (ih x hx)

private lemma mem_listTailFrom_append {i : ι} {l₁ l₂ : List ι}
    (hnodup : (l₁ ++ i :: l₂).Nodup) (j : ι) :
    j ∈ listTailFrom i (l₁ ++ i :: l₂) ↔ j ∈ i :: l₂ := by
  induction l₁ with
  | nil => rw [List.nil_append, listTailFrom_cons_eq]; classical exact List.mem_toFinset
  | cons x xs ih =>
    rw [List.cons_append, List.nodup_cons] at hnodup
    have hxi : x ≠ i := fun h ↦ hnodup.1 (h ▸ List.mem_append.2 (Or.inr List.mem_cons_self))
    rw [List.cons_append, listTailFrom_cons_ne hxi]; exact ih hnodup.2

private def listPrec (l : List ι) (a b : ι) : Prop :=
  match l with
  | [] => False
  | x :: xs => (x = a ∧ b ∈ xs) ∨ (x ≠ a ∧ x ≠ b ∧ listPrec xs a b)

private lemma listPrec_mem_right {l : List ι} {a b : ι} (h : listPrec l a b) : b ∈ l := by
  induction l with
  | nil => exact False.elim h
  | cons x xs ih =>
    exact h.elim (fun ⟨_, hb⟩ ↦ List.mem_cons_of_mem x hb)
      (fun ⟨_, _, hxs⟩ ↦ List.mem_cons_of_mem x (ih hxs))

private lemma listPrec_irrefl {l : List ι} (hl : l.Nodup) (a : ι) : ¬ listPrec l a a := by
  induction l with
  | nil => simp [listPrec]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rintro (⟨rfl, ha⟩ | ⟨_, _, hxs⟩); exacts [hl.1 ha, ih hl.2 hxs]

private lemma listPrec_trans {l : List ι} (hl : l.Nodup) {a b c : ι}
    (hab : listPrec l a b) (hbc : listPrec l b c) : listPrec l a c := by
  induction l with
  | nil => exact False.elim hab
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rcases hab with ⟨rfl, hb⟩ | ⟨hxa, hxb, hab'⟩
    · rcases hbc with ⟨hxb', _⟩ | ⟨_, _, hbc'⟩
      · exact False.elim (hl.1 (hxb' ▸ hb))
      · exact Or.inl ⟨rfl, listPrec_mem_right hbc'⟩
    · rcases hbc with ⟨rfl, _⟩ | ⟨_, hxc, hbc'⟩
      · exact False.elim (hxb rfl)
      · exact Or.inr ⟨hxa, hxc, ih hl.2 hab' hbc'⟩

private lemma listPrec_total {l : List ι} {a b : ι} (ha : a ∈ l) (hb : b ∈ l) :
    listPrec l a b ∨ a = b ∨ listPrec l b a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact (List.mem_cons.1 hb).elim (fun h ↦ Or.inr (Or.inl h.symm))
        fun hb' ↦ Or.inl (Or.inl ⟨rfl, hb'⟩)
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, ha'⟩))
      · by_cases hax : x = a
        · subst hax; exact Or.inl (Or.inl ⟨rfl, hb'⟩)
        · by_cases hbx : x = b
          · subst hbx; exact Or.inr (Or.inr (Or.inl ⟨rfl, ha'⟩))
          · rcases ih ha' hb' with h | h | h
            · exact Or.inl (Or.inr ⟨hax, hbx, h⟩)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr ⟨hbx, hax, h⟩))

private lemma mem_listTailFrom_iff {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) (j : ι) :
    j ∈ listTailFrom i l ↔ j ∈ l ∧ (j = i ∨ listPrec l i j) := by
  induction l with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    by_cases hxi : x = i
    · subst hxi; rw [listTailFrom_cons_eq]; classical rw [List.mem_toFinset]
      exact ⟨fun hj ↦ ⟨hj, (List.mem_cons.1 hj).elim Or.inl fun hj' ↦
        Or.inr (Or.inl ⟨rfl, hj'⟩)⟩, And.left⟩
    · have hi' : i ∈ xs := (List.mem_cons.1 hi).resolve_left (Ne.symm hxi)
      rw [listTailFrom_cons_ne hxi, ih hl.2 hi']
      constructor
      · rintro ⟨hj, rfl | hprec⟩
        · exact ⟨List.mem_cons_of_mem x hj, Or.inl rfl⟩
        · exact ⟨List.mem_cons_of_mem x hj, Or.inr (Or.inr ⟨hxi, fun h ↦ hl.1 (h ▸ hj), hprec⟩)⟩
      · rintro ⟨hj, hrel⟩
        rcases List.mem_cons.1 hj with rfl | hj'
        · rcases hrel with rfl | (⟨rfl, _⟩ | ⟨_, hxx, _⟩) <;> contradiction
        · refine ⟨hj', hrel.imp_right ?_⟩
          rintro (⟨rfl, _⟩ | ⟨_, _, hprec'⟩)
          · exact False.elim (hxi rfl)
          · exact hprec'

/-- The ordered removal list produced by the improved greedy algorithm (Algorithm 2). -/
def approxCarlesonImprovedOrder (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) : List ι :=
  (approxCarlesonImprovedPair μ R s η).1

/-- The remaining tail subcollection `\mathcal{E}_{\succeq i}` when `i` is removed by
Algorithm 2. -/
def approxCarlesonImprovedTail (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) (i : ι) : Finset ι :=
  listTailFrom i (approxCarlesonImprovedOrder μ R s η)

/-- The running maximum constant `A` output by Algorithm 2 (initialized at `1`). -/
def approxCarlesonImprovedConst (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) : ℝ≥0∞ :=
  (approxCarlesonImprovedPair μ R s η).2

/-- The low-height good subset `E(R_i)` selected at step `i` of Algorithm 2. -/
def approxCarlesonImprovedSet (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) (i : ι) : Set α :=
  {x ∈ R i | height R (approxCarlesonImprovedTail μ R s η i) x ≤
    2 * maximalRWTConstFinset μ R s η * approxCarlesonImprovedConst μ R s η}

theorem approxCarlesonImprovedSet_def (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) (i : ι) :
    approxCarlesonImprovedSet μ R s η i =
      {x ∈ R i | height R (approxCarlesonImprovedTail μ R s η i) x ≤
        2 * maximalRWTConstFinset μ R s η * approxCarlesonImprovedConst μ R s η} := by rfl

@[simp, grind =]
theorem mem_approxCarlesonImprovedSet (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) (i : ι) (x : α) :
    x ∈ approxCarlesonImprovedSet μ R s η i ↔
      x ∈ R i ∧ height R (approxCarlesonImprovedTail μ R s η i) x ≤
        2 * maximalRWTConstFinset μ R s η * approxCarlesonImprovedConst μ R s η := by
  rw [approxCarlesonImprovedSet_def]; rfl

theorem approxCarlesonImprovedSet_subset (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) (i : ι) :
    approxCarlesonImprovedSet μ R s η i ⊆ R i := fun _ hx ↦
  (mem_approxCarlesonImprovedSet μ R s η i _).1 hx |>.1

private lemma approxCarlesonImprovedConst_props (μ : Measure α) (R : ι → Set α)
    (s : Finset ι) (η : ℝ≥0∞) :
    1 ≤ approxCarlesonImprovedConst μ R s η ∧ approxCarlesonImprovedConst μ R s η ≠ ⊤ ∧
      approxCarlesonImprovedConst μ R s η ≤
        max 1 (⨆ F ∈ s.powerset, weakL1HeightRatio μ R F) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    subst hn
    by_cases hgood : GoodState μ R s η
    · set i₀ := pickStep μ R s η hgood
      set s' := eraseClassical s i₀
      obtain ⟨h1', htop', hsup'⟩ := ih s'.card (card_eraseClassical_lt (pickStep_mem hgood)) s' rfl
      have hconst : approxCarlesonImprovedConst μ R s η =
          max (weakL1HeightRatio μ R s) (approxCarlesonImprovedConst μ R s' η) := by
        simp only [approxCarlesonImprovedConst, approxCarlesonImprovedPair_of_good hgood]; rfl
      have hs_sup : weakL1HeightRatio μ R s ≤ ⨆ F ∈ s.powerset, weakL1HeightRatio μ R F :=
        le_biSup (weakL1HeightRatio μ R) (Finset.mem_powerset.2 Subset.rfl)
      have hs'_sup : ⨆ F ∈ s'.powerset, weakL1HeightRatio μ R F ≤
          ⨆ F ∈ s.powerset, weakL1HeightRatio μ R F :=
        iSup₂_le fun F hF ↦ le_biSup (weakL1HeightRatio μ R)
          (Finset.mem_powerset.2 ((Finset.mem_powerset.1 hF).trans (eraseClassical_subset s i₀)))
      rw [hconst]
      exact ⟨h1'.trans (le_max_right _ _),
        max_ne_top (weakL1HeightRatio_ne_top μ hgood.2.2.1) htop',
        max_le (hs_sup.trans (le_max_right _ _)) (hsup'.trans (max_le_max_left 1 hs'_sup))⟩
    · have hconst : approxCarlesonImprovedConst μ R s η = 1 := by
        simp only [approxCarlesonImprovedConst, approxCarlesonImprovedPair_of_not_good hgood]
      rw [hconst]; exact ⟨le_rfl, ENNReal.one_ne_top, le_max_left _ _⟩

theorem one_le_approxCarlesonImprovedConst (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) : 1 ≤ approxCarlesonImprovedConst μ R s η :=
  (approxCarlesonImprovedConst_props μ R s η).1

theorem approxCarlesonImprovedConst_ne_top (μ : Measure α) (R : ι → Set α) (s : Finset ι)
    (η : ℝ≥0∞) : approxCarlesonImprovedConst μ R s η ≠ ⊤ :=
  (approxCarlesonImprovedConst_props μ R s η).2.1

theorem approxCarlesonImprovedConst_le_max_one_sup_weakL1HeightRatio (μ : Measure α)
    (R : ι → Set α) (s : Finset ι) (η : ℝ≥0∞) :
    approxCarlesonImprovedConst μ R s η ≤ max 1 (⨆ F ∈ s.powerset, weakL1HeightRatio μ R F) :=
  (approxCarlesonImprovedConst_props μ R s η).2.2

theorem approxCarlesonImprovedConst_le_sup_weakL1HeightRatio {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} (hpos : ∃ i ∈ s, 0 < μ (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (η : ℝ≥0∞) :
    approxCarlesonImprovedConst μ R s η ≤ ⨆ F ∈ s.powerset, weakL1HeightRatio μ R F :=
  (approxCarlesonImprovedConst_le_max_one_sup_weakL1HeightRatio μ R s η).trans
    (max_le ((one_le_weakL1HeightRatio hpos hfin).trans
      (le_biSup (weakL1HeightRatio μ R) (Finset.mem_powerset.2 Subset.rfl))) le_rfl)

theorem approxCarlesonImprovedConst_le_carlesonConstFinset {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} (hpos : ∃ i ∈ s, 0 < μ (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (η : ℝ≥0∞) :
    approxCarlesonImprovedConst μ R s η ≤ carlesonConstFinset μ R s := by
  by_cases hR : ∀ j ∈ s, MeasurableSet (R j)
  · refine (approxCarlesonImprovedConst_le_sup_weakL1HeightRatio hpos hfin η).trans
      (iSup₂_le fun F hFs ↦ ?_)
    rw [Finset.mem_powerset] at hFs
    exact (weakL1HeightRatio_le_avgHeight μ fun j hj ↦ hR j (hFs hj)).trans
      (avgHeight_le_carlesonConstFinset hFs)
  · have hnot : ¬ GoodState μ R s η := fun h ↦ hR h.2.2.1
    have hconst : approxCarlesonImprovedConst μ R s η = 1 := by
      simp only [approxCarlesonImprovedConst, approxCarlesonImprovedPair_of_not_good hnot]
    rw [hconst]; exact one_le_carlesonConstFinset hpos hfin

private lemma approxCarlesonImproved_invariants {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤) :
    (approxCarlesonImprovedOrder μ R s η).Nodup ∧
      (∀ i, i ∈ approxCarlesonImprovedOrder μ R s η ↔ i ∈ s) ∧
      ∀ i ∈ s,
        weakL1HeightRatio μ R (approxCarlesonImprovedTail μ R s η i) ≤
          approxCarlesonImprovedConst μ R s η ∧
        (1 - η) * μ (R i) ≤
          μ {x ∈ R i | height R (approxCarlesonImprovedTail μ R s η i) x ≤
            2 * maximalRWTConstFinset μ R (approxCarlesonImprovedTail μ R s η i) η *
              weakL1HeightRatio μ R (approxCarlesonImprovedTail μ R s η i)} := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    subst hn
    by_cases hs : s.Nonempty
    · have hgood : GoodState μ R s η := ⟨hs, hη1, hR, hfin, hM⟩
      set i₀ := pickStep μ R s η hgood; have hi₀ : i₀ ∈ s := pickStep_mem hgood
      set s' := eraseClassical s i₀; have hs'_sub := eraseClassical_subset s i₀
      have hR' : ∀ j ∈ s', MeasurableSet (R j) := fun j hj ↦ hR j (hs'_sub hj)
      have hfin' : ∀ j ∈ s', μ (R j) ≠ ⊤ := fun j hj ↦ hfin j (hs'_sub hj)
      have hM' : maximalRWTConstFinset μ R s' η ≠ ⊤ :=
        (lt_of_le_of_lt (maximalRWTConstFinset_mono hs'_sub η) hM.lt_top).ne
      obtain ⟨hnodup', hmem', hstep'⟩ :=
        ih s'.card (card_eraseClassical_lt hi₀) hR' hfin' hM' rfl
      have hord : approxCarlesonImprovedOrder μ R s η =
          i₀ :: approxCarlesonImprovedOrder μ R s' η := by
        simp only [approxCarlesonImprovedOrder, approxCarlesonImprovedPair_of_good hgood]; rfl
      have hconst : approxCarlesonImprovedConst μ R s η =
          max (weakL1HeightRatio μ R s) (approxCarlesonImprovedConst μ R s' η) := by
        simp only [approxCarlesonImprovedConst, approxCarlesonImprovedPair_of_good hgood]; rfl
      have hnodup : (approxCarlesonImprovedOrder μ R s η).Nodup := by
        rw [hord, List.nodup_cons, hmem']; exact ⟨fun h ↦ (mem_eraseClassical.1 h).1 rfl, hnodup'⟩
      have hmem : ∀ i, i ∈ approxCarlesonImprovedOrder μ R s η ↔ i ∈ s := fun j ↦ by
        rw [hord, List.mem_cons, hmem', mem_eraseClassical]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hi₀) And.right,
          fun hj ↦ (eq_or_ne j i₀).elim Or.inl fun hne ↦ Or.inr ⟨hne, hj⟩⟩
      refine ⟨hnodup, hmem, fun i hi ↦ ?_⟩
      by_cases hii₀ : i = i₀
      · subst hii₀
        have htail_eq : approxCarlesonImprovedTail μ R s η i₀ = s := by
          rw [approxCarlesonImprovedTail, hord, listTailFrom_cons_eq]
          ext j
          classical
          rw [List.mem_toFinset, List.mem_cons, hmem', mem_eraseClassical]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hi₀) And.right,
            fun hj ↦ (eq_or_ne j i₀).elim Or.inl fun hne ↦ Or.inr ⟨hne, hj⟩⟩
        rw [htail_eq, hconst]; exact ⟨le_max_left _ _, pickStep_spec hgood⟩
      · have htail_eq : approxCarlesonImprovedTail μ R s η i =
            approxCarlesonImprovedTail μ R s' η i := by
          rw [approxCarlesonImprovedTail, hord, listTailFrom_cons_ne (Ne.symm hii₀)]; rfl
        obtain ⟨h1, h2⟩ := hstep' i (mem_eraseClassical.2 ⟨hii₀, hi⟩)
        rw [htail_eq, hconst]; exact ⟨h1.trans (le_max_right _ _), h2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      have hord : approxCarlesonImprovedOrder μ R ∅ η = [] := by
        simp only [approxCarlesonImprovedOrder,
          approxCarlesonImprovedPair_of_not_good (fun h ↦ Finset.not_nonempty_empty h.1)]
      rw [hord]; simp

theorem approxCarlesonImprovedOrder_nodup {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤) :
    (approxCarlesonImprovedOrder μ R s η).Nodup :=
  (approxCarlesonImproved_invariants hη1 hR hfin hM).1

theorem mem_approxCarlesonImprovedOrder {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤) (i : ι) :
    i ∈ approxCarlesonImprovedOrder μ R s η ↔ i ∈ s :=
  (approxCarlesonImproved_invariants hη1 hR hfin hM).2.1 i

theorem approxCarlesonImprovedTail_subset {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤) (i : ι) :
    approxCarlesonImprovedTail μ R s η i ⊆ s := fun x hx ↦
  (mem_approxCarlesonImprovedOrder hη1 hR hfin hM x).1
    (listTailFrom_subset i (approxCarlesonImprovedOrder μ R s η) x hx)

theorem mem_approxCarlesonImprovedTail_self {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤)
    {i : ι} (hi : i ∈ s) :
    i ∈ approxCarlesonImprovedTail μ R s η i := by
  have hi_ord := (mem_approxCarlesonImprovedOrder hη1 hR hfin hM i).2 hi
  rw [approxCarlesonImprovedTail,
    mem_listTailFrom_iff (approxCarlesonImprovedOrder_nodup hη1 hR hfin hM) hi_ord]
  exact ⟨hi_ord, Or.inl rfl⟩

theorem measurableSet_approxCarlesonImprovedSet {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤)
    {i : ι} (hi : i ∈ s) :
    MeasurableSet (approxCarlesonImprovedSet μ R s η i) := by
  rw [approxCarlesonImprovedSet_def]
  exact (hR i hi).inter (measurableSet_le (measurable_height fun j hj ↦
    hR j (approxCarlesonImprovedTail_subset hη1 hR hfin hM i hj)) measurable_const)

theorem weakL1HeightRatio_approxCarlesonImprovedTail_le {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤)
    {i : ι} (hi : i ∈ s) :
    weakL1HeightRatio μ R (approxCarlesonImprovedTail μ R s η i) ≤
      approxCarlesonImprovedConst μ R s η :=
  ((approxCarlesonImproved_invariants hη1 hR hfin hM).2.2 i hi).1

theorem approxCarlesonImproved_key_ineq_local {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤)
    {i : ι} (hi : i ∈ s) :
    (1 - η) * μ (R i) ≤
      μ {x ∈ R i | height R (approxCarlesonImprovedTail μ R s η i) x ≤
        2 * maximalRWTConstFinset μ R (approxCarlesonImprovedTail μ R s η i) η *
          weakL1HeightRatio μ R (approxCarlesonImprovedTail μ R s η i)} :=
  ((approxCarlesonImproved_invariants hη1 hR hfin hM).2.2 i hi).2

/-- Equation `(3.6)` (`snippet.tex:588`): every `i ∈ s` keeps measure at least `(1 - η) μ(R i)`
inside its good subset `approxCarlesonImprovedSet μ R s η i`. -/
theorem approxCarlesonImproved_key_ineq {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ j ∈ s, MeasurableSet (R j))
    (hfin : ∀ j ∈ s, μ (R j) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤)
    {i : ι} (hi : i ∈ s) :
    (1 - η) * μ (R i) ≤ μ (approxCarlesonImprovedSet μ R s η i) := by
  have h1 := approxCarlesonImproved_key_ineq_local hη1 hR hfin hM hi
  have hM_le : maximalRWTConstFinset μ R (approxCarlesonImprovedTail μ R s η i) η ≤
      maximalRWTConstFinset μ R s η :=
    maximalRWTConstFinset_mono (approxCarlesonImprovedTail_subset hη1 hR hfin hM i) η
  have hA_le := weakL1HeightRatio_approxCarlesonImprovedTail_le hη1 hR hfin hM hi
  refine h1.trans (measure_mono fun _ hx ↦ ?_)
  rw [mem_approxCarlesonImprovedSet]; rw [mem_sep_iff] at hx
  exact ⟨hx.1, hx.2.trans (by gcongr)⟩

end Algorithm

section GeneralTheoremAndCorollaries

variable {α ι : Type*} [MeasurableSpace α]

private lemma exists_min_of_strictTotalOrder {s : Finset ι} (prec : ι → ι → Prop)
    (htrans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, prec a b → prec b c → prec a c)
    (htotal : ∀ a ∈ s, ∀ b ∈ s, prec a b ∨ a = b ∨ prec b a)
    {B : Finset ι} (hB : B.Nonempty) (hBs : B ⊆ s) :
    ∃ r ∈ B, ∀ j ∈ B, j = r ∨ prec r j := by
  classical
  induction B using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hB)
  | insert a B' _ ih =>
    by_cases hB' : B'.Nonempty
    · have hB's : B' ⊆ s := Finset.Subset.trans (Finset.subset_insert a B') hBs
      obtain ⟨r', hr', hmin⟩ := ih hB' hB's
      have has : a ∈ s := hBs (Finset.mem_insert_self a B')
      rcases htotal a has r' (hB's hr') with har' | rfl | hr'a
      · exact ⟨a, Finset.mem_insert_self a B', fun j hj ↦ (Finset.mem_insert.1 hj).elim Or.inl
          fun hj' ↦ (hmin j hj').elim (fun h ↦ Or.inr (h ▸ har'))
            fun hrel ↦ Or.inr (htrans a has r' (hB's hr') j (hB's hj') har' hrel)⟩
      · exact ⟨a, Finset.mem_insert_self a B', fun j hj ↦
          (Finset.mem_insert.1 hj).elim Or.inl (hmin j)⟩
      · exact ⟨r', Finset.mem_insert_of_mem hr', fun j hj ↦
          (Finset.mem_insert.1 hj).elim (fun h ↦ Or.inr (h ▸ hr'a)) (hmin j)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hB'; subst hB'
      exact ⟨a, Finset.mem_insert_self a ∅, fun j hj ↦ Or.inl (Finset.mem_singleton.1 hj)⟩

private lemma measure_eq_zero_of_height_le_zero {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (tail : ι → Finset ι) (htail_self : ∀ i ∈ s, i ∈ tail i) {η : ℝ≥0∞} (hη0 : 0 < η)
    (hle : ∀ i ∈ s, η * μ (R i) ≤ μ {x ∈ R i | height R (tail i) x ≤ 0}) :
    ∀ i ∈ s, μ (R i) = 0 := fun i hi ↦ by
  have hempty : {x ∈ R i | height R (tail i) x ≤ 0} = ∅ := by
    ext x; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun hx ↦ lt_of_lt_of_le zero_lt_one
      (one_le_height_iff.2 (subset_shadow (htail_self i hi) hx))
  have hle0 := hle i hi
  rw [hempty, measure_empty, nonpos_iff_eq_zero, mul_eq_zero] at hle0
  exact hle0.resolve_left hη0.ne'

/-- Sparseness conclusion of Theorem 3.2 (`snippet.tex:594-600`) in tail-set form. -/
theorem maximal_general_thm_sparse_tail {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (prec : ι → ι → Prop)
    (htrans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, prec a b → prec b c → prec a c)
    (htotal : ∀ a ∈ s, ∀ b ∈ s, prec a b ∨ a = b ∨ prec b a)
    (tail : ι → Finset ι) (htail : ∀ i ∈ s, ∀ j, j ∈ tail i ↔ j ∈ s ∧ (j = i ∨ prec i j))
    {η Λ : ℝ≥0∞} (hη0 : 0 < η) (hΛ : Λ ≠ ⊤)
    (hle : ∀ i ∈ s, η * μ (R i) ≤ μ {x ∈ R i | height R (tail i) x ≤ Λ}) :
    IsSparseFinset μ R s (η * Λ⁻¹) := by
  classical
  rw [isSparseFinset_iff]
  by_cases hΛ0 : Λ = 0
  · subst hΛ0
    have hz := measure_eq_zero_of_height_le_zero tail
      (fun i hi ↦ (htail i hi i).2 ⟨hi, Or.inl rfl⟩) hη0 hle
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ measurable_const, fun i hi ↦ by simp [hz i hi], fun _ ↦ by simp⟩
  · let E : ι → Set α := fun i ↦ {x ∈ R i | height R (tail i) x ≤ Λ}
    have hE_meas : ∀ i ∈ s, MeasurableSet (E i) := fun i hi ↦ (hR i hi).inter
      (measurableSet_le (measurable_height fun j hj ↦ hR j ((htail i hi j).1 hj).1)
        measurable_const)
    let φ : ι → α → ℝ≥0∞ := fun i ↦ (E i).indicator fun _ ↦ Λ⁻¹
    refine ⟨φ, fun i hi ↦ measurable_const.indicator (hE_meas i hi), fun i hi ↦ ?_, fun x ↦ ?_⟩
    · have hsub : E i ⊆ R i := fun _ hx ↦ by dsimp only [E] at hx; exact hx.1
      rw [setLIntegral_indicator (hE_meas i hi), Set.inter_eq_left.2 hsub,
        setLIntegral_const, mul_comm η Λ⁻¹, mul_assoc]
      exact mul_le_mul_right (hle i hi) Λ⁻¹
    · set B : Finset ι := s.filter fun i ↦ x ∈ E i
      have hsum_eq : ∑ i ∈ s, φ i x = (B.card : ℝ≥0∞) * Λ⁻¹ := by
        have hterm : ∀ i ∈ s, φ i x = if i ∈ B then Λ⁻¹ else 0 := fun i hi ↦ by
          by_cases hx : x ∈ E i <;> simp [φ, B, hi, hx]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
          Finset.inter_eq_right.2 (Finset.filter_subset _ s), Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      by_cases hB : B.Nonempty
      · have hBs : B ⊆ s := Finset.filter_subset _ s
        obtain ⟨r, hrB, hr_min⟩ := exists_min_of_strictTotalOrder prec htrans htotal hB hBs
        have hB_sub : B ⊆ (tail r).filter fun j ↦ x ∈ R j := fun j hjB ↦
          Finset.mem_filter.2 ⟨(htail r (hBs hrB) j).2 ⟨hBs hjB, hr_min j hjB⟩,
            (Finset.mem_filter.1 hjB).2.1⟩
        have hcard_le : (B.card : ℝ≥0∞) ≤ Λ :=
          (Nat.cast_le.2 (Finset.card_le_card hB_sub)).trans_eq
            (height_eq_card_filter R (tail r) x).symm |>.trans (Finset.mem_filter.1 hrB).2.2
        exact (mul_le_mul_left hcard_le Λ⁻¹).trans_eq (ENNReal.mul_inv_cancel hΛ0 hΛ)
      · rw [Finset.not_nonempty_iff_eq_empty] at hB; simp [hB]

/-- Sparseness conclusion of Theorem 3.2 (`snippet.tex:594-600`) using `Finset.filter`. -/
theorem maximal_general_thm_sparse {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    [DecidableEq ι] (hR : ∀ i ∈ s, MeasurableSet (R i)) (prec : ι → ι → Prop)
    [DecidableRel prec]
    (htrans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, prec a b → prec b c → prec a c)
    (htotal : ∀ a ∈ s, ∀ b ∈ s, prec a b ∨ a = b ∨ prec b a)
    {η Λ : ℝ≥0∞} (hη0 : 0 < η) (hΛ : Λ ≠ ⊤)
    (hle : ∀ i ∈ s, η * μ (R i) ≤
      μ {x ∈ R i | height R (s.filter fun j ↦ j = i ∨ prec i j) x ≤ Λ}) :
    IsSparseFinset μ R s (η * Λ⁻¹) :=
  maximal_general_thm_sparse_tail hR prec htrans htotal
    (fun i ↦ s.filter fun j ↦ j = i ∨ prec i j)
    (fun _ _ _ ↦ by simp only [Finset.mem_filter]) hη0 hΛ hle

/-- Lower bound on `sparseConstFinset` from Theorem 3.2 (`snippet.tex:594-600`). -/
theorem maximal_general_thm_sparseConst {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    [DecidableEq ι] (hR : ∀ i ∈ s, MeasurableSet (R i)) (prec : ι → ι → Prop)
    [DecidableRel prec]
    (htrans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, prec a b → prec b c → prec a c)
    (htotal : ∀ a ∈ s, ∀ b ∈ s, prec a b ∨ a = b ∨ prec b a)
    {η Λ : ℝ≥0∞} (hη0 : 0 < η) (hΛ : Λ ≠ ⊤)
    (hle : ∀ i ∈ s, η * μ (R i) ≤
      μ {x ∈ R i | height R (s.filter fun j ↦ j = i ∨ prec i j) x ≤ Λ}) :
    η * Λ⁻¹ ≤ sparseConstFinset μ R s :=
  (maximal_general_thm_sparse hR prec htrans htotal hη0 hΛ hle).le_sparseConstFinset

/-- Theorem 3.2 (`snippet.tex:594-600`) in tail-set form:
`carlesonConstFinset μ R s ≤ Λ * η⁻¹`. -/
theorem maximal_general_thm_tail {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (prec : ι → ι → Prop)
    (htrans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, prec a b → prec b c → prec a c)
    (htotal : ∀ a ∈ s, ∀ b ∈ s, prec a b ∨ a = b ∨ prec b a)
    (tail : ι → Finset ι) (htail : ∀ i ∈ s, ∀ j, j ∈ tail i ↔ j ∈ s ∧ (j = i ∨ prec i j))
    {η Λ : ℝ≥0∞} (hη0 : 0 < η) (hη1 : η ≤ 1) (hΛ : Λ ≠ ⊤)
    (hle : ∀ i ∈ s, η * μ (R i) ≤ μ {x ∈ R i | height R (tail i) x ≤ Λ}) :
    carlesonConstFinset μ R s ≤ Λ * η⁻¹ := by
  by_cases hΛ0 : Λ = 0
  · subst hΛ0
    rw [carlesonConstFinset_eq_zero_of_forall_zero (measure_eq_zero_of_height_le_zero tail
      (fun i hi ↦ (htail i hi i).2 ⟨hi, Or.inl rfl⟩) hη0 hle)]; exact zero_le
  · have hsp := maximal_general_thm_sparse_tail hR prec htrans htotal tail htail hη0 hΛ hle
    have hη_top : η ≠ ⊤ := (lt_of_le_of_lt hη1 ENNReal.one_lt_top).ne
    have hcar := carlesonConstFinset_le_inv_of_isSparseFinset hR hfin
      (mul_ne_zero hη0.ne' (ENNReal.inv_ne_zero.2 hΛ))
      (ENNReal.mul_ne_top hη_top (ENNReal.inv_ne_top.2 hΛ0)) hsp
    rwa [ENNReal.mul_inv (Or.inl hη0.ne') (Or.inl hη_top), inv_inv, mul_comm] at hcar

/-- Theorem 3.2 (`snippet.tex:594-600`): if `s` has a strict total order `prec` such that each
`R i` retains `η * μ(R i)` measure where `height R (tail_prec i) ≤ Λ`, then
`carlesonConstFinset μ R s ≤ Λ * η⁻¹`. -/
theorem maximal_general_thm {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    [DecidableEq ι] (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (prec : ι → ι → Prop) [DecidableRel prec]
    (htrans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, prec a b → prec b c → prec a c)
    (htotal : ∀ a ∈ s, ∀ b ∈ s, prec a b ∨ a = b ∨ prec b a)
    {η Λ : ℝ≥0∞} (hη0 : 0 < η) (hη1 : η ≤ 1) (hΛ : Λ ≠ ⊤)
    (hle : ∀ i ∈ s, η * μ (R i) ≤
      μ {x ∈ R i | height R (s.filter fun j ↦ j = i ∨ prec i j) x ≤ Λ}) :
    carlesonConstFinset μ R s ≤ Λ * η⁻¹ :=
  maximal_general_thm_tail hR hfin prec htrans htotal
    (fun i ↦ s.filter fun j ↦ j = i ∨ prec i j)
    (fun _ _ _ ↦ by simp only [Finset.mem_filter]) hη0 hη1 hΛ hle

/-- Corollary 3.3 (`snippet.tex:626-631`, upper bound, unconditional on non-zero measure sets):
`carlesonConstFinset μ R s ≤ 2 * (1 - η)⁻¹ * maximalRWTConstFinset μ R s η * A`. -/
theorem maximal_coro_upper {μ : Measure α} {R : ι → Set α} {s : Finset ι} {η : ℝ≥0∞}
    (hη1 : η < 1) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤) :
    carlesonConstFinset μ R s ≤
      2 * (1 - η)⁻¹ * maximalRWTConstFinset μ R s η * approxCarlesonImprovedConst μ R s η := by
  let l := approxCarlesonImprovedOrder μ R s η
  have hnodup := approxCarlesonImprovedOrder_nodup hη1 hR hfin hM
  have hmem := mem_approxCarlesonImprovedOrder hη1 hR hfin hM
  have htail : ∀ i ∈ s, ∀ j,
      j ∈ approxCarlesonImprovedTail μ R s η i ↔ j ∈ s ∧ (j = i ∨ listPrec l i j) := by
    intro i hi j; rw [approxCarlesonImprovedTail, mem_listTailFrom_iff hnodup ((hmem i).2 hi), hmem]
  have hΛ_top : 2 * maximalRWTConstFinset μ R s η * approxCarlesonImprovedConst μ R s η ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM)
      (approxCarlesonImprovedConst_ne_top μ R s η)
  have hle : ∀ i ∈ s, (1 - η) * μ (R i) ≤
      μ {x ∈ R i | height R (approxCarlesonImprovedTail μ R s η i) x ≤
        2 * maximalRWTConstFinset μ R s η * approxCarlesonImprovedConst μ R s η} := fun i hi ↦ by
    simpa only [approxCarlesonImprovedSet_def] using
      approxCarlesonImproved_key_ineq hη1 hR hfin hM hi
  refine (maximal_general_thm_tail hR hfin (listPrec l)
    (fun _ _ _ _ _ _ hab hbc ↦ listPrec_trans hnodup hab hbc)
    (fun a ha b hb ↦ listPrec_total ((hmem a).2 ha) ((hmem b).2 hb))
    (approxCarlesonImprovedTail μ R s η) htail (tsub_pos_of_lt hη1)
    tsub_le_self hΛ_top hle).trans_eq ?_
  ring

/-- Corollary 3.3 (`snippet.tex:626-631`): two-sided equivalence between the algorithm constant `A`
and `carlesonConstFinset μ R s` when at least one set in `s` has positive measure. -/
theorem maximal_coro {μ : Measure α} {R : ι → Set α} {s : Finset ι} {η : ℝ≥0∞}
    (hη1 : η < 1) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (hM : maximalRWTConstFinset μ R s η ≠ ⊤)
    (hpos : ∃ i ∈ s, 0 < μ (R i)) :
    approxCarlesonImprovedConst μ R s η ≤ carlesonConstFinset μ R s ∧
      carlesonConstFinset μ R s ≤
        2 * (1 - η)⁻¹ * maximalRWTConstFinset μ R s η * approxCarlesonImprovedConst μ R s η :=
  ⟨approxCarlesonImprovedConst_le_carlesonConstFinset hpos hfin η,
    maximal_coro_upper hη1 hR hfin hM⟩

/-- Key inequality Eq. `(3.6)` (`snippet.tex:588`) with `2 * M * carlesonConstFinset μ R s`
threshold, used for Theorem 4.1. -/
theorem approxCarlesonImproved_key_ineq_carleson {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M : ℝ≥0∞} (hη1 : η < 1) (hM : M ≠ ⊤) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M)
    {i : ι} (hi : i ∈ s) :
    (1 - η) * μ (R i) ≤
      μ {x ∈ R i | height R (approxCarlesonImprovedTail μ R s η i) x ≤
        2 * M * carlesonConstFinset μ R s} := by
  by_cases hpos : ∃ j ∈ s, 0 < μ (R j)
  · have hM_le : maximalRWTConstFinset μ R s η ≤ M := maximalRWTConstFinset_le hrwt
    have hM_top : maximalRWTConstFinset μ R s η ≠ ⊤ := (lt_of_le_of_lt hM_le hM.lt_top).ne
    have hA_le := approxCarlesonImprovedConst_le_carlesonConstFinset hpos hfin η
    have hkey := approxCarlesonImproved_key_ineq hη1 hR hfin hM_top hi
    rw [approxCarlesonImprovedSet_def] at hkey
    refine hkey.trans (measure_mono fun _ hx ↦ ?_)
    rw [mem_sep_iff] at hx ⊢; exact ⟨hx.1, hx.2.trans (by gcongr)⟩
  · push Not at hpos; simp [le_antisymm (hpos i hi) zero_le]

/-- Complement form Eq. `(4.1)` (`snippet.tex:668`) of
`approxCarlesonImproved_key_ineq_carleson`. -/
theorem approxCarlesonImproved_measure_gt_le_carleson {μ : Measure α} {R : ι → Set α}
    {s : Finset ι} {η M : ℝ≥0∞} (hη1 : η < 1) (hM : M ≠ ⊤)
    (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (hrwt : HasMaximalRWTFinset μ R s η M) {i : ι} (hi : i ∈ s) :
    μ {x ∈ R i | 2 * M * carlesonConstFinset μ R s <
        height R (approxCarlesonImprovedTail μ R s η i) x} ≤ η * μ (R i) := by
  have hM_top : maximalRWTConstFinset μ R s η ≠ ⊤ :=
    (lt_of_le_of_lt (maximalRWTConstFinset_le hrwt) hM.lt_top).ne
  have hmeas_ht := measurable_height fun j hj ↦
    hR j (approxCarlesonImprovedTail_subset hη1 hR hfin hM_top i hj)
  have hμ_add := measure_sep_le_add_gt (μ := μ) (hR i hi) hmeas_ht
    (2 * M * carlesonConstFinset μ R s)
  have hfin_lhs : (1 - η) * μ (R i) ≠ ⊤ :=
    ENNReal.mul_ne_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne (hfin i hi)
  have hsum_le : (1 - η) * μ (R i) +
      μ {x ∈ R i | 2 * M * carlesonConstFinset μ R s <
          height R (approxCarlesonImprovedTail μ R s η i) x} ≤
      (1 - η) * μ (R i) + η * μ (R i) := by
    calc (1 - η) * μ (R i) + μ {x ∈ R i | 2 * M * carlesonConstFinset μ R s <
            height R (approxCarlesonImprovedTail μ R s η i) x}
        ≤ μ {x ∈ R i | height R (approxCarlesonImprovedTail μ R s η i) x ≤
              2 * M * carlesonConstFinset μ R s} +
            μ {x ∈ R i | 2 * M * carlesonConstFinset μ R s <
              height R (approxCarlesonImprovedTail μ R s η i) x} :=
          add_le_add (approxCarlesonImproved_key_ineq_carleson hη1 hM hR hfin hrwt hi) le_rfl
      _ = μ (R i) := hμ_add
      _ = (1 - η) * μ (R i) + η * μ (R i) := by
          rw [← add_mul, tsub_add_cancel_of_le hη1.le, one_mul]
  exact (ENNReal.add_le_add_iff_left hfin_lhs).1 hsum_le

/-- Existential strict-total-order and tail packaging of Eq. `(4.1)` (`snippet.tex:668`) for
`Splitting.lean`. -/
theorem exists_strictTotalOrder_carleson {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M : ℝ≥0∞} (hη1 : η < 1) (hM : M ≠ ⊤) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M) :
    ∃ (prec : ι → ι → Prop) (tail : ι → Finset ι),
      (∀ a ∈ s, ¬ prec a a) ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, prec a b → prec b c → prec a c) ∧
      (∀ a ∈ s, ∀ b ∈ s, prec a b ∨ a = b ∨ prec b a) ∧
      (∀ i ∈ s, ∀ j, j ∈ tail i ↔ j ∈ s ∧ (j = i ∨ prec i j)) ∧
      (∀ i ∈ s, (1 - η) * μ (R i) ≤
        μ {x ∈ R i | height R (tail i) x ≤ 2 * M * carlesonConstFinset μ R s}) ∧
      (∀ i ∈ s, μ {x ∈ R i | 2 * M * carlesonConstFinset μ R s < height R (tail i) x} ≤
        η * μ (R i)) := by
  have hM_top : maximalRWTConstFinset μ R s η ≠ ⊤ :=
    (lt_of_le_of_lt (maximalRWTConstFinset_le hrwt) hM.lt_top).ne
  let l := approxCarlesonImprovedOrder μ R s η
  have hnodup := approxCarlesonImprovedOrder_nodup hη1 hR hfin hM_top
  have hmem := mem_approxCarlesonImprovedOrder hη1 hR hfin hM_top
  refine ⟨listPrec l, approxCarlesonImprovedTail μ R s η, fun a _ ↦ listPrec_irrefl hnodup a,
    fun _ _ _ _ _ _ hab hbc ↦ listPrec_trans hnodup hab hbc,
    fun a ha b hb ↦ listPrec_total ((hmem a).2 ha) ((hmem b).2 hb), fun i hi j ↦ ?_,
    fun _ hi ↦ approxCarlesonImproved_key_ineq_carleson hη1 hM hR hfin hrwt hi,
    fun _ hi ↦ approxCarlesonImproved_measure_gt_le_carleson hη1 hM hR hfin hrwt hi⟩
  rw [approxCarlesonImprovedTail, mem_listTailFrom_iff hnodup ((hmem i).2 hi), hmem j]

/-- Existential ordered-list packaging of `approxCarlesonImprovedOrder` and
`approxCarlesonImprovedTail` for `Splitting.lean`. -/
theorem exists_order_carleson {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M : ℝ≥0∞} (hη1 : η < 1) (hM : M ≠ ⊤) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M) :
    ∃ (order : List ι) (tail : ι → Finset ι),
      order.Nodup ∧ (∀ i, i ∈ order ↔ i ∈ s) ∧
      (∀ i ∈ s, ∀ l₁ l₂, order = l₁ ++ i :: l₂ → ∀ j, j ∈ tail i ↔ j ∈ i :: l₂) ∧
      (∀ i ∈ s, (1 - η) * μ (R i) ≤
        μ {x ∈ R i | height R (tail i) x ≤ 2 * M * carlesonConstFinset μ R s}) := by
  have hM_top : maximalRWTConstFinset μ R s η ≠ ⊤ :=
    (lt_of_le_of_lt (maximalRWTConstFinset_le hrwt) hM.lt_top).ne
  have hnodup := approxCarlesonImprovedOrder_nodup hη1 hR hfin hM_top
  refine ⟨approxCarlesonImprovedOrder μ R s η, approxCarlesonImprovedTail μ R s η,
    hnodup, mem_approxCarlesonImprovedOrder hη1 hR hfin hM_top, fun i _ l₁ l₂ hsplit j ↦ ?_,
    fun _ hi ↦ approxCarlesonImproved_key_ineq_carleson hη1 hM hR hfin hrwt hi⟩
  rw [approxCarlesonImprovedTail, hsplit]
  exact mem_listTailFrom_append (hsplit ▸ hnodup) j

/-- Theorem C: for a finite collection `s`, the Carleson constant is
controlled by the supremum of weak-$L^1$ normalized height ratios whenever the maximal operator
satisfies restricted weak-type `(\eta, M)`. -/
theorem weaktype11 {μ : Measure α} {R : ι → Set α} {s : Finset ι} {η M : ℝ≥0∞}
    (hη1 : η < 1) (hM : M ≠ ⊤) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M) :
    carlesonConstFinset μ R s ≤
      2 * (1 - η)⁻¹ * M * (⨆ F ∈ s.powerset, weakL1HeightRatio μ R F) := by
  by_cases hpos : ∃ i ∈ s, 0 < μ (R i)
  · have hM_top : maximalRWTConstFinset μ R s η ≠ ⊤ :=
      (lt_of_le_of_lt (maximalRWTConstFinset_le hrwt) hM.lt_top).ne
    have hup := maximal_coro_upper hη1 hR hfin hM_top
    have hM_le : maximalRWTConstFinset μ R s η ≤ M := maximalRWTConstFinset_le hrwt
    have hA := approxCarlesonImprovedConst_le_sup_weakL1HeightRatio hpos hfin η
    exact hup.trans (by gcongr)
  · push Not at hpos
    rw [carlesonConstFinset_eq_zero_of_forall_zero fun i hi ↦ le_antisymm (hpos i hi) zero_le]
    exact zero_le

/-- Theorem C for an arbitrary indexed collection `R : ι → Set α`. -/
theorem weaktype11_collection {μ : Measure α} {R : ι → Set α} {η M : ℝ≥0∞}
    (hη1 : η < 1) (hM : M ≠ ⊤) (hR : ∀ i, MeasurableSet (R i))
    (hfin : ∀ i, μ (R i) ≠ ⊤) (hrwt : HasMaximalRWT μ R η M) :
    carlesonConst μ R ≤
      2 * (1 - η)⁻¹ * M * (⨆ F : Finset ι, weakL1HeightRatio μ R F) := by
  rw [carlesonConst_def]
  refine iSup_le fun F ↦ ?_
  have hwt := weaktype11 hη1 hM (fun i _ ↦ hR i) (fun i _ ↦ hfin i) (hrwt.hasMaximalRWTFinset F)
  have hle : avgHeight μ R F ≤ carlesonConstFinset μ R F :=
    avgHeight_le_carlesonConstFinset Subset.rfl
  have hsup : ⨆ G ∈ F.powerset, weakL1HeightRatio μ R G ≤
      ⨆ G : Finset ι, weakL1HeightRatio μ R G :=
    iSup₂_le fun (G : Finset ι) _ ↦ le_iSup (weakL1HeightRatio μ R) G
  exact hle.trans (hwt.trans (by gcongr))

end GeneralTheoremAndCorollaries

end Papers.arxiv_2202_10267

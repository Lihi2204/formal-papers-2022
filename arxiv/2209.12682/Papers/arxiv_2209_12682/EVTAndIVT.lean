module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude-Alain Faure, "The last proof of
   extreme value theorem and intermediate value theorem", arXiv:2209.12682 (v1),
   https://arxiv.org/abs/2209.12682v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2209_12682.KeyLemma

import Mathlib.Tactic.Linarith

/-!
# Extreme Value Theorem and Intermediate Value Theorem via Faure's Key-Lemma

Formalizes Claude-Alain Faure's unified proofs of the Extreme Value Theorem and the Intermediate
Value Theorem (`arXiv:2209.12682v1`) as direct applications of Faure's Key-lemma.

## Main declarations

- `Papers.arxiv_2209_12682.evtMaxFamily`: interval family used in Faure's proof of the
  Extreme Value Theorem.
- `Papers.arxiv_2209_12682.exists_isMaxOn_Icc`: existence of a global maximum on `[a, b]`.
- `Papers.arxiv_2209_12682.exists_isMinOn_Icc`: existence of a global minimum on `[a, b]`.
- `Papers.arxiv_2209_12682.extremeValueTheorem`: Faure's Extreme Value Theorem for
  `ContinuousOn f (Set.Icc a b)`.
- `Papers.arxiv_2209_12682.extremeValueTheorem_subtype`: subtype formulation for
  `f : Set.Icc a b → ℝ`.
- `Papers.arxiv_2209_12682.ivtFamily`: interval family used in Faure's proof of the
  Intermediate Value Theorem.
- `Papers.arxiv_2209_12682.intermediateValueTheorem`: Faure's Intermediate Value Theorem for
  `ContinuousOn f (Set.Icc a b)`.
- `Papers.arxiv_2209_12682.intermediateValueTheorem_subtype`: subtype formulation for
  `f : Set.Icc a b → ℝ`.

## Source correspondence

- `main.tex` (lines 84–143, `arXiv:2209.12682v1`): Extreme Value
  Theorem and Intermediate Value Theorem with their Key-lemma proofs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_12682

/-! ### Extreme Value Theorem -/

/-- The interval family `ℐ = {I ⊆ [a, b] | ∃ u ∈ [a, b], ∀ x ∈ I, f x < f u}` used in Faure's
contradiction proof of the Extreme Value Theorem. -/
@[expose]
def evtMaxFamily (a b : ℝ) (f : ℝ → ℝ) : Set (Set ℝ) :=
  {I | I ⊆ Set.Icc a b ∧ ∃ u ∈ Set.Icc a b, ∀ x ∈ I, f x < f u}

theorem evtMaxFamily_def (a b : ℝ) (f : ℝ → ℝ) :
    evtMaxFamily a b f = {I | I ⊆ Set.Icc a b ∧ ∃ u ∈ Set.Icc a b, ∀ x ∈ I, f x < f u} :=
  rfl

@[simp]
theorem mem_evtMaxFamily_iff {a b : ℝ} {f : ℝ → ℝ} {I : Set ℝ} :
    I ∈ evtMaxFamily a b f ↔ I ⊆ Set.Icc a b ∧ ∃ u ∈ Set.Icc a b, ∀ x ∈ I, f x < f u :=
  Iff.rfl

private lemma continuousOn_Icc_left_bound {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Ioc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ s - a ∧ ∀ x ∈ Set.Icc (s - δ) s, |f x - f s| < ε := by
  have hs_icc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousOn_iff.mp hf s hs_icc ε hε
  refine ⟨min (δ₀ / 2) (s - a), lt_min (half_pos hδ₀_pos) (sub_pos.mpr hs.1),
    min_le_right _ _, ?_⟩
  intro x hx
  have hδ_le_half : min (δ₀ / 2) (s - a) ≤ δ₀ / 2 := min_le_left _ _
  have hδ_le_sa : min (δ₀ / 2) (s - a) ≤ s - a := min_le_right _ _
  have hx_icc : x ∈ Set.Icc a b := ⟨by linarith [hx.1], le_trans hx.2 hs.2⟩
  have hdist : dist x s < δ₀ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith [hx.1]
  simpa [Real.dist_eq] using hδ₀ x hx_icc hdist

private lemma continuousOn_Icc_right_bound {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Ico a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b - s ∧ ∀ x ∈ Set.Icc s (s + δ), |f x - f s| < ε := by
  have hs_icc : s ∈ Set.Icc a b := ⟨hs.1, hs.2.le⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousOn_iff.mp hf s hs_icc ε hε
  refine ⟨min (δ₀ / 2) (b - s), lt_min (half_pos hδ₀_pos) (sub_pos.mpr hs.2),
    min_le_right _ _, ?_⟩
  intro x hx
  have hδ_le_half : min (δ₀ / 2) (b - s) ≤ δ₀ / 2 := min_le_left _ _
  have hδ_le_bs : min (δ₀ / 2) (b - s) ≤ b - s := min_le_right _ _
  have hx_icc : x ∈ Set.Icc a b := ⟨le_trans hs.1 hx.1, by linarith [hx.2]⟩
  have hdist : dist x s < δ₀ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  simpa [Real.dist_eq] using hδ₀ x hx_icc hdist

private lemma continuousOn_neg_real {s : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ -f x) s := by
  rw [Metric.continuousOn_iff] at hf ⊢
  intro x hx ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hf x hx ε hε
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  have h := hδ y hy hdist
  rw [Real.dist_eq] at h ⊢
  have habs : |-f y - -f x| = |f x - f y| := by
    rw [neg_sub_neg, abs_sub_comm]
  rw [habs, abs_sub_comm]
  exact h

private lemma evtMaxFamily_isAdditiveOn (a b : ℝ) (f : ℝ → ℝ) :
    IsAdditiveOn a b (evtMaxFamily a b f) := by
  intro r s t har hrs hst htb hrs_mem hst_mem
  obtain ⟨_, u, hu_icc, hu_lt⟩ := hrs_mem
  obtain ⟨_, v, hv_icc, hv_lt⟩ := hst_mem
  refine ⟨Set.Icc_subset_Icc har htb, ?_⟩
  rcases le_total (f u) (f v) with huv | hvu
  · refine ⟨v, hv_icc, fun x hx ↦ ?_⟩
    rcases le_total x s with hxs | hsx
    · exact lt_of_lt_of_le (hu_lt x ⟨hx.1, hxs⟩) huv
    · exact hv_lt x ⟨hsx, hx.2⟩
  · refine ⟨u, hu_icc, fun x hx ↦ ?_⟩
    rcases le_total x s with hxs | hsx
    · exact hu_lt x ⟨hx.1, hxs⟩
    · exact lt_of_lt_of_le (hv_lt x ⟨hsx, hx.2⟩) hvu

private lemma evtMaxFamily_hasLeftLocalProperty {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hNoMax : ¬ ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f d) :
    HasLeftLocalProperty a b (evtMaxFamily a b f) := by
  intro s hs
  have hs_icc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
  have hex : ∃ u ∈ Set.Icc a b, f s < f u := by
    by_contra h
    push Not at h
    exact hNoMax ⟨s, hs_icc, h⟩
  obtain ⟨u, hu_icc, hsu⟩ := hex
  have hε : 0 < (f u - f s) / 2 := half_pos (sub_pos.mpr hsu)
  obtain ⟨δ, hδ_pos, hδ_le, hδ_bound⟩ := continuousOn_Icc_left_bound hf hs hε
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  intro r hr
  refine ⟨Set.Icc_subset_Icc (by linarith [hr.1]) hs.2, u, hu_icc, ?_⟩
  intro x hx
  have hx_bound : |f x - f s| < (f u - f s) / 2 := hδ_bound x ⟨le_trans hr.1 hx.1, hx.2⟩
  have hfx_lt : f x - f s < (f u - f s) / 2 := (abs_lt.mp hx_bound).2
  linarith

private lemma evtMaxFamily_hasRightLocalProperty {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hNoMax : ¬ ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f d) :
    HasRightLocalProperty a b (evtMaxFamily a b f) := by
  intro s hs
  have hs_icc : s ∈ Set.Icc a b := ⟨hs.1, hs.2.le⟩
  have hex : ∃ u ∈ Set.Icc a b, f s < f u := by
    by_contra h
    push Not at h
    exact hNoMax ⟨s, hs_icc, h⟩
  obtain ⟨u, hu_icc, hsu⟩ := hex
  have hε : 0 < (f u - f s) / 2 := half_pos (sub_pos.mpr hsu)
  obtain ⟨δ, hδ_pos, hδ_le, hδ_bound⟩ := continuousOn_Icc_right_bound hf hs hε
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  intro t ht
  refine ⟨Set.Icc_subset_Icc hs.1 (by linarith [ht.2]), u, hu_icc, ?_⟩
  intro x hx
  have hx_bound : |f x - f s| < (f u - f s) / 2 := hδ_bound x ⟨hx.1, le_trans hx.2 ht.2⟩
  have hfx_lt : f x - f s < (f u - f s) / 2 := (abs_lt.mp hx_bound).2
  linarith

/-- Existence of a global maximum of a continuous real function on `[a, b]`, proved by applying
Faure's Key-lemma to `evtMaxFamily a b f`. -/
theorem exists_isMaxOn_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f d := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨a, Set.left_mem_Icc.mpr le_rfl, fun x hx ↦ ?_⟩
    have hxa : x = a := le_antisymm hx.2 hx.1
    rw [hxa]
  · by_contra hNoMax
    have hab_in : Set.Icc a b ∈ evtMaxFamily a b f :=
      keyLemma_of_rightLocal hlt
        (evtMaxFamily_isAdditiveOn a b f)
        (evtMaxFamily_hasLeftLocalProperty hf hNoMax)
        (evtMaxFamily_hasRightLocalProperty hf hNoMax)
    obtain ⟨_, u, hu_icc, hu_lt⟩ := hab_in
    exact lt_irrefl (f u) (hu_lt u hu_icc)

/-- Existence of a global minimum of a continuous real function on `[a, b]`, deduced by applying
`exists_isMaxOn_Icc` to `-f`. -/
theorem exists_isMinOn_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f c ≤ f x := by
  obtain ⟨c, hc_icc, hc_max⟩ := exists_isMaxOn_Icc hab (continuousOn_neg_real hf)
  refine ⟨c, hc_icc, fun x hx ↦ ?_⟩
  have hneg : -f x ≤ -f c := hc_max x hx
  linarith

/-- **Extreme Value Theorem** (`arXiv:2209.12682v1`): if `f : ℝ → ℝ` is continuous on `[a, b]`
(`a ≤ b`), then there exist `c, d ∈ [a, b]` such that `f c ≤ f x ≤ f d` for all `x ∈ [a, b]`. -/
theorem extremeValueTheorem {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b, ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f c ≤ f x ∧ f x ≤ f d := by
  obtain ⟨c, hc_icc, hc_min⟩ := exists_isMinOn_Icc hab hf
  obtain ⟨d, hd_icc, hd_max⟩ := exists_isMaxOn_Icc hab hf
  exact ⟨c, hc_icc, d, hd_icc, fun x hx ↦ ⟨hc_min x hx, hd_max x hx⟩⟩

/-- Subtype formulation of the Extreme Value Theorem for `f : Set.Icc a b → ℝ`. -/
theorem extremeValueTheorem_subtype {a b : ℝ} (hab : a ≤ b) {f : Set.Icc a b → ℝ}
    (hf : Continuous f) :
    ∃ c d : Set.Icc a b, ∀ x : Set.Icc a b, f c ≤ f x ∧ f x ≤ f d := by
  classical
  let g : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ else 0
  have hg_val : ∀ {x : ℝ} (hx : x ∈ Set.Icc a b), g x = f ⟨x, hx⟩ := by
    intro x hx
    dsimp only [g]
    split_ifs
    rfl
  have hg : ContinuousOn g (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc a b).domRestrict g = f := by
      ext x
      exact hg_val x.2
    rwa [heq]
  obtain ⟨c, hc, d, hd, hcd⟩ := extremeValueTheorem hab hg
  refine ⟨⟨c, hc⟩, ⟨d, hd⟩, fun x ↦ ?_⟩
  have h1 := hcd x.1 x.2
  rw [hg_val hc, hg_val hd, hg_val x.2] at h1
  exact h1

/-! ### Intermediate Value Theorem -/

/-- The interval family `ℐ = {I ⊆ [a, b] | (∀ x ∈ I, f x < y) ∨ (∀ x ∈ I, f x > y)}` used in
Faure's contradiction proof of the Intermediate Value Theorem. -/
@[expose]
def ivtFamily (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : Set (Set ℝ) :=
  {I | I ⊆ Set.Icc a b ∧ ((∀ x ∈ I, f x < y) ∨ (∀ x ∈ I, f x > y))}

theorem ivtFamily_def (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    ivtFamily a b f y = {I | I ⊆ Set.Icc a b ∧ ((∀ x ∈ I, f x < y) ∨ (∀ x ∈ I, f x > y))} :=
  rfl

@[simp]
theorem mem_ivtFamily_iff {a b : ℝ} {f : ℝ → ℝ} {y : ℝ} {I : Set ℝ} :
    I ∈ ivtFamily a b f y ↔ I ⊆ Set.Icc a b ∧ ((∀ x ∈ I, f x < y) ∨ (∀ x ∈ I, f x > y)) :=
  Iff.rfl

private lemma ivtFamily_isAdditiveOn (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    IsAdditiveOn a b (ivtFamily a b f y) := by
  intro r s t har hrs hst htb hrs_mem hst_mem
  obtain ⟨_, h1⟩ := hrs_mem
  obtain ⟨_, h2⟩ := hst_mem
  have hs_rs : s ∈ Set.Icc r s := ⟨hrs, le_rfl⟩
  have hs_st : s ∈ Set.Icc s t := ⟨le_rfl, hst⟩
  refine ⟨Set.Icc_subset_Icc har htb, ?_⟩
  rcases h1 with h1_lt | h1_gt
  · rcases h2 with h2_lt | h2_gt
    · left
      intro x hx
      rcases le_total x s with hxs | hsx
      · exact h1_lt x ⟨hx.1, hxs⟩
      · exact h2_lt x ⟨hsx, hx.2⟩
    · exact absurd (h2_gt s hs_st) (not_lt.mpr (h1_lt s hs_rs).le)
  · rcases h2 with h2_lt | h2_gt
    · exact absurd (h1_gt s hs_rs) (not_lt.mpr (h2_lt s hs_st).le)
    · right
      intro x hx
      rcases le_total x s with hxs | hsx
      · exact h1_gt x ⟨hx.1, hxs⟩
      · exact h2_gt x ⟨hsx, hx.2⟩

private lemma ivtFamily_hasLeftLocalProperty {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {y : ℝ}
    (hNoRoot : ∀ x ∈ Set.Icc a b, f x ≠ y) :
    HasLeftLocalProperty a b (ivtFamily a b f y) := by
  intro s hs
  have hs_icc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
  rcases lt_or_gt_of_ne (hNoRoot s hs_icc) with hlt | hgt
  · have hε : 0 < (y - f s) / 2 := half_pos (sub_pos.mpr hlt)
    obtain ⟨δ, hδ_pos, hδ_le, hδ_bound⟩ := continuousOn_Icc_left_bound hf hs hε
    refine ⟨δ, hδ_pos, hδ_le, ?_⟩
    intro r hr
    refine ⟨Set.Icc_subset_Icc (by linarith [hr.1]) hs.2, Or.inl ?_⟩
    intro x hx
    have hfx_lt : f x - f s < (y - f s) / 2 :=
      (abs_lt.mp (hδ_bound x ⟨le_trans hr.1 hx.1, hx.2⟩)).2
    linarith
  · have hε : 0 < (f s - y) / 2 := half_pos (sub_pos.mpr hgt)
    obtain ⟨δ, hδ_pos, hδ_le, hδ_bound⟩ := continuousOn_Icc_left_bound hf hs hε
    refine ⟨δ, hδ_pos, hδ_le, ?_⟩
    intro r hr
    refine ⟨Set.Icc_subset_Icc (by linarith [hr.1]) hs.2, Or.inr ?_⟩
    intro x hx
    have hfx_gt : -((f s - y) / 2) < f x - f s :=
      (abs_lt.mp (hδ_bound x ⟨le_trans hr.1 hx.1, hx.2⟩)).1
    linarith

private lemma ivtFamily_hasRightLocalProperty {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {y : ℝ}
    (hNoRoot : ∀ x ∈ Set.Icc a b, f x ≠ y) :
    HasRightLocalProperty a b (ivtFamily a b f y) := by
  intro s hs
  have hs_icc : s ∈ Set.Icc a b := ⟨hs.1, hs.2.le⟩
  rcases lt_or_gt_of_ne (hNoRoot s hs_icc) with hlt | hgt
  · have hε : 0 < (y - f s) / 2 := half_pos (sub_pos.mpr hlt)
    obtain ⟨δ, hδ_pos, hδ_le, hδ_bound⟩ := continuousOn_Icc_right_bound hf hs hε
    refine ⟨δ, hδ_pos, hδ_le, ?_⟩
    intro t ht
    refine ⟨Set.Icc_subset_Icc hs.1 (by linarith [ht.2]), Or.inl ?_⟩
    intro x hx
    have hfx_lt : f x - f s < (y - f s) / 2 :=
      (abs_lt.mp (hδ_bound x ⟨hx.1, le_trans hx.2 ht.2⟩)).2
    linarith
  · have hε : 0 < (f s - y) / 2 := half_pos (sub_pos.mpr hgt)
    obtain ⟨δ, hδ_pos, hδ_le, hδ_bound⟩ := continuousOn_Icc_right_bound hf hs hε
    refine ⟨δ, hδ_pos, hδ_le, ?_⟩
    intro t ht
    refine ⟨Set.Icc_subset_Icc hs.1 (by linarith [ht.2]), Or.inr ?_⟩
    intro x hx
    have hfx_gt : -((f s - y) / 2) < f x - f s :=
      (abs_lt.mp (hδ_bound x ⟨hx.1, le_trans hx.2 ht.2⟩)).1
    linarith

/-- **Intermediate Value Theorem** (`arXiv:2209.12682v1`): if `f : ℝ → ℝ` is continuous on `[a, b]`
(`a ≤ b`) and `y` lies between `f a` and `f b`, then there exists `c ∈ [a, b]` with `f c = y`. -/
theorem intermediateValueTheorem {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {y : ℝ}
    (hy : (f a ≤ y ∧ y ≤ f b) ∨ (f b ≤ y ∧ y ≤ f a)) :
    ∃ c ∈ Set.Icc a b, f c = y := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨a, Set.left_mem_Icc.mpr le_rfl, ?_⟩
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (le_antisymm h2 h1).symm
  · by_contra hNo
    have hNoRoot : ∀ x ∈ Set.Icc a b, f x ≠ y := fun x hx hxy ↦ hNo ⟨x, hx, hxy⟩
    have hab_in : Set.Icc a b ∈ ivtFamily a b f y :=
      keyLemma_of_rightLocal hlt
        (ivtFamily_isAdditiveOn a b f y)
        (ivtFamily_hasLeftLocalProperty hf hNoRoot)
        (ivtFamily_hasRightLocalProperty hf hNoRoot)
    have ha_icc : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hlt.le
    have hb_icc : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hlt.le
    obtain ⟨_, h_lt | h_gt⟩ := hab_in
    · have hfa : f a < y := h_lt a ha_icc
      have hfb : f b < y := h_lt b hb_icc
      rcases hy with ⟨_, hyb⟩ | ⟨_, hya⟩ <;> linarith
    · have hfa : y < f a := h_gt a ha_icc
      have hfb : y < f b := h_gt b hb_icc
      rcases hy with ⟨hya, _⟩ | ⟨hyb, _⟩ <;> linarith

/-- Subtype formulation of the Intermediate Value Theorem for `f : Set.Icc a b → ℝ`. -/
theorem intermediateValueTheorem_subtype {a b : ℝ} (hab : a ≤ b) {f : Set.Icc a b → ℝ}
    (hf : Continuous f) {y : ℝ}
    (hy : (f ⟨a, Set.left_mem_Icc.mpr hab⟩ ≤ y ∧ y ≤ f ⟨b, Set.right_mem_Icc.mpr hab⟩) ∨
      (f ⟨b, Set.right_mem_Icc.mpr hab⟩ ≤ y ∧ y ≤ f ⟨a, Set.left_mem_Icc.mpr hab⟩)) :
    ∃ c : Set.Icc a b, f c = y := by
  classical
  let g : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ else 0
  have hg_val : ∀ {x : ℝ} (hx : x ∈ Set.Icc a b), g x = f ⟨x, hx⟩ := by
    intro x hx
    dsimp only [g]
    split_ifs
    rfl
  have hg : ContinuousOn g (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc a b).domRestrict g = f := by
      ext x
      exact hg_val x.2
    rwa [heq]
  have hy' : (g a ≤ y ∧ y ≤ g b) ∨ (g b ≤ y ∧ y ≤ g a) := by
    rwa [hg_val (Set.left_mem_Icc.mpr hab), hg_val (Set.right_mem_Icc.mpr hab)]
  obtain ⟨c, hc, hgc⟩ := intermediateValueTheorem hab hg hy'
  refine ⟨⟨c, hc⟩, ?_⟩
  rwa [hg_val hc] at hgc

end Papers.arxiv_2209_12682

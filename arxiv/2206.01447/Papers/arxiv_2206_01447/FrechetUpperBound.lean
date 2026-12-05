module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01447.Defs
public import Papers.arxiv_2206_01447.IsotonicEmbedding
public import Papers.arxiv_2206_01447.FrechetLSEstimator

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2206_01447.GaussianMaximal

/-!
# $O(N^{-1/3})$ Upper Bound on the Risk of the Fréchet Least-Squares Estimator

This module establishes the universal $O(N^{-2/3})$ squared-$L^2(Q)$ risk upper bound and
$O(N^{-1/3})$ $L^2(Q)$ risk upper bound for `diracFrechetLSEstimator` on `gaussianDiracOTLaw N`.

## Main declarations

- `diracFrechetLSEstimator_l2SqRisk_le`: $O(N^{-2/3})$ squared-$L^2(Q)$ risk upper bound.
- `diracFrechetLSEstimator_l2Risk_le`: $O(N^{-1/3})$ $L^2(Q)$ risk upper bound.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2206.01447v1`):
- Section 1 (, lines 160–166): upper-bound rate analysis for the Fréchet
  least-squares estimator $\hat{T}_N = \arg\min_{T \in \mathcal{T}} M_N(T)$.
- Section 3 (Corollary, lines 210–212): upper-bound half of the minimax optimality corollary,
  instantiated on `gaussianDiracOTLaw N` via `diracFrechetLSEstimator`
  (`diracFrechetLSEstimator_l2SqRisk_le`, `diracFrechetLSEstimator_l2Risk_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_01447

open scoped Papers.arxiv_2206_01447

/-! ### 1. Sorting, Independence, and Conditional Gaussian Tail Bounds -/

section ConditionalTails

private lemma l2IntervalDist_unitInterval_le_one {Q : Measure (DomainInterval 0 1)}
    [IsProbabilityMeasure Q] (T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1) :
    l2IntervalDist Q T₁ T₂ ≤ 1 := by
  rw [l2IntervalDist_def]; refine Real.sqrt_le_one.mpr ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_const 1) (Filter.Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp)
  have h1 := (T₁ x).2.1; have h2 := (T₁ x).2.2; have h3 := (T₂ x).2.1; have h4 := (T₂ x).2.2
  exact (sq_abs _).symm.trans_le
    (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩))

private lemma exists_ordered_fin_of_finset {N : ℕ} (U : Finset (Fin N)) (f : Fin N → ℝ) :
    ∃ r : Fin U.card → Fin N, Function.Injective r ∧ (∀ a, r a ∈ U) ∧
      (∀ i ∈ U, ∃ a, r a = i) ∧ (∀ a b : Fin U.card, a ≤ b → f (r a) ≤ f (r b)) := by
  classical
  let rel : Fin N → Fin N → Prop := fun i j ↦ f i < f j ∨ (f i = f j ∧ i ≤ j)
  have htrans : IsTrans (Fin N) rel := ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    exacts [Or.inl (h1.trans h2), Or.inl (e2 ▸ h1),
      Or.inl (e1 ▸ h2), Or.inr ⟨e1.trans e2, l1.trans l2⟩]⟩
  have hanti : Std.Antisymm rel := ⟨fun _ _ hab hba ↦ by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hba with h2 | ⟨e2, l2⟩
    exacts [False.elim (lt_asymm h1 h2), False.elim (h1.ne e2.symm),
      False.elim (h2.ne e1.symm), le_antisymm l1 l2]⟩
  have htot : Std.Total rel := ⟨fun a b ↦ by
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      exacts [Or.inl (Or.inr ⟨h, hab⟩), Or.inr (Or.inr ⟨h.symm, hba⟩)]
    · exact Or.inr (Or.inl h)⟩
  let L := U.sort rel; have hlen : L.length = U.card := Finset.length_sort rel
  let r : Fin U.card → Fin N := fun a ↦ L[a.1]'(Nat.lt_of_lt_of_eq a.2 hlen.symm)
  refine ⟨r, fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff (U.sort_nodup rel)).mp h),
    fun a ↦ (Finset.mem_sort rel).mp (List.getElem_mem (Nat.lt_of_lt_of_eq a.2 hlen.symm)),
    fun i hi ↦ let ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort rel).mpr hi)
      ⟨⟨k, Nat.lt_of_lt_of_eq hk hlen⟩, hki⟩, fun a b hab ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rcases (List.pairwise_iff_getElem.mp (Finset.pairwise_sort U rel)) a.1 b.1
      (Nat.lt_of_lt_of_eq a.2 hlen.symm) (Nat.lt_of_lt_of_eq b.2 hlen.symm) hlt with h | ⟨he, _⟩
    exacts [h.le, he.le]

private lemma downward_closed_eq_filter {M : ℕ} (A : Finset (Fin M))
    (hdown : ∀ a b : Fin M, b ∈ A → a ≤ b → a ∈ A) :
    A = Finset.univ.filter fun a : Fin M ↦ (a : ℕ) < A.card := by
  refine Finset.eq_of_subset_of_card_le (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ b, by
    by_contra hnot; push Not at hnot
    let g : Fin ((b : ℕ) + 1) → Fin M := fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 b.2⟩
    have hg : Function.Injective g := fun _ _ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)
    have hle : (b : ℕ) + 1 ≤ A.card :=
      ((Finset.card_fin _).symm.trans (Finset.card_image_of_injective _ hg).symm).trans_le
        (Finset.card_le_card fun a ha ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp ha
          hk ▸ hdown (g k) b hb (Nat.lt_succ_iff.mp k.2))
    omega⟩) ?_
  have hM : A.card ≤ M := by simpa [Finset.card_fin] using Finset.card_le_univ A
  exact (Finset.card_le_card (t := (Finset.univ : Finset (Fin A.card)).image (Fin.castLE hM))
    fun a ha ↦ Finset.mem_image.mpr
      ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩).trans
    (Finset.card_image_le.trans_eq (Finset.card_fin _))

private lemma block_subset_stdGaussian_tail {N : ℕ} (U_all : Finset (Fin N)) (k : ℕ) (hk : 1 ≤ k)
    (hk_all : k ≤ U_all.card) {t : ℝ} (ht : 0 < t) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (f_ord : Fin N → ℝ) (E : Set (Fin N → ℝ))
    (hE : ∀ Z ∈ E, ∃ B : Finset (Fin N), k ≤ B.card ∧ B ⊆ U_all ∧
      (∀ a b : Fin N, b ∈ B → a ∈ U_all → f_ord a ≤ f_ord b → a ∈ B) ∧
      t / 2 < (∑ j ∈ B, s * Z j) / (B.card : ℝ)) :
    (stdGaussianProdMeasure N).real E ≤ 34 * Real.exp (-((k : ℝ) * t ^ 2 / 16)) := by
  classical
  obtain ⟨r, hr_inj, hr_mem, hr_surj, hr_mono⟩ := exists_ordered_fin_of_finset U_all f_ord
  let M := U_all.card
  let W : Fin M → (Fin N → ℝ) → ℝ := fun a Z ↦ s * Z (r a)
  have hW_meas : ∀ a, Measurable (W a) := fun a ↦ measurable_const.mul (measurable_pi_apply (r a))
  have h_base : ProbabilityTheory.iIndepFun (fun i (Z : Fin N → ℝ) ↦ Z i)
      (stdGaussianProdMeasure N) :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hW_indep : ProbabilityTheory.iIndepFun W (stdGaussianProdMeasure N) :=
    (h_base.precomp hr_inj).comp (fun _ z ↦ s * z) fun _ ↦ measurable_const.mul measurable_id
  have hW_law : ∀ a, Measure.map (W a) (stdGaussianProdMeasure N) = gaussianReal 0 1 := fun a ↦ by
    have hev := (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) (r a)).map_eq
    rw [show W a = (fun z : ℝ ↦ s * z) ∘ Function.eval (r a) from rfl,
      ← Measure.map_map (measurable_const_mul s) (measurable_pi_apply (r a)),
      show stdGaussianProdMeasure N = Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 from rfl, hev]
    rcases hs with rfl | rfl
    · simp only [one_mul]; exact Measure.map_id
    · simp only [neg_mul, one_mul]; exact gaussianReal_symm_neg
  have hsub : E ⊆ {Z : Fin N → ℝ | ∃ m : ℕ, k ≤ m ∧ m ≤ M ∧
      t / 2 < (∑ a : Fin M, if (a : ℕ) < m then W a Z else 0) / (m : ℝ)} := by
    intro Z hZ; obtain ⟨B, hkB, hB_sub, hB_down, havg⟩ := hE Z hZ
    let A : Finset (Fin M) := Finset.univ.filter fun a ↦ r a ∈ B
    have hA_down : ∀ a b : Fin M, b ∈ A → a ≤ b → a ∈ A := fun a b hb hab ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ a,
        hB_down (r a) (r b) (Finset.mem_filter.mp hb).2 (hr_mem a) (hr_mono a b hab)⟩
    have hB_img : A.image r = B := by
      ext j; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, ?_⟩
      intro hjB; obtain ⟨a, ha⟩ := hr_surj j (hB_sub hjB); exact ⟨a, ha ▸ hjB, ha⟩
    have hcard : B.card = A.card := by rw [← hB_img, Finset.card_image_of_injective _ hr_inj]
    have hsum : ∑ j ∈ B, s * Z j = ∑ a : Fin M, if (a : ℕ) < A.card then W a Z else 0 := by
      rw [← hB_img, Finset.sum_image (fun a _ b _ h ↦ hr_inj h)]
      conv_lhs => rw [downward_closed_eq_filter A hA_down, Finset.sum_filter]
    refine ⟨A.card, hcard ▸ hkB, by simpa [Finset.card_fin] using Finset.card_le_univ A, ?_⟩
    rw [← hsum, ← hcard]; exact havg
  exact (measureReal_mono hsub).trans
    (reversed_avg_gaussian_tail k hk hk_all ht hW_meas hW_indep hW_law)

private def posSupportSet (T₀ : DomainInterval 0 1 → DomainInterval 0 1) (t : ℝ)
    (x : DomainInterval 0 1) : Set (DomainInterval 0 1) :=
  {u | x ≤ u ∧ (T₀ u : ℝ) ≤ (T₀ x : ℝ) + t / 2}

private def negSupportSet (T₀ : DomainInterval 0 1 → DomainInterval 0 1) (t : ℝ)
    (x : DomainInterval 0 1) : Set (DomainInterval 0 1) :=
  {u | u ≤ x ∧ (T₀ x : ℝ) - t / 2 ≤ (T₀ u : ℝ)}

private lemma upper_tail_cond_le {N : ℕ} (X : Fin N → DomainInterval 0 1)
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} (hT₀ : Monotone T₀)
    (x : DomainInterval 0 1) {t : ℝ} (ht : 0 < t) [DecidablePred (· ∈ posSupportSet T₀ t x)] :
    (stdGaussianProdMeasure N).real {Z : Fin N → ℝ | (T₀ x : ℝ) + t <
      (diracIsoLSE N X (fun i ↦ (T₀ (X i) : ℝ) + Z i) x : ℝ)} ≤
      if (Finset.univ.filter fun i ↦ X i ∈ posSupportSet T₀ t x).card = 0 then (1 : ℝ)
      else 34 * Real.exp
        (-(((Finset.univ.filter fun i ↦ X i ∈ posSupportSet T₀ t x).card : ℝ) * t ^ 2 / 16)) := by
  classical
  let U := Finset.univ.filter fun i ↦ X i ∈ posSupportSet T₀ t x
  by_cases hU0 : U.card = 0
  · simp only [U] at hU0; simp only [hU0, ↓reduceIte]
    exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  · simp only [show ¬ (Finset.univ.filter fun i ↦ X i ∈ posSupportSet T₀ t x).card = 0 from hU0,
      ↓reduceIte]
    have hU_pos : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
    obtain ⟨jmax, hjmaxU, hjmax_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.card_pos.mp hU_pos) (fun j ↦ (X j : ℝ))
    have hjmax_prop := (Finset.mem_filter.mp hjmaxU).2
    have hU_le : ∀ k ∈ U, X k ≤ X jmax := fun k hk ↦
      Subtype.coe_le_coe.mp (hjmax_eq ▸ Finset.le_sup' (fun j ↦ (X j : ℝ)) hk)
    refine block_subset_stdGaussian_tail (Finset.univ.filter fun k ↦ X k ≤ X jmax) U.card hU_pos
      (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hU_le k hk⟩)
      ht 1 (Or.inl rfl) (fun k ↦ -(X k : ℝ)) _ fun Z hZ ↦ ?_
    obtain ⟨i, hix, hi_all⟩ := diracIsoLSE_upper_witness ht hZ
    let B := Finset.univ.filter fun k : Fin N ↦ X i ≤ X k ∧ X k ≤ X jmax
    have hU_sub : U ⊆ B := fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, hix.trans (Finset.mem_filter.mp hk).2.1, hU_le k hk⟩
    have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
      Nat.cast_pos.mpr (hU_pos.trans (Finset.card_le_card hU_sub))
    have h_avg := hi_all jmax hjmax_prop.1
    have hT_sum : ∑ k ∈ B, (T₀ (X k) : ℝ) ≤ (B.card : ℝ) * ((T₀ x : ℝ) + t / 2) :=
      (Finset.sum_le_sum fun k hk ↦ (Subtype.coe_le_coe.mpr
        (hT₀ (Finset.mem_filter.mp hk).2.2)).trans hjmax_prop.2).trans_eq (by simp; ring)
    refine ⟨B, Finset.card_le_card hU_sub, fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        (Finset.mem_filter.mp hk).2.2⟩, fun a b hb ha hord ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ a,
          (Finset.mem_filter.mp hb).2.1.trans (Subtype.coe_le_coe.mp (by linarith)),
        (Finset.mem_filter.mp ha).2⟩, ?_⟩
    simp only [one_mul]; rw [lt_div_iff₀ hB_pos]
    rw [Finset.sum_add_distrib, lt_div_iff₀ hB_pos] at h_avg; linarith [hT_sum]

private lemma lower_tail_cond_le {N : ℕ} (X : Fin N → DomainInterval 0 1)
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} (hT₀ : Monotone T₀)
    (x : DomainInterval 0 1) {t : ℝ} (ht : 0 < t) [DecidablePred (· ∈ negSupportSet T₀ t x)] :
    (stdGaussianProdMeasure N).real {Z : Fin N → ℝ |
      (diracIsoLSE N X (fun i ↦ (T₀ (X i) : ℝ) + Z i) x : ℝ) < (T₀ x : ℝ) - t} ≤
      if (Finset.univ.filter fun i ↦ X i ∈ negSupportSet T₀ t x).card = 0 then (1 : ℝ)
      else 34 * Real.exp
        (-(((Finset.univ.filter fun i ↦ X i ∈ negSupportSet T₀ t x).card : ℝ) * t ^ 2 / 16)) := by
  classical
  let U := Finset.univ.filter fun i ↦ X i ∈ negSupportSet T₀ t x
  by_cases hU0 : U.card = 0
  · simp only [U] at hU0; simp only [hU0, ↓reduceIte]
    exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  · simp only [show ¬ (Finset.univ.filter fun i ↦ X i ∈ negSupportSet T₀ t x).card = 0 from hU0,
      ↓reduceIte]
    have hU_pos : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
    obtain ⟨imin, himinU, himin_eq⟩ :=
      Finset.exists_mem_eq_inf' (Finset.card_pos.mp hU_pos) (fun i ↦ (X i : ℝ))
    have himin_prop := (Finset.mem_filter.mp himinU).2
    have himin_le : ∀ k ∈ U, X imin ≤ X k := fun k hk ↦
      Subtype.coe_le_coe.mp (himin_eq ▸ Finset.inf'_le (fun i ↦ (X i : ℝ)) hk)
    refine block_subset_stdGaussian_tail (Finset.univ.filter fun k ↦ X imin ≤ X k) U.card hU_pos
      (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, himin_le k hk⟩)
      ht (-1) (Or.inr rfl) (fun k ↦ (X k : ℝ)) _ fun Z hZ ↦ ?_
    rcases diracIsoLSE_lower_witness ht hZ with hno | ⟨_, _, hall⟩
    · exact False.elim (hno imin himin_prop.1)
    · obtain ⟨j, hxj, hj_lt⟩ := hall imin himin_prop.1
      let B := Finset.univ.filter fun k : Fin N ↦ X imin ≤ X k ∧ X k ≤ X j
      have hU_sub : U ⊆ B := fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, himin_le k hk, (Finset.mem_filter.mp hk).2.1.trans hxj⟩
      have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
        Nat.cast_pos.mpr (hU_pos.trans (Finset.card_le_card hU_sub))
      have hT_sum : (B.card : ℝ) * ((T₀ x : ℝ) - t / 2) ≤ ∑ k ∈ B, (T₀ (X k) : ℝ) :=
        (by simp; ring : (B.card : ℝ) * ((T₀ x : ℝ) - t / 2) = ∑ _ ∈ B, ((T₀ x : ℝ) - t / 2)) ▸
          Finset.sum_le_sum fun k hk ↦ himin_prop.2.trans
            (Subtype.coe_le_coe.mpr (hT₀ (Finset.mem_filter.mp hk).2.1))
      refine ⟨B, Finset.card_le_card hU_sub, fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          (Finset.mem_filter.mp hk).2.1⟩, fun a b hb ha hord ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2,
          (Subtype.coe_le_coe.mp hord).trans (Finset.mem_filter.mp hb).2.2⟩, ?_⟩
      rw [lt_div_iff₀ hB_pos]; rw [Finset.sum_add_distrib, div_lt_iff₀ hB_pos] at hj_lt
      simp only [neg_mul, one_mul, Finset.sum_neg_distrib]; linarith [hT_sum]

end ConditionalTails

/-! ### 2. Sublevel-Set Measure Bounds for Support Masses -/

section SublevelBounds

private lemma measurable_measureReal_set {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure β) [IsFiniteMeasure μ] {G : α → β → Prop}
    (hG : MeasurableSet {p : α × β | G p.1 p.2}) : Measurable fun a ↦ μ.real {b | G a b} := by
  classical
  have heq : (fun a ↦ μ.real {b | G a b}) = fun a ↦ ∫ b, (if G a b then (1 : ℝ) else 0) ∂μ := by
    ext a; have ha : MeasurableSet {b | G a b} :=
      hG.preimage (measurable_const.prodMk measurable_id)
    rw [← integral_indicator_one ha]
    exact integral_congr_ae (Filter.Eventually.of_forall fun b ↦ by
      by_cases hb : G a b <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb])
  rw [heq]; exact ((Measurable.ite hG measurable_const measurable_const).stronglyMeasurable
    |>.integral_prod_right' (ν := μ)).measurable

private lemma integral_ite_lt_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Measurable f) (t c : ℝ) :
    ∫ a, (if t < f a then c else 0) ∂μ = c * μ.real {a | t < f a} := by
  rw [show (fun a ↦ if t < f a then c else 0) =
      fun a ↦ c * Set.indicator {a | t < f a} (1 : α → ℝ) a from
    funext fun a ↦ by by_cases h : t < f a <;> simp [h],
    integral_const_mul, integral_indicator_one (measurableSet_lt measurable_const hf)]

private lemma integrableOn_Icc_of_mem_Icc (a b C : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc (0 : ℝ) C) : IntegrableOn f (Set.Icc a b) volume := by
  refine Integrable.mono' (integrableOn_const (C := C) (hs := isCompact_Icc.measure_lt_top.ne))
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (hbdd x hx).1]; exact (hbdd x hx).2

private lemma intervalIntegrable_of_mem_Icc (a b C : ℝ) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Measurable f) (hbdd : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((integrableOn_Icc_of_mem_Icc a b C hf fun x _ ↦ hbdd x).mono_set Set.Ioc_subset_Icc_self)

private lemma unitIntervalUniform_real_preimage_val {B : Set ℝ} (hB : MeasurableSet B) :
    unitIntervalUniform.real ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' B) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).real B := by
  have hmap : unitIntervalUniform.map Subtype.val = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    ext A hA
    have hemb : MeasurableEmbedding (Subtype.val : DomainInterval 0 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hcomap : unitIntervalUniform (Subtype.val ⁻¹' A) =
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (Subtype.val '' (Subtype.val ⁻¹' A)) :=
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs ↦ hemb.measurableSet_image.mpr hs) _ (measurable_subtype_coe hA)
    rw [Measure.map_apply measurable_subtype_coe hA, hcomap, Subtype.image_preimage_coe,
      Set.inter_comm, Measure.restrict_apply (hA.inter measurableSet_Icc),
      Measure.restrict_apply hA, Set.inter_assoc, Set.inter_self]
  rw [← map_measureReal_apply measurable_subtype_coe hB, hmap]

private lemma unitIntervalUniform_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIntervalUniform.real ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' Set.Icc a b) = b - a := by
  rw [unitIntervalUniform_real_preimage_val measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb),
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma measurableSet_posSupportSet {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Monotone T₀) (t : ℝ) (x : DomainInterval 0 1) : MeasurableSet (posSupportSet T₀ t x) :=
  (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le (continuous_subtype_val.measurable.comp hT₀.measurable) measurable_const)

private lemma measurableSet_negSupportSet {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Monotone T₀) (t : ℝ) (x : DomainInterval 0 1) : MeasurableSet (negSupportSet T₀ t x) :=
  (measurableSet_le measurable_id measurable_const).inter
    (measurableSet_le measurable_const (continuous_subtype_val.measurable.comp hT₀.measurable))

private lemma measurable_posSupportMass {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Monotone T₀) (t : ℝ) :
    Measurable fun x ↦ unitIntervalUniform.real (posSupportSet T₀ t x) :=
  measurable_measureReal_set unitIntervalUniform
    ((measurableSet_le measurable_fst measurable_snd).inter (measurableSet_le
      (continuous_subtype_val.measurable.comp (hT₀.measurable.comp measurable_snd))
      ((continuous_subtype_val.measurable.comp
        (hT₀.measurable.comp measurable_fst)).add measurable_const)))

private lemma measurable_negSupportMass {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Monotone T₀) (t : ℝ) :
    Measurable fun x ↦ unitIntervalUniform.real (negSupportSet T₀ t x) :=
  measurable_measureReal_set unitIntervalUniform
    ((measurableSet_le measurable_snd measurable_fst).inter (measurableSet_le
      ((continuous_subtype_val.measurable.comp
        (hT₀.measurable.comp measurable_fst)).sub measurable_const)
      (continuous_subtype_val.measurable.comp (hT₀.measurable.comp measurable_snd))))

private lemma extendIntervalMap_mem_Icc (T₀ : DomainInterval 0 1 → DomainInterval 0 1) (y : ℝ) :
    extendIntervalMap T₀ y ∈ Set.Icc (0 : ℝ) 1 := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  simp only [extendIntervalMap_def, h01, ↓reduceDIte]; exact (T₀ _).2

private lemma extendIntervalMap_mono {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Monotone T₀) : Monotone (extendIntervalMap T₀) := fun _ _ hy ↦ by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  simp only [extendIntervalMap_def, h01, ↓reduceDIte]
  exact Subtype.coe_le_coe.mpr (hT₀ (Subtype.coe_le_coe.mp
    (max_le_max le_rfl (min_le_min le_rfl hy))))

private lemma integral_diff_shift_le (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_mem : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ u in s..1, f u) - (∫ y in (0 : ℝ)..(1 - s), f y) ≤ s := by
  have hf_iv := intervalIntegrable_of_mem_Icc 0 1 1 zero_le_one hf_meas hf_mem
  have hsu : s ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hs0, hs1⟩
  have h1su : 1 - s ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact ⟨sub_nonneg.mpr hs1, sub_le_self 1 hs0⟩
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_iv.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hsu))
    (hf_iv.mono_set (Set.uIcc_subset_uIcc hsu Set.right_mem_uIcc))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_iv.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h1su))
    (hf_iv.mono_set (Set.uIcc_subset_uIcc h1su Set.right_mem_uIcc))
  have h_nn : 0 ≤ ∫ u in (0 : ℝ)..s, f u :=
    intervalIntegral.integral_nonneg hs0 fun u _ ↦ (hf_mem u).1
  have h_le : ∫ u in (1 - s)..1, f u ≤ s :=
    (intervalIntegral.integral_mono_on (sub_le_self 1 hs0)
      (hf_iv.mono_set (Set.uIcc_subset_uIcc h1su Set.right_mem_uIcc)) intervalIntegrable_const
      fun u _ ↦ (hf_mem u).2).trans_eq (by simp [intervalIntegral.integral_const])
  linarith

private lemma supportMass_sublevel_of_shift (S : DomainInterval 0 1 → Set (DomainInterval 0 1))
    {a b t s : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1)
    (hint : (∫ y in a..b, g y) ≤ s) (B₁ : Set ℝ) (hB₁ : MeasurableSet B₁)
    (hB₁_le : volume.real (B₁ ∩ Set.Icc (0 : ℝ) 1) ≤ s)
    (hcover : ∀ x : DomainInterval 0 1, unitIntervalUniform.real (S x) < s →
      (x : ℝ) ∈ B₁ ∨ ((x : ℝ) ∈ Set.Icc a b ∧ t / 2 < g x)) :
    unitIntervalUniform.real {x : DomainInterval 0 1 | unitIntervalUniform.real (S x) < s} ≤
      3 * s / t := by
  let B₂ := Set.Icc a b ∩ {y : ℝ | t / 2 < g y}
  have hB₂ : MeasurableSet B₂ :=
    measurableSet_Icc.inter (measurableSet_lt (measurable_const (a := t / 2)) hg_meas)
  have h1 : unitIntervalUniform.real ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' B₁) ≤ s / t := by
    rw [unitIntervalUniform_real_preimage_val hB₁, measureReal_restrict_apply hB₁]
    exact hB₁_le.trans (le_div_self hs0 ht0 ht1)
  have h2 : unitIntervalUniform.real ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' B₂) ≤ 2 * s / t :=
    by
    rw [unitIntervalUniform_real_preimage_val hB₂, measureReal_restrict_apply hB₂,
      show B₂ ∩ Set.Icc (0 : ℝ) 1 = {y : ℝ | t / 2 < g y} ∩ Set.Icc a b from Set.ext fun y ↦
        ⟨fun ⟨⟨h0, h1⟩, _⟩ ↦ ⟨h1, h0⟩, fun ⟨h1, h0⟩ ↦ ⟨⟨h0, h1⟩, ha0.trans h0.1, h0.2.trans hb1⟩⟩,
      ← measureReal_restrict_apply' measurableSet_Icc]
    let ν : Measure ℝ := volume.restrict (Set.Icc a b)
    have hsub : {y : ℝ | t / 2 < g y} ⊆ {y : ℝ | t / 2 ≤ g y} :=
      fun _ hy ↦ le_of_lt (Set.mem_ofPred_eq.mp hy)
    have hmarkov : (t / 2) * ν.real {y : ℝ | t / 2 < g y} ≤ ∫ y, g y ∂ν :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_lt_top ν _).ne)
        (by positivity)).trans (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun y ↦ (hg_mem y).1)
        (integrableOn_Icc_of_mem_Icc a b 1 hg_meas fun y _ ↦ hg_mem y) (t / 2))
    have hint' : ∫ y, g y ∂ν ≤ s := by
      rwa [show ∫ y, g y ∂ν = ∫ y in Set.Icc a b, g y from rfl, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    rw [le_div_iff₀ ht0]; linarith
  calc unitIntervalUniform.real {x | unitIntervalUniform.real (S x) < s}
      ≤ unitIntervalUniform.real (((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' B₁) ∪
          ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' B₂)) := measureReal_mono hcover
    _ ≤ unitIntervalUniform.real ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' B₁) +
          unitIntervalUniform.real ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' B₂) :=
        measureReal_union_le _ _
    _ ≤ s / t + 2 * s / t := add_le_add h1 h2
    _ = 3 * s / t := by ring

private lemma posSupportMass_sublevel_le {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Monotone T₀) {t s : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    unitIntervalUniform.real {x | unitIntervalUniform.real (posSupportSet T₀ t x) < s} ≤
      3 * s / t := by
  let f : ℝ → ℝ := extendIntervalMap T₀; let f_s : ℝ → ℝ := fun y ↦ f (y + s)
  let g : ℝ → ℝ := fun y ↦ f_s y - f y
  have hf : Measurable f := measurable_extendIntervalMap_of_monotone hT₀
  have hf_s : Measurable f_s := hf.comp (measurable_id.add_const s)
  have hg_mem : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦
    ⟨sub_nonneg.mpr (extendIntervalMap_mono hT₀ (le_add_of_nonneg_right hs0)),
      by linarith [(extendIntervalMap_mem_Icc T₀ (y + s)).2, (extendIntervalMap_mem_Icc T₀ y).1]⟩
  have hint_g : (∫ y in (0 : ℝ)..(1 - s), g y) ≤ s := by
    have hsub := intervalIntegral.integral_sub
      (intervalIntegrable_of_mem_Icc 0 (1 - s) 1 (sub_nonneg.mpr hs1) hf_s
        fun _ ↦ extendIntervalMap_mem_Icc T₀ _)
      (intervalIntegrable_of_mem_Icc 0 (1 - s) 1 (sub_nonneg.mpr hs1) hf
        (extendIntervalMap_mem_Icc T₀))
    dsimp only [g]; rw [hsub]; dsimp only [f_s]
    rw [intervalIntegral.integral_comp_add_right f s, zero_add, sub_add_cancel]
    exact integral_diff_shift_le f hf (extendIntervalMap_mem_Icc T₀) hs0 hs1
  have hsub_ioc : Set.Ioi (1 - s) ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Ioc (1 - s) 1 := fun _ h ↦ ⟨h.1, h.2.2⟩
  have hvol_le : volume.real (Set.Ioi (1 - s) ∩ Set.Icc (0 : ℝ) 1) ≤ s :=
    (measureReal_mono hsub_ioc (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans_eq
      (by rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring)
  refine supportMass_sublevel_of_shift (posSupportSet T₀ t) (sub_nonneg.mpr hs1) le_rfl
    (sub_le_self 1 hs0) ht0 ht1 hs0 (hf_s.sub hf) hg_mem hint_g (Set.Ioi (1 - s))
    measurableSet_Ioi hvol_le fun x hx ↦ ?_
  by_cases hx1 : 1 - s < (x : ℝ)
  · exact Or.inl hx1
  · push Not at hx1; right; refine ⟨⟨x.2.1, hx1⟩, ?_⟩
    change t / 2 < g (x : ℝ); by_contra hle; rw [not_lt] at hle
    let xp : DomainInterval 0 1 := ⟨(x : ℝ) + s, ⟨by linarith [x.2.1], by linarith⟩⟩
    have hT_plus : (T₀ xp : ℝ) ≤ (T₀ x : ℝ) + t / 2 := by
      have h1 := extendIntervalMap_coe T₀ xp; have h2 := extendIntervalMap_coe T₀ x
      dsimp only [g, f_s, f] at hle; linarith
    have hJ_sub : (Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' Set.Icc (x : ℝ) ((x : ℝ) + s) ⊆
        posSupportSet T₀ t x := fun u hu ↦ ⟨Subtype.coe_le_coe.mp hu.1,
      (Subtype.coe_le_coe.mpr (hT₀ (Subtype.coe_le_coe.mp hu.2))).trans hT_plus⟩
    have hJ_s : s ≤ unitIntervalUniform.real (posSupportSet T₀ t x) :=
      (by rw [unitIntervalUniform_real_Icc x.2.1 (by linarith) (by linarith)]; ring :
        s = unitIntervalUniform.real (_ ⁻¹' Set.Icc (x : ℝ) ((x : ℝ) + s))) ▸
        measureReal_mono hJ_sub
    linarith [show unitIntervalUniform.real (posSupportSet T₀ t x) < s from hx]

private lemma negSupportMass_sublevel_le {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Monotone T₀) {t s : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    unitIntervalUniform.real {x | unitIntervalUniform.real (negSupportSet T₀ t x) < s} ≤
      3 * s / t := by
  let f : ℝ → ℝ := extendIntervalMap T₀; let f_sub : ℝ → ℝ := fun u ↦ f (u - s)
  let g : ℝ → ℝ := fun u ↦ f u - f_sub u
  have hf : Measurable f := measurable_extendIntervalMap_of_monotone hT₀
  have hf_sub : Measurable f_sub := hf.comp (measurable_id.sub_const s)
  have hg_mem : ∀ u, g u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦
    ⟨sub_nonneg.mpr (extendIntervalMap_mono hT₀ (sub_le_self u hs0)),
      by linarith [(extendIntervalMap_mem_Icc T₀ u).2, (extendIntervalMap_mem_Icc T₀ (u - s)).1]⟩
  have hint_g : (∫ u in s..1, g u) ≤ s := by
    have hsub := intervalIntegral.integral_sub
      (intervalIntegrable_of_mem_Icc s 1 1 hs1 hf (extendIntervalMap_mem_Icc T₀))
      (intervalIntegrable_of_mem_Icc s 1 1 hs1 hf_sub fun _ ↦ extendIntervalMap_mem_Icc T₀ _)
    dsimp only [g]; rw [hsub]; dsimp only [f_sub]
    rw [intervalIntegral.integral_comp_sub_right f s, sub_self]
    exact integral_diff_shift_le f hf (extendIntervalMap_mem_Icc T₀) hs0 hs1
  have hsub_ico : Set.Iio s ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Ico 0 s := fun _ hu ↦ ⟨hu.2.1, hu.1⟩
  have hvol_le : volume.real (Set.Iio s ∩ Set.Icc (0 : ℝ) 1) ≤ s :=
    (measureReal_mono hsub_ico (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans_eq
      (by rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring)
  refine supportMass_sublevel_of_shift (negSupportSet T₀ t) hs1 hs0 le_rfl ht0 ht1 hs0
    (hf.sub hf_sub) hg_mem hint_g (Set.Iio s) measurableSet_Iio hvol_le fun x hx ↦ ?_
  by_cases hx1 : (x : ℝ) < s
  · exact Or.inl hx1
  · push Not at hx1; right; refine ⟨⟨hx1, x.2.2⟩, ?_⟩
    change t / 2 < g (x : ℝ); by_contra hle; rw [not_lt] at hle
    let xm : DomainInterval 0 1 := ⟨(x : ℝ) - s, ⟨by linarith, by linarith [x.2.2]⟩⟩
    have hT_minus : (T₀ x : ℝ) - t / 2 ≤ (T₀ xm : ℝ) := by
      have h1 := extendIntervalMap_coe T₀ x; have h2 := extendIntervalMap_coe T₀ xm
      dsimp only [g, f_sub, f] at hle; linarith
    have hJ_sub : (Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' Set.Icc ((x : ℝ) - s) (x : ℝ) ⊆
        negSupportSet T₀ t x := fun u hu ↦ ⟨Subtype.coe_le_coe.mp hu.2,
      hT_minus.trans (Subtype.coe_le_coe.mpr (hT₀ (Subtype.coe_le_coe.mp hu.1)))⟩
    have hJ_s : s ≤ unitIntervalUniform.real (negSupportSet T₀ t x) :=
      (by rw [unitIntervalUniform_real_Icc (by linarith) (by linarith) x.2.2]; ring :
        s = unitIntervalUniform.real (_ ⁻¹' Set.Icc ((x : ℝ) - s) (x : ℝ))) ▸
        measureReal_mono hJ_sub
    linarith [show unitIntervalUniform.real (negSupportSet T₀ t x) < s from hx]

end SublevelBounds

/-! ### 3. Layer-Cake Integration and Exceedance Probability Bound -/

section LayerCake

private lemma exp_neg_mul_eq_exp_add_integral {A u : ℝ} (hA : 0 < A) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-A * u) = Real.exp (-A) +
      ∫ s in Set.Icc (0 : ℝ) 1, A * Real.exp (-A * s) * (if u < s then (1 : ℝ) else 0) := by
  let φ : ℝ → ℝ := fun s ↦ A * Real.exp (-A * s) * (if u < s then (1 : ℝ) else 0)
  have hφ_meas : Measurable φ :=
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hφ_iv : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_Icc_of_mem_Icc 0 1 A hφ_meas fun s hs ↦ by
        have hexp : Real.exp (-A * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        refine ⟨mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le) (by split_ifs <;> norm_num), ?_⟩
        dsimp only [φ]; split_ifs <;> nlinarith).mono_set Set.Ioc_subset_Icc_self)
  have hu_u : u ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hu0, hu1⟩
  have h1 : ∫ s in (0 : ℝ)..u, φ s = 0 := by
    rw [intervalIntegral.integral_of_le hu0]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; simp [φ, not_lt_of_ge hs.2]
  have h2 : ∫ s in u..1, φ s = Real.exp (-A * u) - Real.exp (-A) := by
    have h_eq : ∫ s in u..1, φ s = ∫ s in u..1, A * Real.exp (-A * s) := by
      rw [intervalIntegral.integral_of_le hu1, intervalIntegral.integral_of_le hu1]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [φ, hs.1]
    have hderiv : ∀ s ∈ Set.uIcc u 1,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-A * x)) (A * Real.exp (-A * s)) s := fun s _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ -A * x) (-A) s := by
        simpa using (hasDerivAt_id s).const_mul (-A)
      convert hd.exp.neg using 1; ring
    rw [h_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    simp only [mul_one]; ring
  calc Real.exp (-A * u) = Real.exp (-A) + ((∫ s in (0 : ℝ)..u, φ s) + (∫ s in u..1, φ s)) := by
        rw [h1, h2]; ring
    _ = Real.exp (-A) + ∫ s in (0 : ℝ)..1, φ s := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hφ_iv.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hu_u))
          (hφ_iv.mono_set (Set.uIcc_subset_uIcc hu_u Set.right_mem_uIcc))]
    _ = Real.exp (-A) + ∫ s in Set.Icc (0 : ℝ) 1, φ s := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_mul_exp_neg_mul_Icc {A : ℝ} (hA : 0 < A) :
    ∫ s in Set.Icc (0 : ℝ) 1, A * s * Real.exp (-A * s) =
      1 / A - Real.exp (-A) - Real.exp (-A) / A := by
  let F : ℝ → ℝ := fun s ↦ -(s + 1 / A) * Real.exp (-A * s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (A * s * Real.exp (-A * s)) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(x + 1 / A)) (-1) s := ((hasDerivAt_id s).add_const _).neg
    have hd2 : HasDerivAt (fun x : ℝ ↦ -A * x) (-A) s := by
      simpa using (hasDerivAt_id s).const_mul (-A)
    convert hd1.mul hd2.exp using 1; field_simp [hA.ne']; ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (((continuous_const.mul continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  dsimp only [F]; simp only [mul_one, mul_zero, Real.exp_zero, zero_add]; ring

private lemma integral_exp_neg_le_of_sublevel {h : DomainInterval 0 1 → ℝ} (hh_meas : Measurable h)
    (hh_mem : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, unitIntervalUniform.real {x | h x < s} ≤ 3 * s / t) :
    ∫ x : DomainInterval 0 1, Real.exp (-(((N : ℝ) * t ^ 2 / 32) * h x)) ∂unitIntervalUniform ≤
      96 / ((N : ℝ) * t ^ 3) := by
  let A : ℝ := (N : ℝ) * t ^ 2 / 32
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; have hA : 0 < A := by positivity
  let K : DomainInterval 0 1 × ℝ → ℝ :=
    fun p ↦ A * Real.exp (-A * p.2) * (if h p.1 < p.2 then 1 else 0)
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hK_int : Integrable K (unitIntervalUniform.prod ν) := by
    refine Integrable.mono' (integrable_const A)
      ((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_snd))).mul
        (Measurable.ite (measurableSet_lt (hh_meas.comp measurable_fst) measurable_snd)
          measurable_const measurable_const)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    have hexp : Real.exp (-A * p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hp.1])
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le)
      (by split_ifs <;> norm_num))]; split_ifs <;> nlinarith
  have h_inner_eq : ∀ s, (∫ x : DomainInterval 0 1, K (x, s) ∂unitIntervalUniform) =
      A * Real.exp (-A * s) * unitIntervalUniform.real {x | h x < s} := fun s ↦ by
    rw [show (fun x : DomainInterval 0 1 ↦ K (x, s)) = fun x ↦
          (A * Real.exp (-A * s)) * Set.indicator {x | h x < s} (1 : DomainInterval 0 1 → ℝ) x from
        funext fun x ↦ by by_cases hx : h x < s <;> simp [K, hx], integral_const_mul,
      integral_indicator_one (measurableSet_lt hh_meas (measurable_const (a := s)))]
  have h_rhs_int : Integrable (fun s : ℝ ↦ (3 / t) * (A * s * Real.exp (-A * s))) ν :=
    ((continuous_const.mul ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).continuousOn).integrableOn_Icc
  calc ∫ x : DomainInterval 0 1, Real.exp (-(A * h x)) ∂unitIntervalUniform
      = ∫ x : DomainInterval 0 1, (Real.exp (-A) + ∫ s, K (x, s) ∂ν) ∂unitIntervalUniform :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [show -(A * h x) = -A * h x by ring]
          exact exp_neg_mul_eq_exp_add_integral hA (hh_mem x).1 (hh_mem x).2)
    _ = Real.exp (-A) + ∫ s, (∫ x : DomainInterval 0 1, K (x, s) ∂unitIntervalUniform) ∂ν := by
        rw [integral_add (integrable_const _) hK_int.integral_prod_left, integral_const,
          probReal_univ, one_smul, integral_integral_swap hK_int]
    _ ≤ Real.exp (-A) + ∫ s, (3 / t) * (A * s * Real.exp (-A * s)) ∂ν := by
        refine add_le_add le_rfl (integral_mono_ae hK_int.integral_prod_right h_rhs_int ?_)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [h_inner_eq s]
        exact (mul_le_mul_of_nonneg_left (hsub s hs)
          (mul_nonneg hA.le (Real.exp_pos _).le)).trans_eq
          (by ring)
    _ = Real.exp (-A) + (3 / t) * (1 / A - Real.exp (-A) - Real.exp (-A) / A) := by
        rw [integral_const_mul, integral_mul_exp_neg_mul_Icc hA]
    _ ≤ 3 / (t * A) := by
        have hrew : Real.exp (-A) + (3 / t) * (1 / A - Real.exp (-A) - Real.exp (-A) / A) =
            3 / (t * A) - Real.exp (-A) * (3 / t - 1) - 3 * Real.exp (-A) / (t * A) := by
          field_simp [ht0.ne', hA.ne']; ring
        have h3t : 0 ≤ 3 / t - 1 := by rw [sub_nonneg, le_div_iff₀ ht0]; linarith
        have hnn1 := mul_nonneg (Real.exp_pos (-A)).le h3t
        have hnn2 : 0 ≤ 3 * Real.exp (-A) / (t * A) := by positivity
        linarith
    _ = 96 / ((N : ℝ) * t ^ 3) := by dsimp only [A]; field_simp [ht0.ne', hN_pos.ne']; ring

private lemma integrable_binomial_exp_term {N : ℕ} (S : Set (DomainInterval 0 1))
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun X : Fin N → DomainInterval 0 1 ↦
      if (Finset.univ.filter fun i ↦ X i ∈ S).card = 0 then (1 : ℝ)
      else 34 * Real.exp (-(((Finset.univ.filter fun i ↦ X i ∈ S).card : ℝ) * c)))
      (uniformUnitSampleMeasure N) := by
  have hcard_m : Measurable fun X : Fin N → DomainInterval 0 1 ↦
      (Finset.univ.filter fun i ↦ X i ∈ S).card := by
    rw [show (fun X : Fin N → DomainInterval 0 1 ↦ (Finset.univ.filter fun i ↦ X i ∈ S).card) =
        fun X ↦ ∑ i : Fin N, if X i ∈ S then (1 : ℕ) else 0 from
      funext fun X ↦ Finset.card_filter _ _]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (hS.preimage (measurable_pi_apply i)) measurable_const measurable_const
  refine Integrable.of_mem_Icc 0 34 (Measurable.ite ((measurableSet_singleton 0).preimage hcard_m)
    measurable_const (measurable_const.mul (Real.measurable_exp.comp
      (((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp hcard_m).mul
        measurable_const).neg))).aemeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
  split_ifs
  · exact ⟨zero_le_one, by norm_num⟩
  · exact ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hc)))⟩

private def diracShiftErr {N : ℕ} (T₀ : DomainInterval 0 1 → DomainInterval 0 1)
    (X : Fin N → DomainInterval 0 1) (Z : Fin N → ℝ) (x : DomainInterval 0 1) : ℝ :=
  |(diracIsoLSE N X (fun i ↦ (T₀ (X i) : ℝ) + Z i) x : ℝ) - (T₀ x : ℝ)|

private lemma measurable_diracShiftErr (N : ℕ) {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Measurable T₀) :
    Measurable fun q : ((Fin N → DomainInterval 0 1) × (Fin N → ℝ)) × DomainInterval 0 1 ↦
      diracShiftErr T₀ q.1.1 q.1.2 q.2 := by
  have hemb : Measurable fun (p : (Fin N → DomainInterval 0 1) × (Fin N → ℝ)) i ↦
      (p.1 i, (T₀ (p.1 i) : ℝ) + p.2 i) := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (((continuous_subtype_val.measurable.comp hT₀).comp
        ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd))
  exact continuous_abs.measurable.comp ((continuous_subtype_val.measurable.comp
    ((measurable_diracIsoLSE_prod N).comp (hemb.prodMap measurable_id))).sub
    (continuous_subtype_val.measurable.comp (hT₀.comp measurable_snd)))

private lemma prod_exceedance_pointwise_le {N : ℕ} {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Monotone T₀) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (x : DomainInterval 0 1) :
    ((uniformUnitSampleMeasure N).prod (stdGaussianProdMeasure N)).real
      {p : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) | t < diracShiftErr T₀ p.1 p.2 x} ≤
      34 * Real.exp (-(((N : ℝ) * t ^ 2 / 32) * unitIntervalUniform.real (posSupportSet T₀ t x))) +
      34 * Real.exp
        (-(((N : ℝ) * t ^ 2 / 32) * unitIntervalUniform.real (negSupportSet T₀ t x))) := by
  classical
  let P := (uniformUnitSampleMeasure N).prod (stdGaussianProdMeasure N)
  let fx : ((Fin N → DomainInterval 0 1) × (Fin N → ℝ)) → ℝ := fun p ↦ diracShiftErr T₀ p.1 p.2 x
  have hfx : Measurable fx :=
    (measurable_diracShiftErr N hT₀.measurable).comp (measurable_id.prodMk measurable_const)
  have hfx_set : MeasurableSet {p : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) | t < fx p} :=
    measurableSet_lt measurable_const hfx
  have hint_ite : Integrable (fun p ↦ if t < fx p then (1 : ℝ) else 0) P :=
    Integrable.of_mem_Icc 0 1
      (Measurable.ite hfx_set measurable_const measurable_const).aemeasurable
      (Filter.Eventually.of_forall fun p ↦ by split_ifs <;> norm_num)
  have h1 := integral_ite_lt_mul P hfx t 1; rw [one_mul] at h1
  have h_fub : P.real {p | t < fx p} = ∫ X,
      (stdGaussianProdMeasure N).real {Z | t < diracShiftErr T₀ X Z x}
        ∂uniformUnitSampleMeasure N := by
    rw [← h1]; dsimp only [P]; rw [integral_prod _ hint_ite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    have h2 := integral_ite_lt_mul (stdGaussianProdMeasure N)
      (hfx.comp (measurable_const (a := X) |>.prodMk measurable_id)) t 1
    rwa [one_mul] at h2
  rw [h_fub]
  let fp : (Fin N → DomainInterval 0 1) → ℝ := fun X ↦
    if (Finset.univ.filter fun i ↦ X i ∈ posSupportSet T₀ t x).card = 0 then 1
    else 34 * Real.exp (-(((Finset.univ.filter fun i ↦
      X i ∈ posSupportSet T₀ t x).card : ℝ) * (t ^ 2 / 16)))
  let fn : (Fin N → DomainInterval 0 1) → ℝ := fun X ↦
    if (Finset.univ.filter fun i ↦ X i ∈ negSupportSet T₀ t x).card = 0 then 1
    else 34 * Real.exp (-(((Finset.univ.filter fun i ↦
      X i ∈ negSupportSet T₀ t x).card : ℝ) * (t ^ 2 / 16)))
  have hf_pos := integrable_binomial_exp_term (N := N) (posSupportSet T₀ t x)
    (measurableSet_posSupportSet hT₀ t x) (t ^ 2 / 16) (by positivity)
  have hf_neg := integrable_binomial_exp_term (N := N) (negSupportSet T₀ t x)
    (measurableSet_negSupportSet hT₀ t x) (t ^ 2 / 16) (by positivity)
  have hG_int : Integrable (fun X ↦
      (stdGaussianProdMeasure N).real {Z | t < diracShiftErr T₀ X Z x})
      (uniformUnitSampleMeasure N) :=
    Integrable.of_mem_Icc 0 1 (measurable_measureReal_set (stdGaussianProdMeasure N)
      (G := fun X Z ↦ t < diracShiftErr T₀ X Z x) hfx_set).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩)
  have hc_lb : t ^ 2 / 32 ≤ 1 - Real.exp (-(t ^ 2 / 16)) := by
    have : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
    linarith [one_sub_exp_neg_ge_of_le_one (by positivity : 0 ≤ t ^ 2 / 16) (by linarith)]
  have h_mono : ∀ m : ℝ, 0 ≤ m → Real.exp (-((N : ℝ) * m * (1 - Real.exp (-(t ^ 2 / 16))))) ≤
      Real.exp (-(((N : ℝ) * t ^ 2 / 32) * m)) := fun m hm ↦ Real.exp_le_exp.mpr (neg_le_neg (by
    calc ((N : ℝ) * t ^ 2 / 32) * m = (N : ℝ) * m * (t ^ 2 / 32) := by ring
      _ ≤ (N : ℝ) * m * (1 - Real.exp (-(t ^ 2 / 16))) :=
          mul_le_mul_of_nonneg_left hc_lb (mul_nonneg (Nat.cast_nonneg N) hm)))
  calc ∫ X, (stdGaussianProdMeasure N).real {Z | t < diracShiftErr T₀ X Z x}
        ∂uniformUnitSampleMeasure N
      ≤ ∫ X, (fp X + fn X) ∂uniformUnitSampleMeasure N :=
        integral_mono hG_int (hf_pos.add hf_neg) fun X ↦ by
          let E₁ := {Z : Fin N → ℝ | (T₀ x : ℝ) + t <
            (diracIsoLSE N X (fun i ↦ (T₀ (X i) : ℝ) + Z i) x : ℝ)}
          let E₂ := {Z : Fin N → ℝ | (diracIsoLSE N X (fun i ↦ (T₀ (X i) : ℝ) + Z i) x : ℝ) <
            (T₀ x : ℝ) - t}
          have hsplit : {Z : Fin N → ℝ | t < diracShiftErr T₀ X Z x} ⊆ E₁ ∪ E₂ := fun Z hZ ↦ by
            rcases lt_abs.mp (show t < |(diracIsoLSE N X
                (fun i ↦ (T₀ (X i) : ℝ) + Z i) x : ℝ) - (T₀ x : ℝ)| from hZ) with h | h
            · exact Or.inl (show (T₀ x : ℝ) + t < _ by linarith)
            · exact Or.inr (show _ < (T₀ x : ℝ) - t by linarith)
          have h_bnd := add_le_add (upper_tail_cond_le X hT₀ x ht0) (lower_tail_cond_le X hT₀ x ht0)
          dsimp only [fp, fn]; simp only [← mul_div_assoc]
          exact (measureReal_mono (μ := stdGaussianProdMeasure N) hsplit).trans
            ((measureReal_union_le E₁ E₂).trans h_bnd)
    _ = (∫ X, fp X ∂uniformUnitSampleMeasure N) + (∫ X, fn X ∂uniformUnitSampleMeasure N) :=
        integral_add hf_pos hf_neg
    _ ≤ 34 * Real.exp (-((N : ℝ) * unitIntervalUniform.real (posSupportSet T₀ t x) *
          (1 - Real.exp (-(t ^ 2 / 16))))) +
        34 * Real.exp (-((N : ℝ) * unitIntervalUniform.real (negSupportSet T₀ t x) *
          (1 - Real.exp (-(t ^ 2 / 16))))) := add_le_add
        (expect_exp_binomial_indicator_le (posSupportSet T₀ t x)
          (measurableSet_posSupportSet hT₀ t x) (by positivity))
        (expect_exp_binomial_indicator_le (negSupportSet T₀ t x)
          (measurableSet_negSupportSet hT₀ t x) (by positivity))
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h_mono _ measureReal_nonneg) (by norm_num))
        (mul_le_mul_of_nonneg_left (h_mono _ measureReal_nonneg) (by norm_num))

private lemma prod_exceedance_integral_le {N : ℕ} (hN : 1 ≤ N)
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} (hT₀ : Monotone T₀)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x : DomainInterval 0 1,
      ((uniformUnitSampleMeasure N).prod (stdGaussianProdMeasure N)).real
        {p : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) | t < diracShiftErr T₀ p.1 p.2 x}
      ∂unitIntervalUniform ≤ min 1 (6528 / ((N : ℝ) * t ^ 3)) := by
  let P := (uniformUnitSampleMeasure N).prod (stdGaussianProdMeasure N)
  have hF_set : MeasurableSet {q : DomainInterval 0 1 ×
      ((Fin N → DomainInterval 0 1) × (Fin N → ℝ)) | t < diracShiftErr T₀ q.2.1 q.2.2 q.1} :=
    measurableSet_lt measurable_const
      ((measurable_diracShiftErr N hT₀.measurable).comp measurable_swap)
  have h_lhs_int : Integrable (fun x : DomainInterval 0 1 ↦
      P.real {p | t < diracShiftErr T₀ p.1 p.2 x}) unitIntervalUniform :=
    Integrable.of_mem_Icc 0 1 (measurable_measureReal_set P
      (G := fun x p ↦ t < diracShiftErr T₀ p.1 p.2 x) hF_set).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩)
  refine le_min ((integral_mono h_lhs_int (integrable_const 1) fun _ ↦
    (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le).trans_eq (by simp)) ?_
  let A : ℝ := (N : ℝ) * t ^ 2 / 32
  let hpos := fun x ↦ unitIntervalUniform.real (posSupportSet T₀ t x)
  let hneg := fun x ↦ unitIntervalUniform.real (negSupportSet T₀ t x)
  have hh_int : ∀ (h : DomainInterval 0 1 → ℝ), Measurable h → (∀ x, 0 ≤ h x) →
      Integrable (fun x ↦ 34 * Real.exp (-(A * h x))) unitIntervalUniform := fun h hh hnn ↦
    Integrable.of_mem_Icc 0 34 (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.mul hh).neg))).aemeasurable (Filter.Eventually.of_forall fun x ↦
      ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, mul_le_of_le_one_right (by norm_num)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (by dsimp only [A]; positivity) (hnn x))))⟩)
  have hp_int := hh_int hpos (measurable_posSupportMass hT₀ t) (fun _ ↦ measureReal_nonneg)
  have hn_int := hh_int hneg (measurable_negSupportMass hT₀ t) (fun _ ↦ measureReal_nonneg)
  calc ∫ x, P.real {p | t < diracShiftErr T₀ p.1 p.2 x} ∂unitIntervalUniform
      ≤ ∫ x, (34 * Real.exp (-(A * hpos x)) + 34 * Real.exp (-(A * hneg x)))
          ∂unitIntervalUniform :=
        integral_mono h_lhs_int (hp_int.add hn_int) (prod_exceedance_pointwise_le hT₀ ht0 ht1)
    _ = 34 * (∫ x, Real.exp (-(A * hpos x)) ∂unitIntervalUniform) +
        34 * (∫ x, Real.exp (-(A * hneg x)) ∂unitIntervalUniform) := by
        rw [integral_add hp_int hn_int, integral_const_mul, integral_const_mul]
    _ ≤ 34 * (96 / ((N : ℝ) * t ^ 3)) + 34 * (96 / ((N : ℝ) * t ^ 3)) := add_le_add
        (mul_le_mul_of_nonneg_left
          (integral_exp_neg_le_of_sublevel (measurable_posSupportMass hT₀ t)
            (fun _ ↦ ⟨measureReal_nonneg,
              (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩)
            hN ht0 ht1 (fun s hs ↦ posSupportMass_sublevel_le hT₀ ht0 ht1 hs.1 hs.2))
          (by norm_num))
        (mul_le_mul_of_nonneg_left
          (integral_exp_neg_le_of_sublevel (measurable_negSupportMass hT₀ t)
            (fun _ ↦ ⟨measureReal_nonneg,
              (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩)
            hN ht0 ht1 (fun s hs ↦ negSupportMass_sublevel_le hT₀ ht0 ht1 hs.1 hs.2))
          (by norm_num))
    _ = 6528 / ((N : ℝ) * t ^ 3) := by ring

end LayerCake

/-! ### 4. Universal $O(N^{-2/3})$ and $O(N^{-1/3})$ Risk Upper Bounds -/

section RiskUpperBounds

private lemma sq_eq_integral_two_mul_indicator {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, if t < d then 2 * t else 0 := by
  let φ : ℝ → ℝ := fun t ↦ if t < d then 2 * t else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite measurableSet_Iio (measurable_const.mul measurable_id) measurable_const
  have hφ_iv : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_Icc_of_mem_Icc 0 1 2 hφ_meas fun t ht ↦
        ⟨by dsimp only [φ]; split_ifs <;> linarith [ht.1],
         by dsimp only [φ]; split_ifs <;> linarith [ht.1, ht.2]⟩).mono_set Set.Ioc_subset_Icc_self)
  have hd_u : d ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hd0, hd1⟩
  have h1 : ∫ t in (0 : ℝ)..d, φ t = d ^ 2 := by
    have h_eq : ∫ t in (0 : ℝ)..d, φ t = ∫ t in (0 : ℝ)..d, 2 * t := by
      rw [intervalIntegral.integral_of_le hd0, intervalIntegral.integral_of_le hd0,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [φ, ht.2]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) d, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      fun t _ ↦ by convert hasDerivAt_pow 2 t using 1; norm_num
    rw [h_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)]; ring
  have h2 : ∫ t in d..1, φ t = 0 := by
    rw [intervalIntegral.integral_of_le hd1]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; simp [φ, not_lt_of_gt ht.1]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hφ_iv.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hd_u))
      (hφ_iv.mono_set (Set.uIcc_subset_uIcc hd_u Set.right_mem_uIcc)), h1, h2, add_zero]

/-- Universal $O(N^{-2/3})$ upper bound on the worst-case squared-$L^2(Q)$ risk of
`diracFrechetLSEstimator` on `gaussianDiracOTLaw N` (Zhang 2002 / Ghodrati–Panaretos 2021). -/
theorem diracFrechetLSEstimator_l2SqRisk_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ T₀ : optimalTransportMapSet 0 1
          (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw),
        ∫ sample, l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
          (diracFrechetLSEstimator N sample) T₀.1 ^ 2
          ∂((gaussianDiracOTLaw N).sampleLaw T₀) ≤ C * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  classical
  refine ⟨13057, by norm_num, fun {N} hN T₀ ↦ ?_⟩
  have hQ : avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw = unitIntervalUniform := by
    change avgRegressorMeasure diracUniformRegressorLaw = unitIntervalUniform
    exact avgRegressorMeasure_diracUniformRegressorLaw
  have hT₀_mem : T₀.1 ∈ optimalTransportMapSet 0 1 unitIntervalUniform := hQ ▸ T₀.2
  have hT₀_mono : Monotone T₀.1 := mem_optimalTransportMapSet_unitIntervalUniform_iff.mp hT₀_mem
  have hT₀_meas : Measurable T₀.1 := measurable_of_mem_optimalTransportMapSet hT₀_mem
  let P := (uniformUnitSampleMeasure N).prod (stdGaussianProdMeasure N)
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let φ : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) → (Fin N → DomainInterval 0 1 × ℝ) :=
    fun p i ↦ (p.1 i, (T₀.1 (p.1 i) : ℝ) + p.2 i)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (((continuous_subtype_val.measurable.comp hT₀_meas).comp
        ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd))
  have hD_meas := measurable_diracShiftErr N hT₀_meas
  have hD_mem : ∀ (p : (Fin N → DomainInterval 0 1) × (Fin N → ℝ)) x,
      diracShiftErr T₀.1 p.1 p.2 x ∈ Set.Icc (0 : ℝ) 1 := fun p x ↦ ⟨abs_nonneg _, abs_le.mpr
    ⟨by linarith [(diracIsoLSE N p.1 (fun i ↦ (T₀.1 (p.1 i) : ℝ) + p.2 i) x).2.1, (T₀.1 x).2.2],
     by linarith [(diracIsoLSE N p.1 (fun i ↦ (T₀.1 (p.1 i) : ℝ) + p.2 i) x).2.2, (T₀.1 x).2.1]⟩⟩
  have h_map1 :
      ∫ sample, l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
        (diracFrechetLSEstimator N sample) T₀.1 ^ 2 ∂((gaussianDiracOTLaw N).sampleLaw T₀) =
      ∫ p, ∫ x, diracShiftErr T₀.1 p.1 p.2 x ^ 2 ∂unitIntervalUniform ∂P := by
    have hm_s : Measurable fun s : Fin N → DomainInterval 0 1 × ℝ ↦
        l2IntervalDist unitIntervalUniform (diracIsoLSE N (fun i ↦ (s i).1) (fun i ↦ (s i).2))
          T₀.1 ^ 2 := by
      rw [show (fun s : Fin N → DomainInterval 0 1 × ℝ ↦ l2IntervalDist unitIntervalUniform
          (diracIsoLSE N (fun i ↦ (s i).1) (fun i ↦ (s i).2)) T₀.1 ^ 2) =
          (fun sample ↦ l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
            (diracFrechetLSEstimator N sample) T₀.1 ^ 2) ∘ diracSampleEmbed N from
        funext fun s ↦ by
          simp only [Function.comp_apply, hQ, diracFrechetLSEstimator_diracSampleEmbed]]
      exact ((diracFrechetLSEstimator_l2_measurable N T₀.1).pow_const 2).comp
        (measurable_diracSampleEmbed N)
    rw [show (gaussianDiracOTLaw N).sampleLaw T₀ =
        (isotonicSampleLaw N 1 T₀.1 hT₀_meas).map (diracSampleEmbed N) from rfl,
      integral_map (measurable_diracSampleEmbed N).aemeasurable
        ((diracFrechetLSEstimator_l2_measurable N T₀.1).pow_const 2).aestronglyMeasurable]
    simp_rw [hQ, diracFrechetLSEstimator_diracSampleEmbed]
    rw [isotonicSampleLaw_one_eq_map_prod_gaussian N hT₀_meas,
      integral_map hφ.aemeasurable hm_s.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [l2IntervalDist_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (sq_abs _).symm)
  have hD_sq_int : Integrable (fun q : ((Fin N → DomainInterval 0 1) × (Fin N → ℝ)) ×
      DomainInterval 0 1 ↦ diracShiftErr T₀.1 q.1.1 q.1.2 q.2 ^ 2) (P.prod unitIntervalUniform) :=
    Integrable.of_mem_Icc 0 1 (hD_meas.pow_const 2).aemeasurable (Filter.Eventually.of_forall
      fun q ↦ ⟨sq_nonneg _, pow_le_one₀ (hD_mem q.1 q.2).1 (hD_mem q.1 q.2).2⟩)
  have h_swap_x : ∀ x : DomainInterval 0 1, ∫ p, diracShiftErr T₀.1 p.1 p.2 x ^ 2 ∂P =
      ∫ t, 2 * t * P.real {p | t < diracShiftErr T₀.1 p.1 p.2 x} ∂ν := fun x ↦ by
    let K₁ : ((Fin N → DomainInterval 0 1) × (Fin N → ℝ)) × ℝ → ℝ :=
      fun q ↦ if q.2 < diracShiftErr T₀.1 q.1.1 q.1.2 x then 2 * q.2 else 0
    have hK₁_int : Integrable K₁ (P.prod ν) := by
      refine Integrable.mono' (integrable_const 2) (Measurable.ite (measurableSet_lt measurable_snd
        (hD_meas.comp (measurable_fst.prodMk measurable_const)))
        (measurable_const.mul measurable_snd) measurable_const).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
        with q hq
      rw [Real.norm_of_nonneg (by dsimp only [K₁]; split_ifs <;> linarith [hq.1])]
      dsimp only [K₁]; split_ifs <;> linarith [hq.1, hq.2]
    calc ∫ p, diracShiftErr T₀.1 p.1 p.2 x ^ 2 ∂P
        = ∫ p, (∫ t, K₁ (p, t) ∂ν) ∂P := integral_congr_ae (Filter.Eventually.of_forall fun p ↦
          sq_eq_integral_two_mul_indicator (hD_mem p x).1 (hD_mem p x).2)
      _ = ∫ t, (∫ p, K₁ (p, t) ∂P) ∂ν := integral_integral_swap hK₁_int
      _ = ∫ t, 2 * t * P.real {p | t < diracShiftErr T₀.1 p.1 p.2 x} ∂ν := integral_congr_ae
          (Filter.Eventually.of_forall fun t ↦
            integral_ite_lt_mul P (hD_meas.comp (measurable_id.prodMk measurable_const)) t (2 * t))
  let K₂ : DomainInterval 0 1 × ℝ → ℝ :=
    fun q ↦ 2 * q.2 * P.real {p | q.2 < diracShiftErr T₀.1 p.1 p.2 q.1}
  have hK₂_int : Integrable K₂ (unitIntervalUniform.prod ν) := by
    refine Integrable.mono' (integrable_const 2) ((measurable_const.mul measurable_snd).mul
      (measurable_measureReal_set P (measurableSet_lt (measurable_snd.comp measurable_fst)
        (hD_meas.comp (measurable_snd.prodMk
          (measurable_fst.comp measurable_fst)))))).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
      with q hq
    have hp_le : P.real {p | q.2 < diracShiftErr T₀.1 p.1 p.2 q.1} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq.1) measureReal_nonneg)]
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) hq.1) hp_le).trans (by linarith [hq.2])
  have hK₂_outer : ∀ t : ℝ, (∫ x, K₂ (x, t) ∂unitIntervalUniform) =
      2 * t * ∫ x, P.real {p | t < diracShiftErr T₀.1 p.1 p.2 x} ∂unitIntervalUniform := by
    intro t
    simpa [K₂] using
      integral_const_mul (2 * t) (fun x ↦ P.real {p | t < diracShiftErr T₀.1 p.1 p.2 x})
  have h_rhs_int : Integrable (fun t : ℝ ↦ 2 * t * min 1 (6528 / ((N : ℝ) * t ^ 3)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (integrableOn_Icc_of_mem_Icc 0 1 2 ((measurable_const.mul measurable_id).mul
      (measurable_const.min (measurable_const.div (measurable_const.mul
        (measurable_id.pow_const 3))))) fun t ht ↦
      ⟨mul_nonneg (mul_nonneg (by norm_num) ht.1) (le_min zero_le_one (div_nonneg (by norm_num)
          (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg ht.1 3)))),
       (mul_le_of_le_one_right (mul_nonneg (by norm_num) ht.1) (min_le_left _ _)).trans
        (mul_le_of_le_one_right (by norm_num) ht.2)⟩).mono_set Set.Ioc_subset_Icc_self
  calc ∫ sample, l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
        (diracFrechetLSEstimator N sample) T₀.1 ^ 2 ∂((gaussianDiracOTLaw N).sampleLaw T₀)
      = ∫ p, ∫ x, diracShiftErr T₀.1 p.1 p.2 x ^ 2 ∂unitIntervalUniform ∂P := h_map1
    _ = ∫ x, (∫ t, K₂ (x, t) ∂ν) ∂unitIntervalUniform := by
        rw [integral_integral_swap hD_sq_int]
        exact integral_congr_ae (Filter.Eventually.of_forall h_swap_x)
    _ = ∫ t, (∫ x, K₂ (x, t) ∂unitIntervalUniform) ∂ν := integral_integral_swap hK₂_int
    _ = ∫ t in Set.Ioc (0 : ℝ) 1,
          2 * t * ∫ x, P.real {p | t < diracShiftErr T₀.1 p.1 p.2 x} ∂unitIntervalUniform := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hK₂_outer)]
        exact integral_Icc_eq_integral_Ioc
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, 2 * t * min 1 (6528 / ((N : ℝ) * t ^ 3)) := by
        refine integral_mono_ae ((hK₂_int.integral_prod_right.congr
          (Filter.Eventually.of_forall hK₂_outer)).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) h_rhs_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_le_mul_of_nonneg_left (prod_exceedance_integral_le hN hT₀_mono ht.1 ht.2)
          (mul_nonneg (by norm_num) ht.1.le)
    _ = ∫ t in Set.Icc (0 : ℝ) 1, 2 * t * min 1 (6528 / ((N : ℝ) * t ^ 3)) :=
        integral_Icc_eq_integral_Ioc.symm
    _ ≤ (1 + 2 * 6528) * (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
        integral_min_one_inv_cube_le (C := 6528) (by norm_num) hN
    _ = 13057 * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by norm_num

/-- Universal $O(N^{-1/3})$ upper bound on the worst-case $L^2(Q)$ risk of
`diracFrechetLSEstimator` on `gaussianDiracOTLaw N`. -/
theorem diracFrechetLSEstimator_l2Risk_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ T₀ : optimalTransportMapSet 0 1
          (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw),
        ∫ sample, l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
          (diracFrechetLSEstimator N sample) T₀.1
          ∂((gaussianDiracOTLaw N).sampleLaw T₀) ≤ C * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C, hC, hsq_le⟩ := diracFrechetLSEstimator_l2SqRisk_le
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun {N} hN T₀ ↦ ?_⟩
  let μ := (gaussianDiracOTLaw N).sampleLaw T₀
  have hprob : IsProbabilityMeasure μ := (gaussianDiracOTLaw N).isProb_sampleLaw T₀
  have hprob_reg : IsProbabilityMeasure (gaussianDiracOTLaw N).regressorLaw :=
    (gaussianDiracOTLaw N).isProb_regressorLaw
  let f : (Fin N → RegressorSpace 0 1 × ResponseSpace) → ℝ := fun sample ↦
    l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
      (diracFrechetLSEstimator N sample) T₀.1
  have hf_meas : Measurable f := diracFrechetLSEstimator_l2_measurable N T₀.1
  have hf_mem : ∀ sample, f sample ∈ Set.Icc (0 : ℝ) 1 := fun sample ↦
    ⟨l2IntervalDist_nonneg _ _ _, l2IntervalDist_unitInterval_le_one _ _⟩
  have hf_int : Integrable f μ :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (Filter.Eventually.of_forall hf_mem)
  have hf2_int : Integrable (fun sample ↦ f sample ^ 2) μ :=
    Integrable.of_mem_Icc 0 1 (hf_meas.pow_const 2).aemeasurable
      (Filter.Eventually.of_forall fun s ↦ ⟨sq_nonneg _, pow_le_one₀ (hf_mem s).1 (hf_mem s).2⟩)
  let m : ℝ := ∫ sample, f sample ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg fun s ↦ (hf_mem s).1
  have hjensen : m ^ 2 ≤ ∫ sample, f sample ^ 2 ∂μ := by
    have hint1 : Integrable (fun sample ↦ f sample ^ 2 - 2 * m * f sample) μ :=
      hf2_int.sub (hf_int.const_mul (2 * m))
    have hvar : 0 ≤ ∫ sample, (f sample - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun sample ↦ (f sample - m) ^ 2) =
        fun sample ↦ (f sample ^ 2 - 2 * m * f sample) + m ^ 2 := funext fun _ ↦ by ring
    rw [hexp, integral_add hint1 (integrable_const (m ^ 2)),
      show ∫ sample, (f sample ^ 2 - 2 * m * f sample) ∂μ =
        (∫ sample, f sample ^ 2 ∂μ) - (∫ sample, (2 * m) * f sample ∂μ) from
        integral_sub hf2_int (hf_int.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
    linarith
  have hsq : m ^ 2 ≤ C * (N : ℝ) ^ (-(2 / 3 : ℝ)) := hjensen.trans (hsq_le hN T₀)
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nn).symm
    _ ≤ Real.sqrt (C * (N : ℝ) ^ (-(2 / 3 : ℝ))) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * Real.sqrt ((N : ℝ) ^ (-(2 / 3 : ℝ))) := Real.sqrt_mul hC.le _
    _ = Real.sqrt C * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num

end RiskUpperBounds

end Papers.arxiv_2206_01447

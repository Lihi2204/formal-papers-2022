module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2212_05820.LagrangeAnalysis

/-!
# Compactness and Lower Semicontinuity for Bounded Support Tuple Sets

This module establishes the variational existence foundation for Lemma 3
(`minimum_condition`, line 330) of Tomohiro Nishiyama, *"Lower Bounds for the Total Variation
Distance Given Means and Variances of Distributions"* (`arXiv:2212.05820v2`):

- `feasibleTupleSet`, `mem_feasibleTupleSet_to_measures`, `isCompact_feasibleTupleSet`,
  `lowerSemicontinuousOn_probTvDist_feasibleTupleSet`, and `exists_isMinOn_feasibleTupleSet`:
  the feasible parameter set `feasibleTupleSet n R mP σP mQ σQ` of support points `x ∈ [-R, R]^n`
  and probability weights `p, q ∈ Δ_n` satisfying the six moment equations is compact, and
  `(x, p, q) ↦ probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x)` is lower
  semicontinuous (via the dual supremum over continuous bounded test functions), hence attains
  its global minimum on `feasibleTupleSet n R mP σP mQ σQ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Feasible Tuple Set, Compactness, and Lower Semicontinuity -/

/-- Parameter-space feasible set of tuples `(x, p, q)` with `|x_i| ≤ R`, `p, q ∈ Δ_n`, and
first and second moments matching `(m_P, σ_P)` and `(m_Q, σ_Q)`. -/
@[nolint defsWithUnderscore]
def feasibleTupleSet (n : ℕ) (R mP σP mQ σQ : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  {t | (∀ i, |t.1 i| ≤ R) ∧
    (∀ i, 0 ≤ t.2.1 i) ∧ ∑ i, t.2.1 i = 1 ∧
    (∀ i, 0 ≤ t.2.2 i) ∧ ∑ i, t.2.2 i = 1 ∧
    ∑ i, t.2.1 i * t.1 i = mP ∧
    ∑ i, t.2.1 i * t.1 i ^ 2 = mP ^ 2 + σP ^ 2 ∧
    ∑ i, t.2.2 i * t.1 i = mQ ∧
    ∑ i, t.2.2 i * t.1 i ^ 2 = mQ ^ 2 + σQ ^ 2}

/-- Membership characterization for `feasibleTupleSet`. -/
lemma mem_feasibleTupleSet_iff {n : ℕ} {R mP σP mQ σQ : ℝ}
    {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)} :
    t ∈ feasibleTupleSet n R mP σP mQ σQ ↔
      (∀ i, |t.1 i| ≤ R) ∧
      (∀ i, 0 ≤ t.2.1 i) ∧ ∑ i, t.2.1 i = 1 ∧
      (∀ i, 0 ≤ t.2.2 i) ∧ ∑ i, t.2.2 i = 1 ∧
      ∑ i, t.2.1 i * t.1 i = mP ∧
      ∑ i, t.2.1 i * t.1 i ^ 2 = mP ^ 2 + σP ^ 2 ∧
      ∑ i, t.2.2 i * t.1 i = mQ ∧
      ∑ i, t.2.2 i * t.1 i ^ 2 = mQ ^ 2 + σQ ^ 2 := by
  exact Iff.rfl

/-- Membership in `feasibleTupleSet n R mP σP mQ σQ` implies membership of the induced discrete
measures in `boundedDiscretePairSet n R ∩ momentPairSet mP σP mQ σQ`. -/
lemma mem_feasibleTupleSet_to_measures {n : ℕ} {R mP σP mQ σQ : ℝ}
    (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ)
    {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)}
    (ht : t ∈ feasibleTupleSet n R mP σP mQ σQ) :
    (finiteAtomicMeasure t.2.1 t.1, finiteAtomicMeasure t.2.2 t.1) ∈
      boundedDiscretePairSet n R ∩ momentPairSet mP σP mQ σQ := by
  rcases ht with ⟨hxR, hp_nn, hp_sum, hq_nn, hq_sum, hmP, hsP, hmQ, hsQ⟩
  refine ⟨mem_boundedDiscretePairSet_iff.mpr
      ⟨t.1, t.2.1, t.2.2, hxR, hp_nn, hp_sum, hq_nn, hq_sum, rfl, rfl⟩,
    mem_momentPairSet_iff.mpr ⟨isProbabilityMeasure_finiteAtomicMeasure t.1 hp_nn hp_sum,
      isProbabilityMeasure_finiteAtomicMeasure t.1 hq_nn hq_sum,
      memLp_finiteAtomicMeasure _ t.1 id 2,
      memLp_finiteAtomicMeasure _ t.1 id 2, ?_, ?_, hσP, hσQ, ?_, ?_⟩⟩
  · rw [integral_finiteAtomicMeasure_real t.1 hp_nn]; exact hmP
  · rw [integral_finiteAtomicMeasure_real t.1 hq_nn]; exact hmQ
  · rw [variance_finiteAtomicMeasure t.1 hp_nn hp_sum, hmP, hsP]; ring
  · rw [variance_finiteAtomicMeasure t.1 hq_nn hq_sum, hmQ, hsQ]; ring

/-- Compactness of `feasibleTupleSet n R mP σP mQ σQ` for any `R : ℝ`. -/
theorem isCompact_feasibleTupleSet (n : ℕ) (R mP σP mQ σQ : ℝ) :
    IsCompact (feasibleTupleSet n R mP σP mQ σQ) := by
  let box : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R) ×ˢ
    ((Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1))
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hsub : feasibleTupleSet n R mP σP mQ σQ ⊆ box := by
    rintro ⟨x, p, q⟩ ⟨hxR, hp_nn, hp_sum, hq_nn, hq_sum, _⟩
    refine ⟨fun i _ ↦ abs_le.mp (hxR i),
      ⟨fun i _ ↦ ⟨hp_nn i, hp_sum ▸ Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ i)⟩,
       fun i _ ↦ ⟨hq_nn i, hq_sum ▸ Finset.single_le_sum (fun j _ ↦ hq_nn j) (Finset.mem_univ i)⟩⟩⟩
  have hcont_sum (s : Finset (Fin n))
      (f : Fin n → ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
      (hf : ∀ i ∈ s, Continuous (f i)) :
      Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hclosed : IsClosed (feasibleTupleSet n R mP σP mQ σQ) := by
    have h1 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, |t.1 i| ≤ R} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦
        isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_fst))
          continuous_const
    have h2 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, 0 ≤ t.2.1 i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have h3 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, t.2.1 i = 1} :=
      isClosed_eq (hcont_sum Finset.univ (fun i t ↦ t.2.1 i) fun i _ ↦
        (continuous_apply i).comp (continuous_fst.comp continuous_snd)) continuous_const
    have h4 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, 0 ≤ t.2.2 i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    have h5 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, t.2.2 i = 1} :=
      isClosed_eq (hcont_sum Finset.univ (fun i t ↦ t.2.2 i) fun i _ ↦
        (continuous_apply i).comp (continuous_snd.comp continuous_snd)) continuous_const
    have h6 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, t.2.1 i * t.1 i = mP} :=
      isClosed_eq (hcont_sum Finset.univ (fun i t ↦ t.2.1 i * t.1 i) fun i _ ↦
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul
          ((continuous_apply i).comp continuous_fst)) continuous_const
    have h7 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
        ∑ i, t.2.1 i * t.1 i ^ 2 = mP ^ 2 + σP ^ 2} :=
      isClosed_eq (hcont_sum Finset.univ (fun i t ↦ t.2.1 i * t.1 i ^ 2) fun i _ ↦
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul
          (((continuous_apply i).comp continuous_fst).pow 2)) continuous_const
    have h8 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, t.2.2 i * t.1 i = mQ} :=
      isClosed_eq (hcont_sum Finset.univ (fun i t ↦ t.2.2 i * t.1 i) fun i _ ↦
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).mul
          ((continuous_apply i).comp continuous_fst)) continuous_const
    have h9 : IsClosed {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
        ∑ i, t.2.2 i * t.1 i ^ 2 = mQ ^ 2 + σQ ^ 2} :=
      isClosed_eq (hcont_sum Finset.univ (fun i t ↦ t.2.2 i * t.1 i ^ 2) fun i _ ↦
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).mul
          (((continuous_apply i).comp continuous_fst).pow 2)) continuous_const
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter h9)))))))
  exact hbox.of_isClosed_subset hclosed hsub

private lemma exists_continuous_bound_one_eq_on_finset (S : Finset ℝ) (g : ℝ → ℝ)
    (hg : ∀ y ∈ S, |g y| ≤ 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, |f t| ≤ 1) ∧ ∀ y ∈ S, f y = g y := by
  classical
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * δ ≤ |a - b| := by
    let pairs := (S ×ˢ S).filter fun ab : ℝ × ℝ ↦ ab.1 ≠ ab.2
    by_cases hp : pairs.Nonempty
    · let m := pairs.inf' hp fun ab ↦ |ab.1 - ab.2|
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro ab hab
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hab).2)
      refine ⟨m / 3, by positivity, fun a ha b hb hab ↦ ?_⟩
      have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      have hle : m ≤ |a - b| := Finset.inf'_le _ hmem
      linarith
    · refine ⟨1, zero_lt_one, fun a ha b hb hab ↦ False.elim ?_⟩
      exact hp ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  rcases hex_δ with ⟨δ, hδ_pos, hsep⟩
  let bump (y t : ℝ) : ℝ := max 0 (1 - |t - y| / δ)
  have hbump_cont (y : ℝ) : Continuous (bump y) :=
    continuous_const.max
      (continuous_const.sub
        ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const δ))
  have hbump_nonneg (y t : ℝ) : 0 ≤ bump y t := le_max_left _ _
  have hbump_le_one (y t : ℝ) : bump y t ≤ 1 := by
    apply max_le zero_le_one
    have : 0 ≤ |t - y| / δ := div_nonneg (abs_nonneg _) hδ_pos.le
    linarith
  have hbump_self (y : ℝ) : bump y y = 1 := by simp [bump]
  have hbump_other {a b t : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hbt : 0 < bump b t) :
      bump a t = 0 := by
    have hlt1 : |t - b| < δ := by
      have : 0 < 1 - |t - b| / δ := by
        by_contra hle
        dsimp [bump] at hbt
        rw [max_eq_left (not_lt.mp hle)] at hbt
        exact lt_irrefl 0 hbt
      exact (div_lt_one hδ_pos).mp (by linarith)
    have hge1 : δ ≤ |t - a| := by
      have htri : |a - b| ≤ |t - a| + |t - b| := by
        calc |a - b| = |(t - b) - (t - a)| := by ring_nf
          _ ≤ |t - b| + |t - a| := abs_sub _ _
          _ = |t - a| + |t - b| := add_comm _ _
      have := hsep a ha b hb hab
      linarith
    apply max_eq_left
    have : 1 ≤ |t - a| / δ := (one_le_div hδ_pos).mpr hge1
    linarith
  have hsum_cont : Continuous (fun t ↦ ∑ y ∈ S, g y * bump y t) := by
    have hgen : ∀ s : Finset ℝ, Continuous (fun t ↦ ∑ y ∈ s, g y * bump y t) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun t ↦ ∑ y ∈ insert a s, g y * bump y t) =
            fun t ↦ g a * bump a t + ∑ y ∈ s, g y * bump y t := by
          ext t; exact Finset.sum_insert ha
        rw [heq]
        exact (continuous_const.mul (hbump_cont a)).add ih
    exact hgen S
  refine ⟨fun t ↦ ∑ y ∈ S, g y * bump y t, hsum_cont, ?_, ?_⟩
  · intro t
    dsimp only
    by_cases hex : ∃ y0 ∈ S, 0 < bump y0 t
    · rcases hex with ⟨y0, hy0, hpos0⟩
      have hsum_eq : (∑ y ∈ S, g y * bump y t) = g y0 * bump y0 t :=
        Finset.sum_eq_single y0
          (fun y hy hy0' ↦ by rw [hbump_other hy hy0 hy0' hpos0, mul_zero])
          (fun hnot ↦ False.elim (hnot hy0))
      rw [hsum_eq, abs_mul, abs_of_nonneg (hbump_nonneg y0 t)]
      calc |g y0| * bump y0 t ≤ 1 * 1 :=
            mul_le_mul (hg y0 hy0) (hbump_le_one y0 t) (hbump_nonneg y0 t) zero_le_one
        _ = 1 := one_mul 1
    · push Not at hex
      have hsum0 : (∑ y ∈ S, g y * bump y t) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [le_antisymm (hex y hy) (hbump_nonneg y t), mul_zero]
      simp [hsum0]
  · intro y hy
    dsimp only
    have hsum_eq : (∑ z ∈ S, g z * bump z y) = g y * bump y y :=
      Finset.sum_eq_single y
        (fun z hz hzy ↦ by
          rw [hbump_other hz hy hzy (by rw [hbump_self]; exact zero_lt_one), mul_zero])
        (fun hnot ↦ False.elim (hnot hy))
    rw [hsum_eq, hbump_self, mul_one]

private lemma probTvDist_finiteAtomicMeasure_eq_half_sum_image {n : ℕ}
    {x p q : Fin n → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hq_nn : ∀ i, 0 ≤ q i) :
    probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) =
      1 / 2 * ∑ y ∈ Finset.univ.image x,
        |(∑ i with x i = y, p i) - (∑ i with x i = y, q i)| := by
  let S := Finset.univ.image x
  let e := S.equivFin
  let x' : Fin S.card → ℝ := fun j ↦ (e.symm j).1
  let p' : Fin S.card → ℝ := fun j ↦ ∑ i with x i = x' j, p i
  let q' : Fin S.card → ℝ := fun j ↦ ∑ i with x i = x' j, q i
  have hx'_inj : Function.Injective x' := fun a b hab ↦
    e.symm.injective (Subtype.ext hab)
  have hp'_nn : ∀ j, 0 ≤ p' j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hp_nn i
  have hq'_nn : ∀ j, 0 ≤ q' j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hq_nn i
  have hmeas_w (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
      finiteAtomicMeasure (fun j ↦ ∑ i with x i = x' j, w i) x' = finiteAtomicMeasure w x := by
    rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def]
    have h1 : (∑ j, ENNReal.ofReal (∑ i with x i = x' j, w i) • Measure.dirac (x' j)) =
        ∑ y : S, ENNReal.ofReal (∑ i with x i = y.1, w i) • Measure.dirac y.1 :=
      Fintype.sum_bijective e.symm e.symm.bijective _ _ (fun _ ↦ rfl)
    rw [h1, Finset.sum_coe_sort S
      (fun y ↦ ENNReal.ofReal (∑ i with x i = y, w i) • Measure.dirac y)]
    have h2 : (∑ y ∈ S, ENNReal.ofReal (∑ i with x i = y, w i) • Measure.dirac y) =
        ∑ y ∈ S, ∑ i with x i = y, ENNReal.ofReal (w i) • Measure.dirac (x i) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i), Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [h2, Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := x)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
  rw [← hmeas_w p hp_nn, ← hmeas_w q hq_nn,
    probTvDist_finiteAtomicMeasure_of_injective hx'_inj hp'_nn hq'_nn]
  have h1 : (∑ j, |p' j - q' j|) =
      ∑ y : S, |(∑ i with x i = y.1, p i) - (∑ i with x i = y.1, q i)| :=
    Fintype.sum_bijective e.symm e.symm.bijective _ _ (fun _ ↦ rfl)
  rw [h1, Finset.sum_coe_sort S
    (fun y ↦ |(∑ i with x i = y, p i) - (∑ i with x i = y, q i)|)]

private lemma probTvDist_finiteAtomicMeasure_eq_iSup_cont {n : ℕ}
    {x p q : Fin n → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hq_nn : ∀ i, 0 ≤ q i) :
    probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) =
      ⨆ (f : {f : ℝ → ℝ // Continuous f ∧ ∀ t, |f t| ≤ 1}),
        1 / 2 * |∑ i, p i * f.1 (x i) - ∑ i, q i * f.1 (x i)| := by
  have htv_eq := probTvDist_finiteAtomicMeasure_eq_half_sum_image (x := x) hp_nn hq_nn
  have hle_all : ∀ f : {f : ℝ → ℝ // Continuous f ∧ ∀ t, |f t| ≤ 1},
      1 / 2 * |∑ i, p i * f.1 (x i) - ∑ i, q i * f.1 (x i)| ≤
        probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) := by
    intro f
    let S := Finset.univ.image x
    have hdiff : ∑ i, p i * f.1 (x i) - ∑ i, q i * f.1 (x i) =
        ∑ y ∈ S, ((∑ i with x i = y, p i) - (∑ i with x i = y, q i)) * f.1 y := by
      have hrew (w : Fin n → ℝ) :
          ∑ i, w i * f.1 (x i) = ∑ y ∈ S, (∑ i with x i = y, w i) * f.1 y := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := x)
          (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hrew p, hrew q, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hdiff, htv_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ y ∈ S, ((∑ i with x i = y, p i) - (∑ i with x i = y, q i)) * f.1 y|
        ≤ ∑ y ∈ S, |((∑ i with x i = y, p i) - (∑ i with x i = y, q i)) * f.1 y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S, |(∑ i with x i = y, p i) - (∑ i with x i = y, q i)| := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (f.2.2 y)
  have hbdd : BddAbove (Set.range fun f : {f : ℝ → ℝ // Continuous f ∧ ∀ t, |f t| ≤ 1} ↦
      1 / 2 * |∑ i, p i * f.1 (x i) - ∑ i, q i * f.1 (x i)|) :=
    ⟨probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x),
      by rintro _ ⟨f, rfl⟩; exact hle_all f⟩
  let f_zero : {f : ℝ → ℝ // Continuous f ∧ ∀ t, |f t| ≤ 1} :=
    ⟨fun _ ↦ 0, continuous_const, fun _ ↦ by norm_num⟩
  let : Nonempty {f : ℝ → ℝ // Continuous f ∧ ∀ t, |f t| ≤ 1} := ⟨f_zero⟩
  refine le_antisymm ?_ (ciSup_le hle_all)
  let S := Finset.univ.image x
  let g : ℝ → ℝ := fun y ↦ if (∑ i with x i = y, q i) ≤ (∑ i with x i = y, p i) then 1 else -1
  obtain ⟨f0, hf0_cont, hf0_bdd, hf0_eq⟩ :=
    exists_continuous_bound_one_eq_on_finset S g fun y _ ↦ by
      dsimp [g]; split_ifs <;> norm_num
  have hval : 1 / 2 * |∑ i, p i * f0 (x i) - ∑ i, q i * f0 (x i)| =
      probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) := by
    have hrew (w : Fin n → ℝ) :
        ∑ i, w i * f0 (x i) = ∑ y ∈ S, (∑ i with x i = y, w i) * g y := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := x)
        (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, hf0_eq y hy]
    have hsum_abs : ∑ i, p i * f0 (x i) - ∑ i, q i * f0 (x i) =
        ∑ y ∈ S, |(∑ i with x i = y, p i) - (∑ i with x i = y, q i)| := by
      rw [hrew p, hrew q, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [g]
      split_ifs with hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_neg (sub_neg.mpr (not_le.mp hle))]; ring
    have hnonneg : 0 ≤ ∑ y ∈ S, |(∑ i with x i = y, p i) - (∑ i with x i = y, q i)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [hsum_abs, abs_of_nonneg hnonneg, htv_eq]
  rw [← hval]
  exact le_ciSup hbdd ⟨f0, hf0_cont, hf0_bdd⟩

/-- Lower semicontinuity of `probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x)` on
`feasibleTupleSet n R mP σP mQ σQ`. -/
theorem lowerSemicontinuousOn_probTvDist_feasibleTupleSet (n : ℕ) (R mP σP mQ σQ : ℝ) :
    LowerSemicontinuousOn
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1))
      (feasibleTupleSet n R mP σP mQ σQ) := by
  let F := {f : ℝ → ℝ // Continuous f ∧ ∀ x, |f x| ≤ 1}
  let g (f : F) (t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
    1 / 2 * |∑ i, t.2.1 i * f.1 (t.1 i) - ∑ i, t.2.2 i * f.1 (t.1 i)|
  have hg_cont (f : F) : Continuous (g f) := by
    have hsum1 : Continuous (fun t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ i, t.2.1 i * f.1 (t.1 i)) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
            ∑ i ∈ insert a s, t.2.1 i * f.1 (t.1 i)) =
            fun t ↦ t.2.1 a * f.1 (t.1 a) + ∑ i ∈ s, t.2.1 i * f.1 (t.1 i) := by
          ext t; exact Finset.sum_insert ha
        rw [heq]
        exact (((continuous_apply a).comp (continuous_fst.comp continuous_snd)).mul
          (f.2.1.comp ((continuous_apply a).comp continuous_fst))).add ih
    have hsum2 : Continuous (fun t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ i, t.2.2 i * f.1 (t.1 i)) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
            ∑ i ∈ insert a s, t.2.2 i * f.1 (t.1 i)) =
            fun t ↦ t.2.2 a * f.1 (t.1 a) + ∑ i ∈ s, t.2.2 i * f.1 (t.1 i) := by
          ext t; exact Finset.sum_insert ha
        rw [heq]
        exact (((continuous_apply a).comp (continuous_snd.comp continuous_snd)).mul
          (f.2.1.comp ((continuous_apply a).comp continuous_fst))).add ih
    exact continuous_const.mul (continuous_abs.comp (hsum1.sub hsum2))
  let h : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun t ↦ ⨆ f : F, g f t
  have hh_lsc : LowerSemicontinuous h := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    have hpre : h ⁻¹' Set.Ioi r = ⋃ f : F, g f ⁻¹' Set.Ioi r := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, h]
      let f0 : F := ⟨fun _ ↦ 0, continuous_const, fun _ ↦ by norm_num⟩
      let : Nonempty F := ⟨f0⟩
      have hbdd : BddAbove (Set.range fun f : F ↦ g f t) := by
        refine ⟨1 / 2 * ((∑ i, |t.2.1 i|) + (∑ i, |t.2.2 i|)), ?_⟩
        rintro _ ⟨f, rfl⟩
        dsimp [g]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∑ i, t.2.1 i * f.1 (t.1 i) - ∑ i, t.2.2 i * f.1 (t.1 i)|
            ≤ |∑ i, t.2.1 i * f.1 (t.1 i)| + |∑ i, t.2.2 i * f.1 (t.1 i)| := abs_sub _ _
          _ ≤ (∑ i, |t.2.1 i * f.1 (t.1 i)|) + (∑ i, |t.2.2 i * f.1 (t.1 i)|) :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ (∑ i, |t.2.1 i|) + (∑ i, |t.2.2 i|) := by
              refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
              · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (f.2.2 _)
              · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (f.2.2 _)
      exact lt_ciSup_iff hbdd
    rw [hpre]
    exact isOpen_iUnion fun f ↦ isOpen_lt continuous_const (hg_cont f)
  intro t ht r hr
  dsimp only at hr ⊢
  have heq_t : probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) = h t :=
    probTvDist_finiteAtomicMeasure_eq_iSup_cont ht.2.1 ht.2.2.2.1
  rw [heq_t] at hr
  have h1 : ∀ᶠ s in 𝓝[feasibleTupleSet n R mP σP mQ σQ] t, r < h s :=
    (hh_lsc t r hr).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ s in 𝓝[feasibleTupleSet n R mP σP mQ σQ] t, s ∈ feasibleTupleSet n R mP σP mQ σQ :=
    self_mem_nhdsWithin
  filter_upwards [h1, h2] with s hs1 hs2
  rwa [probTvDist_finiteAtomicMeasure_eq_iSup_cont hs2.2.1 hs2.2.2.2.1]

/-- **Global minimum attainment on `feasibleTupleSet n R mP σP mQ σQ` (Lemma 3, line 330)**:
whenever `feasibleTupleSet n R mP σP mQ σQ` is nonempty, there exists a tuple
`(x*, p*, q*) ∈ feasibleTupleSet n R mP σP mQ σQ` minimizing
`probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x)`. -/
theorem exists_isMinOn_feasibleTupleSet {n : ℕ} {R mP σP mQ σQ : ℝ}
    (hne : (feasibleTupleSet n R mP σP mQ σQ).Nonempty) :
    ∃ t ∈ feasibleTupleSet n R mP σP mQ σQ,
      IsMinOn
        (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
          probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1))
        (feasibleTupleSet n R mP σP mQ σQ) t :=
  (lowerSemicontinuousOn_probTvDist_feasibleTupleSet n R mP σP mQ σQ).exists_isMinOn
    hne (isCompact_feasibleTupleSet n R mP σP mQ σQ)

end Papers.arxiv_2212_05820

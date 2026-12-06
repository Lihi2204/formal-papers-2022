module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.KKTSupportClassification

/-!
# Active-Support Reduction for Interior Bounded-Support Minimizers

This module proves the support-compression reduction used in Lemma 3 (`minimum_condition`,
lines 331–348) of Tomohiro Nishiyama, *"Lower Bounds for the Total Variation Distance Given Means
and Variances of Distributions"* (`arXiv:2212.05820v2`):

1. `activeMomentSimplex`: the unconstrained-support simplex-and-moment feasible set on `Fin m`.
2. `exists_activeSupport_isLocalMinOn`: any interior global minimizer
   `t ∈ feasibleTupleSet n R mP σP mQ σQ` (`∀ i, |t.1 i| < R`) compresses to an active injective
   support `(x', p', q')` (`0 < p' j + q' j` for all `j : Fin m`) that locally minimizes the
   discrete TV objective `1 / 2 * ∑ j, |u j - v j|` on `activeMomentSimplex m mP σP mQ σQ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-- Moment-and-simplex feasible set on `Fin m` without the `|x_j| ≤ R` box constraint. -/
@[nolint defsWithUnderscore]
def activeMomentSimplex (m : ℕ) (mP σP mQ σQ : ℝ) :
    Set ((Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) :=
  {w | (∀ j, 0 ≤ w.2.1 j) ∧ ∑ j, w.2.1 j = 1 ∧
    (∀ j, 0 ≤ w.2.2 j) ∧ ∑ j, w.2.2 j = 1 ∧
    ∑ j, w.2.1 j * w.1 j = mP ∧
    ∑ j, w.2.1 j * w.1 j ^ 2 = mP ^ 2 + σP ^ 2 ∧
    ∑ j, w.2.2 j * w.1 j = mQ ∧
    ∑ j, w.2.2 j * w.1 j ^ 2 = mQ ^ 2 + σQ ^ 2}

/-- Membership characterization for `activeMomentSimplex`. -/
lemma mem_activeMomentSimplex_iff {m : ℕ} {mP σP mQ σQ : ℝ}
    {w : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)} :
    w ∈ activeMomentSimplex m mP σP mQ σQ ↔
      (∀ j, 0 ≤ w.2.1 j) ∧ ∑ j, w.2.1 j = 1 ∧
      (∀ j, 0 ≤ w.2.2 j) ∧ ∑ j, w.2.2 j = 1 ∧
      ∑ j, w.2.1 j * w.1 j = mP ∧
      ∑ j, w.2.1 j * w.1 j ^ 2 = mP ^ 2 + σP ^ 2 ∧
      ∑ j, w.2.2 j * w.1 j = mQ ∧
      ∑ j, w.2.2 j * w.1 j ^ 2 = mQ ^ 2 + σQ ^ 2 := by
  exact Iff.rfl

private noncomputable def padFin {m n : ℕ} (f : Fin m → ℝ) (c : ℝ) : Fin n → ℝ := fun i ↦
  if h : i.1 < m then f ⟨i.1, h⟩ else c

private lemma sum_padFin_zero {m n : ℕ} {M : Type} [AddCommMonoid M] (hm_le : m ≤ n)
    (f : Fin m → M) :
    (∑ i : Fin n, if h : i.1 < m then f ⟨i.1, h⟩ else 0) = ∑ j : Fin m, f j := by
  let emb : Fin m ↪ Fin n := ⟨fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm_le⟩,
    fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ Finset.univ.map emb →
      (if h : i.1 < m then f ⟨i.1, h⟩ else 0) = 0 := by
    intro i _ hnot
    have hge : ¬ i.1 < m := fun hlt ↦
      hnot (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) hzero, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact dite_eq_left_of_eq_true (eq_true j.2)

private lemma finiteAtomicMeasure_padFin {m n : ℕ} (hm_le : m ≤ n) (x : Fin m → ℝ)
    (c : ℝ) (f : Fin m → ℝ) :
    finiteAtomicMeasure (padFin f 0) (padFin x c : Fin n → ℝ) = finiteAtomicMeasure f x := by
  rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def]
  have hcongr : (∑ i : Fin n, ENNReal.ofReal (padFin f 0 i) • Measure.dirac (padFin x c i)) =
      ∑ i : Fin n, if h : i.1 < m then
        ENNReal.ofReal (f ⟨i.1, h⟩) • Measure.dirac (x ⟨i.1, h⟩) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.1 < m <;> simp [padFin, h]
  rw [hcongr]
  exact sum_padFin_zero hm_le (fun j ↦ ENNReal.ofReal (f j) • Measure.dirac (x j))

private lemma padFin_mem_feasibleTupleSet {m n : ℕ} {R mP σP mQ σQ : ℝ} (hm_le : m ≤ n)
    {c : ℝ} (hcR : |c| ≤ R)
    {w : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)}
    (hwR : ∀ j, |w.1 j| ≤ R)
    (hw_feas : w ∈ activeMomentSimplex m mP σP mQ σQ) :
    (padFin w.1 c, padFin w.2.1 0, padFin w.2.2 0) ∈
      feasibleTupleSet n R mP σP mQ σQ := by
  rcases hw_feas with ⟨hu_nn, hu_sum, hv_nn, hv_sum, hmP_w, hsP_w, hmQ_w, hsQ_w⟩
  rw [mem_feasibleTupleSet_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp [padFin]; split_ifs with h
    · exact hwR _
    · exact hcR
  · intro i; dsimp [padFin]; split_ifs with h
    · exact hu_nn _
    · exact le_rfl
  · have hcongr : (∑ i : Fin n, padFin w.2.1 0 i) =
        ∑ i : Fin n, if h : i.1 < m then w.2.1 ⟨i.1, h⟩ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : i.1 < m <;> simp [padFin, h]
    rw [hcongr, sum_padFin_zero hm_le (fun j ↦ w.2.1 j)]; exact hu_sum
  · intro i; dsimp [padFin]; split_ifs with h
    · exact hv_nn _
    · exact le_rfl
  · have hcongr : (∑ i : Fin n, padFin w.2.2 0 i) =
        ∑ i : Fin n, if h : i.1 < m then w.2.2 ⟨i.1, h⟩ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : i.1 < m <;> simp [padFin, h]
    rw [hcongr, sum_padFin_zero hm_le (fun j ↦ w.2.2 j)]; exact hv_sum
  · have hcongr : (∑ i : Fin n, padFin w.2.1 0 i * padFin w.1 c i) =
        ∑ i : Fin n, if h : i.1 < m then w.2.1 ⟨i.1, h⟩ * w.1 ⟨i.1, h⟩ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : i.1 < m <;> simp [padFin, h]
    rw [hcongr, sum_padFin_zero hm_le (fun j ↦ w.2.1 j * w.1 j)]; exact hmP_w
  · have hcongr : (∑ i : Fin n, padFin w.2.1 0 i * padFin w.1 c i ^ 2) =
        ∑ i : Fin n, if h : i.1 < m then w.2.1 ⟨i.1, h⟩ * w.1 ⟨i.1, h⟩ ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : i.1 < m <;> simp [padFin, h]
    rw [hcongr, sum_padFin_zero hm_le (fun j ↦ w.2.1 j * w.1 j ^ 2)]; exact hsP_w
  · have hcongr : (∑ i : Fin n, padFin w.2.2 0 i * padFin w.1 c i) =
        ∑ i : Fin n, if h : i.1 < m then w.2.2 ⟨i.1, h⟩ * w.1 ⟨i.1, h⟩ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : i.1 < m <;> simp [padFin, h]
    rw [hcongr, sum_padFin_zero hm_le (fun j ↦ w.2.2 j * w.1 j)]; exact hmQ_w
  · have hcongr : (∑ i : Fin n, padFin w.2.2 0 i * padFin w.1 c i ^ 2) =
        ∑ i : Fin n, if h : i.1 < m then w.2.2 ⟨i.1, h⟩ * w.1 ⟨i.1, h⟩ ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : i.1 < m <;> simp [padFin, h]
    rw [hcongr, sum_padFin_zero hm_le (fun j ↦ w.2.2 j * w.1 j ^ 2)]; exact hsQ_w

private lemma exists_activeSupport_partition {n : ℕ} {R mP σP mQ σQ : ℝ}
    {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)}
    (ht : t ∈ feasibleTupleSet n R mP σP mQ σQ)
    (hint : ∀ i, |t.1 i| < R) :
    ∃ (m : ℕ) (x' p' q' : Fin m → ℝ),
      0 < m ∧ m ≤ n ∧
      Function.Injective x' ∧
      (∀ j, |x' j| < R) ∧
      (∀ j, 0 < p' j + q' j) ∧
      (x', p', q') ∈ activeMomentSimplex m mP σP mQ σQ ∧
      finiteAtomicMeasure p' x' = finiteAtomicMeasure t.2.1 t.1 ∧
      finiteAtomicMeasure q' x' = finiteAtomicMeasure t.2.2 t.1 := by
  classical
  rw [mem_feasibleTupleSet_iff] at ht
  rcases ht with ⟨_, hp_nn, hp_sum, hq_nn, hq_sum, hmP, hsP, hmQ, hsQ⟩
  let S := Finset.univ.image t.1
  let S_act := S.filter fun y ↦ 0 < (∑ i with t.1 i = y, t.2.1 i) + (∑ i with t.1 i = y, t.2.2 i)
  let m := S_act.card
  let e := S_act.equivFin
  let x' : Fin m → ℝ := fun j ↦ (e.symm j).1
  let p' : Fin m → ℝ := fun j ↦ ∑ i with t.1 i = x' j, t.2.1 i
  let q' : Fin m → ℝ := fun j ↦ ∑ i with t.1 i = x' j, t.2.2 i
  have hm_le : m ≤ n := by
    calc m = S_act.card := rfl
      _ ≤ S.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  have hx'_inj : Function.Injective x' := fun a b hab ↦
    e.symm.injective (Subtype.ext hab)
  have hact_mem : ∀ j : Fin m, x' j ∈ S_act := fun j ↦ (e.symm j).2
  have hp'_nn : ∀ j, 0 ≤ p' j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hp_nn i
  have hq'_nn : ∀ j, 0 ≤ q' j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hq_nn i
  have hpq'_act : ∀ j, 0 < p' j + q' j := fun j ↦ (Finset.mem_filter.mp (hact_mem j)).2
  have hsum_fiber {M : Type} [AddCommMonoid M] (g : ℝ → Fin n → M)
      (hg0 : ∀ y ∈ S, y ∉ S_act → ∑ i with t.1 i = y, g y i = 0) :
      (∑ j : Fin m, ∑ i with t.1 i = x' j, g (x' j) i) = ∑ i : Fin n, g (t.1 i) i := by
    have h1 : (∑ j : Fin m, ∑ i with t.1 i = x' j, g (x' j) i) =
        ∑ y : S_act, ∑ i with t.1 i = y.1, g y.1 i :=
      Fintype.sum_bijective e.symm e.symm.bijective _ _ (fun _ ↦ rfl)
    rw [h1, Finset.sum_coe_sort S_act (fun y ↦ ∑ i with t.1 i = y, g y i)]
    have hsub : ∑ y ∈ S_act, ∑ i with t.1 i = y, g y i =
        ∑ y ∈ S, ∑ i with t.1 i = y, g y i :=
      Finset.sum_subset (Finset.filter_subset _ _) hg0
    rw [hsub]
    have hcongr : (∑ y ∈ S, ∑ i with t.1 i = y, g y i) =
        ∑ y ∈ S, ∑ i with t.1 i = y, g (t.1 i) i := by
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := t.1)
      (fun i _ ↦ Finset.mem_image_of_mem t.1 (Finset.mem_univ i))]
  have hnot_act_zero : ∀ y ∈ S, y ∉ S_act →
      (∑ i with t.1 i = y, t.2.1 i) = 0 ∧ (∑ i with t.1 i = y, t.2.2 i) = 0 := by
    intro y hy hnot
    have hle : (∑ i with t.1 i = y, t.2.1 i) + (∑ i with t.1 i = y, t.2.2 i) ≤ 0 := by
      by_contra hgt
      exact hnot (Finset.mem_filter.mpr ⟨hy, not_le.mp hgt⟩)
    have h1 : 0 ≤ ∑ i with t.1 i = y, t.2.1 i := Finset.sum_nonneg fun i _ ↦ hp_nn i
    have h2 : 0 ≤ ∑ i with t.1 i = y, t.2.2 i := Finset.sum_nonneg fun i _ ↦ hq_nn i
    exact ⟨by linarith, by linarith⟩
  have hp'_sum : ∑ j, p' j = 1 :=
    (hsum_fiber (fun _ i ↦ t.2.1 i) (fun y hy hnot ↦ (hnot_act_zero y hy hnot).1)).trans hp_sum
  have hq'_sum : ∑ j, q' j = 1 :=
    (hsum_fiber (fun _ i ↦ t.2.2 i) (fun y hy hnot ↦ (hnot_act_zero y hy hnot).2)).trans hq_sum
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hs0 : ∑ j : Fin m, p' j = 0 := by
      have : IsEmpty (Fin m) := by rw [h0]; infer_instance
      exact Finset.univ_eq_empty_iff.mpr this ▸ Finset.sum_empty
    linarith
  have hmP' : ∑ j, p' j * x' j = mP := by
    have h1 : (∑ j, p' j * x' j) = ∑ j, ∑ i with t.1 i = x' j, t.2.1 i * x' j :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    rw [h1, hsum_fiber (fun y i ↦ t.2.1 i * y) (fun y hy hnot ↦ by
      rw [← Finset.sum_mul, (hnot_act_zero y hy hnot).1, zero_mul])]
    exact hmP
  have hsP' : ∑ j, p' j * x' j ^ 2 = mP ^ 2 + σP ^ 2 := by
    have h1 : (∑ j, p' j * x' j ^ 2) = ∑ j, ∑ i with t.1 i = x' j, t.2.1 i * x' j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    rw [h1, hsum_fiber (fun y i ↦ t.2.1 i * y ^ 2) (fun y hy hnot ↦ by
      rw [← Finset.sum_mul, (hnot_act_zero y hy hnot).1, zero_mul])]
    exact hsP
  have hmQ' : ∑ j, q' j * x' j = mQ := by
    have h1 : (∑ j, q' j * x' j) = ∑ j, ∑ i with t.1 i = x' j, t.2.2 i * x' j :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    rw [h1, hsum_fiber (fun y i ↦ t.2.2 i * y) (fun y hy hnot ↦ by
      rw [← Finset.sum_mul, (hnot_act_zero y hy hnot).2, zero_mul])]
    exact hmQ
  have hsQ' : ∑ j, q' j * x' j ^ 2 = mQ ^ 2 + σQ ^ 2 := by
    have h1 : (∑ j, q' j * x' j ^ 2) = ∑ j, ∑ i with t.1 i = x' j, t.2.2 i * x' j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    rw [h1, hsum_fiber (fun y i ↦ t.2.2 i * y ^ 2) (fun y hy hnot ↦ by
      rw [← Finset.sum_mul, (hnot_act_zero y hy hnot).2, zero_mul])]
    exact hsQ
  have hP_eq : finiteAtomicMeasure p' x' = finiteAtomicMeasure t.2.1 t.1 := by
    rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def]
    have h1 : (∑ j, ENNReal.ofReal (p' j) • Measure.dirac (x' j)) =
        ∑ j, ∑ i with t.1 i = x' j, ENNReal.ofReal (t.2.1 i) • Measure.dirac (x' j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nn i), Finset.sum_smul]
    rw [h1]
    exact hsum_fiber (fun y i ↦ ENNReal.ofReal (t.2.1 i) • Measure.dirac y) (fun y hy hnot ↦ by
      rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nn i),
        (hnot_act_zero y hy hnot).1, ENNReal.ofReal_zero, zero_smul])
  have hQ_eq : finiteAtomicMeasure q' x' = finiteAtomicMeasure t.2.2 t.1 := by
    rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def]
    have h1 : (∑ j, ENNReal.ofReal (q' j) • Measure.dirac (x' j)) =
        ∑ j, ∑ i with t.1 i = x' j, ENNReal.ofReal (t.2.2 i) • Measure.dirac (x' j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq_nn i), Finset.sum_smul]
    rw [h1]
    exact hsum_fiber (fun y i ↦ ENNReal.ofReal (t.2.2 i) • Measure.dirac y) (fun y hy hnot ↦ by
      rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq_nn i),
        (hnot_act_zero y hy hnot).2, ENNReal.ofReal_zero, zero_smul])
  have hx'_int : ∀ j : Fin m, |x' j| < R := by
    intro j
    have hx_mem : x' j ∈ S := (Finset.mem_filter.mp (hact_mem j)).1
    rcases Finset.mem_image.mp hx_mem with ⟨i, _, hi⟩
    rw [← hi]
    exact hint i
  exact ⟨m, x', p', q', hm_pos, hm_le, hx'_inj, hx'_int, hpq'_act,
    ⟨hp'_nn, hp'_sum, hq'_nn, hq'_sum, hmP', hsP', hmQ', hsQ'⟩, hP_eq, hQ_eq⟩

/-- Any interior global minimizer `t ∈ feasibleTupleSet n R mP σP mQ σQ` (`∀ i, |t.1 i| < R`)
compresses to an active injective support `(x', p', q')` (`0 < p' j + q' j`) that locally minimizes
`1 / 2 * ∑ j, |u j - v j|` on `activeMomentSimplex m mP σP mQ σQ`. -/
theorem exists_activeSupport_isLocalMinOn {n : ℕ} {R mP σP mQ σQ : ℝ}
    {t : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)}
    (ht : t ∈ feasibleTupleSet n R mP σP mQ σQ)
    (hint : ∀ i, |t.1 i| < R)
    (hmin : IsMinOn
      (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        probTvDist (finiteAtomicMeasure s.2.1 s.1) (finiteAtomicMeasure s.2.2 s.1))
      (feasibleTupleSet n R mP σP mQ σQ) t) :
    ∃ (m : ℕ) (x' p' q' : Fin m → ℝ),
      0 < m ∧ m ≤ n ∧
      Function.Injective x' ∧
      (∀ j, 0 < p' j + q' j) ∧
      (x', p', q') ∈ activeMomentSimplex m mP σP mQ σQ ∧
      finiteAtomicMeasure p' x' = finiteAtomicMeasure t.2.1 t.1 ∧
      finiteAtomicMeasure q' x' = finiteAtomicMeasure t.2.2 t.1 ∧
      IsLocalMinOn
        (fun w : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦
          1 / 2 * ∑ j, |w.2.1 j - w.2.2 j|)
        (activeMomentSimplex m mP σP mQ σQ) (x', p', q') := by
  obtain ⟨m, x', p', q', hm_pos, hm_le, hx'_inj, hx'_int, hpq'_act, hfeas, hP_eq, hQ_eq⟩ :=
    exists_activeSupport_partition ht hint
  rcases hfeas with ⟨hp'_nn, hp'_sum, hq'_nn, hq'_sum, hmP', hsP', hmQ', hsQ'⟩
  refine ⟨m, x', p', q', hm_pos, hm_le, hx'_inj, hpq'_act,
    ⟨hp'_nn, hp'_sum, hq'_nn, hq'_sum, hmP', hsP', hmQ', hsQ'⟩, hP_eq, hQ_eq, ?_⟩
  have hnhds : ∀ᶠ w in 𝓝 (x', p', q'), ∀ j, |w.1 j| < R :=
    Filter.eventually_all.mpr fun j ↦
      (isOpen_lt (continuous_abs.comp ((continuous_apply j).comp continuous_fst))
        continuous_const).mem_nhds (hx'_int j)
  dsimp [IsLocalMinOn, IsMinFilter]
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hnhds] with w hwR hw_feas
  let j0 : Fin m := ⟨0, hm_pos⟩
  have hpad_mem := padFin_mem_feasibleTupleSet hm_le (hx'_int j0).le (fun j ↦ (hwR j).le) hw_feas
  rcases hw_feas with ⟨hu_nn, _, hv_nn, _⟩
  have hle_tv := hmin hpad_mem
  rw [Set.mem_ofPred_eq] at hle_tv
  dsimp only at hle_tv
  rw [finiteAtomicMeasure_padFin hm_le, finiteAtomicMeasure_padFin hm_le, ← hP_eq, ← hQ_eq,
    probTvDist_finiteAtomicMeasure_of_injective hx'_inj hp'_nn hq'_nn] at hle_tv
  exact hle_tv.trans
    (probTvDist_finiteAtomicMeasure_le w.1 hu_nn hv_nn)

end Papers.arxiv_2212_05820

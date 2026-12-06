module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.DyadicDiscretization

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Tail-Completed Dyadic Grid Convergence (Section 3.2)

This module formalizes the tail-completed dyadic grid approximation `(P_d', Q_d')` on `[-M, M)`
(unnumbered dyadic display, lines 489–504 of Tomohiro Nishiyama, *"Lower Bounds for the Total
Variation Distance Given Means and Variances of Distributions"*, `arXiv:2212.05820v2`) and proves
its convergence in total variation, mean, and standard deviation as `M → ∞`:

1. `dyadicGridProbDiscretization`: extends `dyadicGridDiscretization P Q M δ` by placing the tail
   masses `P (Ico (-M) M)ᶜ` and `Q (Ico (-M) M)ᶜ` at `-(M : ℝ) - 1`.
2. `dyadicGridProbDiscretization_tendsto`: proves that for `δ_M = 1 / 2^(M+2)`,
   `dyadicGridProbDiscretization P Q M δ_M` belongs to `discretePairSet` and converges to `(P, Q)`
   in total variation distance, means, and standard deviations as `M → ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

private lemma setIntegral_biUnion_finset_real {ι : Type*} (s : Finset ι)
    {t : ι → Set ℝ} {μ : Measure ℝ} {f : ℝ → ℝ}
    (ht : ∀ i ∈ s, MeasurableSet (t i))
    (hdisj : (s : Set ι).PairwiseDisjoint t)
    (hf : Integrable f μ) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, t i) = t a ∪ ⋃ i ∈ s, t i := by ext x; simp
    rw [hunion, Finset.sum_insert ha]
    have hdisj_a : Disjoint (t a) (⋃ i ∈ s, t i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    have hmeas_s : MeasurableSet (⋃ i ∈ s, t i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    rw [setIntegral_union hdisj_a hmeas_s hf.integrableOn hf.integrableOn,
      ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.subset_insert a s))]

/-! ### Tail-Completed Dyadic Approximation and Convergence as `M → ∞` -/

/-- Tail-completed dyadic discretization `(Pd', Qd')` obtained by placing the tail masses
`P (Ico (-M) M)ᶜ` and `Q (Ico (-M) M)ᶜ` at `-(M : ℝ) - 1`. -/
@[nolint defsWithUnderscore]
def dyadicGridProbDiscretization (P Q : Measure ℝ) (M : ℕ) (δ : ℝ) :
    Measure ℝ × Measure ℝ :=
  let d := dyadicGridDiscretization P Q M δ
  let I : Set ℝ := Ico (-(M : ℝ)) (M : ℝ)
  (d.1 + P Iᶜ • Measure.dirac (-(M : ℝ) - 1),
   d.2 + Q Iᶜ • Measure.dirac (-(M : ℝ) - 1))

/-- Definitional unfolding of `dyadicGridProbDiscretization`. -/
lemma dyadicGridProbDiscretization_def (P Q : Measure ℝ) (M : ℕ) (δ : ℝ) :
    dyadicGridProbDiscretization P Q M δ =
      (let d := dyadicGridDiscretization P Q M δ
       let I : Set ℝ := Ico (-(M : ℝ)) (M : ℝ)
       (d.1 + P Iᶜ • Measure.dirac (-(M : ℝ) - 1),
        d.2 + Q Iᶜ • Measure.dirac (-(M : ℝ) - 1))) := by
  rfl

private lemma tendsto_setIntegral_Ico_compl_zero {ν : Measure ℝ}
    {g : ℝ → ℝ} (hg : Integrable g ν) :
    Tendsto (fun M : ℕ ↦ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, g x ∂ν) atTop (𝓝 0) := by
  have h0 : (∫ x : ℝ, (0 : ℝ) ∂ν) = 0 := integral_zero ℝ ℝ
  rw [← h0]
  have hcongr : (fun M : ℕ ↦ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, g x ∂ν) =
      fun M : ℕ ↦ ∫ x, (Ico (-(M : ℝ)) (M : ℝ))ᶜ.indicator g x ∂ν := by
    ext M; exact (integral_indicator measurableSet_Ico.compl).symm
  rw [hcongr]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ico.compl) hg.norm
    (fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self g x)
    (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  refine tendsto_atTop_of_eventually_const fun M (hMN : N ≤ M) ↦ ?_
  have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMN
  have hx_abs : |x| < (M : ℝ) := hN.trans_le hNM
  have hx_mem : x ∈ Ico (-(M : ℝ)) (M : ℝ) := by
    rw [abs_lt] at hx_abs
    exact ⟨hx_abs.1.le, hx_abs.2⟩
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx_mem) g

private lemma dyadicGridProbDiscretization_repr {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) (M : ℕ) :
    let δ : ℝ := 1 / (2 : ℝ) ^ (M + 2)
    let approx := dyadicGridProbDiscretization P Q M δ
    ∃ (nPts : ℕ) (xs : Fin (nPts + 1) → ℝ) (wp wq : Fin (nPts + 1) → ℝ),
      (∀ i, 0 ≤ wp i) ∧ ∑ i, wp i = 1 ∧
      (∀ i, 0 ≤ wq i) ∧ ∑ i, wq i = 1 ∧
      approx.1 = finiteAtomicMeasure wp xs ∧
      approx.2 = finiteAtomicMeasure wq xs ∧
      (∀ i : Fin nPts,
        xs i.castSucc ∈ Ico (-(M : ℝ)) (M : ℝ) ∧
        wp i.castSucc + wq i.castSucc ≤ 2) ∧
      xs (Fin.last nPts) = -(M : ℝ) - 1 ∧
      wp (Fin.last nPts) = (P (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal ∧
      wq (Fin.last nPts) = (Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal ∧
      |(∫ x, x ∂approx.1) - ∫ x, x ∂P| ≤
        2 / (2 : ℝ) ^ M + (M + 1 + |∫ x, x ∂P|) * (P (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal +
          ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂P ∧
      |(∫ y, y ∂approx.2) - ∫ y, y ∂Q| ≤
        2 / (2 : ℝ) ^ M + (M + 1 + |∫ y, y ∂Q|) * (Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal +
          ∫ y in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |y| ∂Q ∧
      |(∫ x, x ^ 2 ∂approx.1) - ∫ x, x ^ 2 ∂P| ≤
        (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) +
          (M + 1) ^ 2 * (P (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal +
          ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, x ^ 2 ∂P ∧
      |(∫ y, y ^ 2 ∂approx.2) - ∫ y, y ^ 2 ∂Q| ≤
        (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) +
          (M + 1) ^ 2 * (Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal +
          ∫ y in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, y ^ 2 ∂Q := by
  intro δ approx
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 / (2 : ℝ) ^ (M + 1) := by
    dsimp [δ]
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    have h2 : (2 : ℝ) ^ (M + 2) = 2 * (2 : ℝ) ^ (M + 1) := by ring
    have hp : (0 : ℝ) < (2 : ℝ) ^ (M + 1) := by positivity
    linarith
  let μ : Measure ℝ := P + Q
  let p : ℝ → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let q : ℝ → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  let I : Set ℝ := Ico (-(M : ℝ)) (M : ℝ)
  let S : Set ℝ := {x ∈ I | q x < p x}
  let cell (k : ℤ) : Set ℝ := Ico ((k : ℝ) / (2 : ℝ) ^ M) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M)
  let y0 (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ (M + 1)
  let y1 (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ (M + 1) + δ
  let ks : Finset ℤ := Finset.Ico (-(M : ℤ) * (2 : ℤ) ^ M) ((M : ℤ) * (2 : ℤ) ^ M)
  let e := ks.equivFin
  let nPts := 2 * ks.card
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hks_cover : (⋃ k ∈ ks, cell k) = I := by
    ext x
    simp only [mem_iUnion, exists_prop, ks, Finset.mem_Ico, cell, I, Set.mem_Ico]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, hx1, hx2⟩
      have hk1' : (-(M : ℝ)) * (2 : ℝ) ^ M ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk2' : (k + 1 : ℤ) ≤ (M : ℤ) * (2 : ℤ) ^ M := by omega
      have hk2'' : ((k + 1 : ℤ) : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ M := by exact_mod_cast hk2'
      refine ⟨?_, ?_⟩
      · calc -(M : ℝ) = (-(M : ℝ) * (2 : ℝ) ^ M) / (2 : ℝ) ^ M := by
              rw [mul_div_cancel_right₀ _ hpow_pos.ne']
          _ ≤ (k : ℝ) / (2 : ℝ) ^ M := div_le_div_of_nonneg_right hk1' hpow_pos.le
          _ ≤ x := hx1
      · calc x < ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M := hx2
          _ ≤ ((M : ℝ) * (2 : ℝ) ^ M) / (2 : ℝ) ^ M := div_le_div_of_nonneg_right hk2'' hpow_pos.le
          _ = M := mul_div_cancel_right₀ _ hpow_pos.ne'
    · rintro ⟨hx1, hx2⟩
      let k : ℤ := ⌊x * (2 : ℝ) ^ M⌋
      refine ⟨k, ⟨?_, ?_⟩, ?_, ?_⟩
      · have hle : (-(M : ℝ) * (2 : ℝ) ^ M) ≤ x * (2 : ℝ) ^ M :=
          mul_le_mul_of_nonneg_right hx1 hpow_pos.le
        have hfl : (-(M : ℤ) * (2 : ℤ) ^ M) ≤ k := by rw [Int.le_floor]; exact_mod_cast hle
        exact hfl
      · have hlt : x * (2 : ℝ) ^ M < (M : ℝ) * (2 : ℝ) ^ M :=
          mul_lt_mul_of_pos_right hx2 hpow_pos
        have hfl : k < (M : ℤ) * (2 : ℤ) ^ M := by rw [Int.floor_lt]; exact_mod_cast hlt
        exact hfl
      · exact (div_le_iff₀ hpow_pos).mpr (Int.floor_le (x * (2 : ℝ) ^ M))
      · dsimp [k]
        rw [lt_div_iff₀ hpow_pos, Int.cast_add, Int.cast_one]
        exact Int.lt_floor_add_one (x * (2 : ℝ) ^ M)
  have hks_disj : (ks : Set ℤ).PairwiseDisjoint cell := by
    intro k1 _ k2 _ hne
    change Disjoint (cell k1) (cell k2)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk12 : ((k1 + 1 : ℤ) : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast (show k1 + 1 ≤ k2 by omega)
      have h1 := hx1.2
      have h2 := hx2.1
      have h3 : ((k1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M ≤ (k2 : ℝ) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right hk12 hpow_pos.le
      linarith
    · have hk21 : ((k2 + 1 : ℤ) : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast (show k2 + 1 ≤ k1 by omega)
      have h1 := hx2.2
      have h2 := hx1.1
      have h3 : ((k2 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M ≤ (k1 : ℝ) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right hk21 hpow_pos.le
      linarith
  let xs0 : Fin nPts → ℝ := fun idx ↦
    if h : idx.1 < ks.card then y0 (e.symm ⟨idx.1, h⟩).1
    else y1 (e.symm ⟨idx.1 - ks.card, by omega⟩).1
  let wp0 : Fin nPts → ℝ := fun idx ↦
    if h : idx.1 < ks.card then (P (S ∩ cell (e.symm ⟨idx.1, h⟩).1)).toReal
    else (P ((I \ S) ∩ cell (e.symm ⟨idx.1 - ks.card, by omega⟩).1)).toReal
  let wq0 : Fin nPts → ℝ := fun idx ↦
    if h : idx.1 < ks.card then (Q (S ∩ cell (e.symm ⟨idx.1, h⟩).1)).toReal
    else (Q ((I \ S) ∩ cell (e.symm ⟨idx.1 - ks.card, by omega⟩).1)).toReal
  let xs : Fin (nPts + 1) → ℝ := Fin.snoc xs0 (-(M : ℝ) - 1)
  let wp : Fin (nPts + 1) → ℝ := Fin.snoc wp0 (P Iᶜ).toReal
  let wq : Fin (nPts + 1) → ℝ := Fin.snoc wq0 (Q Iᶜ).toReal
  have hp_meas : Measurable p := (P.measurable_rnDeriv μ).ennreal_toReal
  have hq_meas : Measurable q := (Q.measurable_rnDeriv μ).ennreal_toReal
  have hS_meas : MeasurableSet S :=
    measurableSet_Ico.inter (measurableSet_lt hq_meas hp_meas)
  have hwp_nn : ∀ i, 0 ≤ wp i := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [wp, ENNReal.toReal_nonneg]
    · simp only [wp, Fin.snoc_castSucc]; dsimp [wp0]; split_ifs <;> exact ENNReal.toReal_nonneg
  have hwq_nn : ∀ i, 0 ≤ wq i := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [wq, ENNReal.toReal_nonneg]
    · simp only [wq, Fin.snoc_castSucc]; dsimp [wq0]; split_ifs <;> exact ENNReal.toReal_nonneg
  have h2_card : ks.card + ks.card = nPts := by dsimp [nPts]; omega
  let e2 : Fin (ks.card + ks.card) ≃ Fin nPts := finCongr h2_card
  have hsum0_real (f : Fin nPts → ℝ) :
      (∑ idx : Fin nPts, f idx) =
        (∑ j : Fin ks.card, f ⟨j.1, by omega⟩) +
        (∑ j : Fin ks.card, f ⟨ks.card + j.1, by omega⟩) := by
    rw [← Equiv.sum_comp e2 f, Fin.sum_univ_add]
    rfl
  have hsum_part (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      (∑ k ∈ ks, ((ν (S ∩ cell k)).toReal + (ν ((I \ S) ∩ cell k)).toReal)) =
        (ν I).toReal := by
    have hterm : ∀ k ∈ ks, (ν (S ∩ cell k)).toReal + (ν ((I \ S) ∩ cell k)).toReal =
        (ν (I ∩ cell k)).toReal := by
      intro k _
      have hdisj_k : Disjoint (S ∩ cell k) ((I \ S) ∩ cell k) :=
        disjoint_sdiff_self_right.mono Set.inter_subset_left Set.inter_subset_left
      have hmeas_k : MeasurableSet ((I \ S) ∩ cell k) :=
        (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico
      rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        ← measure_union hdisj_k hmeas_k]
      congr 2
      have hSI : S ⊆ I := fun _ hx ↦ hx.1
      exact Set.ext fun x ↦ by
        have := @hSI x
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    rw [Finset.sum_congr rfl hterm]
    have hdisj_I : (ks : Set ℤ).PairwiseDisjoint (fun k ↦ I ∩ cell k) :=
      fun k1 hk1 k2 hk2 hne ↦ (hks_disj hk1 hk2 hne).mono inter_subset_right inter_subset_right
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν _),
      ← measure_biUnion_finset hdisj_I (fun _ _ ↦ measurableSet_Ico.inter measurableSet_Ico)]
    have hunion_I : (⋃ k ∈ ks, I ∩ cell k) = I := by
      rw [← inter_iUnion₂, hks_cover, Set.inter_self]
    rw [hunion_I]
  have hwp_sum : ∑ i, wp i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [wp, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum0_real]
    have h1 : (∑ j : Fin ks.card, wp0 ⟨j.1, by omega⟩) +
        (∑ j : Fin ks.card, wp0 ⟨ks.card + j.1, by omega⟩) =
        ∑ k ∈ ks, ((P (S ∩ cell k)).toReal + (P ((I \ S) ∩ cell k)).toReal) := by
      rw [← Finset.sum_add_distrib]
      have hcongr : (∑ j : Fin ks.card, (wp0 ⟨j.1, by omega⟩ + wp0 ⟨ks.card + j.1, by omega⟩)) =
          ∑ j : Fin ks.card, ((P (S ∩ cell (e.symm j).1)).toReal +
            (P ((I \ S) ∩ cell (e.symm j).1)).toReal) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ ks.card + j.1 < ks.card := by omega
        dsimp [wp0]; simp only [j.2, hnot, ↓reduceDIte]
        have hj_eq : (⟨ks.card + j.1 - ks.card, by omega⟩ : Fin ks.card) = j := by ext; simp
        rw [hj_eq]
      rw [hcongr,
        Equiv.sum_comp e.symm
          (fun k : ks ↦ (P (S ∩ cell k.1)).toReal + (P ((I \ S) ∩ cell k.1)).toReal),
        Finset.sum_coe_sort ks
          (fun k ↦ (P (S ∩ cell k)).toReal + (P ((I \ S) ∩ cell k)).toReal)]
    rw [h1, hsum_part P, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    dsimp [I]
    rw [measure_add_measure_compl measurableSet_Ico, measure_univ, ENNReal.toReal_one]
  have hwq_sum : ∑ i, wq i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [wq, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum0_real]
    have h1 : (∑ j : Fin ks.card, wq0 ⟨j.1, by omega⟩) +
        (∑ j : Fin ks.card, wq0 ⟨ks.card + j.1, by omega⟩) =
        ∑ k ∈ ks, ((Q (S ∩ cell k)).toReal + (Q ((I \ S) ∩ cell k)).toReal) := by
      rw [← Finset.sum_add_distrib]
      have hcongr : (∑ j : Fin ks.card, (wq0 ⟨j.1, by omega⟩ + wq0 ⟨ks.card + j.1, by omega⟩)) =
          ∑ j : Fin ks.card, ((Q (S ∩ cell (e.symm j).1)).toReal +
            (Q ((I \ S) ∩ cell (e.symm j).1)).toReal) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ ks.card + j.1 < ks.card := by omega
        dsimp [wq0]; simp only [j.2, hnot, ↓reduceDIte]
        have hj_eq : (⟨ks.card + j.1 - ks.card, by omega⟩ : Fin ks.card) = j := by ext; simp
        rw [hj_eq]
      rw [hcongr,
        Equiv.sum_comp e.symm
          (fun k : ks ↦ (Q (S ∩ cell k.1)).toReal + (Q ((I \ S) ∩ cell k.1)).toReal),
        Finset.sum_coe_sort ks
          (fun k ↦ (Q (S ∩ cell k)).toReal + (Q ((I \ S) ∩ cell k)).toReal)]
    rw [h1, hsum_part Q, ← ENNReal.toReal_add (measure_ne_top Q _) (measure_ne_top Q _)]
    dsimp [I]
    rw [measure_add_measure_compl measurableSet_Ico, measure_univ, ENNReal.toReal_one]
  have hsum0_meas (f : Fin nPts → Measure ℝ) :
      (∑ idx : Fin nPts, f idx) =
        (∑ j : Fin ks.card, f ⟨j.1, by omega⟩) +
        (∑ j : Fin ks.card, f ⟨ks.card + j.1, by omega⟩) := by
    rw [← Equiv.sum_comp e2 f, Fin.sum_univ_add]
    rfl
  have happ1 : approx.1 = finiteAtomicMeasure wp xs := by
    rw [finiteAtomicMeasure_def, Fin.sum_univ_castSucc]
    simp only [xs, wp, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum0_meas]
    have h1 : (∑ j : Fin ks.card,
        ENNReal.ofReal (wp0 ⟨j.1, by omega⟩) • Measure.dirac (xs0 ⟨j.1, by omega⟩)) =
        ∑ k ∈ ks, P (S ∩ cell k) • Measure.dirac (y0 k) := by
      have hcongr : (∑ j : Fin ks.card,
          ENNReal.ofReal (wp0 ⟨j.1, by omega⟩) • Measure.dirac (xs0 ⟨j.1, by omega⟩)) =
          ∑ j : Fin ks.card, P (S ∩ cell (e.symm j).1) • Measure.dirac (y0 (e.symm j).1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [xs0, wp0]
        simp only [j.2, ↓reduceDIte, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hcongr, Equiv.sum_comp e.symm (fun k : ks ↦ P (S ∩ cell k.1) • Measure.dirac (y0 k.1)),
        Finset.sum_coe_sort ks (fun k ↦ P (S ∩ cell k) • Measure.dirac (y0 k))]
    have h2 : (∑ j : Fin ks.card,
        ENNReal.ofReal (wp0 ⟨ks.card + j.1, by omega⟩) •
          Measure.dirac (xs0 ⟨ks.card + j.1, by omega⟩)) =
        ∑ k ∈ ks, P ((I \ S) ∩ cell k) • Measure.dirac (y1 k) := by
      have hcongr : (∑ j : Fin ks.card,
          ENNReal.ofReal (wp0 ⟨ks.card + j.1, by omega⟩) •
            Measure.dirac (xs0 ⟨ks.card + j.1, by omega⟩)) =
          ∑ j : Fin ks.card, P ((I \ S) ∩ cell (e.symm j).1) • Measure.dirac (y1 (e.symm j).1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ ks.card + j.1 < ks.card := by omega
        dsimp [xs0, wp0]
        simp only [hnot, ↓reduceDIte]
        have hj_eq : (⟨ks.card + j.1 - ks.card, by omega⟩ : Fin ks.card) = j := by ext; simp
        rw [hj_eq, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hcongr,
        Equiv.sum_comp e.symm (fun k : ks ↦ P ((I \ S) ∩ cell k.1) • Measure.dirac (y1 k.1)),
        Finset.sum_coe_sort ks (fun k ↦ P ((I \ S) ∩ cell k) • Measure.dirac (y1 k))]
    rw [h1, h2, ← Finset.sum_add_distrib]
    dsimp [approx, dyadicGridProbDiscretization]
    rw [dyadicGridDiscretization_def]
    dsimp only
    rw [ENNReal.ofReal_toReal (measure_ne_top P _)]
  have happ2 : approx.2 = finiteAtomicMeasure wq xs := by
    rw [finiteAtomicMeasure_def, Fin.sum_univ_castSucc]
    simp only [xs, wq, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum0_meas]
    have h1 : (∑ j : Fin ks.card,
        ENNReal.ofReal (wq0 ⟨j.1, by omega⟩) • Measure.dirac (xs0 ⟨j.1, by omega⟩)) =
        ∑ k ∈ ks, Q (S ∩ cell k) • Measure.dirac (y0 k) := by
      have hcongr : (∑ j : Fin ks.card,
          ENNReal.ofReal (wq0 ⟨j.1, by omega⟩) • Measure.dirac (xs0 ⟨j.1, by omega⟩)) =
          ∑ j : Fin ks.card, Q (S ∩ cell (e.symm j).1) • Measure.dirac (y0 (e.symm j).1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [xs0, wq0]
        simp only [j.2, ↓reduceDIte, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      rw [hcongr, Equiv.sum_comp e.symm (fun k : ks ↦ Q (S ∩ cell k.1) • Measure.dirac (y0 k.1)),
        Finset.sum_coe_sort ks (fun k ↦ Q (S ∩ cell k) • Measure.dirac (y0 k))]
    have h2 : (∑ j : Fin ks.card,
        ENNReal.ofReal (wq0 ⟨ks.card + j.1, by omega⟩) •
          Measure.dirac (xs0 ⟨ks.card + j.1, by omega⟩)) =
        ∑ k ∈ ks, Q ((I \ S) ∩ cell k) • Measure.dirac (y1 k) := by
      have hcongr : (∑ j : Fin ks.card,
          ENNReal.ofReal (wq0 ⟨ks.card + j.1, by omega⟩) •
            Measure.dirac (xs0 ⟨ks.card + j.1, by omega⟩)) =
          ∑ j : Fin ks.card, Q ((I \ S) ∩ cell (e.symm j).1) • Measure.dirac (y1 (e.symm j).1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ ks.card + j.1 < ks.card := by omega
        dsimp [xs0, wq0]
        simp only [hnot, ↓reduceDIte]
        have hj_eq : (⟨ks.card + j.1 - ks.card, by omega⟩ : Fin ks.card) = j := by ext; simp
        rw [hj_eq, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      rw [hcongr,
        Equiv.sum_comp e.symm (fun k : ks ↦ Q ((I \ S) ∩ cell k.1) • Measure.dirac (y1 k.1)),
        Finset.sum_coe_sort ks (fun k ↦ Q ((I \ S) ∩ cell k) • Measure.dirac (y1 k))]
    rw [h1, h2, ← Finset.sum_add_distrib]
    dsimp [approx, dyadicGridProbDiscretization]
    rw [dyadicGridDiscretization_def]
    dsimp only
    rw [ENNReal.ofReal_toReal (measure_ne_top Q _)]
  have hcell_y0_mem : ∀ k ∈ ks, y0 k ∈ cell k := by
    intro k _
    have h2M1 : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by ring
    dsimp [y0, cell]
    rw [Set.mem_Ico, Int.cast_add, Int.cast_one, h2M1]
    refine ⟨by linarith [show (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ M) by positivity], ?_⟩
    have h1 : ((k : ℝ) + 1) / (2 : ℝ) ^ M - ((k : ℝ) / (2 : ℝ) ^ M + 1 / (2 * (2 : ℝ) ^ M)) =
        1 / (2 * (2 : ℝ) ^ M) := by field_simp [hpow_pos.ne']; ring
    linarith [show (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ M) by positivity]
  have hcell_y1_mem : ∀ k ∈ ks, y1 k ∈ cell k := by
    intro k _
    have h2M1 : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by ring
    have hδM := hδ_lt
    rw [h2M1] at hδM
    dsimp [y1, cell]
    rw [Set.mem_Ico, Int.cast_add, Int.cast_one, h2M1]
    refine ⟨by linarith [show (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ M) by positivity, hδ_pos], ?_⟩
    have h1 : ((k : ℝ) + 1) / (2 : ℝ) ^ M -
        ((k : ℝ) / (2 : ℝ) ^ M + 1 / (2 * (2 : ℝ) ^ M) + δ) =
        1 / (2 * (2 : ℝ) ^ M) - δ := by field_simp [hpow_pos.ne']; ring
    linarith
  have hmom_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
      (w0 : Fin nPts → ℝ) (hw0 : w0 = fun idx ↦
        if h : idx.1 < ks.card then (ν (S ∩ cell (e.symm ⟨idx.1, h⟩).1)).toReal
        else (ν ((I \ S) ∩ cell (e.symm ⟨idx.1 - ks.card, by omega⟩).1)).toReal) :
      let w : Fin (nPts + 1) → ℝ := Fin.snoc w0 (ν Iᶜ).toReal
      have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [w, ENNReal.toReal_nonneg]
        · simp only [w, Fin.snoc_castSucc]; rw [hw0]; dsimp only
          split_ifs <;> exact ENNReal.toReal_nonneg
      |(∫ x, x ∂finiteAtomicMeasure w xs) - ∫ x, x ∂ν| ≤
        2 / (2 : ℝ) ^ M + (M + 1 + |∫ x, x ∂ν|) * (ν Iᶜ).toReal +
          ∫ x in Iᶜ, |x| ∂ν ∧
      |(∫ x, x ^ 2 ∂finiteAtomicMeasure w xs) - ∫ x, x ^ 2 ∂ν| ≤
        (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) +
          (M + 1) ^ 2 * (ν Iᶜ).toReal +
          ∫ x in Iᶜ, x ^ 2 ∂ν := by
    intro w hw_nn
    have hint1 : Integrable (fun x : ℝ ↦ x) ν := hν.integrable one_le_two
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν := hν.integrable_sq
    have hsplit_g (g : ℝ → ℝ) (hg : Integrable g ν) :
        ∫ x, g x ∂ν =
          (∑ k ∈ ks, ((∫ x in S ∩ cell k, g x ∂ν) + (∫ x in (I \ S) ∩ cell k, g x ∂ν))) +
            ∫ x in Iᶜ, g x ∂ν := by
      have hdisj_I : (ks : Set ℤ).PairwiseDisjoint (fun k ↦ I ∩ cell k) :=
        fun k1 hk1 k2 hk2 hne ↦ (hks_disj hk1 hk2 hne).mono inter_subset_right inter_subset_right
      have hunion_I : (⋃ k ∈ ks, I ∩ cell k) = I := by
        rw [← inter_iUnion₂, hks_cover, Set.inter_self]
      have h1 : ∫ x, g x ∂ν = (∫ x in I, g x ∂ν) + ∫ x in Iᶜ, g x ∂ν := by
        rw [← setIntegral_union disjoint_compl_right measurableSet_Ico.compl
          hg.integrableOn hg.integrableOn, Set.union_compl_self, setIntegral_univ]
      rw [h1]
      conv_lhs =>
        arg 1
        rw [← hunion_I,
          setIntegral_biUnion_finset_real ks (fun _ _ ↦ measurableSet_Ico.inter measurableSet_Ico)
            hdisj_I hg]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdisj_k : Disjoint (S ∩ cell k) ((I \ S) ∩ cell k) :=
        disjoint_sdiff_self_right.mono Set.inter_subset_left Set.inter_subset_left
      have hmeas_k : MeasurableSet ((I \ S) ∩ cell k) :=
        (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico
      have hSI : S ⊆ I := fun _ hx ↦ hx.1
      have hunion_k : (S ∩ cell k) ∪ ((I \ S) ∩ cell k) = I ∩ cell k :=
        Set.ext fun x ↦ by
          have := @hSI x
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      rw [← hunion_k, setIntegral_union hdisj_k hmeas_k hg.integrableOn hg.integrableOn]
    have hdisc_g (g : ℝ → ℝ) :
        ∫ x, g x ∂finiteAtomicMeasure w xs =
          (∑ k ∈ ks, ((ν (S ∩ cell k)).toReal * g (y0 k) +
            (ν ((I \ S) ∩ cell k)).toReal * g (y1 k))) +
          (ν Iᶜ).toReal * g (-(M : ℝ) - 1) := by
      rw [integral_finiteAtomicMeasure_real xs hw_nn, Fin.sum_univ_castSucc]
      simp only [w, xs, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsum0_real, ← Finset.sum_add_distrib]
      congr 1
      have hcongr : (∑ j : Fin ks.card,
          (w0 ⟨j.1, by omega⟩ * g (xs0 ⟨j.1, by omega⟩) +
           w0 ⟨ks.card + j.1, by omega⟩ * g (xs0 ⟨ks.card + j.1, by omega⟩))) =
          ∑ j : Fin ks.card, ((ν (S ∩ cell (e.symm j).1)).toReal * g (y0 (e.symm j).1) +
            (ν ((I \ S) ∩ cell (e.symm j).1)).toReal * g (y1 (e.symm j).1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ ks.card + j.1 < ks.card := by omega
        rw [hw0]; dsimp [xs0]; simp only [j.2, hnot, ↓reduceDIte]
        have hj_eq : (⟨ks.card + j.1 - ks.card, by omega⟩ : Fin ks.card) = j := by ext; simp
        rw [hj_eq]
      rw [hcongr,
        Equiv.sum_comp e.symm
          (fun k : ks ↦ (ν (S ∩ cell k.1)).toReal * g (y0 k.1) +
            (ν ((I \ S) ∩ cell k.1)).toReal * g (y1 k.1)),
        Finset.sum_coe_sort ks
          (fun k ↦ (ν (S ∩ cell k)).toReal * g (y0 k) +
            (ν ((I \ S) ∩ cell k)).toReal * g (y1 k))]
    have hcell_dist0 : ∀ k ∈ ks, ∀ x ∈ S ∩ cell k, |y0 k - x| ≤ 2 / (2 : ℝ) ^ M := by
      intro k hk x hx
      have hy := hcell_y0_mem k hk
      have hx' := hx.2
      dsimp [cell] at hy hx'
      rw [Set.mem_Ico, Int.cast_add, Int.cast_one] at hy hx'
      rw [abs_le]
      have hstep : ((k : ℝ) + 1) / (2 : ℝ) ^ M - (k : ℝ) / (2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M := by
        field_simp [hpow_pos.ne']; ring
      have h1 : 1 / (2 : ℝ) ^ M ≤ 2 / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right (by norm_num) hpow_pos.le
      refine ⟨by linarith, by linarith⟩
    have hcell_dist1 : ∀ k ∈ ks, ∀ x ∈ (I \ S) ∩ cell k, |y1 k - x| ≤ 2 / (2 : ℝ) ^ M := by
      intro k hk x hx
      have hy := hcell_y1_mem k hk
      have hx' := hx.2
      dsimp [cell] at hy hx'
      rw [Set.mem_Ico, Int.cast_add, Int.cast_one] at hy hx'
      rw [abs_le]
      have hstep : ((k : ℝ) + 1) / (2 : ℝ) ^ M - (k : ℝ) / (2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M := by
        field_simp [hpow_pos.ne']; ring
      have h1 : 1 / (2 : ℝ) ^ M ≤ 2 / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right (by norm_num) hpow_pos.le
      refine ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hdisc_g (fun x ↦ x), hsplit_g (fun x ↦ x) hint1]
      have hdiff_eq :
          ((∑ k ∈ ks, ((ν (S ∩ cell k)).toReal * y0 k +
            (ν ((I \ S) ∩ cell k)).toReal * y1 k)) + (ν Iᶜ).toReal * (-(M : ℝ) - 1)) -
          ((∑ k ∈ ks, ((∫ x in S ∩ cell k, x ∂ν) + (∫ x in (I \ S) ∩ cell k, x ∂ν))) +
            ∫ x in Iᶜ, x ∂ν) =
          (∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k - x) ∂ν) +
            (∫ x in (I \ S) ∩ cell k, (y1 k - x) ∂ν))) +
            (ν Iᶜ).toReal * (-(M : ℝ) - 1) - ∫ x in Iᶜ, x ∂ν := by
        rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib, add_sub_assoc]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hm1 : MeasurableSet (S ∩ cell k) := hS_meas.inter measurableSet_Ico
        have hm2 : MeasurableSet ((I \ S) ∩ cell k) :=
          (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico
        rw [integral_sub (integrableOn_const (hs := measure_ne_top ν _)) hint1.integrableOn,
          integral_sub (integrableOn_const (hs := measure_ne_top ν _)) hint1.integrableOn,
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
          Measure.real, Measure.real]
        ring
      rw [hdiff_eq]
      have hsum_le :
          |∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k - x) ∂ν) +
            (∫ x in (I \ S) ∩ cell k, (y1 k - x) ∂ν))| ≤
            2 / (2 : ℝ) ^ M := by
        calc |∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k - x) ∂ν) +
                (∫ x in (I \ S) ∩ cell k, (y1 k - x) ∂ν))|
            ≤ ∑ k ∈ ks, |(∫ x in S ∩ cell k, (y0 k - x) ∂ν) +
                (∫ x in (I \ S) ∩ cell k, (y1 k - x) ∂ν)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ ks, ((∫ x in S ∩ cell k, |y0 k - x| ∂ν) +
                (∫ x in (I \ S) ∩ cell k, |y1 k - x| ∂ν)) := by
              refine Finset.sum_le_sum fun k _ ↦ (abs_add_le _ _).trans ?_
              exact add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
          _ ≤ ∑ k ∈ ks, ((ν (S ∩ cell k)).toReal * (2 / (2 : ℝ) ^ M) +
                (ν ((I \ S) ∩ cell k)).toReal * (2 / (2 : ℝ) ^ M)) := by
              refine Finset.sum_le_sum fun k hk ↦ add_le_add ?_ ?_
              · have hm1 : MeasurableSet (S ∩ cell k) := hS_meas.inter measurableSet_Ico
                calc ∫ x in S ∩ cell k, |y0 k - x| ∂ν
                    ≤ ∫ _ in S ∩ cell k, (2 / (2 : ℝ) ^ M) ∂ν :=
                      setIntegral_mono_on
                        ((integrableOn_const (C := y0 k) (hs := measure_ne_top ν _)).sub
                          hint1.integrableOn).abs
                        (integrableOn_const (hs := measure_ne_top ν _)) hm1
                        (fun x hx ↦ hcell_dist0 k hk x hx)
                  _ = (ν (S ∩ cell k)).toReal * (2 / (2 : ℝ) ^ M) := by
                      rw [setIntegral_const, smul_eq_mul, Measure.real]
              · have hm2 : MeasurableSet ((I \ S) ∩ cell k) :=
                  (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico
                calc ∫ x in (I \ S) ∩ cell k, |y1 k - x| ∂ν
                    ≤ ∫ _ in (I \ S) ∩ cell k, (2 / (2 : ℝ) ^ M) ∂ν :=
                      setIntegral_mono_on
                        ((integrableOn_const (C := y1 k) (hs := measure_ne_top ν _)).sub
                          hint1.integrableOn).abs
                        (integrableOn_const (hs := measure_ne_top ν _)) hm2
                        (fun x hx ↦ hcell_dist1 k hk x hx)
                  _ = (ν ((I \ S) ∩ cell k)).toReal * (2 / (2 : ℝ) ^ M) := by
                      rw [setIntegral_const, smul_eq_mul, Measure.real]
          _ = (∑ k ∈ ks, ((ν (S ∩ cell k)).toReal + (ν ((I \ S) ∩ cell k)).toReal)) *
                (2 / (2 : ℝ) ^ M) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (ν I).toReal * (2 / (2 : ℝ) ^ M) := by rw [hsum_part ν]
          _ ≤ 1 * (2 / (2 : ℝ) ^ M) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle1 : ν I ≤ ν Set.univ := measure_mono (Set.subset_univ I)
              rw [measure_univ] at hle1
              exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
          _ = 2 / (2 : ℝ) ^ M := one_mul _
      have htail1 : |(ν Iᶜ).toReal * (-(M : ℝ) - 1)| ≤
          (M + 1 + |∫ x, x ∂ν|) * (ν Iᶜ).toReal := by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have habs_m : |-(M : ℝ) - 1| = (M : ℝ) + 1 := by
          rw [show -(M : ℝ) - 1 = -((M : ℝ) + 1) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        rw [habs_m]
        nlinarith [ENNReal.toReal_nonneg (a := ν Iᶜ), abs_nonneg (∫ x, x ∂ν)]
      have htail2 : |∫ x in Iᶜ, x ∂ν| ≤ ∫ x in Iᶜ, |x| ∂ν := abs_integral_le_integral_abs
      calc |(∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k - x) ∂ν) +
              (∫ x in (I \ S) ∩ cell k, (y1 k - x) ∂ν))) +
              (ν Iᶜ).toReal * (-(M : ℝ) - 1) - ∫ x in Iᶜ, x ∂ν|
          ≤ |∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k - x) ∂ν) +
              (∫ x in (I \ S) ∩ cell k, (y1 k - x) ∂ν))| +
            |(ν Iᶜ).toReal * (-(M : ℝ) - 1)| + |∫ x in Iᶜ, x ∂ν| := by
              rw [sub_eq_add_neg]
              have := abs_add_le
                ((∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k - x) ∂ν) +
                  (∫ x in (I \ S) ∩ cell k, (y1 k - x) ∂ν))) +
                  (ν Iᶜ).toReal * (-(M : ℝ) - 1)) (-∫ x in Iᶜ, x ∂ν)
              rw [abs_neg] at this
              linarith [abs_add_le
                (∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k - x) ∂ν) +
                  (∫ x in (I \ S) ∩ cell k, (y1 k - x) ∂ν)))
                ((ν Iᶜ).toReal * (-(M : ℝ) - 1))]
        _ ≤ 2 / (2 : ℝ) ^ M + (M + 1 + |∫ x, x ∂ν|) * (ν Iᶜ).toReal +
              ∫ x in Iᶜ, |x| ∂ν := by linarith
    · conv_lhs => rw [hdisc_g (fun x ↦ x ^ 2), hsplit_g (fun x ↦ x ^ 2) hint2]
      have hdiff_eq :
          ((∑ k ∈ ks, ((ν (S ∩ cell k)).toReal * y0 k ^ 2 +
            (ν ((I \ S) ∩ cell k)).toReal * y1 k ^ 2)) + (ν Iᶜ).toReal * (-(M : ℝ) - 1) ^ 2) -
          ((∑ k ∈ ks, ((∫ x in S ∩ cell k, x ^ 2 ∂ν) +
            (∫ x in (I \ S) ∩ cell k, x ^ 2 ∂ν))) + ∫ x in Iᶜ, x ^ 2 ∂ν) =
          (∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k ^ 2 - x ^ 2) ∂ν) +
            (∫ x in (I \ S) ∩ cell k, (y1 k ^ 2 - x ^ 2) ∂ν))) +
            (ν Iᶜ).toReal * (-(M : ℝ) - 1) ^ 2 - ∫ x in Iᶜ, x ^ 2 ∂ν := by
        rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib, add_sub_assoc]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hm1 : MeasurableSet (S ∩ cell k) := hS_meas.inter measurableSet_Ico
        have hm2 : MeasurableSet ((I \ S) ∩ cell k) :=
          (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico
        rw [integral_sub (integrableOn_const (hs := measure_ne_top ν _)) hint2.integrableOn,
          integral_sub (integrableOn_const (hs := measure_ne_top ν _)) hint2.integrableOn,
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
          Measure.real, Measure.real]
        ring
      rw [hdiff_eq]
      have hI_abs : ∀ z ∈ I, |z| ≤ (M : ℝ) := fun z hz ↦ abs_le.mpr ⟨hz.1, hz.2.le⟩
      have hsq_dist0 : ∀ k ∈ ks, ∀ x ∈ S ∩ cell k,
          |y0 k ^ 2 - x ^ 2| ≤ (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) := by
        intro k hk x hx
        have hyI : y0 k ∈ I := by
          rw [← hks_cover]; exact Set.mem_iUnion₂.mpr ⟨k, hk, hcell_y0_mem k hk⟩
        have hxI : x ∈ I := hx.1.1
        have hfac : |y0 k ^ 2 - x ^ 2| = |y0 k - x| * |y0 k + x| := by
          rw [← abs_mul]; congr 1; ring
        have hsum_b : |y0 k + x| ≤ 2 * (M : ℝ) + 1 := by
          calc |y0 k + x| ≤ |y0 k| + |x| := abs_add_le _ _
            _ ≤ (M : ℝ) + (M : ℝ) := add_le_add (hI_abs _ hyI) (hI_abs _ hxI)
            _ ≤ 2 * (M : ℝ) + 1 := by linarith
        rw [hfac]
        exact mul_le_mul (hcell_dist0 k hk x hx) hsum_b (abs_nonneg _) (by positivity)
      have hsq_dist1 : ∀ k ∈ ks, ∀ x ∈ (I \ S) ∩ cell k,
          |y1 k ^ 2 - x ^ 2| ≤ (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) := by
        intro k hk x hx
        have hyI : y1 k ∈ I := by
          rw [← hks_cover]; exact Set.mem_iUnion₂.mpr ⟨k, hk, hcell_y1_mem k hk⟩
        have hxI : x ∈ I := hx.1.1
        have hfac : |y1 k ^ 2 - x ^ 2| = |y1 k - x| * |y1 k + x| := by
          rw [← abs_mul]; congr 1; ring
        have hsum_b : |y1 k + x| ≤ 2 * (M : ℝ) + 1 := by
          calc |y1 k + x| ≤ |y1 k| + |x| := abs_add_le _ _
            _ ≤ (M : ℝ) + (M : ℝ) := add_le_add (hI_abs _ hyI) (hI_abs _ hxI)
            _ ≤ 2 * (M : ℝ) + 1 := by linarith
        rw [hfac]
        exact mul_le_mul (hcell_dist1 k hk x hx) hsum_b (abs_nonneg _) (by positivity)
      have hsum_le :
          |∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k ^ 2 - x ^ 2) ∂ν) +
            (∫ x in (I \ S) ∩ cell k, (y1 k ^ 2 - x ^ 2) ∂ν))| ≤
            (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) := by
        calc |∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k ^ 2 - x ^ 2) ∂ν) +
                (∫ x in (I \ S) ∩ cell k, (y1 k ^ 2 - x ^ 2) ∂ν))|
            ≤ ∑ k ∈ ks, |(∫ x in S ∩ cell k, (y0 k ^ 2 - x ^ 2) ∂ν) +
                (∫ x in (I \ S) ∩ cell k, (y1 k ^ 2 - x ^ 2) ∂ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ ks, ((∫ x in S ∩ cell k, |y0 k ^ 2 - x ^ 2| ∂ν) +
                (∫ x in (I \ S) ∩ cell k, |y1 k ^ 2 - x ^ 2| ∂ν)) := by
              refine Finset.sum_le_sum fun k _ ↦ (abs_add_le _ _).trans ?_
              exact add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
          _ ≤ ∑ k ∈ ks, ((ν (S ∩ cell k)).toReal * ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) +
                (ν ((I \ S) ∩ cell k)).toReal * ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun k hk ↦ add_le_add ?_ ?_
              · have hm1 : MeasurableSet (S ∩ cell k) := hS_meas.inter measurableSet_Ico
                calc ∫ x in S ∩ cell k, |y0 k ^ 2 - x ^ 2| ∂ν
                    ≤ ∫ _ in S ∩ cell k, ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) ∂ν :=
                      setIntegral_mono_on
                        ((integrable_const (y0 k ^ 2)).sub hint2).abs.integrableOn
                        (integrableOn_const (hs := measure_ne_top ν _)) hm1
                        (fun x hx ↦ hsq_dist0 k hk x hx)
                  _ = (ν (S ∩ cell k)).toReal * ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) := by
                      rw [setIntegral_const, smul_eq_mul, Measure.real]
              · have hm2 : MeasurableSet ((I \ S) ∩ cell k) :=
                  (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico
                calc ∫ x in (I \ S) ∩ cell k, |y1 k ^ 2 - x ^ 2| ∂ν
                    ≤ ∫ _ in (I \ S) ∩ cell k, ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) ∂ν :=
                      setIntegral_mono_on
                        ((integrable_const (y1 k ^ 2)).sub hint2).abs.integrableOn
                        (integrableOn_const (hs := measure_ne_top ν _)) hm2
                        (fun x hx ↦ hsq_dist1 k hk x hx)
                  _ = (ν ((I \ S) ∩ cell k)).toReal * ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) := by
                      rw [setIntegral_const, smul_eq_mul, Measure.real]
          _ = (∑ k ∈ ks, ((ν (S ∩ cell k)).toReal + (ν ((I \ S) ∩ cell k)).toReal)) *
                ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (ν I).toReal * ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) := by rw [hsum_part ν]
          _ ≤ 1 * ((2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle1 : ν I ≤ ν Set.univ := measure_mono (Set.subset_univ I)
              rw [measure_univ] at hle1
              exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
          _ = (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) := one_mul _
      have htail1 : |(ν Iᶜ).toReal * (-(M : ℝ) - 1) ^ 2| ≤
          ((M : ℝ) + 1) ^ 2 * (ν Iᶜ).toReal := by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          show (-(M : ℝ) - 1) ^ 2 = ((M : ℝ) + 1) ^ 2 by ring,
          abs_of_nonneg (sq_nonneg _), mul_comm]
      have htail2 : |∫ x in Iᶜ, x ^ 2 ∂ν| ≤ ∫ x in Iᶜ, x ^ 2 ∂ν :=
        (abs_integral_le_integral_abs).trans_eq
          (setIntegral_congr_fun measurableSet_Ico.compl fun x _ ↦ abs_of_nonneg (sq_nonneg x))
      calc |(∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k ^ 2 - x ^ 2) ∂ν) +
              (∫ x in (I \ S) ∩ cell k, (y1 k ^ 2 - x ^ 2) ∂ν))) +
              (ν Iᶜ).toReal * (-(M : ℝ) - 1) ^ 2 - ∫ x in Iᶜ, x ^ 2 ∂ν|
          ≤ |∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k ^ 2 - x ^ 2) ∂ν) +
              (∫ x in (I \ S) ∩ cell k, (y1 k ^ 2 - x ^ 2) ∂ν))| +
            |(ν Iᶜ).toReal * (-(M : ℝ) - 1) ^ 2| + |∫ x in Iᶜ, x ^ 2 ∂ν| := by
              rw [sub_eq_add_neg]
              have := abs_add_le
                ((∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k ^ 2 - x ^ 2) ∂ν) +
                  (∫ x in (I \ S) ∩ cell k, (y1 k ^ 2 - x ^ 2) ∂ν))) +
                  (ν Iᶜ).toReal * (-(M : ℝ) - 1) ^ 2) (-∫ x in Iᶜ, x ^ 2 ∂ν)
              rw [abs_neg] at this
              linarith [abs_add_le
                (∑ k ∈ ks, ((∫ x in S ∩ cell k, (y0 k ^ 2 - x ^ 2) ∂ν) +
                  (∫ x in (I \ S) ∩ cell k, (y1 k ^ 2 - x ^ 2) ∂ν)))
                ((ν Iᶜ).toReal * (-(M : ℝ) - 1) ^ 2)]
        _ ≤ (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) +
              ((M : ℝ) + 1) ^ 2 * (ν Iᶜ).toReal +
              ∫ x in Iᶜ, x ^ 2 ∂ν := by linarith
  have hmP_bd := hmom_bound P hP wp0 rfl
  have hmQ_bd := hmom_bound Q hQ wq0 rfl
  dsimp only at hmP_bd hmQ_bd
  rw [← happ1] at hmP_bd
  rw [← happ2] at hmQ_bd
  refine ⟨nPts, xs, wp, wq, hwp_nn, hwp_sum, hwq_nn, hwq_sum, happ1, happ2, ?_, ?_, ?_, ?_,
    hmP_bd.1, hmQ_bd.1, hmP_bd.2, hmQ_bd.2⟩
  · intro i
    refine ⟨?_, ?_⟩
    · simp only [xs, Fin.snoc_castSucc]; dsimp [xs0]; split_ifs with h
      · change y0 _ ∈ I
        rw [← hks_cover]
        exact Set.mem_iUnion₂.mpr ⟨_, (e.symm ⟨i.1, h⟩).2, hcell_y0_mem _ (e.symm ⟨i.1, h⟩).2⟩
      · change y1 _ ∈ I
        rw [← hks_cover]
        exact Set.mem_iUnion₂.mpr
          ⟨_, (e.symm ⟨i.1 - ks.card, by omega⟩).2,
            hcell_y1_mem _ (e.symm ⟨i.1 - ks.card, by omega⟩).2⟩
    · simp only [wp, wq, Fin.snoc_castSucc]; dsimp [wp0, wq0]; split_ifs
      · exact (add_le_add
          (ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono Set.inter_subset_left).trans
              ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)))
          (ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono Set.inter_subset_left).trans
              ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)))).trans_eq
          (by rw [ENNReal.toReal_one]; norm_num)
      · exact (add_le_add
          (ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono Set.inter_subset_left).trans
              ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)))
          (ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono Set.inter_subset_left).trans
              ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)))).trans_eq
          (by rw [ENNReal.toReal_one]; norm_num)
  · simp [xs]
  · simp [wp, I]
  · simp [wq, I]

private lemma tendsto_firstMoment_err_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    Tendsto (fun M : ℕ ↦
      2 / (2 : ℝ) ^ M + ((M : ℝ) + 1 + |∫ x, x ∂ν|) * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal +
        ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν) atTop (𝓝 0) := by
  have hpow : Tendsto (fun M : ℕ ↦ 2 / (2 : ℝ) ^ M) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).const_mul 2
  have htail_m : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1 + |∫ x, x ∂ν|) *
      (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal) atTop (𝓝 0) := by
    have h1 := tendsto_setIntegral_Ico_compl_zero (ν := ν)
      (integrable_const (|∫ x, x ∂ν| + 1))
    have h2 : Tendsto (fun M : ℕ ↦ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν) atTop (𝓝 0) := by
      simpa only [id_eq] using tendsto_setIntegral_Ico_compl_zero (ν := ν)
        (hν.integrable one_le_two).abs
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (fun M ↦ ?_) hsum
    have hle_int : (M : ℝ) * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal ≤
        ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν := by
      calc (M : ℝ) * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal
          = ∫ _ in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, (M : ℝ) ∂ν := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        _ ≤ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
                (hν.integrable one_le_two).abs.integrableOn measurableSet_Ico.compl
                (fun x hx ↦ ?_)
              rw [mem_compl_iff, Set.mem_Ico, not_and_or, not_le, not_lt] at hx
              rcases hx with hlt | hge
              · rw [abs_of_neg (by linarith)]; linarith
              · exact hge.trans (le_abs_self x)
    have hconst_eq : (|∫ x, x ∂ν| + 1) * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal =
        ∫ _ in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, (|∫ x, x ∂ν| + 1) ∂ν := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    linarith
  have htail_abs : Tendsto (fun M : ℕ ↦ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν) atTop (𝓝 0) :=
    tendsto_setIntegral_Ico_compl_zero (ν := ν) (hν.integrable one_le_two).abs
  simpa using (hpow.add htail_m).add htail_abs

private lemma tendsto_secondMoment_err_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    Tendsto (fun M : ℕ ↦
      (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1) +
        ((M : ℝ) + 1) ^ 2 * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal +
        ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, x ^ 2 ∂ν) atTop (𝓝 0) := by
  have hlin_pow : Tendsto (fun M : ℕ ↦ (2 / (2 : ℝ) ^ M) * (2 * (M : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).const_mul 4
    have h2 :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).const_mul 2
    have hsum := h1.add h2
    rw [mul_zero, mul_zero, add_zero] at hsum
    refine squeeze_zero (fun _ ↦ by positivity) (fun M ↦ ?_) hsum
    simp only [pow_one, div_eq_mul_inv, Function.comp_apply]
    linarith
  have htail_sq : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) ^ 2 *
      (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal) atTop (𝓝 0) := by
    have h1 := tendsto_setIntegral_Ico_compl_zero (ν := ν) (integrable_const (1 : ℝ))
    have h2 : Tendsto (fun M : ℕ ↦ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν) atTop (𝓝 0) := by
      simpa only [id_eq] using tendsto_setIntegral_Ico_compl_zero (ν := ν)
        (hν.integrable one_le_two).abs
    have h3 : Tendsto (fun M : ℕ ↦ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, x ^ 2 ∂ν) atTop (𝓝 0) := by
      simpa only [id_eq, Pi.pow_apply] using
        tendsto_setIntegral_Ico_compl_zero (ν := ν) hν.integrable_sq
    have hsum := (h3.add (h2.const_mul 2)).add h1
    rw [mul_zero, add_zero, add_zero] at hsum
    refine squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
      (fun M ↦ ?_) hsum
    have hle_int : ((M : ℝ) ^ 2 + 2 * (M : ℝ) + 1) * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal ≤
        (∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, x ^ 2 ∂ν) +
        2 * (∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν) +
        ∫ _ in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, (1 : ℝ) ∂ν := by
      have h1' : (M : ℝ) ^ 2 * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal ≤
          ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, x ^ 2 ∂ν := by
        calc (M : ℝ) ^ 2 * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal
            = ∫ _ in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, (M : ℝ) ^ 2 ∂ν := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, x ^ 2 ∂ν := by
                refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
                  hν.integrable_sq.integrableOn measurableSet_Ico.compl (fun x hx ↦ ?_)
                rw [mem_compl_iff, Set.mem_Ico, not_and_or, not_le, not_lt] at hx
                rcases hx with hlt | hge
                · nlinarith [Nat.cast_nonneg (α := ℝ) M]
                · nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have h2' : (M : ℝ) * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal ≤
          ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν := by
        calc (M : ℝ) * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal
            = ∫ _ in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, (M : ℝ) ∂ν := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, |x| ∂ν := by
                refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
                  (hν.integrable one_le_two).abs.integrableOn measurableSet_Ico.compl
                  (fun x hx ↦ ?_)
                rw [mem_compl_iff, Set.mem_Ico, not_and_or, not_le, not_lt] at hx
                rcases hx with hlt | hge
                · rw [abs_of_neg (by linarith)]; linarith
                · exact hge.trans (le_abs_self x)
      have h3' : (1 : ℝ) * (ν (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal =
          ∫ _ in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, (1 : ℝ) ∂ν := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      linarith
    linarith [show ((M : ℝ) + 1) ^ 2 = (M : ℝ) ^ 2 + 2 * (M : ℝ) + 1 by ring]
  have htail_x2 : Tendsto (fun M : ℕ ↦ ∫ x in (Ico (-(M : ℝ)) (M : ℝ))ᶜ, x ^ 2 ∂ν) atTop (𝓝 0) :=
    tendsto_setIntegral_Ico_compl_zero (ν := ν) hν.integrable_sq
  simpa using (hlin_pow.add htail_sq).add htail_x2

/-- As `M → ∞` with `δ_M = 1 / 2^(M+2)`, `dyadicGridProbDiscretization P Q M δ_M` yields a
sequence of finite discrete probability measure pairs whose total variation distance, means, and
standard deviations converge to those of `(P, Q)` (Section 3.2, lines 489–504). -/
theorem dyadicGridProbDiscretization_tendsto {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    let δ : ℕ → ℝ := fun M ↦ 1 / (2 : ℝ) ^ (M + 2)
    let approx : ℕ → Measure ℝ × Measure ℝ := fun M ↦ dyadicGridProbDiscretization P Q M (δ M)
    (∀ M : ℕ, 1 ≤ M → ∃ n : ℕ, (approx M) ∈ discretePairSet n) ∧
    Tendsto (fun M ↦ probTvDist (approx M).1 (approx M).2) atTop (𝓝 (probTvDist P Q)) ∧
    Tendsto (fun M ↦ ∫ x, x ∂(approx M).1) atTop (𝓝 (∫ x, x ∂P)) ∧
    Tendsto (fun M ↦ ∫ y, y ∂(approx M).2) atTop (𝓝 (∫ y, y ∂Q)) ∧
    Tendsto (fun M ↦ √Var[id; (approx M).1]) atTop (𝓝 √Var[id; P]) ∧
    Tendsto (fun M ↦ √Var[id; (approx M).2]) atTop (𝓝 √Var[id; Q]) := by
  intro δ approx
  have hδ_pos (M : ℕ) : 0 < δ M := by dsimp [δ]; positivity
  have hδ_lt (M : ℕ) : δ M < 1 / (2 : ℝ) ^ (M + 1) := by
    dsimp [δ]
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    have h2 : (2 : ℝ) ^ (M + 2) = 2 * (2 : ℝ) ^ (M + 1) := by ring
    have hp : (0 : ℝ) < (2 : ℝ) ^ (M + 1) := by positivity
    linarith
  have hx1_lim : Tendsto (fun M : ℕ ↦ ∫ x, x ∂(approx M).1) atTop (𝓝 (∫ x, x ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) (tendsto_firstMoment_err_bound hP)
    rw [Real.norm_eq_abs]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ :=
      dyadicGridProbDiscretization_repr hP hQ M
    exact h1
  have hy1_lim : Tendsto (fun M : ℕ ↦ ∫ y, y ∂(approx M).2) atTop (𝓝 (∫ y, y ∂Q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) (tendsto_firstMoment_err_bound hQ)
    rw [Real.norm_eq_abs]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2, _⟩ :=
      dyadicGridProbDiscretization_repr hP hQ M
    exact h2
  have hx2_lim : Tendsto (fun M : ℕ ↦ ∫ x, x ^ 2 ∂(approx M).1) atTop (𝓝 (∫ x, x ^ 2 ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) (tendsto_secondMoment_err_bound hP)
    rw [Real.norm_eq_abs]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h3, _⟩ :=
      dyadicGridProbDiscretization_repr hP hQ M
    exact h3
  have hy2_lim : Tendsto (fun M : ℕ ↦ ∫ y, y ^ 2 ∂(approx M).2) atTop (𝓝 (∫ y, y ^ 2 ∂Q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) (tendsto_secondMoment_err_bound hQ)
    rw [Real.norm_eq_abs]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h4⟩ :=
      dyadicGridProbDiscretization_repr hP hQ M
    exact h4
  refine ⟨fun M _ ↦ ?_, ?_, hx1_lim, hy1_lim, ?_, ?_⟩
  · obtain ⟨nPts, xs, wp, wq, hwp_nn, hwp_sum, hwq_nn, hwq_sum, happ1, happ2, _⟩ :=
      dyadicGridProbDiscretization_repr hP hQ M
    exact ⟨nPts + 1, mem_discretePairSet_iff.mpr
      ⟨xs, wp, wq, hwp_nn, hwp_sum, hwq_nn, hwq_sum, happ1, happ2⟩⟩
  · have htail_PQ :
        Tendsto (fun M : ℕ ↦ ((P + Q) (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal) atTop (𝓝 0) := by
      have h1 := tendsto_setIntegral_Ico_compl_zero (ν := P) (integrable_const (1 : ℝ))
      have h2 := tendsto_setIntegral_Ico_compl_zero (ν := Q) (integrable_const (1 : ℝ))
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr fun M ↦ ?_
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, add_apply,
        ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top Q _)]
    have htv_err : ∀ M ≥ 1, |probTvDist (approx M).1 (approx M).2 - probTvDist P Q| ≤
        (3 / 2 : ℝ) * ((P + Q) (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal := by
      intro M _
      let d := dyadicGridDiscretization P Q M (δ M)
      obtain ⟨_, xs, wp, wq, hwp_nn, hwp_sum, hwq_nn, hwq_sum, happ1, happ2, _⟩ :=
        dyadicGridProbDiscretization_repr hP hQ M
      have : IsProbabilityMeasure (approx M).1 := by
        rw [happ1]; exact isProbabilityMeasure_finiteAtomicMeasure xs hwp_nn hwp_sum
      have : IsProbabilityMeasure (approx M).2 := by
        rw [happ2]; exact isProbabilityMeasure_finiteAtomicMeasure xs hwq_nn hwq_sum
      have hd1_add :
          (approx M).1 = d.1 + P (Ico (-(M : ℝ)) (M : ℝ))ᶜ • Measure.dirac (-(M : ℝ) - 1) :=
        rfl
      have hd2_add :
          (approx M).2 = d.2 + Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ • Measure.dirac (-(M : ℝ) - 1) :=
        rfl
      have : IsFiniteMeasure d.1 :=
        ⟨lt_of_le_of_lt (by rw [hd1_add]; exact le_self_add) (measure_lt_top (approx M).1 _)⟩
      have : IsFiniteMeasure d.2 :=
        ⟨lt_of_le_of_lt (by rw [hd2_add]; exact le_self_add) (measure_lt_top (approx M).2 _)⟩
      have : IsFiniteMeasure (P (Ico (-(M : ℝ)) (M : ℝ))ᶜ • Measure.dirac (-(M : ℝ) - 1)) :=
        ⟨by simp⟩
      have : IsFiniteMeasure (Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ • Measure.dirac (-(M : ℝ) - 1)) :=
        ⟨by simp⟩
      have herr1 : |probTvDist P Q - probTvDist d.1 d.2| ≤
          1 / 2 * ((P + Q) (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal :=
        dyadicGridDiscretization_tv_error_le (P := P) (Q := Q) (hδ_pos M) (hδ_lt M)
      have hdiff1 :
          |probTvDist (approx M).1 d.1| ≤ (P (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal := by
        have hle_etv :
            MeasureTheory.etvDist (approx M).1 d.1 ≤ P (Ico (-(M : ℝ)) (M : ℝ))ᶜ + 0 := by
          rw [hd1_add]
          refine MeasureTheory.etvDist_le_of_forall_le_add (fun E _ ↦ ?_) (fun E _ ↦ ?_)
          · simp only [add_apply, smul_apply, smul_eq_mul]
            exact add_le_add_right
              (mul_le_of_le_one_right' (prob_le_one (μ := Measure.dirac (-(M : ℝ) - 1)))) _
          · simp only [add_apply, add_zero]
            exact le_self_add
        rw [add_zero] at hle_etv
        have hle_tv :
            MeasureTheory.tvDist (approx M).1 d.1 ≤ (P (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal :=
          ENNReal.toReal_mono (measure_ne_top P _) hle_etv
        rw [abs_of_nonneg (probTvDist_nonneg _ _), probTvDist_def]
        linarith [ENNReal.toReal_nonneg (a := P (Ico (-(M : ℝ)) (M : ℝ))ᶜ)]
      have hdiff2 :
          |probTvDist (approx M).2 d.2| ≤ (Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal := by
        have hle_etv :
            MeasureTheory.etvDist (approx M).2 d.2 ≤ Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ + 0 := by
          rw [hd2_add]
          refine MeasureTheory.etvDist_le_of_forall_le_add (fun E _ ↦ ?_) (fun E _ ↦ ?_)
          · simp only [add_apply, smul_apply, smul_eq_mul]
            exact add_le_add_right
              (mul_le_of_le_one_right' (prob_le_one (μ := Measure.dirac (-(M : ℝ) - 1)))) _
          · simp only [add_apply, add_zero]
            exact le_self_add
        rw [add_zero] at hle_etv
        have hle_tv :
            MeasureTheory.tvDist (approx M).2 d.2 ≤ (Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal :=
          ENNReal.toReal_mono (measure_ne_top Q _) hle_etv
        rw [abs_of_nonneg (probTvDist_nonneg _ _), probTvDist_def]
        linarith [ENNReal.toReal_nonneg (a := Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ)]
      have htri1 := probTvDist_triangle (approx M).1 d.1 d.2
      have htri2 := probTvDist_triangle (approx M).1 d.2 (approx M).2
      rw [probTvDist_comm d.2 (approx M).2] at htri2
      have htri3 := probTvDist_triangle d.1 (approx M).1 (approx M).2
      rw [probTvDist_comm d.1 (approx M).1] at htri3
      have htri4 := probTvDist_triangle d.1 (approx M).2 d.2
      have hsum_PQ : (P (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal + (Q (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal =
          ((P + Q) (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal := by
        rw [add_apply, ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top Q _)]
      rw [abs_le] at herr1 hdiff1 hdiff2 ⊢
      refine ⟨by linarith, by linarith⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
      (by simpa using htail_PQ.const_mul (3 / 2 : ℝ))
    rw [Real.norm_eq_abs]
    exact htv_err M hM
  · have hvar_lim : Tendsto (fun M : ℕ ↦ Var[id; (approx M).1]) atTop (𝓝 Var[id; P]) := by
      have hsub := hx2_lim.sub (hx1_lim.pow 2)
      have hvarP : Var[id; P] = ∫ x, x ^ 2 ∂P - (∫ x, x ∂P) ^ 2 := variance_eq_sub hP
      rw [← hvarP] at hsub
      refine hsub.congr fun M ↦ ?_
      obtain ⟨_, xs, wp, _, hwp_nn, hwp_sum, _, _, happ1, _⟩ :=
        dyadicGridProbDiscretization_repr hP hQ M
      have : IsProbabilityMeasure (approx M).1 := by
        rw [happ1]; exact isProbabilityMeasure_finiteAtomicMeasure xs hwp_nn hwp_sum
      have h2 : MemLp id 2 (approx M).1 := by
        rw [happ1]; exact memLp_finiteAtomicMeasure wp xs id 2
      rw [variance_eq_sub h2]
      rfl
    exact hvar_lim.sqrt
  · have hvar_lim : Tendsto (fun M : ℕ ↦ Var[id; (approx M).2]) atTop (𝓝 Var[id; Q]) := by
      have hsub := hy2_lim.sub (hy1_lim.pow 2)
      have hvarQ : Var[id; Q] = ∫ y, y ^ 2 ∂Q - (∫ y, y ∂Q) ^ 2 := variance_eq_sub hQ
      rw [← hvarQ] at hsub
      refine hsub.congr fun M ↦ ?_
      obtain ⟨_, xs, _, wq, _, _, hwq_nn, hwq_sum, _, happ2, _⟩ :=
        dyadicGridProbDiscretization_repr hP hQ M
      have : IsProbabilityMeasure (approx M).2 := by
        rw [happ2]; exact isProbabilityMeasure_finiteAtomicMeasure xs hwq_nn hwq_sum
      have h2 : MemLp id 2 (approx M).2 := by
        rw [happ2]; exact memLp_finiteAtomicMeasure wq xs id 2
      rw [variance_eq_sub h2]
      rfl
    exact hvar_lim.sqrt

end Papers.arxiv_2212_05820

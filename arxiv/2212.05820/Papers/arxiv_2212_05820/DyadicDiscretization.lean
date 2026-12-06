module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.DiscreteLimitApproximation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Dyadic Grid Partition and Total Variation Error Bound (Section 3.2)

This module formalizes the uniform dyadic grid discretization `(P_d, Q_d)` on `[-M, M)`
(unnumbered dyadic display, lines 489–504 of Tomohiro Nishiyama, *"Lower Bounds for the Total
Variation Distance Given Means and Variances of Distributions"*, `arXiv:2212.05820v2`) and its
total variation error estimate:

1. `dyadicGridDiscretization`: partitions `[-M, M)` into `2 M · 2^M` dyadic subintervals
   `[k / 2^M, (k + 1) / 2^M)` and splits each cell across `S = {x ∈ [-M, M) | p(x) > q(x)}`.
2. `dyadicGridDiscretization_tv_error_le`: proves
   `|probTvDist P Q - probTvDist Pd Qd| ≤ 1 / 2 * ((P + Q) (Ico (-M) M)ᶜ).toReal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Helper Lemma for Finite Disjoint Unions -/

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

/-! ### Dyadic Grid Discretization on `[-M, M)` (Lines 489–504) -/

/-- Explicit dyadic grid discretization `(P_d, Q_d)` on `[-M, M)` with mesh `2^{-M}`
and shift `δ ∈ (0, 2^{-(M+1)})` (unnumbered dyadic display, lines 496–503 of `arXiv:2212.05820v2`),
splitting each cell `[k / 2^M, (k + 1) / 2^M)` across `S = {x ∈ [-M, M) | (dP/dμ)(x) > (dQ/dμ)(x)}`
where `μ = P + Q`. -/
@[nolint defsWithUnderscore]
def dyadicGridDiscretization (P Q : Measure ℝ) (M : ℕ) (δ : ℝ) :
    Measure ℝ × Measure ℝ :=
  let μ : Measure ℝ := P + Q
  let p : ℝ → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let q : ℝ → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  let S : Set ℝ := {x ∈ Ico (-(M : ℝ)) (M : ℝ) | q x < p x}
  let cell (k : ℤ) : Set ℝ := Ico ((k : ℝ) / (2 : ℝ) ^ M) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M)
  let y0 (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ (M + 1)
  let y1 (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ (M + 1) + δ
  let ks : Finset ℤ := Finset.Ico (-(M : ℤ) * (2 : ℤ) ^ M) ((M : ℤ) * (2 : ℤ) ^ M)
  let Pd : Measure ℝ := ∑ k ∈ ks,
    (P (S ∩ cell k) • Measure.dirac (y0 k) +
     P ((Ico (-(M : ℝ)) (M : ℝ) \ S) ∩ cell k) • Measure.dirac (y1 k))
  let Qd : Measure ℝ := ∑ k ∈ ks,
    (Q (S ∩ cell k) • Measure.dirac (y0 k) +
     Q ((Ico (-(M : ℝ)) (M : ℝ) \ S) ∩ cell k) • Measure.dirac (y1 k))
  (Pd, Qd)

/-- Definitional equation for `dyadicGridDiscretization`. -/
theorem dyadicGridDiscretization_def (P Q : Measure ℝ) (M : ℕ) (δ : ℝ) :
    dyadicGridDiscretization P Q M δ =
      let μ : Measure ℝ := P + Q
      let p : ℝ → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
      let q : ℝ → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
      let S : Set ℝ := {x ∈ Ico (-(M : ℝ)) (M : ℝ) | q x < p x}
      let cell (k : ℤ) : Set ℝ := Ico ((k : ℝ) / (2 : ℝ) ^ M) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M)
      let y0 (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ (M + 1)
      let y1 (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ (M + 1) + δ
      let ks : Finset ℤ := Finset.Ico (-(M : ℤ) * (2 : ℤ) ^ M) ((M : ℤ) * (2 : ℤ) ^ M)
      (∑ k ∈ ks,
        (P (S ∩ cell k) • Measure.dirac (y0 k) +
         P ((Ico (-(M : ℝ)) (M : ℝ) \ S) ∩ cell k) • Measure.dirac (y1 k)),
       ∑ k ∈ ks,
        (Q (S ∩ cell k) • Measure.dirac (y0 k) +
         Q ((Ico (-(M : ℝ)) (M : ℝ) \ S) ∩ cell k) • Measure.dirac (y1 k))) := by rfl

/-- On `[-M, M)`, the signed cell masses of `dyadicGridDiscretization P Q M δ` preserve the
total variation integral `1 / 2 * ∫ x in Ico (-M) M, |p x - q x| ∂(P + Q)` without sign
cancellation, so `|probTvDist P Q - probTvDist Pd Qd| ≤ 1 / 2 * ((P + Q) (Ico (-M) M)ᶜ).toReal`
(lines 503–504). -/
theorem dyadicGridDiscretization_tv_error_le {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {M : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / (2 : ℝ) ^ (M + 1)) :
    let d := dyadicGridDiscretization P Q M δ
    |probTvDist P Q - probTvDist d.1 d.2| ≤
      1 / 2 * ((P + Q) (Ico (-(M : ℝ)) (M : ℝ))ᶜ).toReal := by
  intro d
  let μ : Measure ℝ := P + Q
  have hP_ac : P ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hμs ↦
    nonpos_iff_eq_zero.mp (hμs ▸ le_self_add)
  have hQ_ac : Q ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hμs ↦
    nonpos_iff_eq_zero.mp (hμs ▸ le_add_self)
  have hP_fin : IsFiniteMeasure P := inferInstance
  have hQ_fin : IsFiniteMeasure Q := inferInstance
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  let p : ℝ → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let q : ℝ → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  let I : Set ℝ := Ico (-(M : ℝ)) (M : ℝ)
  let S : Set ℝ := {x ∈ I | q x < p x}
  let cell (k : ℤ) : Set ℝ := Ico ((k : ℝ) / (2 : ℝ) ^ M) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M)
  let y0 (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ (M + 1)
  let y1 (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ (M + 1) + δ
  let ks : Finset ℤ := Finset.Ico (-(M : ℤ) * (2 : ℤ) ^ M) ((M : ℤ) * (2 : ℤ) ^ M)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hy_inj : ∀ k1 ∈ ks, ∀ k2 ∈ ks,
      y0 k1 ≠ y1 k2 ∧ (y0 k1 = y0 k2 → k1 = k2) ∧ (y1 k1 = y1 k2 → k1 = k2) := by
    intro k1 _ k2 _
    have hdiff_y0 (a b : ℤ) (h : y0 a = y0 b) : a = b := by
      dsimp [y0] at h
      have h1 : (a : ℝ) / (2 : ℝ) ^ M = (b : ℝ) / (2 : ℝ) ^ M := by linarith
      have h2 : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hpow_pos.ne').mp h1
      exact Int.cast_injective h2
    refine ⟨fun h ↦ ?_, hdiff_y0 k1 k2, fun h ↦ ?_⟩
    · dsimp [y0, y1] at h
      have h1 : ((k1 - k2 : ℤ) : ℝ) = δ * (2 : ℝ) ^ M := by
        rw [Int.cast_sub]
        have h2 : ((k1 : ℝ) - (k2 : ℝ)) / (2 : ℝ) ^ M = δ := by
          have : (k1 : ℝ) / (2 : ℝ) ^ M - (k2 : ℝ) / (2 : ℝ) ^ M = δ := by linarith
          rwa [← sub_div] at this
        exact (div_eq_iff hpow_pos.ne').mp h2
      have hlt1 : (0 : ℝ) < δ * (2 : ℝ) ^ M := mul_pos hδ_pos hpow_pos
      have hlt2 : δ * (2 : ℝ) ^ M < 1 := by
        have h2M1 : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by ring
        rw [h2M1] at hδ_lt
        have : δ * (2 * (2 : ℝ) ^ M) < 1 := (lt_div_iff₀ (by positivity)).mp hδ_lt
        linarith
      rw [← h1] at hlt1 hlt2
      have hk_pos : (0 : ℤ) < k1 - k2 := Int.cast_pos.mp hlt1
      have hk_lt : k1 - k2 < (1 : ℤ) := Int.cast_lt.mp (by simpa using hlt2)
      omega
    · dsimp [y1] at h
      exact hdiff_y0 k1 k2 (by dsimp [y0]; linarith)
  have hp_meas : Measurable p := (P.measurable_rnDeriv μ).ennreal_toReal
  have hq_meas : Measurable q := (Q.measurable_rnDeriv μ).ennreal_toReal
  have hS_meas : MeasurableSet S :=
    measurableSet_Ico.inter (measurableSet_lt hq_meas hp_meas)
  have hP_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hQ_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hPw : μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) = P := by
    have hae : (fun x ↦ ENNReal.ofReal (p x)) =ᵐ[μ] P.rnDeriv μ := by
      filter_upwards [P.rnDeriv_ne_top μ] with x hx
      exact ENNReal.ofReal_toReal hx
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq P μ hP_ac]
  have hQw : μ.withDensity (fun x ↦ ENNReal.ofReal (q x)) = Q := by
    have hae : (fun x ↦ ENNReal.ofReal (q x)) =ᵐ[μ] Q.rnDeriv μ := by
      filter_upwards [Q.rnDeriv_ne_top μ] with x hx
      exact ENNReal.ofReal_toReal hx
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq Q μ hQ_ac]
  have hP_set (E : Set ℝ) (hE : MeasurableSet E) :
      (P E).toReal = ∫ x in E, p x ∂μ := by
    rw [← hPw, withDensity_apply _ hE,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hp_meas.aestronglyMeasurable]
  have hQ_set (E : Set ℝ) (hE : MeasurableSet E) :
      (Q E).toReal = ∫ x in E, q x ∂μ := by
    rw [← hQw, withDensity_apply _ hE,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hq_meas.aestronglyMeasurable]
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
        have hfl : (-(M : ℤ) * (2 : ℤ) ^ M) ≤ k := by
          rw [Int.le_floor]; exact_mod_cast hle
        exact hfl
      · have hlt : x * (2 : ℝ) ^ M < (M : ℝ) * (2 : ℝ) ^ M :=
          mul_lt_mul_of_pos_right hx2 hpow_pos
        have hfl : k < (M : ℤ) * (2 : ℤ) ^ M := by
          rw [Int.floor_lt]; exact_mod_cast hlt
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
  let nPts : ℕ := 2 * ks.card
  let e := ks.equivFin
  let xs : Fin nPts → ℝ := fun idx ↦
    if h : idx.1 < ks.card then y0 (e.symm ⟨idx.1, h⟩).1
    else y1 (e.symm ⟨idx.1 - ks.card, by omega⟩).1
  let wp : Fin nPts → ℝ := fun idx ↦
    if h : idx.1 < ks.card then (P (S ∩ cell (e.symm ⟨idx.1, h⟩).1)).toReal
    else (P ((I \ S) ∩ cell (e.symm ⟨idx.1 - ks.card, by omega⟩).1)).toReal
  let wq : Fin nPts → ℝ := fun idx ↦
    if h : idx.1 < ks.card then (Q (S ∩ cell (e.symm ⟨idx.1, h⟩).1)).toReal
    else (Q ((I \ S) ∩ cell (e.symm ⟨idx.1 - ks.card, by omega⟩).1)).toReal
  have hxs_inj : Function.Injective xs := by
    intro a b hab
    dsimp [xs] at hab
    split_ifs at hab with ha hb hb
    · have hk := (hy_inj _ (e.symm ⟨a.1, ha⟩).2 _ (e.symm ⟨b.1, hb⟩).2).2.1 hab
      have hsub : (⟨a.1, ha⟩ : Fin ks.card) = ⟨b.1, hb⟩ := e.symm.injective (Subtype.ext hk)
      exact Fin.ext (Fin.mk.inj hsub)
    · exact False.elim ((hy_inj _ (e.symm ⟨a.1, ha⟩).2 _
        (e.symm ⟨b.1 - ks.card, by omega⟩).2).1 hab)
    · exact False.elim ((hy_inj _ (e.symm ⟨b.1, hb⟩).2 _
        (e.symm ⟨a.1 - ks.card, by omega⟩).2).1 hab.symm)
    · have hk := (hy_inj _ (e.symm ⟨a.1 - ks.card, by omega⟩).2 _
        (e.symm ⟨b.1 - ks.card, by omega⟩).2).2.2 hab
      have hsub : (⟨a.1 - ks.card, by omega⟩ : Fin ks.card) = ⟨b.1 - ks.card, by omega⟩ :=
        e.symm.injective (Subtype.ext hk)
      have heq := Fin.mk.inj hsub
      exact Fin.ext (by omega)
  have hwp_nn : ∀ idx, 0 ≤ wp idx := fun idx ↦ by
    dsimp [wp]; split_ifs <;> exact ENNReal.toReal_nonneg
  have hwq_nn : ∀ idx, 0 ≤ wq idx := fun idx ↦ by
    dsimp [wq]; split_ifs <;> exact ENNReal.toReal_nonneg
  have h2_card : ks.card + ks.card = nPts := by dsimp [nPts]; omega
  let e2 : Fin (ks.card + ks.card) ≃ Fin nPts := finCongr h2_card
  have hsum_split_real (f : Fin nPts → ℝ) :
      (∑ idx : Fin nPts, f idx) =
        (∑ j : Fin ks.card, f ⟨j.1, by omega⟩) +
        (∑ j : Fin ks.card, f ⟨ks.card + j.1, by omega⟩) := by
    rw [← Equiv.sum_comp e2 f, Fin.sum_univ_add]
    rfl
  have hsum_split_meas (f : Fin nPts → Measure ℝ) :
      (∑ idx : Fin nPts, f idx) =
        (∑ j : Fin ks.card, f ⟨j.1, by omega⟩) +
        (∑ j : Fin ks.card, f ⟨ks.card + j.1, by omega⟩) := by
    rw [← Equiv.sum_comp e2 f, Fin.sum_univ_add]
    rfl
  have hd1_eq : d.1 = finiteAtomicMeasure wp xs := by
    rw [finiteAtomicMeasure_def, hsum_split_meas]
    have h1 : (∑ j : Fin ks.card,
        ENNReal.ofReal (wp ⟨j.1, by omega⟩) • Measure.dirac (xs ⟨j.1, by omega⟩)) =
        ∑ k ∈ ks, P (S ∩ cell k) • Measure.dirac (y0 k) := by
      have hcongr : (∑ j : Fin ks.card,
          ENNReal.ofReal (wp ⟨j.1, by omega⟩) • Measure.dirac (xs ⟨j.1, by omega⟩)) =
          ∑ j : Fin ks.card, P (S ∩ cell (e.symm j).1) • Measure.dirac (y0 (e.symm j).1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [xs, wp]
        simp only [j.2, ↓reduceDIte, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hcongr, Equiv.sum_comp e.symm (fun k : ks ↦ P (S ∩ cell k.1) • Measure.dirac (y0 k.1)),
        Finset.sum_coe_sort ks (fun k ↦ P (S ∩ cell k) • Measure.dirac (y0 k))]
    have h2 : (∑ j : Fin ks.card,
        ENNReal.ofReal (wp ⟨ks.card + j.1, by omega⟩) •
          Measure.dirac (xs ⟨ks.card + j.1, by omega⟩)) =
        ∑ k ∈ ks, P ((I \ S) ∩ cell k) • Measure.dirac (y1 k) := by
      have hcongr : (∑ j : Fin ks.card,
          ENNReal.ofReal (wp ⟨ks.card + j.1, by omega⟩) •
            Measure.dirac (xs ⟨ks.card + j.1, by omega⟩)) =
          ∑ j : Fin ks.card, P ((I \ S) ∩ cell (e.symm j).1) • Measure.dirac (y1 (e.symm j).1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ ks.card + j.1 < ks.card := by omega
        dsimp [xs, wp]
        simp only [hnot, ↓reduceDIte]
        have hj_eq : (⟨ks.card + j.1 - ks.card, by omega⟩ : Fin ks.card) = j := by ext; simp
        rw [hj_eq, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hcongr,
        Equiv.sum_comp e.symm (fun k : ks ↦ P ((I \ S) ∩ cell k.1) • Measure.dirac (y1 k.1)),
        Finset.sum_coe_sort ks (fun k ↦ P ((I \ S) ∩ cell k) • Measure.dirac (y1 k))]
    rw [h1, h2, ← Finset.sum_add_distrib]
    rfl
  have hd2_eq : d.2 = finiteAtomicMeasure wq xs := by
    rw [finiteAtomicMeasure_def, hsum_split_meas]
    have h1 : (∑ j : Fin ks.card,
        ENNReal.ofReal (wq ⟨j.1, by omega⟩) • Measure.dirac (xs ⟨j.1, by omega⟩)) =
        ∑ k ∈ ks, Q (S ∩ cell k) • Measure.dirac (y0 k) := by
      have hcongr : (∑ j : Fin ks.card,
          ENNReal.ofReal (wq ⟨j.1, by omega⟩) • Measure.dirac (xs ⟨j.1, by omega⟩)) =
          ∑ j : Fin ks.card, Q (S ∩ cell (e.symm j).1) • Measure.dirac (y0 (e.symm j).1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [xs, wq]
        simp only [j.2, ↓reduceDIte, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      rw [hcongr, Equiv.sum_comp e.symm (fun k : ks ↦ Q (S ∩ cell k.1) • Measure.dirac (y0 k.1)),
        Finset.sum_coe_sort ks (fun k ↦ Q (S ∩ cell k) • Measure.dirac (y0 k))]
    have h2 : (∑ j : Fin ks.card,
        ENNReal.ofReal (wq ⟨ks.card + j.1, by omega⟩) •
          Measure.dirac (xs ⟨ks.card + j.1, by omega⟩)) =
        ∑ k ∈ ks, Q ((I \ S) ∩ cell k) • Measure.dirac (y1 k) := by
      have hcongr : (∑ j : Fin ks.card,
          ENNReal.ofReal (wq ⟨ks.card + j.1, by omega⟩) •
            Measure.dirac (xs ⟨ks.card + j.1, by omega⟩)) =
          ∑ j : Fin ks.card, Q ((I \ S) ∩ cell (e.symm j).1) • Measure.dirac (y1 (e.symm j).1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ ks.card + j.1 < ks.card := by omega
        dsimp [xs, wq]
        simp only [hnot, ↓reduceDIte]
        have hj_eq : (⟨ks.card + j.1 - ks.card, by omega⟩ : Fin ks.card) = j := by ext; simp
        rw [hj_eq, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      rw [hcongr,
        Equiv.sum_comp e.symm (fun k : ks ↦ Q ((I \ S) ∩ cell k.1) • Measure.dirac (y1 k.1)),
        Finset.sum_coe_sort ks (fun k ↦ Q ((I \ S) ∩ cell k) • Measure.dirac (y1 k))]
    rw [h1, h2, ← Finset.sum_add_distrib]
    rfl
  have habs_int : Integrable (fun x ↦ |p x - q x|) μ := (hP_int.sub hQ_int).abs
  have hd_tv : probTvDist d.1 d.2 = 1 / 2 * ∫ x in I, |p x - q x| ∂μ := by
    rw [hd1_eq, hd2_eq, probTvDist_finiteAtomicMeasure_of_injective hxs_inj hwp_nn hwq_nn]
    congr 1
    have hsum1_signed :
        (∑ j : Fin ks.card, (wp ⟨j.1, by omega⟩ - wq ⟨j.1, by omega⟩)) =
        ∫ x in S, |p x - q x| ∂μ := by
      have h1 : (∑ j : Fin ks.card, (wp ⟨j.1, by omega⟩ - wq ⟨j.1, by omega⟩)) =
          ∑ k ∈ ks, ((P (S ∩ cell k)).toReal - (Q (S ∩ cell k)).toReal) := by
        have hcongr : (∑ j : Fin ks.card, (wp ⟨j.1, by omega⟩ - wq ⟨j.1, by omega⟩)) =
            ∑ j : Fin ks.card, ((P (S ∩ cell (e.symm j).1)).toReal -
              (Q (S ∩ cell (e.symm j).1)).toReal) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [wp, wq]; simp only [j.2, ↓reduceDIte]
        rw [hcongr,
          Equiv.sum_comp e.symm
            (fun k : ks ↦ (P (S ∩ cell k.1)).toReal - (Q (S ∩ cell k.1)).toReal),
          Finset.sum_coe_sort ks (fun k ↦ (P (S ∩ cell k)).toReal - (Q (S ∩ cell k)).toReal)]
      rw [h1]
      have hterm : ∀ k ∈ ks, (P (S ∩ cell k)).toReal - (Q (S ∩ cell k)).toReal =
          ∫ x in S ∩ cell k, |p x - q x| ∂μ := by
        intro k _
        have hmeas : MeasurableSet (S ∩ cell k) := hS_meas.inter measurableSet_Ico
        rw [hP_set _ hmeas, hQ_set _ hmeas,
          ← integral_sub (hP_int.integrableOn) (hQ_int.integrableOn)]
        have hnonneg : ∀ x ∈ S ∩ cell k, 0 ≤ p x - q x := fun x hx ↦ sub_nonneg.mpr hx.1.2.le
        exact setIntegral_congr_fun hmeas fun x hx ↦ (abs_of_nonneg (hnonneg x hx)).symm
      rw [Finset.sum_congr rfl hterm]
      have hdisj_S : (ks : Set ℤ).PairwiseDisjoint (fun k ↦ S ∩ cell k) := fun k1 hk1 k2 hk2 hne ↦
        (hks_disj hk1 hk2 hne).mono inter_subset_right inter_subset_right
      rw [← setIntegral_biUnion_finset_real ks (fun k _ ↦ hS_meas.inter measurableSet_Ico)
        hdisj_S habs_int]
      have hunion_S : (⋃ k ∈ ks, S ∩ cell k) = S := by
        rw [← inter_iUnion₂, hks_cover, Set.inter_eq_left.mpr (fun (_ : ℝ) (hx : _ ∈ S) ↦ hx.1)]
      rw [hunion_S]
    have hsum2_signed :
        (∑ j : Fin ks.card, (wq ⟨ks.card + j.1, by omega⟩ - wp ⟨ks.card + j.1, by omega⟩)) =
        ∫ x in I \ S, |p x - q x| ∂μ := by
      have h1 : (∑ j : Fin ks.card,
          (wq ⟨ks.card + j.1, by omega⟩ - wp ⟨ks.card + j.1, by omega⟩)) =
          ∑ k ∈ ks, ((Q ((I \ S) ∩ cell k)).toReal - (P ((I \ S) ∩ cell k)).toReal) := by
        have hcongr : (∑ j : Fin ks.card,
            (wq ⟨ks.card + j.1, by omega⟩ - wp ⟨ks.card + j.1, by omega⟩)) =
            ∑ j : Fin ks.card, ((Q ((I \ S) ∩ cell (e.symm j).1)).toReal -
              (P ((I \ S) ∩ cell (e.symm j).1)).toReal) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnot : ¬ ks.card + j.1 < ks.card := by omega
          dsimp [wp, wq]; simp only [hnot, ↓reduceDIte]
          have hj_eq : (⟨ks.card + j.1 - ks.card, by omega⟩ : Fin ks.card) = j := by ext; simp
          rw [hj_eq]
        rw [hcongr,
          Equiv.sum_comp e.symm
            (fun k : ks ↦ (Q ((I \ S) ∩ cell k.1)).toReal - (P ((I \ S) ∩ cell k.1)).toReal),
          Finset.sum_coe_sort ks
            (fun k ↦ (Q ((I \ S) ∩ cell k)).toReal - (P ((I \ S) ∩ cell k)).toReal)]
      rw [h1]
      have hterm : ∀ k ∈ ks, (Q ((I \ S) ∩ cell k)).toReal - (P ((I \ S) ∩ cell k)).toReal =
          ∫ x in (I \ S) ∩ cell k, |p x - q x| ∂μ := by
        intro k _
        have hmeas : MeasurableSet ((I \ S) ∩ cell k) :=
          (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico
        rw [hQ_set _ hmeas, hP_set _ hmeas,
          ← integral_sub (hQ_int.integrableOn) (hP_int.integrableOn)]
        have hnonpos : ∀ x ∈ (I \ S) ∩ cell k, p x - q x ≤ 0 := fun x hx ↦ by
          have hnot : ¬ (x ∈ I ∧ q x < p x) := hx.1.2
          exact sub_nonpos.mpr (not_lt.mp fun hlt ↦ hnot ⟨hx.1.1, hlt⟩)
        exact setIntegral_congr_fun hmeas fun x hx ↦ by
          rw [abs_of_nonpos (hnonpos x hx)]; ring
      rw [Finset.sum_congr rfl hterm]
      have hdisj_IS : (ks : Set ℤ).PairwiseDisjoint (fun k ↦ (I \ S) ∩ cell k) :=
        fun k1 hk1 k2 hk2 hne ↦ (hks_disj hk1 hk2 hne).mono inter_subset_right inter_subset_right
      rw [← setIntegral_biUnion_finset_real ks
        (fun k _ ↦ (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico) hdisj_IS habs_int]
      have hunion_IS : (⋃ k ∈ ks, (I \ S) ∩ cell k) = I \ S := by
        rw [← inter_iUnion₂, hks_cover, Set.inter_eq_left.mpr Set.sdiff_subset]
      rw [hunion_IS]
    have hle1 : ∀ j : Fin ks.card, wq ⟨j.1, by omega⟩ ≤ wp ⟨j.1, by omega⟩ := fun j ↦ by
      dsimp [wp, wq]; simp only [j.2, ↓reduceDIte]
      have hmeas : MeasurableSet (S ∩ cell (e.symm j).1) := hS_meas.inter measurableSet_Ico
      rw [hP_set _ hmeas, hQ_set _ hmeas]
      exact setIntegral_mono_on hQ_int.integrableOn hP_int.integrableOn hmeas fun _ hx ↦ hx.1.2.le
    have hle2 : ∀ j : Fin ks.card,
        wp ⟨ks.card + j.1, by omega⟩ ≤ wq ⟨ks.card + j.1, by omega⟩ := fun j ↦ by
      have hnot : ¬ ks.card + j.1 < ks.card := by omega
      dsimp [wp, wq]; simp only [hnot, ↓reduceDIte]
      have hmeas : MeasurableSet ((I \ S) ∩ cell (e.symm ⟨ks.card + j.1 - ks.card, by omega⟩).1) :=
        (measurableSet_Ico.diff hS_meas).inter measurableSet_Ico
      rw [hP_set _ hmeas, hQ_set _ hmeas]
      refine setIntegral_mono_on hP_int.integrableOn hQ_int.integrableOn hmeas fun x hx ↦ ?_
      have hnotS : ¬ (x ∈ I ∧ q x < p x) := hx.1.2
      exact not_lt.mp fun hlt ↦ hnotS ⟨hx.1.1, hlt⟩
    rw [hsum_split_real]
    have ha1 : (∑ j : Fin ks.card, |wp ⟨j.1, by omega⟩ - wq ⟨j.1, by omega⟩|) =
        ∫ x in S, |p x - q x| ∂μ := by
      rw [← hsum1_signed]
      exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (sub_nonneg.mpr (hle1 j))
    have ha2 : (∑ j : Fin ks.card,
        |wp ⟨ks.card + j.1, by omega⟩ - wq ⟨ks.card + j.1, by omega⟩|) =
        ∫ x in I \ S, |p x - q x| ∂μ := by
      rw [← hsum2_signed]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (hle2 j)), neg_sub]
    rw [ha1, ha2, ← setIntegral_union (disjoint_sdiff_self_right)
      (measurableSet_Ico.diff hS_meas) habs_int.integrableOn habs_int.integrableOn,
      Set.union_sdiff_self, Set.union_eq_right.mpr (fun (_ : ℝ) (hx : _ ∈ S) ↦ hx.1)]
  rw [hd_tv, probTvDist_eq_half_integral_abs_sub_rnDeriv_of_ac hP_ac hQ_ac]
  have hsplit_univ : ∫ x, |p x - q x| ∂μ =
      (∫ x in I, |p x - q x| ∂μ) + (∫ x in Iᶜ, |p x - q x| ∂μ) := by
    rw [← setIntegral_union disjoint_compl_right measurableSet_Ico.compl
      habs_int.integrableOn habs_int.integrableOn, union_compl_self, setIntegral_univ]
  rw [hsplit_univ,
    show 1 / 2 * ((∫ x in I, |p x - q x| ∂μ) + (∫ x in Iᶜ, |p x - q x| ∂μ)) -
      1 / 2 * ∫ x in I, |p x - q x| ∂μ = 1 / 2 * ∫ x in Iᶜ, |p x - q x| ∂μ by ring]
  have hnonneg_c : 0 ≤ 1 / 2 * ∫ x in Iᶜ, |p x - q x| ∂μ :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ico.compl fun _ _ ↦ abs_nonneg _)
  rw [abs_of_nonneg hnonneg_c]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hle_sum : ∀ᵐ x ∂μ, |p x - q x| ≤ p x + q x := by
    have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    have hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    filter_upwards [hp_nn, hq_nn] with x hpx hqx
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hpx, abs_of_nonneg hqx])
  calc ∫ x in Iᶜ, |p x - q x| ∂μ
      ≤ ∫ x in Iᶜ, (p x + q x) ∂μ :=
        setIntegral_mono_ae_restrict habs_int.integrableOn
          (hP_int.add hQ_int).integrableOn (ae_restrict_of_ae hle_sum)
    _ = (∫ x in Iᶜ, p x ∂μ) + (∫ x in Iᶜ, q x ∂μ) :=
        integral_add hP_int.integrableOn hQ_int.integrableOn
    _ = (P Iᶜ).toReal + (Q Iᶜ).toReal := by
        rw [hP_set Iᶜ measurableSet_Ico.compl, hQ_set Iᶜ measurableSet_Ico.compl]
    _ = (μ Iᶜ).toReal := by
        dsimp [μ]
        rw [add_apply, ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top Q _)]


end Papers.arxiv_2212_05820

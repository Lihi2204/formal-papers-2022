module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Kunde, "There is no complete
   numerical invariant for smooth conjugacy of circle diffeomorphisms", arXiv:2209.02137v1,
   https://arxiv.org/abs/2209.02137v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.DenjoyErgodic
public import Papers.arxiv_2209_02137.MainReduction

import PaperLib.Dynamics.Circle.ExpandingMap
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Section 5.1: Absolutely Continuous and Singular Invariant Measures (`subsec:Abs`)

Formalization of Subsection 5.1 (`subsec:Abs`, lines 735–818) of Philipp Kunde's *There is no
complete numerical invariant for smooth conjugacy of circle diffeomorphisms* (`arXiv:2209.02137`):

- Unique $T$-invariant Borel probability measure $\mu_T = H_* m$ (`invariantProbMeasure`),
  Herman's Lebesgue dichotomy (`IsAbsolutelyContinuousConjugacy` vs. `IsSingularConjugacy`), and
  the null-to-null / null-to-conull characterizations (line 741).
- Parameter-range sharpness note (`not_singularTargetM_subset_singularOuterL_at_one_fifth` at
  $t_n = 1 / 5 \in (0, 1)$) paired with the sharp inclusion
  `singularTargetM_subset_singularOuterL_of_le_one_twentieth` for $0 < t_n \le 1 / 20$.
- **Lemma 5.2 (`isSingularConjugacy_limitConjHomeo_of_scale_one`)**: when $s_k = 1$ for all $k$,
  the conjugating homeomorphism $H_{\mathbf{a}}$ is singular.
- **Lemma 5.3 (`isAbsolutelyContinuousConjugacy_limitConjHomeo_of_scale_two_pow`)**: when
  $s_k \ge 2^{k + 2}$ for all $k$, the conjugating homeomorphism $\overline{H}_{\mathbf{a}}$ is
  absolutely continuous.
- Simultaneous realization in Proposition 3.1 and Main Theorem A (`prop_main_singular`,
  `prop_main_absCont`, `main_theorem_A_singular_and_absCont`).
-/

public section

namespace Papers.arxiv_2209_02137

open Dynamics Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff ENNReal NNReal Topology

section InvariantMeasureDichotomyAndCharacterizations

/-- Pushforward Borel probability measure $\mu_T = H_* m$ on `UnitAddCircle` under a circle
homeomorphism $H$. -/
noncomputable def invariantProbMeasure (H : UnitAddCircle ≃ₜ UnitAddCircle) :
    Measure UnitAddCircle :=
  AddCircle.haarAddCircle.map H

/-- `invariantProbMeasure H` is a Borel probability measure on `UnitAddCircle`. -/
theorem isProbabilityMeasure_invariantProbMeasure (H : UnitAddCircle ≃ₜ UnitAddCircle) :
    IsProbabilityMeasure (invariantProbMeasure H) :=
  (Measure.isProbabilityMeasure_map_iff H.continuous.measurable.aemeasurable).mpr inferInstance

/-- A circle homeomorphism $H$ is an **absolutely continuous conjugacy** (§5.1, line 741) when
$H_* m$ and Haar/Lebesgue measure $m$ are mutually absolutely continuous. -/
def IsAbsolutelyContinuousConjugacy (H : UnitAddCircle ≃ₜ UnitAddCircle) : Prop :=
  MutuallyAbsolutelyContinuous (invariantProbMeasure H) AddCircle.haarAddCircle

/-- A circle homeomorphism $H$ is a **singular conjugacy** (§5.1, line 741) when $H_* m$ and
Haar/Lebesgue measure $m$ are mutually singular. -/
def IsSingularConjugacy (H : UnitAddCircle ≃ₜ UnitAddCircle) : Prop :=
  invariantProbMeasure H ⟂ₘ AddCircle.haarAddCircle

/-- Uniqueness of $\mu_T = H_* m$ and Herman's invariant-measure dichotomy (§5.1, lines 736–740):
if $T \in \mathcal{H}^\infty$ satisfies $H \circ R_\alpha \circ H^{-1} = T$ with irrational
$\alpha$, then $\mu_T = H_* m$ is the unique $T$-invariant Borel probability measure on
`UnitAddCircle`, and $\mu_T$ is either equivalent to $m$ or mutually singular with $m$
(exclusively). -/
theorem unique_invariantProbMeasure_of_conj (T : SmoothCircleDiff) {α : ℝ} (hα : Irrational α)
    (H : UnitAddCircle ≃ₜ UnitAddCircle) (horient : H ∈ orientPresHomeos)
    (hconj : ⇑H ∘ circleRotation α ∘ ⇑H.symm = ⇑T) :
    IsProbabilityMeasure (invariantProbMeasure H) ∧
      MeasurePreserving T (invariantProbMeasure H) (invariantProbMeasure H) ∧
      (∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ → MeasurePreserving T μ μ →
        μ = invariantProbMeasure H) ∧
      (IsAbsolutelyContinuousConjugacy H ∨ IsSingularConjugacy H) ∧
      ¬ (IsAbsolutelyContinuousConjugacy H ∧ IsSingularConjugacy H) := by
  have hsem : Semiconj H.symm T (circleRotation α) := fun z ↦ by
    apply H.injective
    rw [H.apply_symm_apply, ← hconj]
    simp only [comp_apply]
  obtain ⟨hmp₀, hprob₀, huniq₀⟩ := unique_invariantMeasure_of_semiconj_irrational hα hsem
  have hmap_eq : Measure.map H.symm.symm AddCircle.haarAddCircle = invariantProbMeasure H := rfl
  rw [hmap_eq] at hmp₀ hprob₀ huniq₀
  have hrot_T : circleRotationNumber T = Int.fract α := by
    have hrot_H : circleRotationNumber (⇑H ∘ circleRotation α ∘ ⇑H.symm) =
        circleRotationNumber (circleRotation α) :=
      circleRotationNumber_conj_eq (isOrientationPreservingCircleHomeo_circleRotation α) horient
    rw [hconj, circleRotationNumber_circleRotation] at hrot_H
    exact hrot_H
  have hirr_T : Irrational (circleRotationNumber T) := by
    rw [hrot_T]
    rintro ⟨q, hq⟩
    exact hα ⟨q + ⌊α⌋, by push_cast; rw [hq, Int.fract]; ring⟩
  have hdich := (T.unique_invariantMeasure_and_dichotomy hirr_T).2
    (invariantProbMeasure H) hprob₀ hmp₀
  refine ⟨hprob₀, hmp₀, huniq₀, hdich, ?_⟩
  rintro ⟨hac, s, hs_meas, hs_mu, hs_haar⟩
  have hsc_mu : invariantProbMeasure H sᶜ = 0 := hac.1 hs_haar
  have huniv : invariantProbMeasure H Set.univ = 0 := by
    rw [← union_compl_self s]
    exact measure_union_null hs_mu hsc_mu
  have h1 : invariantProbMeasure H Set.univ = 1 :=
    @measure_univ _ _ (invariantProbMeasure H) hprob₀
  exact one_ne_zero (h1.symm.trans huniv)

/-- **Null-to-conull characterization of singular conjugacies (§5.1, line 741)**: a circle
homeomorphism $H$ is singular if and only if $H$ maps some Lebesgue-null Borel set $N$ onto a
Lebesgue-conull set ($m((H '' N)^c) = 0$). -/
theorem isSingularConjugacy_iff_exists_null_conull (H : UnitAddCircle ≃ₜ UnitAddCircle) :
    IsSingularConjugacy H ↔
      ∃ N : Set UnitAddCircle,
        MeasurableSet N ∧ AddCircle.haarAddCircle N = 0 ∧
          AddCircle.haarAddCircle (H '' N)ᶜ = 0 := by
  constructor
  · rintro ⟨A, hA_meas, hA_mu, hA_compl⟩
    refine ⟨H ⁻¹' A, H.continuous.measurable hA_meas, ?_, ?_⟩
    · rwa [invariantProbMeasure, Measure.map_apply H.continuous.measurable hA_meas] at hA_mu
    · rwa [Set.image_preimage_eq A H.surjective]
  · rintro ⟨N, hN_meas, hN_null, hN_conull⟩
    have himg_eq : H '' N = H.symm ⁻¹' N := Homeomorph.image_eq_preimage_symm H N
    have himg_meas : MeasurableSet (H '' N) := by
      rw [himg_eq]; exact H.symm.continuous.measurable hN_meas
    refine ⟨H '' N, himg_meas, ?_, hN_conull⟩
    rw [invariantProbMeasure, Measure.map_apply H.continuous.measurable himg_meas,
      Set.preimage_image_eq N H.injective]
    exact hN_null

/-- **Null-to-null characterization of absolutely continuous conjugacies (§5.1, line 741)**: for
$T \in \mathcal{H}^\infty$ with $H \circ R_\alpha \circ H^{-1} = T$ ($\alpha \notin \mathbb{Q}$),
$H$ is an absolutely continuous conjugacy if and only if $H$ maps every Lebesgue-null set to a
Lebesgue-null set. -/
theorem isAbsolutelyContinuousConjugacy_iff_maps_null_to_null (T : SmoothCircleDiff)
    {α : ℝ} (hα : Irrational α) (H : UnitAddCircle ≃ₜ UnitAddCircle)
    (horient : H ∈ orientPresHomeos) (hconj : ⇑H ∘ circleRotation α ∘ ⇑H.symm = ⇑T) :
    IsAbsolutelyContinuousConjugacy H ↔
      ∀ N : Set UnitAddCircle,
        AddCircle.haarAddCircle N = 0 → AddCircle.haarAddCircle (H '' N) = 0 := by
  obtain ⟨-, -, -, hdich, -⟩ := unique_invariantProbMeasure_of_conj T hα H horient hconj
  constructor
  · intro hac N hN
    obtain ⟨M, hNM, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hN
    have himg_eq : H '' M = H.symm ⁻¹' M := Homeomorph.image_eq_preimage_symm H M
    have himg_meas : MeasurableSet (H '' M) := by
      rw [himg_eq]; exact H.symm.continuous.measurable hM_meas
    have hmu_zero : invariantProbMeasure H (H '' M) = 0 := by
      rw [invariantProbMeasure, Measure.map_apply H.continuous.measurable himg_meas,
        Set.preimage_image_eq M H.injective]
      exact hM_null
    exact measure_mono_null (Set.image_mono hNM) (hac.2 hmu_zero)
  · intro hmaps
    rcases hdich with hac | hsing
    · exact hac
    · exfalso
      obtain ⟨N, -, hN_null, hN_conull⟩ :=
        (isSingularConjugacy_iff_exists_null_conull H).mp hsing
      have himg_null : AddCircle.haarAddCircle (H '' N) = 0 := hmaps N hN_null
      have huniv : AddCircle.haarAddCircle (Set.univ : Set UnitAddCircle) = 0 := by
        rw [← union_compl_self (H '' N)]
        exact measure_union_null himg_null hN_conull
      rw [measure_univ] at huniv
      exact one_ne_zero huniv

end InvariantMeasureDichotomyAndCharacterizations

section SingularInclusionSlipAndSharpRepair

/-- Outer union of affine-slope-$t$ intervals $\widetilde{L}_n$ on `UnitAddCircle` (§5.1, line 751;
every grid set $L_n$ in line 755 satisfies $L_n \subseteq \text{singularOuterL } q\ t$). -/
noncomputable def singularOuterL (q : ℕ) (t : ℝ) : Set UnitAddCircle :=
  ⋃ k ∈ Finset.range q,
    (((↑) : ℝ → UnitAddCircle) ''
        Icc (((k : ℝ) + 2 * t) / (q : ℝ)) (((k : ℝ) + (1 - t + 8 * t ^ 2) / 2) / (q : ℝ)) ∪
      ((↑) : ℝ → UnitAddCircle) ''
        Icc (((k : ℝ) + (1 + t - 8 * t ^ 2) / 2) / (q : ℝ)) (((k : ℝ) + 1 - 2 * t) / (q : ℝ)))

/-- Target set $M_n \subseteq \mathbb{S}^1$ in the proof of Lemma 5.2 (§5.1, line 759). -/
noncomputable def singularTargetM (q : ℕ) (t : ℝ) : Set UnitAddCircle :=
  ⋃ k ∈ Finset.range q,
    (((↑) : ℝ → UnitAddCircle) ''
        Icc (((k : ℝ) + 3 * t - (t - 8 * t ^ 2) / 4) / (q : ℝ))
          (((k : ℝ) + 3 * t + (t - 2 * t ^ 2) / 4) / (q : ℝ)) ∪
      ((↑) : ℝ → UnitAddCircle) ''
        Icc (((k : ℝ) + 1 - 3 * t - (t - 2 * t ^ 2) / 4) / (q : ℝ))
          (((k : ℝ) + 1 - 3 * t + (t - 8 * t ^ 2) / 4) / (q : ℝ)))

/-- **Sharpness counterexample to the literal $t_n < 1$ claim in line 761**: at
$t = 1 / 5 \in (0, 1)$, for every $q \ge 1$ the point $(63 / (100 q) : \mathbb{R}) \in \mathbb{S}^1$
belongs to `singularTargetM q (1 / 5)` but NOT to `singularOuterL q (1 / 5)` (and hence not to any
grid subset $L_n \subseteq \text{singularOuterL } q\ (1 / 5)$). -/
theorem not_singularTargetM_subset_singularOuterL_at_one_fifth {q : ℕ} (hq : 1 ≤ q) :
    ¬ (singularTargetM q (1 / 5) ⊆ singularOuterL q (1 / 5)) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let x₀ : ℝ := 63 / (100 * (q : ℝ))
  let z₀ : UnitAddCircle := (x₀ : UnitAddCircle)
  have hzM : z₀ ∈ singularTargetM q (1 / 5) := by
    rw [singularTargetM, mem_iUnion₂]
    refine ⟨0, Finset.mem_range.mpr (by omega), Or.inl ⟨x₀, ?_, rfl⟩⟩
    dsimp only [x₀]
    constructor <;> (field_simp [hq_pos.ne']; norm_num)
  have hzL : z₀ ∉ singularOuterL q (1 / 5) := by
    rw [singularOuterL, mem_iUnion₂]
    rintro ⟨k, hk_mem, hmem⟩
    have hk_lt : k < q := Finset.mem_range.mp hk_mem
    have hk_le : (k : ℝ) + 1 ≤ q := by exact_mod_cast hk_lt
    have hex_y : ∃ y : ℝ,
        ((k : ℝ) + 2 / 5) / (q : ℝ) ≤ y ∧ y ≤ ((k : ℝ) + 3 / 5) / (q : ℝ) ∧
        (y : UnitAddCircle) = z₀ := by
      rcases hmem with ⟨y, hy, hyz⟩ | ⟨y, hy, hyz⟩
      · refine ⟨y, ?_, ?_, hyz⟩
        · exact (div_le_div_of_nonneg_right (by linarith) hq_pos.le).trans hy.1
        · exact hy.2.trans (div_le_div_of_nonneg_right (by linarith) hq_pos.le)
      · refine ⟨y, ?_, ?_, hyz⟩
        · exact (div_le_div_of_nonneg_right (by linarith) hq_pos.le).trans hy.1
        · exact hy.2.trans (div_le_div_of_nonneg_right (by linarith) hq_pos.le)
    obtain ⟨y, hy1, hy2, hyz⟩ := hex_y
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
    have hy_lt1 : y < 1 := lt_of_le_of_lt hy2 ((div_lt_one hq_pos).mpr (by linarith))
    have hx0 : 0 < x₀ := by dsimp [x₀]; positivity
    have hx_lt1 : x₀ < 1 := by
      dsimp [x₀]; rw [div_lt_one (by positivity)]; linarith
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y x₀).mp hyz
    have hm_gt : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have hm_lt : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero] at hm
    have hyx : y = x₀ := sub_eq_zero.mp hm
    rw [hyx] at hy1 hy2
    have hmul1 : (k : ℝ) + 2 / 5 ≤ 63 / 100 := by
      have h := (div_le_iff₀ hq_pos).mp hy1
      dsimp only [x₀] at h
      have hrew : 63 / (100 * (q : ℝ)) * (q : ℝ) = 63 / 100 := by field_simp [hq_pos.ne']
      linarith
    have hmul2 : 63 / 100 ≤ (k : ℝ) + 3 / 5 := by
      have h := (le_div_iff₀ hq_pos).mp hy2
      dsimp only [x₀] at h
      have hrew : 63 / (100 * (q : ℝ)) * (q : ℝ) = 63 / 100 := by field_simp [hq_pos.ne']
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · norm_num at hmul2
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      linarith
  intro hsub
  exact hzL (hsub hzM)

/-- **Sharp inclusion $M_n \subseteq \widetilde{L}_n$ (§5.1, line 761 repaired)**: for every
$q \ge 1$ and $0 < t \le 1 / 20$ (satisfied by every AbC stage parameter $t_n = q_n^{1 - 2n}$),
`singularTargetM q t ⊆ singularOuterL q t`. -/
theorem singularTargetM_subset_singularOuterL_of_le_one_twentieth (q : ℕ) {t : ℝ}
    (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) :
    singularTargetM q t ⊆ singularOuterL q t := by
  have ht_sq0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  intro z hz
  rw [singularTargetM, mem_iUnion₂] at hz
  rw [singularOuterL, mem_iUnion₂]
  obtain ⟨k, hk, hmem⟩ := hz
  refine ⟨k, hk, ?_⟩
  rcases hmem with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · left
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · exact (div_le_div_of_nonneg_right (by linarith) hq_nn).trans hx.1
    · exact hx.2.trans (div_le_div_of_nonneg_right (by linarith) hq_nn)
  · right
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · exact (div_le_div_of_nonneg_right (by linarith) hq_nn).trans hx.1
    · exact hx.2.trans (div_le_div_of_nonneg_right (by linarith) hq_nn)

end SingularInclusionSlipAndSharpRepair

section Lemma52SingularConjugacy

/-- Subcell-selection predicate inside a $c$-subdivision of $[0, 1]$ on which $\hat{h}_t$
(`bit = false`) or $\hat{h}_t^{-1}$ (`bit = true`) is affine of slope $t$. -/
def isGoodSubcellProp (c : ℕ) (t : ℝ) (bit : Bool) (j : ℕ) : Prop :=
  if bit then
    5 * t ≤ (j : ℝ) / (c : ℝ) ∧ ((j : ℝ) + 1) / (c : ℝ) ≤ 1 - 5 * t
  else
    (2 * t ≤ (j : ℝ) / (c : ℝ) ∧ ((j : ℝ) + 1) / (c : ℝ) ≤ 1 / 2 - t / 2) ∨
      (1 / 2 + t / 2 ≤ (j : ℝ) / (c : ℝ) ∧ ((j : ℝ) + 1) / (c : ℝ) ≤ 1 - 2 * t)

private noncomputable instance instDecidablePredIsGoodSubcellProp (c : ℕ) (t : ℝ) (bit : Bool) :
    DecidablePred (isGoodSubcellProp c t bit) :=
  Classical.decPred _

/-- Finset of good subcell indices $j < q_{n+1} / q_n$ at stage $n$. -/
noncomputable def goodSubcells (P : AbCScaleDenom) (n : ℕ) (bit : Bool) : Finset ℕ :=
  (Finset.range (P.q (n + 1) / P.q n)).filter
    (isGoodSubcellProp (P.q (n + 1) / P.q n) (stageParamT (n + 1) (P.q n)) bit)

/-- Recursive finset of nested $q_n$-grid indices $r < q_n$ forming the open-cell approximations
$C_n$ of the Cantor set $C = \bigcap_n C_n$ in Lemma 5.2. -/
noncomputable def goodCells (P : AbCScaleDenom) (a : ℕ → Bool) : ℕ → Finset ℕ
  | 0 => Finset.range (P.q 0)
  | n + 1 =>
    (goodCells P a n).biUnion fun r ↦
      (goodSubcells P n (a n)).image fun j ↦ r * (P.q (n + 1) / P.q n) + j

private lemma q_dvd_of_le (P : AbCScaleDenom) {n m : ℕ} (hnm : n ≤ m) :
    P.q n ∣ P.q m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction d with
  | zero => simp
  | succ k ih => exact ih.trans (P.q_dvd (n + k))

private lemma stageOrderIso_div_q_of_le (P : AbCScaleDenom) {n m : ℕ} (hnm : n ≤ m)
    (bit : Bool) (r : ℤ) :
    stageOrderIso P m bit ((r : ℝ) / (P.q n : ℝ)) = (r : ℝ) / (P.q n : ℝ) := by
  obtain ⟨d, hd⟩ := q_dvd_of_le P hnm
  have hqn_pos : (0 : ℝ) < P.q n := by exact_mod_cast P.one_le_q n
  have hd_cast : (P.q m : ℝ) = (P.q n : ℝ) * (d : ℝ) := by exact_mod_cast hd
  have hqm_pos : (0 : ℝ) < P.q m := by exact_mod_cast P.one_le_q m
  have hrew : (r : ℝ) / (P.q n : ℝ) = ((r * (d : ℤ) : ℤ) : ℝ) / (P.q m : ℝ) := by
    rw [hd_cast]; push_cast
    have hd_ne : (d : ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hd_cast; linarith
    field_simp [hqn_pos.ne', hd_ne]
  let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos m) (P.twenty_le_q m)
  have hfix : scaledCyclicOrderIso (P.one_le_scale m) (P.one_le_q m) ht.1 ht.2
      ((r : ℝ) / (P.q n : ℝ)) = (r : ℝ) / (P.q n : ℝ) := by
    rw [hrew]
    exact scaledCyclicLift_div_int (P.scale m) (P.one_le_q m) ht.1 ht.2 (r * (d : ℤ))
  cases bit
  · rw [stageOrderIso_false]; exact hfix
  · rw [stageOrderIso_true]
    exact (scaledCyclicOrderIso (P.one_le_scale m) (P.one_le_q m) ht.1 ht.2).symm_apply_eq.mpr
      hfix.symm

private lemma limitConjLift_div_q_eq_cumulOrderIso (P : AbCScaleDenom) (a : ℕ → Bool)
    (n : ℕ) (r : ℤ) :
    limitConjLift P a ((r : ℝ) / (P.q n : ℝ)) =
      cumulOrderIso P a n ((r : ℝ) / (P.q n : ℝ)) := by
  have hconst : ∀ d : ℕ,
      cumulOrderIso P a (n + d) ((r : ℝ) / (P.q n : ℝ)) =
        cumulOrderIso P a n ((r : ℝ) / (P.q n : ℝ)) := fun d ↦ by
    induction d with
    | zero => rfl
    | succ k ih =>
      change cumulOrderIso P a ((n + k) + 1) ((r : ℝ) / (P.q n : ℝ)) =
        cumulOrderIso P a n ((r : ℝ) / (P.q n : ℝ))
      simp only [cumulOrderIso_succ, OrderIso.trans_apply]
      rw [stageOrderIso_div_q_of_le P (Nat.le_add_right n k) (a (n + k)) r, ih]
  have hshift : Tendsto (fun d : ℕ ↦ n + d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun d hd ↦ by omega⟩
  have htend : Tendsto (fun d ↦ cumulOrderIso P a (n + d) ((r : ℝ) / (P.q n : ℝ))) atTop
      (𝓝 (limitConjLift P a ((r : ℝ) / (P.q n : ℝ)))) :=
    (tendsto_cumulOrderIso P a ((r : ℝ) / (P.q n : ℝ))).comp hshift
  simp only [hconst] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma sixty_four_le_step_ratio_mul_stageParamT (P : AbCScaleDenom) (n : ℕ) :
    let c : ℕ := P.q (n + 1) / P.q n
    (64 : ℝ) ≤ (c : ℝ) * stageParamT (n + 1) (P.q n) := by
  intro c
  have hmul_c : P.q n * c = P.q (n + 1) := Nat.mul_div_cancel' (P.q_dvd n)
  have hqn1 : 1 ≤ P.q n := P.one_le_q n
  have hqn_pos : (0 : ℝ) < P.q n := by exact_mod_cast hqn1
  have hpow_le : 64 * (P.q n) ^ (2 * n + 2) ≤ P.q (n + 1) := by
    have hqg := P.q_growth n
    have hb1 : 1 ≤ abcDerivBase := by
      have : (1 : ℝ) ≤ abcDerivBase :=
        (one_le_hatHDerivConst 1).trans hatHDerivConst_one_le_abcDerivBase
      exact_mod_cast this
    have h1 : 1 ≤ 2 ^ (n + 3) * abcDerivBase ^ (2 * (n + 1)) :=
      Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by omega) _)
    have h2 : (P.q n) ^ (2 * n + 2) ≤
        ∏ i ∈ Finset.range (n + 1), (P.q i) ^ (16 * (i + 1)) := by
      have hsingle : (P.q n) ^ (16 * (n + 1)) ≤
          ∏ i ∈ Finset.range (n + 1), (P.q i) ^ (16 * (i + 1)) :=
        Finset.single_le_prod (f := fun i ↦ (P.q i) ^ (16 * (i + 1)))
          (fun i _ ↦ Nat.one_le_pow _ _ (P.one_le_q i)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      exact (Nat.pow_le_pow_right hqn1 (by omega)).trans hsingle
    calc 64 * (P.q n) ^ (2 * n + 2)
        = 64 * 1 * (P.q n) ^ (2 * n + 2) := by ring
      _ ≤ 64 * (2 ^ (n + 3) * abcDerivBase ^ (2 * (n + 1))) *
            (∏ i ∈ Finset.range (n + 1), (P.q i) ^ (16 * (i + 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 64 h1) h2
      _ = 64 * 2 ^ (n + 3) * abcDerivBase ^ (2 * (n + 1)) *
            (∏ i ∈ Finset.range (n + 1), (P.q i) ^ (16 * (i + 1))) := by ring
      _ ≤ P.q (n + 1) := hqg
  have hcast : (64 : ℝ) * (P.q n : ℝ) ^ (2 * n + 2) ≤ (P.q n : ℝ) * (c : ℝ) := by
    have : 64 * (P.q n) ^ (2 * n + 2) ≤ P.q n * c := hpow_le.trans_eq hmul_c.symm
    exact_mod_cast this
  rw [stageParamT_def]
  have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [hexp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hqn_pos _)]
  have hpow_succ : (P.q n : ℝ) ^ (2 * n + 2) = (P.q n : ℝ) * (P.q n : ℝ) ^ (2 * n + 1) := by
    rw [pow_succ']
  rw [hpow_succ] at hcast
  have hmul_le : (P.q n : ℝ) * (64 * (P.q n : ℝ) ^ (2 * n + 1)) ≤ (P.q n : ℝ) * (c : ℝ) := by
    have : (P.q n : ℝ) * (64 * (P.q n : ℝ) ^ (2 * n + 1)) =
        (64 : ℝ) * ((P.q n : ℝ) * (P.q n : ℝ) ^ (2 * n + 1)) := by ring
    linarith
  exact le_of_mul_le_mul_left hmul_le hqn_pos

private lemma ico_subcells_spec {c : ℕ} (hc : 0 < (c : ℝ)) {a b : ℝ} (ha0 : 0 ≤ a)
    (hb1 : b ≤ 1) (hgap : 2 ≤ (b - a) * (c : ℝ)) :
    let j₁ : ℕ := ⌈a * (c : ℝ)⌉₊
    let j₂ : ℕ := ⌊b * (c : ℝ)⌋₊
    (∀ j ∈ Finset.Ico j₁ j₂,
      j < c ∧ a ≤ (j : ℝ) / (c : ℝ) ∧ ((j : ℝ) + 1) / (c : ℝ) ≤ b) ∧
      (b - a) * (c : ℝ) - 2 ≤ ((Finset.Ico j₁ j₂).card : ℝ) := by
  intro j₁ j₂
  have hb0 : 0 ≤ b := ha0.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (by linarith : 0 ≤ (b - a) * (c : ℝ)) hc))
  have hj1_lt : (j₁ : ℝ) < a * (c : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg ha0 hc.le)
  have hj2_gt : b * (c : ℝ) - 1 < (j₂ : ℝ) := Nat.sub_one_lt_floor (b * (c : ℝ))
  have hj2_le : (j₂ : ℝ) ≤ b * (c : ℝ) := Nat.floor_le (mul_nonneg hb0 hc.le)
  have hj12_real : (j₁ : ℝ) < (j₂ : ℝ) := by linarith
  have hj12 : j₁ ≤ j₂ := Nat.cast_le.mp hj12_real.le
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hj
    have hj_ge : a * (c : ℝ) ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hge)
    have hj_succ_le : (j : ℝ) + 1 ≤ b * (c : ℝ) := by
      have hnat : j + 1 ≤ j₂ := hlt
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      exact hcast.trans hj2_le
    have hj_lt_c : j < c := by
      have hbc : b * (c : ℝ) ≤ (c : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 hc.le
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (c : ℝ) := by
        push_cast; exact hj_succ_le.trans hbc
      exact Nat.lt_of_succ_le (Nat.cast_le.mp hcast)
    exact ⟨hj_lt_c, (le_div_iff₀ hc).mpr hj_ge, (div_le_iff₀ hc).mpr hj_succ_le⟩
  · rw [Nat.card_Ico, Nat.cast_sub hj12]
    linarith

private lemma card_goodSubcells_ge (P : AbCScaleDenom) (n : ℕ) (bit : Bool) :
    let c : ℕ := P.q (n + 1) / P.q n
    let t : ℝ := stageParamT (n + 1) (P.q n)
    (1 - 12 * t) * (c : ℝ) ≤ ((goodSubcells P n bit).card : ℝ) := by
  classical
  intro c t
  have ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos n) (P.twenty_le_q n)
  have ht0 : 0 < t := ht.1
  have ht20 : t ≤ 1 / 20 := ht.2
  have hct : (64 : ℝ) ≤ (c : ℝ) * t := sixty_four_le_step_ratio_mul_stageParamT P n
  have hc_pos : 0 < (c : ℝ) := by
    by_contra! hle
    have : (c : ℝ) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ht0.le
    linarith
  have hc_ge : (1280 : ℝ) ≤ c := by
    have hmul := mul_le_mul_of_nonneg_left ht20 hc_pos.le
    linarith
  cases bit
  · -- `bit = false`: two disjoint intervals `[2t, 1/2 - t/2]` and `[1/2 + t/2, 1 - 2t]`
    have hspec1 := ico_subcells_spec hc_pos (a := 2 * t) (b := 1 / 2 - t / 2)
      (by linarith) (by linarith) (by
        have hlen : 3 / 8 ≤ 1 / 2 - t / 2 - 2 * t := by linarith
        have := mul_le_mul_of_nonneg_right hlen hc_pos.le
        linarith)
    have hspec2 := ico_subcells_spec hc_pos (a := 1 / 2 + t / 2) (b := 1 - 2 * t)
      (by linarith) (by linarith) (by
        have hlen : 3 / 8 ≤ (1 - 2 * t) - (1 / 2 + t / 2) := by linarith
        have := mul_le_mul_of_nonneg_right hlen hc_pos.le
        linarith)
    let I1 := Finset.Ico ⌈(2 * t) * (c : ℝ)⌉₊ ⌊(1 / 2 - t / 2) * (c : ℝ)⌋₊
    let I2 := Finset.Ico ⌈(1 / 2 + t / 2) * (c : ℝ)⌉₊ ⌊(1 - 2 * t) * (c : ℝ)⌋₊
    have hsub : I1 ∪ I2 ⊆ goodSubcells P n false := by
      intro j hj
      rw [goodSubcells]
      simp only [Finset.mem_filter, Finset.mem_range, isGoodSubcellProp, Bool.false_eq_true,
        ↓reduceIte]
      rcases Finset.mem_union.mp hj with hj1 | hj2
      · obtain ⟨hlt, ha, hb⟩ := hspec1.1 j hj1
        exact ⟨hlt, Or.inl ⟨ha, hb⟩⟩
      · obtain ⟨hlt, ha, hb⟩ := hspec2.1 j hj2
        exact ⟨hlt, Or.inr ⟨ha, hb⟩⟩
    have hdisj : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have hb := (hspec1.1 j hj1).2.2
      have ha := (hspec2.1 j hj2).2.1
      have h1 : ((j : ℝ) + 1) ≤ (1 / 2 - t / 2) * (c : ℝ) := (div_le_iff₀ hc_pos).mp hb
      have h2 : (1 / 2 + t / 2) * (c : ℝ) ≤ (j : ℝ) := (le_div_iff₀ hc_pos).mp ha
      have htc_pos : 0 < t * (c : ℝ) := mul_pos ht0 hc_pos
      have hexp1 : (1 / 2 - t / 2) * (c : ℝ) = (c : ℝ) / 2 - (t * (c : ℝ)) / 2 := by ring
      have hexp2 : (1 / 2 + t / 2) * (c : ℝ) = (c : ℝ) / 2 + (t * (c : ℝ)) / 2 := by ring
      linarith
    have hcard_le : ((I1.card + I2.card : ℕ) : ℝ) ≤ ((goodSubcells P n false).card : ℝ) := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    push_cast at hcard_le
    have hc1 := hspec1.2
    have hc2 := hspec2.2
    have hsum_alg : ((1 / 2 - t / 2 - 2 * t) * (c : ℝ) - 2) +
        (((1 - 2 * t) - (1 / 2 + t / 2)) * (c : ℝ) - 2) =
        (1 - 12 * t) * (c : ℝ) + (7 * ((c : ℝ) * t) - 4) := by ring
    linarith
  · -- `bit = true`: single interval `[5t, 1 - 5t]`
    have hspec := ico_subcells_spec hc_pos (a := 5 * t) (b := 1 - 5 * t)
      (by linarith) (by linarith) (by
        have hlen : 1 / 2 ≤ (1 - 5 * t) - 5 * t := by linarith
        have := mul_le_mul_of_nonneg_right hlen hc_pos.le
        linarith)
    let I := Finset.Ico ⌈(5 * t) * (c : ℝ)⌉₊ ⌊(1 - 5 * t) * (c : ℝ)⌋₊
    have hsub : I ⊆ goodSubcells P n true := by
      intro j hj
      rw [goodSubcells]
      simp only [Finset.mem_filter, Finset.mem_range, isGoodSubcellProp, ↓reduceIte]
      obtain ⟨hlt, ha, hb⟩ := hspec.1 j hj
      exact ⟨hlt, ha, hb⟩
    have hcard_le : (I.card : ℝ) ≤ ((goodSubcells P n true).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hc0 := hspec.2
    have halg : ((1 - 5 * t) - 5 * t) * (c : ℝ) - 2 =
        (1 - 12 * t) * (c : ℝ) + (2 * ((c : ℝ) * t) - 2) := by ring
    linarith

private lemma mem_goodSubcells_lt (P : AbCScaleDenom) (n : ℕ) (bit : Bool) {j : ℕ}
    (hj : j ∈ goodSubcells P n bit) : j < P.q (n + 1) / P.q n := by
  classical
  exact Finset.mem_range.mp (Finset.mem_of_mem_filter j hj)

private lemma mem_goodSubcells_prop (P : AbCScaleDenom) (n : ℕ) (bit : Bool) {j : ℕ}
    (hj : j ∈ goodSubcells P n bit) :
    isGoodSubcellProp (P.q (n + 1) / P.q n) (stageParamT (n + 1) (P.q n)) bit j := by
  classical
  exact (Finset.mem_filter.mp hj).2

private lemma goodCells_lt_q (P : AbCScaleDenom) (a : ℕ → Bool) :
    ∀ (n : ℕ), ∀ r ∈ goodCells P a n, r < P.q n
  | 0, r, hr => Finset.mem_range.mp hr
  | n + 1, r', hr' => by
    rw [goodCells, Finset.mem_biUnion] at hr'
    obtain ⟨r, hr, hj_img⟩ := hr'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj_img
    have hr_lt : r < P.q n := goodCells_lt_q P a n r hr
    have hj_lt : j < P.q (n + 1) / P.q n := mem_goodSubcells_lt P n (a n) hj
    have hmul_c : P.q n * (P.q (n + 1) / P.q n) = P.q (n + 1) :=
      Nat.mul_div_cancel' (P.q_dvd n)
    calc r * (P.q (n + 1) / P.q n) + j
        < r * (P.q (n + 1) / P.q n) + (P.q (n + 1) / P.q n) := Nat.add_lt_add_left hj_lt _
      _ = (r + 1) * (P.q (n + 1) / P.q n) := by ring
      _ ≤ P.q n * (P.q (n + 1) / P.q n) := Nat.mul_le_mul_right _ hr_lt
      _ = P.q (n + 1) := hmul_c

private lemma card_goodCells_succ (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) :
    (goodCells P a (n + 1)).card = (goodCells P a n).card * (goodSubcells P n (a n)).card := by
  let c : ℕ := P.q (n + 1) / P.q n
  have hc_pos : 0 < c :=
    Nat.div_pos (Nat.le_of_dvd (P.one_le_q (n + 1)) (P.q_dvd n)) (P.one_le_q n)
  rw [goodCells, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (add_right_injective _), Finset.sum_const,
      smul_eq_mul]
  · intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hx₂
    have hj1_lt : j₁ < c := mem_goodSubcells_lt P n (a n) hj₁
    have hj2_lt : j₂ < c := mem_goodSubcells_lt P n (a n) hj₂
    have hdiv1 : (r₁ * c + j₁) / c = r₁ := by
      rw [mul_comm r₁ c, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hj1_lt, add_zero]
    have hdiv2 : (r₂ * c + j₂) / c = r₂ := by
      rw [mul_comm r₂ c, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hj2_lt, add_zero]
    have : r₁ = r₂ := by rw [← hdiv1, ← heq, hdiv2]
    exact hne this

private lemma one_sub_sum_le_prod (f : ℕ → ℝ) (n : ℕ)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i ≤ 1) :
    1 - (∑ i ∈ Finset.range n, f i) ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hfk := hf k (Nat.lt_succ_self k)
    have h1_fk : 0 ≤ 1 - f k := sub_nonneg.mpr hfk.2
    have hih := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    rcases le_or_gt 0 (1 - ∑ i ∈ Finset.range k, f i) with hpos | hneg
    · calc 1 - (∑ i ∈ Finset.range k, f i + f k)
          ≤ (1 - ∑ i ∈ Finset.range k, f i) * (1 - f k) := by
            have : 0 ≤ (∑ i ∈ Finset.range k, f i) * f k :=
              mul_nonneg (Finset.sum_nonneg fun i hi ↦ (hf i (Nat.lt_succ_of_lt
                (Finset.mem_range.mp hi))).1) hfk.1
            linarith [show (1 - ∑ i ∈ Finset.range k, f i) * (1 - f k) =
              1 - (∑ i ∈ Finset.range k, f i + f k) +
                (∑ i ∈ Finset.range k, f i) * f k by ring]
        _ ≤ (∏ i ∈ Finset.range k, (1 - f i)) * (1 - f k) :=
            mul_le_mul_of_nonneg_right hih h1_fk
    · have hprod_nn : 0 ≤ (∏ i ∈ Finset.range k, (1 - f i)) * (1 - f k) :=
        mul_nonneg (Finset.prod_nonneg fun i hi ↦
          sub_nonneg.mpr (hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).2) h1_fk
      linarith [hfk.1]

private lemma three_quarters_le_card_goodCells_div_q (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) :
    3 / 4 ≤ ((goodCells P a n).card : ℝ) / (P.q n : ℝ) := by
  have hprod_le : ∏ i ∈ Finset.range n, (1 - 12 * stageParamT (i + 1) (P.q i)) ≤
      ((goodCells P a n).card : ℝ) / (P.q n : ℝ) := by
    induction n with
    | zero =>
      have hq0_pos : (0 : ℝ) < P.q 0 := by exact_mod_cast P.one_le_q 0
      simp [goodCells, div_self hq0_pos.ne']
    | succ k ih =>
      rw [Finset.prod_range_succ, card_goodCells_succ]
      let c : ℕ := P.q (k + 1) / P.q k
      have hmul_c : (P.q k : ℝ) * (c : ℝ) = P.q (k + 1) := by
        exact_mod_cast Nat.mul_div_cancel' (P.q_dvd k)
      have hqk_pos : (0 : ℝ) < P.q k := by exact_mod_cast P.one_le_q k
      have hq1_pos : (0 : ℝ) < P.q (k + 1) := by exact_mod_cast P.one_le_q (k + 1)
      have hc_pos : (0 : ℝ) < c := by
        by_contra! hle
        have : (P.q k : ℝ) * (c : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hqk_pos.le hle
        linarith
      have hdiv_c : 1 - 12 * stageParamT (k + 1) (P.q k) ≤
          ((goodSubcells P k (a k)).card : ℝ) / (c : ℝ) :=
        (le_div_iff₀ hc_pos).mpr (card_goodSubcells_ge P k (a k))
      have ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
      have h12_nn : 0 ≤ 1 - 12 * stageParamT (k + 1) (P.q k) := by linarith [ht.2]
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.range k, (1 - 12 * stageParamT (i + 1) (P.q i)) :=
        Finset.prod_nonneg fun i _ ↦ by
          have hti := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos i) (P.twenty_le_q i)
          linarith [hti.2]
      calc (∏ i ∈ Finset.range k, (1 - 12 * stageParamT (i + 1) (P.q i))) *
              (1 - 12 * stageParamT (k + 1) (P.q k))
          ≤ (((goodCells P a k).card : ℝ) / (P.q k : ℝ)) *
              (((goodSubcells P k (a k)).card : ℝ) / (c : ℝ)) :=
            mul_le_mul ih hdiv_c h12_nn (by positivity)
        _ = (((goodCells P a k).card * (goodSubcells P k (a k)).card : ℕ) : ℝ) /
              (P.q (k + 1) : ℝ) := by
            push_cast; rw [← hmul_c]; field_simp [hqk_pos.ne', hc_pos.ne']
  have hbern := one_sub_sum_le_prod (fun i ↦ 12 * stageParamT (i + 1) (P.q i)) n fun i _ ↦ by
    have hti := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos i) (P.twenty_le_q i)
    exact ⟨by linarith [hti.1], by linarith [hti.2]⟩
  have hgeom_sum : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsum_le : ∑ i ∈ Finset.range n, 12 * stageParamT (i + 1) (P.q i) ≤ 1 / 4 := by
    have hterm : ∀ i ∈ Finset.range n,
        12 * stageParamT (i + 1) (P.q i) ≤ (12 / 128 : ℝ) * (1 / 2 : ℝ) ^ i := fun i _ ↦ by
      have hqi_ge : (128 : ℝ) * (2 : ℝ) ^ i ≤ P.q i := by exact_mod_cast P.ge_mul_two_pow i
      have hqi_pow : (128 : ℝ) * (2 : ℝ) ^ i ≤ (P.q i : ℝ) ^ (2 * (i + 1) - 1) :=
        hqi_ge.trans (le_self_pow₀ (by exact_mod_cast P.one_le_q i) (by omega))
      rw [stageParamT_def]
      have hinv := inv_anti₀ (by positivity) hqi_pow
      have hrew : ((128 : ℝ) * (2 : ℝ) ^ i)⁻¹ = (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ i := by
        rw [mul_inv, ← inv_pow]; norm_num
      rw [hrew] at hinv
      linarith
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    calc ∑ i ∈ Finset.range n, 12 * stageParamT (i + 1) (P.q i)
        ≤ ∑ i ∈ Finset.range n, (12 / 128 : ℝ) * (1 / 2 : ℝ) ^ i := Finset.sum_le_sum hterm
      _ = (12 / 128 : ℝ) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
      _ = (12 / 128 : ℝ) * (2 - 2 * (1 / 2 : ℝ) ^ n) := by rw [hgeom_sum n]
      _ ≤ (12 / 128 : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  linarith

private lemma stageOrderIso_affine_on_goodSubcell (P : AbCScaleDenom)
    (hscale : ∀ k, P.scale k = 1) (n : ℕ) (bit : Bool) (r : ℕ) {j : ℕ}
    (hj : j ∈ goodSubcells P n bit) :
    let c : ℕ := P.q (n + 1) / P.q n
    let r' : ℕ := r * c + j
    ∀ x ∈ Icc ((r' : ℝ) / (P.q (n + 1) : ℝ)) (((r' : ℝ) + 1) / (P.q (n + 1) : ℝ)),
      stageOrderIso P n bit x - stageOrderIso P n bit ((r' : ℝ) / (P.q (n + 1) : ℝ)) =
        stageParamT (n + 1) (P.q n) * (x - (r' : ℝ) / (P.q (n + 1) : ℝ)) := by
  intro c r' x hx
  have hs1_eq : P.scale n = 1 := hscale n
  have hqn_pos : (0 : ℝ) < P.q n := by exact_mod_cast P.one_le_q n
  have hmul_c : (P.q n : ℝ) * (c : ℝ) = P.q (n + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (P.q_dvd n)
  have hq1_pos : (0 : ℝ) < P.q (n + 1) := by exact_mod_cast P.one_le_q (n + 1)
  have hc_pos : (0 : ℝ) < c := by
    by_contra! hle
    have : (P.q n : ℝ) * (c : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hqn_pos.le hle
    linarith
  have hj_lt : (j : ℝ) + 1 ≤ c := by exact_mod_cast mem_goodSubcells_lt P n bit hj
  have hj_prop := mem_goodSubcells_prop P n bit hj
  let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos n) (P.twenty_le_q n)
  let t : ℝ := stageParamT (n + 1) (P.q n)
  have ht0 : 0 < t := ht.1
  have ht20 : t ≤ 1 / 20 := ht.2
  have ht_sq0 : 0 ≤ t ^ 2 := sq_nonneg t
  let u₀ : ℝ := (r' : ℝ) / (P.q (n + 1) : ℝ)
  have hu₀_eq : (P.q n : ℝ) * u₀ = (r : ℝ) + (j : ℝ) / (c : ℝ) := by
    dsimp only [u₀, r']; push_cast; rw [← hmul_c]; field_simp [hqn_pos.ne', hc_pos.ne']
  have hx_lo : (r : ℝ) + (j : ℝ) / (c : ℝ) ≤ (P.q n : ℝ) * x := by
    rw [← hu₀_eq]; exact mul_le_mul_of_nonneg_left hx.1 hqn_pos.le
  have hx_hi : (P.q n : ℝ) * x ≤ (r : ℝ) + ((j : ℝ) + 1) / (c : ℝ) := by
    have hu1_eq : (P.q n : ℝ) * (((r' : ℝ) + 1) / (P.q (n + 1) : ℝ)) =
        (r : ℝ) + ((j : ℝ) + 1) / (c : ℝ) := by
      dsimp only [r']; push_cast; rw [← hmul_c]; field_simp [hqn_pos.ne', hc_pos.ne']; ring
    rw [← hu1_eq]; exact mul_le_mul_of_nonneg_left hx.2 hqn_pos.le
  have hper := scaledCyclicOrderIso_on_period (P.one_le_scale n) (P.one_le_q n) ht.1 ht.2 r
  have h_in_period : ∀ y : ℝ,
      (r : ℝ) + (j : ℝ) / (c : ℝ) ≤ (P.q n : ℝ) * y →
      (P.q n : ℝ) * y ≤ (r : ℝ) + ((j : ℝ) + 1) / (c : ℝ) →
      (P.q n : ℝ) * y ∈ Icc (((r : ℤ) : ℝ) * (P.scale n : ℝ))
        ((((r : ℤ) : ℝ) + 1) * (P.scale n : ℝ)) := fun y hy1 hy2 ↦ by
    rw [hs1_eq]; push_cast; simp only [mul_one]
    have h0 : 0 ≤ (j : ℝ) / (c : ℝ) := by positivity
    have h1 : ((j : ℝ) + 1) / (c : ℝ) ≤ 1 := (div_le_one hc_pos).mpr hj_lt
    exact ⟨by linarith, by linarith⟩
  have harg_id : ∀ y : ℝ, ((P.q n : ℝ) * y) / ((P.scale n : ℝ) * (P.q n : ℝ)) = y := fun y ↦ by
    rw [hs1_eq, Nat.cast_one, one_mul, mul_div_cancel_left₀ y hqn_pos.ne']
  have hs_cast : (P.scale n : ℝ) = 1 := by exact_mod_cast hs1_eq
  cases bit
  · rw [stageOrderIso_false]
    simp only [isGoodSubcellProp, Bool.false_eq_true, ↓reduceIte] at hj_prop
    have he_x := hper.1 ((P.q n : ℝ) * x) (h_in_period x hx_lo hx_hi)
    have he_0 := hper.1 ((P.q n : ℝ) * u₀)
      (h_in_period u₀ (le_of_eq hu₀_eq.symm) (by rw [hu₀_eq]; gcongr; norm_num))
    rw [harg_id x] at he_x
    rw [harg_id u₀] at he_0
    rw [hs_cast, one_mul, Int.cast_natCast, mul_one] at he_x he_0
    rcases hj_prop with ⟨hj_a, hj_b⟩ | ⟨hj_a, hj_b⟩
    · have hp2 := (hatHBase_affine_pieces ht0 ht20).2.1
      have hv_x := hp2 ((P.q n : ℝ) * x - (r : ℝ)) ⟨by linarith, by linarith⟩
      have hv_0 := hp2 ((P.q n : ℝ) * u₀ - (r : ℝ)) ⟨by linarith, by
        have : (j : ℝ) / (c : ℝ) ≤ ((j : ℝ) + 1) / (c : ℝ) := by gcongr; norm_num
        linarith⟩
      rw [hv_x] at he_x; rw [hv_0] at he_0
      have hmul_diff : (P.q n : ℝ) *
          (scaledCyclicOrderIso (P.one_le_scale n) (P.one_le_q n) ht.1 ht.2 x -
            scaledCyclicOrderIso (P.one_le_scale n) (P.one_le_q n) ht.1 ht.2 u₀) =
          (P.q n : ℝ) * (t * (x - u₀)) := by
        dsimp only [t] at hv_x hv_0 he_x he_0 ⊢
        linarith
      exact mul_left_cancel₀ hqn_pos.ne' hmul_diff
    · have hp4 := (hatHBase_affine_pieces ht0 ht20).2.2.2.1
      have hv_x := hp4 ((P.q n : ℝ) * x - (r : ℝ)) ⟨by linarith, by linarith⟩
      have hv_0 := hp4 ((P.q n : ℝ) * u₀ - (r : ℝ)) ⟨by linarith, by
        have : (j : ℝ) / (c : ℝ) ≤ ((j : ℝ) + 1) / (c : ℝ) := by gcongr; norm_num
        linarith⟩
      rw [hv_x] at he_x; rw [hv_0] at he_0
      have hmul_diff : (P.q n : ℝ) *
          (scaledCyclicOrderIso (P.one_le_scale n) (P.one_le_q n) ht.1 ht.2 x -
            scaledCyclicOrderIso (P.one_le_scale n) (P.one_le_q n) ht.1 ht.2 u₀) =
          (P.q n : ℝ) * (t * (x - u₀)) := by
        dsimp only [t] at hv_x hv_0 he_x he_0 ⊢
        linarith
      exact mul_left_cancel₀ hqn_pos.ne' hmul_diff
  · rw [stageOrderIso_true]
    simp only [isGoodSubcellProp, ↓reduceIte] at hj_prop
    obtain ⟨hj_a, hj_b⟩ := hj_prop
    have he_x := hper.2 ((P.q n : ℝ) * x) (h_in_period x hx_lo hx_hi)
    have he_0 := hper.2 ((P.q n : ℝ) * u₀)
      (h_in_period u₀ (le_of_eq hu₀_eq.symm) (by rw [hu₀_eq]; gcongr; norm_num))
    rw [harg_id x] at he_x
    rw [harg_id u₀] at he_0
    rw [hs_cast, one_mul, Int.cast_natCast, mul_one] at he_x he_0
    have hg3 := (hatHBaseHomeo_symm_affine_pieces ht0 ht20).2.2.1
    have hv_x := hg3 ((P.q n : ℝ) * x - (r : ℝ)) ⟨by linarith, by linarith⟩
    have hv_0 := hg3 ((P.q n : ℝ) * u₀ - (r : ℝ)) ⟨by linarith, by
      have : (j : ℝ) / (c : ℝ) ≤ ((j : ℝ) + 1) / (c : ℝ) := by gcongr; norm_num
      linarith⟩
    rw [hv_x] at he_x; rw [hv_0] at he_0
    have hmul_diff : (P.q n : ℝ) *
        ((scaledCyclicOrderIso (P.one_le_scale n) (P.one_le_q n) ht.1 ht.2).symm x -
          (scaledCyclicOrderIso (P.one_le_scale n) (P.one_le_q n) ht.1 ht.2).symm u₀) =
        (P.q n : ℝ) * (t * (x - u₀)) := by
      dsimp only [t] at hv_x hv_0 he_x he_0 ⊢
      linarith
    exact mul_left_cancel₀ hqn_pos.ne' hmul_diff

private lemma cumulOrderIso_affine_on_goodCells (P : AbCScaleDenom)
    (hscale : ∀ k, P.scale k = 1) (a : ℕ → Bool) :
    ∀ (n : ℕ), ∀ r ∈ goodCells P a n,
      ∀ x ∈ Icc ((r : ℝ) / (P.q n : ℝ)) (((r : ℝ) + 1) / (P.q n : ℝ)),
        cumulOrderIso P a n x - cumulOrderIso P a n ((r : ℝ) / (P.q n : ℝ)) =
          (∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i)) * (x - (r : ℝ) / (P.q n : ℝ))
  | 0, r, _, x, _ => by simp [cumulOrderIso_zero]
  | n + 1, r', hr', x, hx => by
    rw [goodCells, Finset.mem_biUnion] at hr'
    obtain ⟨r, hr, hj_img⟩ := hr'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj_img
    let c : ℕ := P.q (n + 1) / P.q n
    have hmul_c : (P.q n : ℝ) * (c : ℝ) = P.q (n + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (P.q_dvd n)
    have hqn_pos : (0 : ℝ) < P.q n := by exact_mod_cast P.one_le_q n
    have hq1_pos : (0 : ℝ) < P.q (n + 1) := by exact_mod_cast P.one_le_q (n + 1)
    have hj_lt : j < c := mem_goodSubcells_lt P n (a n) hj
    let u₀ : ℝ := ((r * c + j : ℕ) : ℝ) / (P.q (n + 1) : ℝ)
    let u₁ : ℝ := (((r * c + j : ℕ) : ℝ) + 1) / (P.q (n + 1) : ℝ)
    have hu₀_ge : (r : ℝ) / (P.q n : ℝ) ≤ u₀ := by
      dsimp only [u₀]
      rw [div_le_div_iff₀ hqn_pos hq1_pos, ← hmul_c]
      push_cast
      calc (r : ℝ) * ((P.q n : ℝ) * (c : ℝ))
          = ((r : ℝ) * (c : ℝ)) * (P.q n : ℝ) := by ring
        _ ≤ ((r : ℝ) * (c : ℝ) + (j : ℝ)) * (P.q n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg j)) hqn_pos.le
    have hu₁_le : u₁ ≤ ((r : ℝ) + 1) / (P.q n : ℝ) := by
      dsimp only [u₁]
      rw [div_le_div_iff₀ hq1_pos hqn_pos, ← hmul_c]
      have hnat : r * c + j + 1 ≤ (r + 1) * c := by
        calc r * c + j + 1 ≤ r * c + c := by omega
          _ = (r + 1) * c := by ring
      have hcast : (r : ℝ) * (c : ℝ) + (j : ℝ) + 1 ≤ ((r : ℝ) + 1) * (c : ℝ) := by
        exact_mod_cast hnat
      push_cast
      calc ((r : ℝ) * (c : ℝ) + (j : ℝ) + 1) * (P.q n : ℝ)
          ≤ (((r : ℝ) + 1) * (c : ℝ)) * (P.q n : ℝ) :=
            mul_le_mul_of_nonneg_right hcast hqn_pos.le
        _ = ((r : ℝ) + 1) * ((P.q n : ℝ) * (c : ℝ)) := by ring
    have hf_in : ∀ y ∈ Icc u₀ u₁,
        stageOrderIso P n (a n) y ∈
          Icc ((r : ℝ) / (P.q n : ℝ)) (((r : ℝ) + 1) / (P.q n : ℝ)) := fun y hy ↦ by
      have hfix0 : stageOrderIso P n (a n) ((r : ℝ) / (P.q n : ℝ)) = (r : ℝ) / (P.q n : ℝ) := by
        simpa only [Int.cast_natCast] using stageOrderIso_div_q_of_le P le_rfl (a n) (r : ℤ)
      have hfix1 : stageOrderIso P n (a n) (((r : ℝ) + 1) / (P.q n : ℝ)) =
          ((r : ℝ) + 1) / (P.q n : ℝ) := by
        simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using
          stageOrderIso_div_q_of_le P le_rfl (a n) ((r : ℤ) + 1)
      exact ⟨by rw [← hfix0]; exact (stageOrderIso P n (a n)).monotone (hu₀_ge.trans hy.1),
        ((stageOrderIso P n (a n)).monotone (hy.2.trans hu₁_le)).trans_eq hfix1⟩
    have hih_x := cumulOrderIso_affine_on_goodCells P hscale a n r hr
      (stageOrderIso P n (a n) x) (hf_in x hx)
    have hih_0 := cumulOrderIso_affine_on_goodCells P hscale a n r hr
      (stageOrderIso P n (a n) u₀) (hf_in u₀ ⟨le_rfl, hx.1.trans hx.2⟩)
    have hstage := stageOrderIso_affine_on_goodSubcell P hscale n (a n) r hj x hx
    simp only [cumulOrderIso_succ, OrderIso.trans_apply, Finset.prod_range_succ]
    change cumulOrderIso P a n (stageOrderIso P n (a n) x) -
        cumulOrderIso P a n (stageOrderIso P n (a n) u₀) =
      (∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i)) *
        stageParamT (n + 1) (P.q n) * (x - u₀)
    calc cumulOrderIso P a n (stageOrderIso P n (a n) x) -
            cumulOrderIso P a n (stageOrderIso P n (a n) u₀)
        = (cumulOrderIso P a n (stageOrderIso P n (a n) x) -
            cumulOrderIso P a n ((r : ℝ) / (P.q n : ℝ))) -
          (cumulOrderIso P a n (stageOrderIso P n (a n) u₀) -
            cumulOrderIso P a n ((r : ℝ) / (P.q n : ℝ))) := by ring
      _ = (∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i)) *
            (stageOrderIso P n (a n) x - stageOrderIso P n (a n) u₀) := by
          rw [hih_x, hih_0]; ring
      _ = (∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i)) *
            stageParamT (n + 1) (P.q n) * (x - u₀) := by
          rw [hstage]; ring

private lemma pairwiseDisjoint_q_grid_arcs {q : ℕ} (hq : 1 ≤ q) :
    PairwiseDisjoint (↑(Finset.range q) : Set ℕ)
      (fun r : ℕ ↦ circleIoo ((r : ℝ) / (q : ℝ)) (((r : ℝ) + 1) / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro z ⟨hz₁, hz₂⟩
  have hr1_lt : r₁ < q := Finset.mem_range.mp hr₁
  have hr2_lt : r₂ < q := Finset.mem_range.mp hr₂
  have hr1_le : (r₁ : ℝ) + 1 ≤ q := by exact_mod_cast hr1_lt
  have hr2_le : (r₂ : ℝ) + 1 ≤ q := by exact_mod_cast hr2_lt
  obtain ⟨u₁, hu₁, rfl⟩ := (mem_circleIoo_iff _ _ _).mp hz₁
  obtain ⟨u₂, hu₂, hu_eq⟩ := (mem_circleIoo_iff _ _ _).mp hz₂
  have hu1_0 : 0 < u₁ := lt_of_le_of_lt (by positivity) hu₁.1
  have hu1_1 : u₁ < 1 := lt_of_lt_of_le hu₁.2 ((div_le_one hq_pos).mpr hr1_le)
  have hu2_0 : 0 < u₂ := lt_of_le_of_lt (by positivity) hu₂.1
  have hu2_1 : u₂ < 1 := lt_of_lt_of_le hu₂.2 ((div_le_one hq_pos).mpr hr2_le)
  obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u₂ u₁).mp hu_eq
  have hm_gt : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  have hm_lt : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero] at hm
  have hu12 : u₂ = u₁ := sub_eq_zero.mp hm
  rw [hu12] at hu₂
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hle : ((r₁ : ℝ) + 1) / (q : ℝ) ≤ (r₂ : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hq_pos.le
    linarith [hu₁.2, hu₂.1]
  · exact hne heq
  · have hle : ((r₂ : ℝ) + 1) / (q : ℝ) ≤ (r₁ : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hq_pos.le
    linarith [hu₂.2, hu₁.1]

/-- **Lemma 5.2 (§5.1, line 744)**: when $s_k = 1$ for every $k \in \mathbb{N}$ (the Section 4.1
conjugation maps $h_{\mathbf{a}, n}$), the normalized conjugating homeomorphism $H_{\mathbf{a}}$ is
singular (`IsSingularConjugacy`). -/
theorem isSingularConjugacy_limitConjHomeo_of_scale_one (P : AbCScaleDenom)
    (hscale : ∀ k, P.scale k = 1) {α : ℝ} (hα : Irrational α) (a : ℕ → Bool)
    {T_a : SmoothCircleDiff} (hhat : Tendsto (abcHatDiff P α a) atTop (𝓝 T_a)) :
    IsSingularConjugacy (limitConjHomeo P hα a hhat) := by
  let H_a := limitConjHomeo P hα a hhat
  have hSpec := limitConjHomeo_spec P hα a hhat
  obtain ⟨-, -, -, hdich, -⟩ :=
    unique_invariantProbMeasure_of_conj T_a hα H_a hSpec.1 hSpec.2.2.1
  rcases hdich with hac | hsing
  · exfalso
    let C_step : ℕ → Set UnitAddCircle := fun n ↦
      ⋃ r ∈ goodCells P a n, circleIoo ((r : ℝ) / (P.q n : ℝ)) (((r : ℝ) + 1) / (P.q n : ℝ))
    have hC_meas : ∀ n : ℕ, MeasurableSet (C_step n) := fun n ↦
      Finset.measurableSet_biUnion _ fun r _ ↦ (isOpen_circleIoo _ _).measurableSet
    have hC_anti : Antitone C_step := by
      refine antitone_nat_of_succ_le fun n z hz ↦ ?_
      simp only [C_step, mem_iUnion] at hz ⊢
      obtain ⟨r', hr', hz_arc⟩ := hz
      rw [goodCells, Finset.mem_biUnion] at hr'
      obtain ⟨r, hr, hj_img⟩ := hr'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj_img
      obtain ⟨x, hx, rfl⟩ := (mem_circleIoo_iff _ _ _).mp hz_arc
      let c : ℕ := P.q (n + 1) / P.q n
      have hmul_c : (P.q n : ℝ) * (c : ℝ) = P.q (n + 1) := by
        exact_mod_cast Nat.mul_div_cancel' (P.q_dvd n)
      have hqn_pos : (0 : ℝ) < P.q n := by exact_mod_cast P.one_le_q n
      have hq1_pos : (0 : ℝ) < P.q (n + 1) := by exact_mod_cast P.one_le_q (n + 1)
      have hj_lt : j < c := mem_goodSubcells_lt P n (a n) hj
      have hlo : (r : ℝ) / (P.q n : ℝ) ≤ ((r * c + j : ℕ) : ℝ) / (P.q (n + 1) : ℝ) := by
        rw [div_le_div_iff₀ hqn_pos hq1_pos, ← hmul_c]
        push_cast
        calc (r : ℝ) * ((P.q n : ℝ) * (c : ℝ))
            = ((r : ℝ) * (c : ℝ)) * (P.q n : ℝ) := by ring
          _ ≤ ((r : ℝ) * (c : ℝ) + (j : ℝ)) * (P.q n : ℝ) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg j)) hqn_pos.le
      have hhi : (((r * c + j : ℕ) : ℝ) + 1) / (P.q (n + 1) : ℝ) ≤
          ((r : ℝ) + 1) / (P.q n : ℝ) := by
        rw [div_le_div_iff₀ hq1_pos hqn_pos, ← hmul_c]
        have hnat : r * c + j + 1 ≤ (r + 1) * c := by
          calc r * c + j + 1 ≤ r * c + c := by omega
            _ = (r + 1) * c := by ring
        have hcast : (r : ℝ) * (c : ℝ) + (j : ℝ) + 1 ≤ ((r : ℝ) + 1) * (c : ℝ) := by
          exact_mod_cast hnat
        push_cast
        calc ((r : ℝ) * (c : ℝ) + (j : ℝ) + 1) * (P.q n : ℝ)
            ≤ (((r : ℝ) + 1) * (c : ℝ)) * (P.q n : ℝ) :=
              mul_le_mul_of_nonneg_right hcast hqn_pos.le
          _ = ((r : ℝ) + 1) * ((P.q n : ℝ) * (c : ℝ)) := by ring
      exact ⟨r, hr, (mem_circleIoo_iff _ _ _).mpr ⟨x, ⟨hlo.trans_lt hx.1, hx.2.trans_le hhi⟩, rfl⟩⟩
    have hC_step_ge : ∀ n : ℕ, ENNReal.ofReal (3 / 4) ≤ AddCircle.haarAddCircle (C_step n) := by
      intro n
      have hqn_pos : (0 : ℝ) < P.q n := by exact_mod_cast P.one_le_q n
      have hqn1 : (1 : ℝ) ≤ P.q n := by exact_mod_cast P.one_le_q n
      have hsub_range : (↑(goodCells P a n) : Set ℕ) ⊆ ↑(Finset.range (P.q n)) := fun r hr ↦
        Finset.mem_coe.mpr (Finset.mem_range.mpr (goodCells_lt_q P a n r (Finset.mem_coe.mp hr)))
      have hdisj : PairwiseDisjoint (↑(goodCells P a n) : Set ℕ)
          (fun r : ℕ ↦ circleIoo ((r : ℝ) / (P.q n : ℝ)) (((r : ℝ) + 1) / (P.q n : ℝ))) :=
        (pairwiseDisjoint_q_grid_arcs (P.one_le_q n)).subset hsub_range
      have hm_eq := measure_biUnion_finset (μ := AddCircle.haarAddCircle) hdisj
        (fun r _ ↦ (isOpen_circleIoo _ _).measurableSet)
      change AddCircle.haarAddCircle (C_step n) = _ at hm_eq
      rw [hm_eq]
      have hlen : ∀ r : ℕ, (((r : ℝ) + 1) / (P.q n : ℝ)) - ((r : ℝ) / (P.q n : ℝ)) =
          1 / (P.q n : ℝ) := fun r ↦ by field_simp [hqn_pos.ne']; ring
      have h1_le : 1 / (P.q n : ℝ) ≤ 1 := div_le_one_of_le₀ hqn1 hqn_pos.le
      have hsum_eq : (∑ r ∈ goodCells P a n,
            AddCircle.haarAddCircle
              (circleIoo ((r : ℝ) / (P.q n : ℝ)) (((r : ℝ) + 1) / (P.q n : ℝ)))) =
          ENNReal.ofReal (((goodCells P a n).card : ℝ) / (P.q n : ℝ)) := by
        calc _ = ∑ _r ∈ goodCells P a n, ENNReal.ofReal (1 / (P.q n : ℝ)) :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [haarAddCircle_circleIoo (by rw [hlen r]; exact h1_le), hlen r]
          _ = ((goodCells P a n).card : ℝ≥0∞) * ENNReal.ofReal (1 / (P.q n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal (((goodCells P a n).card : ℝ) * (1 / (P.q n : ℝ))) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ = ENNReal.ofReal (((goodCells P a n).card : ℝ) / (P.q n : ℝ)) := by
              rw [mul_one_div]
      rw [hsum_eq]
      exact ENNReal.ofReal_le_ofReal (three_quarters_le_card_goodCells_div_q P a n)
    let C : Set UnitAddCircle := ⋂ n : ℕ, C_step n
    have hC_meas_all : MeasurableSet C := MeasurableSet.iInter hC_meas
    have hC_haar_ge : ENNReal.ofReal (3 / 4) ≤ AddCircle.haarAddCircle C := by
      have hcont := hC_anti.measure_iInter (fun n ↦ (hC_meas n).nullMeasurableSet)
        ⟨0, measure_ne_top AddCircle.haarAddCircle _⟩
      rw [hcont]
      exact le_iInf hC_step_ge
    have hsm_F : StrictMono (limitConjLift P a) := strictMono_limitConjLift P hα a hhat
    have hprod_le_pow_all : ∀ m : ℕ,
        ∏ i ∈ Finset.range m, stageParamT (i + 1) (P.q i) ≤ (1 / 20 : ℝ) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        have htk := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
        exact mul_le_mul ih htk.2 htk.1.le (by positivity)
    have himg_bound : ∀ n : ℕ,
        AddCircle.haarAddCircle (H_a '' C) ≤ ENNReal.ofReal ((1 / 20 : ℝ) ^ n) := fun n ↦ by
      have hsub_step : H_a '' C ⊆ H_a '' C_step n := Set.image_mono (iInter_subset C_step n)
      have himg_union : H_a '' C_step n =
          ⋃ r ∈ goodCells P a n,
            H_a '' circleIoo ((r : ℝ) / (P.q n : ℝ)) (((r : ℝ) + 1) / (P.q n : ℝ)) := by
        simp only [C_step, image_iUnion]
      have hqn_pos : (0 : ℝ) < P.q n := by exact_mod_cast P.one_le_q n
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i) :=
        Finset.prod_nonneg fun i _ ↦
          (stageParamT_pos_and_le_one_twentieth (Nat.succ_pos i) (P.twenty_le_q i)).1.le
      have hprod_le_pow : ∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i) ≤
          (1 / 20 : ℝ) ^ n := hprod_le_pow_all n
      have hprod_le1 : ∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i) ≤ 1 :=
        hprod_le_pow.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have hcell_le : ∀ r ∈ goodCells P a n,
          AddCircle.haarAddCircle
            (H_a '' circleIoo ((r : ℝ) / (P.q n : ℝ)) (((r : ℝ) + 1) / (P.q n : ℝ))) ≤
          ENNReal.ofReal ((1 / (P.q n : ℝ)) *
            ∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i)) := fun r hr ↦ by
        let u := (r : ℝ) / (P.q n : ℝ)
        let v := ((r : ℝ) + 1) / (P.q n : ℝ)
        have hsub_arc : H_a '' circleIoo u v ⊆
            circleIoo (limitConjLift P a u) (limitConjLift P a v) := by
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨x, hx, rfl⟩ := (mem_circleIoo_iff u v w).mp hw
          dsimp only [H_a]
          rw [← limitConjLift_coe P hα a hhat x, mem_circleIoo_iff]
          exact ⟨limitConjLift P a x, ⟨hsm_F hx.1, hsm_F hx.2⟩, rfl⟩
        have hFv_sub : limitConjLift P a v - limitConjLift P a u =
            (1 / (P.q n : ℝ)) * ∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i) := by
          have hv_eq := limitConjLift_div_q_eq_cumulOrderIso P a n ((r : ℤ) + 1)
          have hu_eq := limitConjLift_div_q_eq_cumulOrderIso P a n (r : ℤ)
          push_cast at hv_eq hu_eq
          change limitConjLift P a v - limitConjLift P a u = _
          dsimp only [u, v]
          rw [hv_eq, hu_eq, cumulOrderIso_affine_on_goodCells P hscale a n r hr
            (((r : ℝ) + 1) / (P.q n : ℝ))
            ⟨div_le_div_of_nonneg_right (by linarith) hqn_pos.le, le_rfl⟩]
          have : (((r : ℝ) + 1) / (P.q n : ℝ)) - ((r : ℝ) / (P.q n : ℝ)) = 1 / (P.q n : ℝ) := by
            field_simp [hqn_pos.ne']; ring
          rw [this, mul_comm]
        have hlen_le1 : limitConjLift P a v - limitConjLift P a u ≤ 1 := by
          rw [hFv_sub]
          calc (1 / (P.q n : ℝ)) * ∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i)
              ≤ 1 * 1 := mul_le_mul (div_le_one_of_le₀ (by exact_mod_cast P.one_le_q n) hqn_pos.le)
                  hprod_le1 hprod_nn zero_le_one
            _ = 1 := one_mul 1
        exact (measure_mono hsub_arc).trans_eq
          ((haarAddCircle_circleIoo hlen_le1).trans (congrArg ENNReal.ofReal hFv_sub))
      have hcard_le_q : ((goodCells P a n).card : ℝ) ≤ P.q n := by
        have hsub_r : goodCells P a n ⊆ Finset.range (P.q n) := fun r hr ↦
          Finset.mem_range.mpr (goodCells_lt_q P a n r hr)
        simpa using Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub_r)
      calc AddCircle.haarAddCircle (H_a '' C)
          ≤ AddCircle.haarAddCircle (H_a '' C_step n) := measure_mono hsub_step
        _ ≤ ∑ r ∈ goodCells P a n, AddCircle.haarAddCircle
              (H_a '' circleIoo ((r : ℝ) / (P.q n : ℝ)) (((r : ℝ) + 1) / (P.q n : ℝ))) := by
            rw [himg_union]; exact measure_biUnion_finset_le _ _
        _ ≤ ∑ _r ∈ goodCells P a n, ENNReal.ofReal ((1 / (P.q n : ℝ)) *
              ∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i)) :=
            Finset.sum_le_sum hcell_le
        _ = ENNReal.ofReal ((((goodCells P a n).card : ℝ) / (P.q n : ℝ)) *
              ∏ i ∈ Finset.range n, stageParamT (i + 1) (P.q i)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (1 * (1 / 20 : ℝ) ^ n) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul ((div_le_one hqn_pos).mpr hcard_le_q)
              hprod_le_pow hprod_nn zero_le_one)
        _ = ENNReal.ofReal ((1 / 20 : ℝ) ^ n) := by rw [one_mul]
    have htend0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 20 : ℝ) ^ n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have himg_zero : AddCircle.haarAddCircle (H_a '' C) = 0 :=
      nonpos_iff_eq_zero.mp (ge_of_tendsto' htend0 himg_bound)
    have himg_meas : MeasurableSet (H_a '' C) := by
      rw [Homeomorph.image_eq_preimage_symm]
      exact H_a.symm.continuous.measurable hC_meas_all
    have hmu_zero : invariantProbMeasure H_a (H_a '' C) = 0 := hac.1 himg_zero
    rw [invariantProbMeasure, Measure.map_apply H_a.continuous.measurable himg_meas,
      Set.preimage_image_eq C H_a.injective] at hmu_zero
    rw [hmu_zero] at hC_haar_ge
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (3 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact not_le_of_gt hpos hC_haar_ge
  · exact hsing

end Lemma52SingularConjugacy

section Lemma53AbsolutelyContinuousConjugacy

private lemma stageDiff_fix_of_notMem_badArcs (P : AbCScaleDenom) (k : ℕ) (bit : Bool)
    {z : UnitAddCircle}
    (hz : z ∉ ⋃ m ∈ Finset.range (P.q k),
      circleIoo ((m : ℝ) / (P.q k : ℝ))
        (((m : ℝ) / (P.q k : ℝ)) + 1 / ((P.scale k : ℝ) * (P.q k : ℝ)))) :
    P.stageDiff k bit z = z := by
  induction z using QuotientAddGroup.induction_on with | H x₀ =>
  let x : ℝ := Int.fract x₀
  have hx_coe : (x : UnitAddCircle) = (x₀ : UnitAddCircle) :=
    (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x x₀).mpr
      ⟨-⌊x₀⌋, by dsimp [x]; rw [Int.fract]; push_cast; ring⟩
  rw [← hx_coe] at hz ⊢
  have hx0 : 0 ≤ x := Int.fract_nonneg x₀
  have hx1 : x < 1 := Int.fract_lt_one x₀
  have hqk_pos : (0 : ℝ) < P.q k := by exact_mod_cast P.one_le_q k
  have hsk_pos : (0 : ℝ) < P.scale k := by exact_mod_cast P.one_le_scale k
  let m_int : ℤ := ⌊(P.q k : ℝ) * x⌋
  have hm_nonneg : 0 ≤ m_int := Int.floor_nonneg.mpr (by positivity)
  have hm_lt : m_int < (P.q k : ℤ) := by
    rw [Int.floor_lt]; push_cast; nlinarith
  let m : ℕ := m_int.toNat
  have hm_cast : (m : ℤ) = m_int := Int.toNat_of_nonneg hm_nonneg
  have hm_range : m ∈ Finset.range (P.q k) := Finset.mem_range.mpr (by omega)
  have hm_fl : (⌊(P.q k : ℝ) * x⌋ : ℝ) = (m : ℝ) := by exact_mod_cast hm_cast.symm
  let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
  have hfr_cases : (P.scale k : ℝ) * Int.fract ((P.q k : ℝ) * x) = 0 ∨
      1 ≤ (P.scale k : ℝ) * Int.fract ((P.q k : ℝ) * x) := by
    by_contra! hmid
    apply hz
    rw [mem_iUnion₂]
    refine ⟨m, hm_range, (mem_circleIoo_iff _ _ _).mpr ⟨x, ⟨?_, ?_⟩, rfl⟩⟩
    · have hfr_pos : 0 < Int.fract ((P.q k : ℝ) * x) := by
        have hnn : 0 ≤ Int.fract ((P.q k : ℝ) * x) := Int.fract_nonneg _
        exact lt_of_le_of_ne hnn fun h0 ↦ hmid.1 (by rw [← h0, mul_zero])
      rw [Int.fract, hm_fl] at hfr_pos
      exact (div_lt_iff₀ hqk_pos).mpr (by linarith)
    · have hfr_lt : Int.fract ((P.q k : ℝ) * x) < 1 / (P.scale k : ℝ) :=
        (lt_div_iff₀' hsk_pos).mpr hmid.2
      rw [Int.fract, hm_fl] at hfr_lt
      have h1 : x < ((m : ℝ) + 1 / (P.scale k : ℝ)) / (P.q k : ℝ) :=
        (lt_div_iff₀ hqk_pos).mpr (by linarith)
      refine h1.trans_le (le_of_eq ?_)
      field_simp [hqk_pos.ne', hsk_pos.ne']
  have hF_fix : scaledCyclicLift (P.scale k) (P.q k) (stageParamT (k + 1) (P.q k)) x = x := by
    rw [scaledCyclicLift_def]
    rcases hfr_cases with h0 | h1
    · rw [h0, hatHDelta_eq_zero_of_le ht.1 ht.2 ht.1.le, mul_zero, add_zero]
    · rw [hatHDelta_eq_zero_of_ge ht.1 ht.2 (by linarith [ht.1]), mul_zero, add_zero]
  rw [← stageOrderIso_coe P k bit x]
  cases bit
  · rw [stageOrderIso_false]
    exact congrArg ((↑) : ℝ → UnitAddCircle) hF_fix
  · rw [stageOrderIso_true]
    have hsymm : (scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2).symm x = x :=
      (scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2).symm_apply_eq.mpr
        hF_fix.symm
    exact congrArg ((↑) : ℝ → UnitAddCircle) hsymm

/-- **Lemma 5.3 (§5.1, line 801)**: when $s_k \ge 2^{k + 2}$ for every $k \in \mathbb{N}$ (the
Subsection 5.1 rescaled conjugation maps $\overline{h}_{\mathbf{a}, n}$), the normalized conjugating
homeomorphism $\overline{H}_{\mathbf{a}}$ is absolutely continuous
(`IsAbsolutelyContinuousConjugacy`). -/
theorem isAbsolutelyContinuousConjugacy_limitConjHomeo_of_scale_two_pow (P : AbCScaleDenom)
    (hscale : ∀ k, 2 ^ (k + 2) ≤ P.scale k) {α : ℝ} (hα : Irrational α) (a : ℕ → Bool)
    {T_a : SmoothCircleDiff} (hhat : Tendsto (abcHatDiff P α a) atTop (𝓝 T_a)) :
    IsAbsolutelyContinuousConjugacy (limitConjHomeo P hα a hhat) := by
  let H_a := limitConjHomeo P hα a hhat
  have hSpec := limitConjHomeo_spec P hα a hhat
  obtain ⟨-, -, -, hdich, -⟩ :=
    unique_invariantProbMeasure_of_conj T_a hα H_a hSpec.1 hSpec.2.2.1
  rcases hdich with hac | hsing
  · exact hac
  · exfalso
    let B_k : ℕ → Set UnitAddCircle := fun k ↦
      ⋃ m ∈ Finset.range (P.q k),
        circleIoo ((m : ℝ) / (P.q k : ℝ))
          (((m : ℝ) / (P.q k : ℝ)) + 1 / ((P.scale k : ℝ) * (P.q k : ℝ)))
    let B_all : Set UnitAddCircle := ⋃ k : ℕ, B_k k
    let X : Set UnitAddCircle := B_allᶜ
    have hHa_id_on_X : ∀ z ∈ X, H_a z = z := fun z hz ↦ by
      have hcum_id : ∀ n : ℕ, cumulConjContMap P a n z = z := fun n ↦ by
        induction n with
        | zero => rfl
        | succ k ih =>
          change cumulConjDiff P a k (P.stageDiff k (a k) z) = z
          have hz_not : z ∉ B_k k := fun hk ↦ hz (mem_iUnion.mpr ⟨k, hk⟩)
          rw [stageDiff_fix_of_notMem_badArcs P k (a k) hz_not]
          exact ih
      have htend := tendsto_apply_of_tendsto_continuousMap hSpec.2.2.2.2.1 z
      change Tendsto (fun n ↦ cumulConjContMap P a n z) atTop (𝓝 (H_a z)) at htend
      simp only [hcum_id] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have hBk_le : ∀ k : ℕ,
        AddCircle.haarAddCircle (B_k k) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by
      intro k
      have hqk_pos : (0 : ℝ) < P.q k := by exact_mod_cast P.one_le_q k
      have hsk_pos : (0 : ℝ) < P.scale k := by exact_mod_cast P.one_le_scale k
      have hsk_ge : (2 : ℝ) ^ (k + 2) ≤ P.scale k := by exact_mod_cast hscale k
      have h1_le : 1 / ((P.scale k : ℝ) * (P.q k : ℝ)) ≤ 1 :=
        div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast P.one_le_scale k) (by exact_mod_cast P.one_le_q k)) (by positivity)
      have hinv_le : 1 / (P.scale k : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
        have hrew : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ (k + 2) := by
          have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [pow_add, one_div (2 : ℝ), inv_pow]; field_simp [h2]; ring
        rw [hrew]
        exact one_div_le_one_div_of_le (by positivity) hsk_ge
      calc AddCircle.haarAddCircle (B_k k)
          ≤ ∑ m ∈ Finset.range (P.q k), AddCircle.haarAddCircle
              (circleIoo ((m : ℝ) / (P.q k : ℝ))
                (((m : ℝ) / (P.q k : ℝ)) + 1 / ((P.scale k : ℝ) * (P.q k : ℝ)))) :=
            measure_biUnion_finset_le _ _
        _ = ∑ _m ∈ Finset.range (P.q k),
              ENNReal.ofReal (1 / ((P.scale k : ℝ) * (P.q k : ℝ))) :=
            Finset.sum_congr rfl fun m _ ↦ by
              have hdiff : (((m : ℝ) / (P.q k : ℝ)) + 1 / ((P.scale k : ℝ) * (P.q k : ℝ))) -
                  ((m : ℝ) / (P.q k : ℝ)) = 1 / ((P.scale k : ℝ) * (P.q k : ℝ)) :=
                add_sub_cancel_left _ _
              rw [haarAddCircle_circleIoo (hdiff.trans_le h1_le), hdiff]
        _ = ENNReal.ofReal (1 / (P.scale k : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; field_simp [hqk_pos.ne', hsk_pos.ne']
        _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hinv_le
    have hBall_le : AddCircle.haarAddCircle B_all ≤ ENNReal.ofReal (1 / 2) := by
      have hsum_real : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)
      have htsum_eq : (∑' k : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) = 1 / 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      calc AddCircle.haarAddCircle B_all
          ≤ ∑' k : ℕ, AddCircle.haarAddCircle (B_k k) := measure_iUnion_le B_k
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
            tsum_le_tsum hBk_le
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real).symm
        _ = ENNReal.ofReal (1 / 2) := by rw [htsum_eq]
    obtain ⟨S, hS_meas, hS_mu, hS_compl⟩ := hsing
    have hSX_sub : S ∩ X ⊆ H_a ⁻¹' S := fun z ⟨hzS, hzX⟩ ↦ by
      rw [mem_preimage, hHa_id_on_X z hzX]; exact hzS
    have hpre_zero : AddCircle.haarAddCircle (H_a ⁻¹' S) = 0 := by
      rwa [invariantProbMeasure, Measure.map_apply H_a.continuous.measurable hS_meas] at hS_mu
    have hSX_zero : AddCircle.haarAddCircle (S ∩ X) = 0 := measure_mono_null hSX_sub hpre_zero
    have hX_zero : AddCircle.haarAddCircle X = 0 := by
      have hsub : X ⊆ (S ∩ X) ∪ Sᶜ := fun z hzX ↦ by
        by_cases hzS : z ∈ S
        · exact Or.inl ⟨hzS, hzX⟩
        · exact Or.inr hzS
      exact measure_mono_null hsub (measure_union_null hSX_zero hS_compl)
    have huniv_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := by
      calc (1 : ℝ≥0∞) = AddCircle.haarAddCircle (Set.univ : Set UnitAddCircle) := measure_univ.symm
        _ = AddCircle.haarAddCircle (B_all ∪ X) := by rw [union_compl_self]
        _ ≤ AddCircle.haarAddCircle B_all + AddCircle.haarAddCircle X := measure_union_le _ _
        _ = AddCircle.haarAddCircle B_all := by rw [hX_zero, add_zero]
        _ ≤ ENNReal.ofReal (1 / 2) := hBall_le
    have hlt1 : ENNReal.ofReal (1 / 2) < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact not_le_of_gt hlt1 huniv_le

end Lemma53AbsolutelyContinuousConjugacy

section RealizationInProposition31AndTheoremA

/-- **Subsection 5.1 singular realization (`prop_main_singular`)**: for every Liouville number
$\alpha$, there exists a continuous injective map $\Psi : \{0, 1\}^\mathbb{N} \to
\mathcal{H}^\infty_\alpha$ satisfying `(R1)` and `(R2)` such that for every $\mathbf{a} \in
\{0, 1\}^\mathbb{N}$, the unique normalized conjugating homeomorphism $H_{\mathbf{a}} \in
\mathcal{H}$ ($H_{\mathbf{a}}(0) = 0$, $H_{\mathbf{a}} \circ R_\alpha \circ H_{\mathbf{a}}^{-1} =
\Psi(\mathbf{a})$) is **singular**. -/
theorem prop_main_singular {α : ℝ} (hα : Liouville α) :
    ∃ Ψ : (ℕ → Bool) → HInftyAlpha α,
      Continuous Ψ ∧
      Injective Ψ ∧
      (∀ a b : ℕ → Bool,
        TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1) ∧
      (∀ a b : ℕ → Bool,
        ¬ TauCeti.eZero a b →
          ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) ∧
      (∀ a : ℕ → Bool, ∃ H : UnitAddCircle ≃ₜ UnitAddCircle,
        H ∈ orientPresHomeos ∧ H 0 = 0 ∧
        ⇑H ∘ circleRotation α ∘ ⇑H.symm = ⇑(Ψ a).1 ∧ IsSingularConjugacy H) := by
  let D := buildLiouvilleAbCData hα
  obtain ⟨-, T, -, hhat, hrot, -, hcont⟩ := lem_conv_liouville hα
  let Ψ : (ℕ → Bool) → HInftyAlpha α := fun a ↦ ⟨T a, hrot a⟩
  have hT_inj : Injective T := abc_limit_injective D.singularDenom hα.irrational hhat
  refine ⟨Ψ, hcont.subtype_mk hrot, fun a b h ↦ hT_inj (congrArg Subtype.val h),
    fun a b he0 ↦ abc_areConjugateIn_smooth_of_eZero D.singularDenom α hhat he0,
    fun a b hne0 ↦ abc_not_holder_conjugate_of_not_eZero D.singularDenom hα.irrational hhat hne0,
    fun a ↦ ?_⟩
  have hSpec := limitConjHomeo_spec D.singularDenom hα.irrational a (hhat a)
  have hsc : ∀ k, D.singularDenom.scale k = 1 := fun k ↦ congrFun D.singular_scale_eq k
  exact ⟨limitConjHomeo D.singularDenom hα.irrational a (hhat a),
    hSpec.1, hSpec.2.1, hSpec.2.2.1,
    isSingularConjugacy_limitConjHomeo_of_scale_one D.singularDenom hsc hα.irrational a (hhat a)⟩

/-- **Subsection 5.1 absolutely continuous realization (`prop_main_absCont`)**: for every Liouville
number $\alpha$, there exists a continuous injective map $\overline{\Psi} : \{0, 1\}^\mathbb{N} \to
\mathcal{H}^\infty_\alpha$ satisfying `(R1)` and `(R2)` such that for every $\mathbf{a} \in
\{0, 1\}^\mathbb{N}$, the unique normalized conjugating homeomorphism $\overline{H}_{\mathbf{a}} \in
\mathcal{H}$ ($\overline{H}_{\mathbf{a}}(0) = 0$, $\overline{H}_{\mathbf{a}} \circ R_\alpha \circ
\overline{H}_{\mathbf{a}}^{-1} = \overline{\Psi}(\mathbf{a})$) is **absolutely continuous**. -/
theorem prop_main_absCont {α : ℝ} (hα : Liouville α) :
    ∃ Ψ : (ℕ → Bool) → HInftyAlpha α,
      Continuous Ψ ∧
      Injective Ψ ∧
      (∀ a b : ℕ → Bool,
        TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1) ∧
      (∀ a b : ℕ → Bool,
        ¬ TauCeti.eZero a b →
          ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) ∧
      (∀ a : ℕ → Bool, ∃ H : UnitAddCircle ≃ₜ UnitAddCircle,
        H ∈ orientPresHomeos ∧ H 0 = 0 ∧
        ⇑H ∘ circleRotation α ∘ ⇑H.symm = ⇑(Ψ a).1 ∧ IsAbsolutelyContinuousConjugacy H) := by
  let D := buildLiouvilleAbCData hα
  obtain ⟨hstep, hhat_b⟩ := step_and_hat_bounds_of_err_le D.absContDenom D.p α
    (fun k ↦ by simpa only [D.absCont_q_eq] using D.err_strictAnti k)
    (fun a k ↦ by simpa only [D.absCont_q_eq] using D.err_absCont_le a k)
  obtain ⟨T, -, -, hhat, hrot, -, hcont⟩ :=
    abc_convergence_of_step_bounds D.absContDenom D.p α hstep hhat_b
  let Ψ : (ℕ → Bool) → HInftyAlpha α := fun a ↦ ⟨T a, hrot a⟩
  have hT_inj : Injective T := abc_limit_injective D.absContDenom hα.irrational hhat
  refine ⟨Ψ, hcont.subtype_mk hrot, fun a b h ↦ hT_inj (congrArg Subtype.val h),
    fun a b he0 ↦ abc_areConjugateIn_smooth_of_eZero D.absContDenom α hhat he0,
    fun a b hne0 ↦ abc_not_holder_conjugate_of_not_eZero D.absContDenom hα.irrational hhat hne0,
    fun a ↦ ?_⟩
  have hSpec := limitConjHomeo_spec D.absContDenom hα.irrational a (hhat a)
  have hsc : ∀ k, 2 ^ (k + 2) ≤ D.absContDenom.scale k := fun k ↦
    le_of_eq (congrFun D.absCont_scale_eq k).symm
  exact ⟨limitConjHomeo D.absContDenom hα.irrational a (hhat a),
    hSpec.1, hSpec.2.1, hSpec.2.2.1,
    isAbsolutelyContinuousConjugacy_limitConjHomeo_of_scale_two_pow D.absContDenom hsc
      hα.irrational a (hhat a)⟩

/-- Both singular-conjugacy and absolutely-continuous-conjugacy smooth Liouville diffeomorphism
families independently witness the non-existence of complete numerical Borel invariants for every
regularity class $\mathcal{D}$ from Hölder to $C^\infty$ (§5.1, line 743). -/
theorem main_theorem_A_singular_and_absCont {α : ℝ} (hα : Liouville α)
    {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)} (hD : IsRegularityFromHolderToSmooth D) :
    (∃ Ψ : (ℕ → Bool) → HInftyAlpha α,
      Continuous Ψ ∧ Injective Ψ ∧
      (∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ AreConjugateIn D (Ψ a).1 (Ψ b).1) ∧
      ∀ a : ℕ → Bool, ∃ H : UnitAddCircle ≃ₜ UnitAddCircle,
        H ∈ orientPresHomeos ∧ H 0 = 0 ∧
        ⇑H ∘ circleRotation α ∘ ⇑H.symm = ⇑(Ψ a).1 ∧ IsSingularConjugacy H) ∧
    (∃ Ψ : (ℕ → Bool) → HInftyAlpha α,
      Continuous Ψ ∧ Injective Ψ ∧
      (∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ AreConjugateIn D (Ψ a).1 (Ψ b).1) ∧
      ∀ a : ℕ → Bool, ∃ H : UnitAddCircle ≃ₜ UnitAddCircle,
        H ∈ orientPresHomeos ∧ H 0 = 0 ∧
        ⇑H ∘ circleRotation α ∘ ⇑H.symm = ⇑(Ψ a).1 ∧ IsAbsolutelyContinuousConjugacy H) := by
  obtain ⟨_, hsm_sub, hhold⟩ := (isRegularityFromHolderToSmooth_iff D).mp hD
  obtain ⟨Ψ₁, hΨ₁_c, hΨ₁_i, hR1_1, hR2_1, hsing⟩ := prop_main_singular hα
  obtain ⟨Ψ₂, hΨ₂_c, hΨ₂_i, hR1_2, hR2_2, hac⟩ := prop_main_absCont hα
  have hred : ∀ {Ψ : (ℕ → Bool) → HInftyAlpha α},
      (∀ a b : ℕ → Bool,
        TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1) →
      (∀ a b : ℕ → Bool,
        ¬ TauCeti.eZero a b →
          ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) →
      ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ AreConjugateIn D (Ψ a).1 (Ψ b).1 := by
    intro Ψ hR1 hR2 a b
    refine ⟨fun h ↦ areConjugateIn_mono hsm_sub (hR1 a b h), fun h ↦ ?_⟩
    by_contra hnot
    apply hR2 a b hnot
    obtain ⟨g, hgD, hgeq⟩ := (areConjugateIn_iff _ _ _).mp h
    obtain ⟨d, hd0, hd1, hgh⟩ := hhold g hgD
    exact ⟨d, ⟨hd0, hd1⟩, (areConjugateIn_iff _ _ _).mpr ⟨g, hgh, hgeq⟩⟩
  exact ⟨⟨Ψ₁, hΨ₁_c, hΨ₁_i, hred hR1_1 hR2_1, hsing⟩,
    ⟨Ψ₂, hΨ₂_c, hΨ₂_i, hred hR1_2 hR2_2, hac⟩⟩

end RealizationInProposition31AndTheoremA

end Papers.arxiv_2209_02137

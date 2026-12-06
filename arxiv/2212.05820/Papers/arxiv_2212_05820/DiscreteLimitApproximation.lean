module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.BoundedMinimum

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Discrete Support Escape (`R → ∞`, Section 3.2)

This module formalizes the finite-discrete support-escape limit argument of Section 3.2
(lines 458–487) of Tomohiro Nishiyama, *"Lower Bounds for the Total Variation Distance Given Means
and Variances of Distributions"* (`arXiv:2212.05820v2`):

- `discretePairSet_probTvDist_ge`: derives Theorem 1(a) on finite discrete distributions `𝒫_n`
  from Lemma 3 (`exists_globalMin_boundedDiscretePairSet_dichotomy`) by letting `R → ∞` and
  extracting a convergent subsequence on the bounded support points while escaping points carry
  away excess variance `C², D² ≥ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Subsequence Extraction and Support Escape `R → ∞` (Lines 458–487) -/

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_subseq_tendsto_or_abs_atTop :
    ∀ {n : ℕ} (x : ℕ → Fin n → ℝ),
      ∃ (ψ : ℕ → ℕ) (B : Finset (Fin n)) (xInf : Fin n → ℝ),
        StrictMono ψ ∧
        (∀ i ∈ B, Tendsto (fun k ↦ x (ψ k) i) atTop (𝓝 (xInf i))) ∧
        (∀ i ∉ B, Tendsto (fun k ↦ |x (ψ k) i|) atTop atTop)
  | 0, _ => ⟨id, ∅, Fin.elim0, strictMono_id, fun i hi ↦ by simp at hi, fun i ↦ Fin.elim0 i⟩
  | n + 1, x => by
    obtain ⟨ψ1, B1, xInf1, hψ1, hB1, hU1⟩ :=
      exists_subseq_tendsto_or_abs_atTop (fun k (i : Fin n) ↦ x k i.succ)
    let y : ℕ → ℝ := fun k ↦ x (ψ1 k) 0
    by_cases hbdd : ∃ M : ℝ, ∀ k, |y k| ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      have hs_bdd : Bornology.IsBounded (Icc (-M) M) := isCompact_Icc.isBounded
      have hy_mem : ∀ k, y k ∈ Icc (-M) M := fun k ↦ abs_le.mp (hM k)
      obtain ⟨y0, _, ψ2, hψ2, hy_lim⟩ := tendsto_subseq_of_bounded hs_bdd hy_mem
      refine ⟨ψ1 ∘ ψ2, insert 0 (B1.map (Fin.succEmb n)), Fin.cons y0 xInf1,
        hψ1.comp hψ2, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hy_lim
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi'
          exact (hB1 j hj).comp hψ2.tendsto_atTop
      · intro i hi
        have hi0 : i ≠ 0 := fun h ↦ hi (h ▸ Finset.mem_insert_self 0 (B1.map (Fin.succEmb n)))
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        have hj : j ∉ B1 := fun hj ↦
          hi (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
        exact (hU1 j hj).comp hψ2.tendsto_atTop
    · push Not at hbdd
      have hex : ∀ m prev : ℕ, ∃ k, prev < k ∧ ((m + 1 : ℕ) : ℝ) < |y k| := by
        intro m prev
        let M : ℝ := max ((m + 1 : ℕ) : ℝ) (∑ j ∈ Finset.range (prev + 1), |y j|)
        obtain ⟨k, hk⟩ := hbdd M
        refine ⟨k, ?_, (le_max_left _ _).trans_lt hk⟩
        by_contra hle
        have hk_mem : k ∈ Finset.range (prev + 1) := Finset.mem_range.mpr (by omega)
        have hsum_le : |y k| ≤ ∑ j ∈ Finset.range (prev + 1), |y j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) hk_mem
        linarith [le_max_right ((m + 1 : ℕ) : ℝ) (∑ j ∈ Finset.range (prev + 1), |y j|)]
      let step : ∀ m prev : ℕ, { k : ℕ // prev < k ∧ ((m + 1 : ℕ) : ℝ) < |y k| } :=
        fun m prev ↦ ⟨Nat.find (hex m prev), Nat.find_spec (hex m prev)⟩
      let f : ℕ → ℕ := Nat.rec 0 fun m prev ↦ (step m prev).1
      have hf_step : ∀ m, f m < f (m + 1) ∧ ((m + 1 : ℕ) : ℝ) < |y (f (m + 1))| :=
        fun m ↦ (step m (f m)).2
      have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun m ↦ (hf_step m).1
      have hy_top : Tendsto (fun k ↦ |y (f k)|) atTop atTop := by
        rw [tendsto_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt b
        refine Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
        have hmN : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + 1)
        linarith [(hf_step m).2]
      refine ⟨ψ1 ∘ f, B1.map (Fin.succEmb n), Fin.cons 0 xInf1, hψ1.comp hf_mono, ?_, ?_⟩
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact (hB1 j hj).comp hf_mono.tendsto_atTop
      · intro i hi
        cases i using Fin.cases with
        | zero => exact hy_top
        | succ j =>
          have hj : j ∉ B1 := fun hj ↦ hi (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
          exact (hU1 j hj).comp hf_mono.tendsto_atTop

private lemma feasibleTupleSet_of_discretePairSet {n : ℕ} {mP σP mQ σQ : ℝ}
    {x p q : Fin n → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1)
    (hmem : (finiteAtomicMeasure p x, finiteAtomicMeasure q x) ∈ momentPairSet mP σP mQ σQ) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ R ≥ R0, (x, p, q) ∈ feasibleTupleSet n R mP σP mQ σQ := by
  rw [mem_momentPairSet_iff] at hmem
  rcases hmem with ⟨_, _, _, _, hmP, hmQ, _, _, hvP, hvQ⟩
  rw [integral_finiteAtomicMeasure_real x hp_nn] at hmP
  rw [integral_finiteAtomicMeasure_real x hq_nn] at hmQ
  rw [variance_finiteAtomicMeasure x hp_nn hp_sum, hmP] at hvP
  rw [variance_finiteAtomicMeasure x hq_nn hq_sum, hmQ] at hvQ
  refine ⟨1 + ∑ i : Fin n, |x i|, by positivity, fun R hR ↦ ?_⟩
  rw [mem_feasibleTupleSet_iff]
  refine ⟨fun i ↦ ?_, hp_nn, hp_sum, hq_nn, hq_sum, hmP, by linarith, hmQ, by linarith⟩
  have hle : |x i| ≤ ∑ j : Fin n, |x j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  linarith

private lemma probTvDist_liminf_le_of_escape {n : ℕ} {B : Finset (Fin n)}
    {x : ℕ → Fin n → ℝ} {p q : ℕ → Fin n → ℝ}
    {xInf pInf qInf : Fin n → ℝ}
    (hp_nn : ∀ k i, 0 ≤ p k i) (hp_sum : ∀ k, ∑ i, p k i = 1)
    (hq_nn : ∀ k i, 0 ≤ q k i) (hq_sum : ∀ k, ∑ i, q k i = 1)
    (hxB : ∀ i ∈ B, Tendsto (fun k ↦ x k i) atTop (𝓝 (xInf i)))
    (hp_lim : ∀ i, Tendsto (fun k ↦ p k i) atTop (𝓝 (pInf i)))
    (hq_lim : ∀ i, Tendsto (fun k ↦ q k i) atTop (𝓝 (qInf i)))
    (hpU : ∀ i ∉ B, pInf i = 0) (hqU : ∀ i ∉ B, qInf i = 0)
    {c : ℝ}
    (hc : ∀ k, probTvDist (finiteAtomicMeasure (p k) (x k))
      (finiteAtomicMeasure (q k) (x k)) ≤ c) :
    let eB := B.equivFin
    let xB : Fin B.card → ℝ := fun j ↦ xInf (eB.symm j).1
    let pB : Fin B.card → ℝ := fun j ↦ pInf (eB.symm j).1
    let qB : Fin B.card → ℝ := fun j ↦ qInf (eB.symm j).1
    probTvDist (finiteAtomicMeasure pB xB) (finiteAtomicMeasure qB xB) ≤ c := by
  intro eB xB pB qB
  classical
  have hpB_nn : ∀ j, 0 ≤ pB j := fun j ↦
    ge_of_tendsto' (hp_lim _) fun k ↦ hp_nn k _
  have hqB_nn : ∀ j, 0 ≤ qB j := fun j ↦
    ge_of_tendsto' (hq_lim _) fun k ↦ hq_nn k _
  have hp_sum_inf : ∑ i : Fin n, pInf i = 1 :=
    tendsto_nhds_unique (tendsto_finset_sum_real Finset.univ fun i _ ↦ hp_lim i)
      (by simp only [hp_sum]; exact tendsto_const_nhds)
  have hq_sum_inf : ∑ i : Fin n, qInf i = 1 :=
    tendsto_nhds_unique (tendsto_finset_sum_real Finset.univ fun i _ ↦ hq_lim i)
      (by simp only [hq_sum]; exact tendsto_const_nhds)
  have hpB_sum : ∑ j : Fin B.card, pB j = 1 := by
    have hsumB : ∑ i ∈ B, pInf i = 1 := by
      rw [← hp_sum_inf, ← Finset.sum_add_sum_compl B pInf]
      have hz : ∑ i ∈ Bᶜ, pInf i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hpU i (Finset.mem_compl.mp hi)
      linarith
    rw [← hsumB, ← Finset.sum_coe_sort B pInf]
    exact Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)
  have hqB_sum : ∑ j : Fin B.card, qB j = 1 := by
    have hsumB : ∑ i ∈ B, qInf i = 1 := by
      rw [← hq_sum_inf, ← Finset.sum_add_sum_compl B qInf]
      have hz : ∑ i ∈ Bᶜ, qInf i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hqU i (Finset.mem_compl.mp hi)
      linarith
    rw [← hsumB, ← Finset.sum_coe_sort B qInf]
    exact Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)
  have : IsProbabilityMeasure (finiteAtomicMeasure pB xB) :=
    isProbabilityMeasure_finiteAtomicMeasure xB hpB_nn hpB_sum
  have : IsProbabilityMeasure (finiteAtomicMeasure qB xB) :=
    isProbabilityMeasure_finiteAtomicMeasure xB hqB_nn hqB_sum
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun E ↦ ?_
  by_cases hE : MeasurableSet E
  · rw [ciSup_pos hE]
    let suppB : Finset ℝ := B.image xInf
    let F : Finset ℝ := suppB.filter (· ∈ E)
    have hP'_eq :
        (finiteAtomicMeasure pB xB).real E = ∑ i ∈ B, if xInf i ∈ F then pInf i else 0 := by
      rw [finiteAtomicMeasure_real_apply xB hpB_nn E, ← Finset.sum_coe_sort B]
      rw [← Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem_supp : xB j ∈ suppB :=
        Finset.mem_image.mpr ⟨(eB.symm j).1, (eB.symm j).2, rfl⟩
      by_cases hxj : xB j ∈ E
      · have hxF : xB j ∈ F := Finset.mem_filter.mpr ⟨hmem_supp, hxj⟩
        simp [Set.indicator_of_mem hxj, hxF, xB, pB]
      · have hxF : xB j ∉ F := fun h ↦ hxj (Finset.mem_filter.mp h).2
        simp [Set.indicator_of_notMem hxj, hxF, xB]
    have hQ'_eq :
        (finiteAtomicMeasure qB xB).real E = ∑ i ∈ B, if xInf i ∈ F then qInf i else 0 := by
      rw [finiteAtomicMeasure_real_apply xB hqB_nn E, ← Finset.sum_coe_sort B]
      rw [← Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem_supp : xB j ∈ suppB :=
        Finset.mem_image.mpr ⟨(eB.symm j).1, (eB.symm j).2, rfl⟩
      by_cases hxj : xB j ∈ E
      · have hxF : xB j ∈ F := Finset.mem_filter.mpr ⟨hmem_supp, hxj⟩
        simp [Set.indicator_of_mem hxj, hxF, xB, qB]
      · have hxF : xB j ∉ F := fun h ↦ hxj (Finset.mem_filter.mp h).2
        simp [Set.indicator_of_notMem hxj, hxF, xB]
    let dMin : ℝ :=
      if h : ((suppB ×ˢ suppB).filter (fun uv ↦ uv.1 ≠ uv.2)).Nonempty then
        ((suppB ×ˢ suppB).filter (fun uv ↦ uv.1 ≠ uv.2)).inf' h (fun uv ↦ |uv.1 - uv.2|)
      else 1
    have hdMin_pos : 0 < dMin := by
      dsimp [dMin]
      split_ifs with hne_set
      · rw [Finset.lt_inf'_iff]
        intro uv huv
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp huv).2)
      · exact zero_lt_one
    let r : ℝ := dMin / 3
    have hr_pos : 0 < r := by positivity
    let U_F : Set ℝ := ⋃ y ∈ F, Metric.ball y r
    have hUF_meas : MeasurableSet U_F :=
      Finset.measurableSet_biUnion F fun _ _ ↦ Metric.isOpen_ball.measurableSet
    have hmem_UF_iff : ∀ i ∈ B, (∀ᶠ k in atTop, (x k i ∈ U_F ↔ xInf i ∈ F)) := by
      intro i hi
      by_cases hxiF : xInf i ∈ F
      · have hev : ∀ᶠ k in atTop, dist (x k i) (xInf i) < r :=
          (Metric.tendsto_nhds.mp (hxB i hi)) r hr_pos
        filter_upwards [hev] with k hk
        refine ⟨fun _ ↦ hxiF, fun _ ↦ ?_⟩
        exact Set.mem_iUnion₂.mpr ⟨xInf i, hxiF, hk⟩
      · have hev : ∀ᶠ k in atTop, dist (x k i) (xInf i) < r :=
          (Metric.tendsto_nhds.mp (hxB i hi)) r hr_pos
        filter_upwards [hev] with k hk
        refine ⟨fun hmemU ↦ False.elim ?_, fun h ↦ absurd h hxiF⟩
        obtain ⟨y, hyF, hyb⟩ := Set.mem_iUnion₂.mp hmemU
        have hy_supp : y ∈ suppB := (Finset.mem_filter.mp hyF).1
        have hxi_supp : xInf i ∈ suppB := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        have hne : xInf i ≠ y := fun heq ↦ hxiF (heq ▸ hyF)
        have hmem_pair : (xInf i, y) ∈ (suppB ×ˢ suppB).filter (fun uv ↦ uv.1 ≠ uv.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxi_supp, hy_supp⟩, hne⟩
        have hpair_ne : ((suppB ×ˢ suppB).filter (fun uv ↦ uv.1 ≠ uv.2)).Nonempty :=
          ⟨(xInf i, y), hmem_pair⟩
        have hd_le : dMin ≤ |xInf i - y| := by
          simp only [dMin, hpair_ne, ↓reduceDIte]
          exact Finset.inf'_le _ hmem_pair
        have htri : |xInf i - y| ≤ dist (x k i) (xInf i) + dist (x k i) y := by
          rw [← Real.dist_eq, dist_comm (xInf i) y]
          exact (dist_triangle_left y (xInf i) (x k i)).trans_eq (add_comm _ _)
        have hdisty : dist (x k i) y < r := hyb
        dsimp [r] at hr_pos hk hdisty
        linarith
    have hallB : ∀ᶠ k in atTop, ∀ i ∈ B, (x k i ∈ U_F ↔ xInf i ∈ F) :=
      Filter.eventually_all_finset B |>.mpr hmem_UF_iff
    have hP_lim_UF : Tendsto (fun k ↦ (finiteAtomicMeasure (p k) (x k)).real U_F) atTop
        (𝓝 ((finiteAtomicMeasure pB xB).real E)) := by
      have hterm_lim : Tendsto
          (fun k ↦ (∑ i ∈ B, if xInf i ∈ F then p k i else 0) +
            ∑ i ∈ Bᶜ, U_F.indicator (fun _ ↦ p k i) (x k i)) atTop
          (𝓝 ((finiteAtomicMeasure pB xB).real E)) := by
        rw [hP'_eq, ← add_zero (∑ i ∈ B, if xInf i ∈ F then pInf i else 0),
          ← Finset.sum_const_zero (s := Bᶜ)]
        refine Tendsto.add (tendsto_finset_sum_real B fun i _ ↦ ?_)
          (tendsto_finset_sum_real Bᶜ fun i hi ↦ ?_)
        · by_cases hxi : xInf i ∈ F <;> simp [hxi, hp_lim i]
        · have hp0 : Tendsto (fun k ↦ p k i) atTop (𝓝 0) :=
            hpU i (Finset.mem_compl.mp hi) ▸ hp_lim i
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (tendsto_zero_iff_norm_tendsto_zero.mp hp0)
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hmemU : x k i ∈ U_F
          · simp [Set.indicator_of_mem hmemU]
          · simp [Set.indicator_of_notMem hmemU]
      refine hterm_lim.congr' ?_
      filter_upwards [hallB] with k hk
      rw [finiteAtomicMeasure_real_apply (x k) (hp_nn k) U_F, ← Finset.sum_add_sum_compl B]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      by_cases hxi : xInf i ∈ F
      · have hmemU : x k i ∈ U_F := (hk i hi).mpr hxi
        simp [hxi, Set.indicator_of_mem hmemU]
      · have hmemU : x k i ∉ U_F := fun h ↦ hxi ((hk i hi).mp h)
        simp [hxi, Set.indicator_of_notMem hmemU]
    have hQ_lim_UF : Tendsto (fun k ↦ (finiteAtomicMeasure (q k) (x k)).real U_F) atTop
        (𝓝 ((finiteAtomicMeasure qB xB).real E)) := by
      have hterm_lim : Tendsto
          (fun k ↦ (∑ i ∈ B, if xInf i ∈ F then q k i else 0) +
            ∑ i ∈ Bᶜ, U_F.indicator (fun _ ↦ q k i) (x k i)) atTop
          (𝓝 ((finiteAtomicMeasure qB xB).real E)) := by
        rw [hQ'_eq, ← add_zero (∑ i ∈ B, if xInf i ∈ F then qInf i else 0),
          ← Finset.sum_const_zero (s := Bᶜ)]
        refine Tendsto.add (tendsto_finset_sum_real B fun i _ ↦ ?_)
          (tendsto_finset_sum_real Bᶜ fun i hi ↦ ?_)
        · by_cases hxi : xInf i ∈ F <;> simp [hxi, hq_lim i]
        · have hq0 : Tendsto (fun k ↦ q k i) atTop (𝓝 0) :=
            hqU i (Finset.mem_compl.mp hi) ▸ hq_lim i
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (tendsto_zero_iff_norm_tendsto_zero.mp hq0)
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hmemU : x k i ∈ U_F
          · simp [Set.indicator_of_mem hmemU]
          · simp [Set.indicator_of_notMem hmemU]
      refine hterm_lim.congr' ?_
      filter_upwards [hallB] with k hk
      rw [finiteAtomicMeasure_real_apply (x k) (hq_nn k) U_F, ← Finset.sum_add_sum_compl B]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      by_cases hxi : xInf i ∈ F
      · have hmemU : x k i ∈ U_F := (hk i hi).mpr hxi
        simp [hxi, Set.indicator_of_mem hmemU]
      · have hmemU : x k i ∉ U_F := fun h ↦ hxi ((hk i hi).mp h)
        simp [hxi, Set.indicator_of_notMem hmemU]
    have habs_lim : Tendsto (fun k ↦
        |(finiteAtomicMeasure (p k) (x k)).real U_F -
          (finiteAtomicMeasure (q k) (x k)).real U_F|) atTop
        (𝓝 |(finiteAtomicMeasure pB xB).real E - (finiteAtomicMeasure qB xB).real E|) :=
      (hP_lim_UF.sub hQ_lim_UF).abs
    refine le_of_tendsto' habs_lim fun k ↦ ?_
    have : IsProbabilityMeasure (finiteAtomicMeasure (p k) (x k)) :=
      isProbabilityMeasure_finiteAtomicMeasure (x k) (hp_nn k) (hp_sum k)
    have : IsProbabilityMeasure (finiteAtomicMeasure (q k) (x k)) :=
      isProbabilityMeasure_finiteAtomicMeasure (x k) (hq_nn k) (hq_sum k)
    exact (abs_measureReal_sub_le_probTvDist _ _ hUF_meas).trans (hc k)
  · rw [ciSup_neg hE, Real.sSup_empty]
    exact le_trans (probTvDist_nonneg _ _) (hc 0)

/-- **Theorem 1(a) on finite discrete distributions `𝒫_n` (`TVDistance_v2.tex`, lines 458–487)**:
derived from Lemma 3 (`exists_globalMin_boundedDiscretePairSet_dichotomy`) via the `R → ∞`
support-escape limit argument. -/
theorem discretePairSet_probTvDist_ge {n : ℕ} {mP σP mQ σQ : ℝ}
    (hm_ne : mP ≠ mQ) {P Q : Measure ℝ}
    (hmem : (P, Q) ∈ discretePairSet n ∩ momentPairSet mP σP mQ σQ) :
    (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ≤ probTvDist P Q := by
  induction n using Nat.strong_induction_on generalizing mP σP mQ σQ P Q with
  | ind n ih =>
    rw [Set.mem_inter_iff, mem_discretePairSet_iff, mem_momentPairSet_iff] at hmem
    rcases hmem with ⟨⟨x0, p0, q0, hp0_nn, hp0_sum, hq0_nn, hq0_sum, hP0, hQ0⟩, hmom0⟩
    have hn_pos : 0 < n := by
      by_contra hn0
      have hnz : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst hnz
      simp at hp0_sum
    have hσP : 0 ≤ σP := hmom0.2.2.2.2.2.2.1
    have hσQ : 0 ≤ σQ := hmom0.2.2.2.2.2.2.2.1
    by_contra hlt
    push Not at hlt
    have hmom0_disc :
        (finiteAtomicMeasure p0 x0, finiteAtomicMeasure q0 x0) ∈ momentPairSet mP σP mQ σQ := by
      rwa [← hP0, ← hQ0, mem_momentPairSet_iff]
    obtain ⟨R0, hR0_pos, hR0_feas⟩ :=
      feasibleTupleSet_of_discretePairSet hp0_nn hp0_sum hq0_nn hq0_sum hmom0_disc
    let R : ℕ → ℝ := fun k ↦ R0 + (k : ℝ)
    have hchoice : ∀ k : ℕ, ∃ t ∈ feasibleTupleSet n (R k) mP σP mQ σQ,
        probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) ≤
          probTvDist P Q ∧ ∃ i : Fin n, |t.1 i| = R k := by
      intro k
      have hRk_ge : R0 ≤ R k := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h0_mem : (x0, p0, q0) ∈ feasibleTupleSet n (R k) mP σP mQ σQ := hR0_feas (R k) hRk_ge
      have hne_k : (feasibleTupleSet n (R k) mP σP mQ σQ).Nonempty := ⟨(x0, p0, q0), h0_mem⟩
      obtain ⟨t, ht, hmin, hdich⟩ :=
        exists_globalMin_boundedDiscretePairSet_dichotomy hσP hσQ hm_ne hne_k
      have hle_PQ :
          probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) ≤
            probTvDist P Q := by
        rw [hP0, hQ0]
        exact hmin (a := (x0, p0, q0)) h0_mem
      have hlt_bd :
          probTvDist (finiteAtomicMeasure t.2.1 t.1) (finiteAtomicMeasure t.2.2 t.1) <
            (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) :=
        hle_PQ.trans_lt hlt
      rcases hdich with ⟨heq, _, _, _⟩ | ⟨hgt, _⟩ | hbnd
      · exact absurd heq hlt_bd.ne
      · exact absurd (hlt_bd.trans hgt) (lt_irrefl _)
      · exact ⟨t, ht, hle_PQ, hbnd⟩
    let t : ℕ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := fun k ↦ (hchoice k).choose
    have ht_feas : ∀ k,
        (∀ i, |(t k).1 i| ≤ R k) ∧
        (∀ i, 0 ≤ (t k).2.1 i) ∧ ∑ i, (t k).2.1 i = 1 ∧
        (∀ i, 0 ≤ (t k).2.2 i) ∧ ∑ i, (t k).2.2 i = 1 ∧
        ∑ i, (t k).2.1 i * (t k).1 i = mP ∧
        ∑ i, (t k).2.1 i * (t k).1 i ^ 2 = mP ^ 2 + σP ^ 2 ∧
        ∑ i, (t k).2.2 i * (t k).1 i = mQ ∧
        ∑ i, (t k).2.2 i * (t k).1 i ^ 2 = mQ ^ 2 + σQ ^ 2 :=
      fun k ↦ mem_feasibleTupleSet_iff.mp (hchoice k).choose_spec.1
    have ht_le : ∀ k, probTvDist (finiteAtomicMeasure (t k).2.1 (t k).1)
        (finiteAtomicMeasure (t k).2.2 (t k).1) ≤ probTvDist P Q :=
      fun k ↦ (hchoice k).choose_spec.2.1
    have ht_bnd : ∀ k, ∃ i : Fin n, |(t k).1 i| = R k :=
      fun k ↦ (hchoice k).choose_spec.2.2
    let x : ℕ → Fin n → ℝ := fun k ↦ (t k).1
    let p : ℕ → Fin n → ℝ := fun k ↦ (t k).2.1
    let q : ℕ → Fin n → ℝ := fun k ↦ (t k).2.2
    let w : ℕ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := fun k ↦
      (p k, q k, fun i ↦ p k i * x k i ^ 2, fun i ↦ q k i * x k i ^ 2)
    let boxP : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
    let boxM2P : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) (mP ^ 2 + σP ^ 2)
    let boxM2Q : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) (mQ ^ 2 + σQ ^ 2)
    let sBox := boxP ×ˢ boxP ×ˢ boxM2P ×ˢ boxM2Q
    have hsBox_comp : IsCompact sBox :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
    have hw_mem : ∀ k, w k ∈ sBox := by
      intro k
      rcases ht_feas k with ⟨_, hp_nn, hp_sum, hq_nn, hq_sum, _, hsP, _, hsQ⟩
      refine ⟨fun i _ ↦ ⟨hp_nn i, ?_⟩, fun i _ ↦ ⟨hq_nn i, ?_⟩,
        fun i _ ↦ ⟨mul_nonneg (hp_nn i) (sq_nonneg _), ?_⟩,
        fun i _ ↦ ⟨mul_nonneg (hq_nn i) (sq_nonneg _), ?_⟩⟩
      · exact (Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ i)).trans_eq hp_sum
      · exact (Finset.single_le_sum (fun j _ ↦ hq_nn j) (Finset.mem_univ i)).trans_eq hq_sum
      · exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hp_nn j) (sq_nonneg _))
          (Finset.mem_univ i)).trans_eq hsP
      · exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hq_nn j) (sq_nonneg _))
          (Finset.mem_univ i)).trans_eq hsQ
    obtain ⟨wInf, _, φ0, hφ0_mono, hw_lim⟩ :=
      tendsto_subseq_of_bounded hsBox_comp.isBounded hw_mem
    obtain ⟨ψ, B, xInf, hψ_mono, hxB, hxU⟩ :=
      exists_subseq_tendsto_or_abs_atTop (fun k ↦ x (φ0 k))
    let φ : ℕ → ℕ := φ0 ∘ ψ
    have hφ_mono : StrictMono φ := hφ0_mono.comp hψ_mono
    have hw_lim' : Tendsto (w ∘ φ) atTop (𝓝 wInf) := hw_lim.comp hψ_mono.tendsto_atTop
    let pInf : Fin n → ℝ := wInf.1
    let qInf : Fin n → ℝ := wInf.2.1
    let cInf : Fin n → ℝ := wInf.2.2.1
    let dInf : Fin n → ℝ := wInf.2.2.2
    have hp_lim : ∀ i, Tendsto (fun k ↦ p (φ k) i) atTop (𝓝 (pInf i)) := fun i ↦
      (continuous_apply i).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hw_lim')
    have hq_lim : ∀ i, Tendsto (fun k ↦ q (φ k) i) atTop (𝓝 (qInf i)) := fun i ↦
      (continuous_apply i).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hw_lim'))
    have hc_lim : ∀ i, Tendsto (fun k ↦ p (φ k) i * x (φ k) i ^ 2) atTop (𝓝 (cInf i)) := fun i ↦
      (continuous_apply i).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp
            (continuous_snd.continuousAt.tendsto.comp hw_lim')))
    have hd_lim : ∀ i, Tendsto (fun k ↦ q (φ k) i * x (φ k) i ^ 2) atTop (𝓝 (dInf i)) := fun i ↦
      (continuous_apply i).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp
            (continuous_snd.continuousAt.tendsto.comp hw_lim')))
    have hB_lt_n : B.card < n := by
      by_contra hge
      have hcard_eq : B.card = (Finset.univ : Finset (Fin n)).card := by
        have hle_u : B.card ≤ n := by simpa using B.card_le_univ
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B hcard_eq
      have hM_exists : ∃ M : ℝ, ∀ k (i : Fin n), |x (φ k) i| ≤ M := by
        have hcoord : ∀ i : Fin n, ∃ Mi : ℝ, ∀ k, |x (φ k) i| ≤ Mi := by
          intro i
          have hlim_abs : Tendsto (fun k ↦ |x (φ k) i|) atTop (𝓝 |xInf i|) :=
            (hxB i (hBuniv ▸ Finset.mem_univ i)).abs
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
            ((Metric.tendsto_nhds.mp hlim_abs) 1 zero_lt_one)
          refine ⟨max (|xInf i| + 1) (∑ j ∈ Finset.range (K + 1), |x (φ j) i|), fun k ↦ ?_⟩
          by_cases hkK : K ≤ k
          · have h1 := hK k hkK
            rw [Real.dist_eq, abs_lt] at h1
            linarith [le_max_left (|xInf i| + 1) (∑ j ∈ Finset.range (K + 1), |x (φ j) i|)]
          · have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
            have h1 : |x (φ k) i| ≤ ∑ j ∈ Finset.range (K + 1), |x (φ j) i| :=
              Finset.single_le_sum (f := fun j ↦ |x (φ j) i|) (fun j _ ↦ abs_nonneg _) hk_mem
            linarith [le_max_right (|xInf i| + 1) (∑ j ∈ Finset.range (K + 1), |x (φ j) i|)]
        choose Mi hMi using hcoord
        refine ⟨∑ i : Fin n, Mi i, fun k i ↦ (hMi i k).trans ?_⟩
        exact Finset.single_le_sum (fun j _ ↦ (abs_nonneg _).trans (hMi j 0)) (Finset.mem_univ i)
      obtain ⟨M, hM⟩ := hM_exists
      obtain ⟨k, hk⟩ := exists_nat_gt (M - R0)
      obtain ⟨ik, hik⟩ := ht_bnd (φ k)
      have hRk : R (φ k) = R0 + (φ k : ℝ) := rfl
      have hφ_ge : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
      linarith [hM k ik]
    have hU_vanish : ∀ i ∉ B,
        pInf i = 0 ∧ qInf i = 0 ∧
        Tendsto (fun k ↦ p (φ k) i * x (φ k) i) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ q (φ k) i * x (φ k) i) atTop (𝓝 0) := by
      intro i hi
      have habs_top := hxU i hi
      have hp_zero : Tendsto (fun k ↦ p (φ k) i) atTop (𝓝 0) := by
        have hdiv : Tendsto
            (fun k ↦ (p (φ k) i * x (φ k) i ^ 2) / (|x (φ k) i| * |x (φ k) i|)) atTop
            (𝓝 (cInf i * 0)) :=
          (hc_lim i).mul (tendsto_inv_atTop_zero.comp (habs_top.atTop_mul_atTop₀ habs_top))
        rw [mul_zero] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ) |> habs_top.eventually] with k hk
        rw [← sq, sq_abs]
        have hx1 : x (φ k) i ≠ 0 := abs_pos.mp hk
        have hx2 : x (φ k) i ^ 2 ≠ 0 := pow_ne_zero 2 hx1
        field_simp [hx2]
      have hq_zero : Tendsto (fun k ↦ q (φ k) i) atTop (𝓝 0) := by
        have hdiv : Tendsto
            (fun k ↦ (q (φ k) i * x (φ k) i ^ 2) / (|x (φ k) i| * |x (φ k) i|)) atTop
            (𝓝 (dInf i * 0)) :=
          (hd_lim i).mul (tendsto_inv_atTop_zero.comp (habs_top.atTop_mul_atTop₀ habs_top))
        rw [mul_zero] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ) |> habs_top.eventually] with k hk
        rw [← sq, sq_abs]
        have hx1 : x (φ k) i ≠ 0 := abs_pos.mp hk
        have hx2 : x (φ k) i ^ 2 ≠ 0 := pow_ne_zero 2 hx1
        field_simp [hx2]
      have hpx_zero : Tendsto (fun k ↦ p (φ k) i * x (φ k) i) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hdiv : Tendsto (fun k ↦ (p (φ k) i * x (φ k) i ^ 2) / |x (φ k) i|) atTop
            (𝓝 (cInf i * 0)) :=
          (hc_lim i).mul (tendsto_inv_atTop_zero.comp habs_top)
        rw [mul_zero] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ) |> habs_top.eventually] with k hk
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ht_feas (φ k)).2.1 i), ← sq_abs]
        have hx_ne : |x (φ k) i| ≠ 0 := hk.ne'
        field_simp [hx_ne]
        rfl
      have hqx_zero : Tendsto (fun k ↦ q (φ k) i * x (φ k) i) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hdiv : Tendsto (fun k ↦ (q (φ k) i * x (φ k) i ^ 2) / |x (φ k) i|) atTop
            (𝓝 (dInf i * 0)) :=
          (hd_lim i).mul (tendsto_inv_atTop_zero.comp habs_top)
        rw [mul_zero] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ) |> habs_top.eventually] with k hk
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ht_feas (φ k)).2.2.2.1 i), ← sq_abs]
        have hx_ne : |x (φ k) i| ≠ 0 := hk.ne'
        field_simp [hx_ne]
        rfl
      exact ⟨tendsto_nhds_unique (hp_lim i) hp_zero, tendsto_nhds_unique (hq_lim i) hq_zero,
        hpx_zero, hqx_zero⟩
    let eB := B.equivFin
    let xB : Fin B.card → ℝ := fun j ↦ xInf (eB.symm j).1
    let pB : Fin B.card → ℝ := fun j ↦ pInf (eB.symm j).1
    let qB : Fin B.card → ℝ := fun j ↦ qInf (eB.symm j).1
    have hpB_nn : ∀ j, 0 ≤ pB j := fun j ↦
      ge_of_tendsto' (hp_lim _) fun k ↦ (ht_feas (φ k)).2.1 _
    have hqB_nn : ∀ j, 0 ≤ qB j := fun j ↦
      ge_of_tendsto' (hq_lim _) fun k ↦ (ht_feas (φ k)).2.2.2.1 _
    have hpB_sum : ∑ j : Fin B.card, pB j = 1 := by
      have hconst_p : (fun k ↦ ∑ i : Fin n, p (φ k) i) = fun _ ↦ 1 :=
        funext fun k ↦ (ht_feas (φ k)).2.2.1
      have hsum_all : ∑ i : Fin n, pInf i = 1 :=
        tendsto_nhds_unique (tendsto_finset_sum_real Finset.univ fun i _ ↦ hp_lim i)
          (hconst_p ▸ tendsto_const_nhds)
      have hsumB : ∑ i ∈ B, pInf i = 1 := by
        rw [← hsum_all, ← Finset.sum_add_sum_compl B pInf]
        have hz : ∑ i ∈ Bᶜ, pInf i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ (hU_vanish i (Finset.mem_compl.mp hi)).1
        linarith
      rw [← hsumB, ← Finset.sum_coe_sort B pInf]
      exact Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)
    have hqB_sum : ∑ j : Fin B.card, qB j = 1 := by
      have hconst_q : (fun k ↦ ∑ i : Fin n, q (φ k) i) = fun _ ↦ 1 :=
        funext fun k ↦ (ht_feas (φ k)).2.2.2.2.1
      have hsum_all : ∑ i : Fin n, qInf i = 1 :=
        tendsto_nhds_unique (tendsto_finset_sum_real Finset.univ fun i _ ↦ hq_lim i)
          (hconst_q ▸ tendsto_const_nhds)
      have hsumB : ∑ i ∈ B, qInf i = 1 := by
        rw [← hsum_all, ← Finset.sum_add_sum_compl B qInf]
        have hz : ∑ i ∈ Bᶜ, qInf i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ (hU_vanish i (Finset.mem_compl.mp hi)).2.1
        linarith
      rw [← hsumB, ← Finset.sum_coe_sort B qInf]
      exact Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)
    have hmPB : ∑ j : Fin B.card, pB j * xB j = mP := by
      have hlim_all : Tendsto (fun k ↦ ∑ i : Fin n, p (φ k) i * x (φ k) i) atTop
          (𝓝 ((∑ i ∈ B, pInf i * xInf i) + ∑ i ∈ Bᶜ, (0 : ℝ))) := by
        have hsplit : (fun k ↦ ∑ i : Fin n, p (φ k) i * x (φ k) i) =
            fun k ↦ (∑ i ∈ B, p (φ k) i * x (φ k) i) + ∑ i ∈ Bᶜ, p (φ k) i * x (φ k) i := by
          ext k; exact (Finset.sum_add_sum_compl B _).symm
        rw [hsplit]
        refine Tendsto.add (tendsto_finset_sum_real B fun i hi ↦ (hp_lim i).mul (hxB i hi))
          (tendsto_finset_sum_real Bᶜ fun i hi ↦ (hU_vanish i (Finset.mem_compl.mp hi)).2.2.1)
      have hconst_mp : (fun k ↦ ∑ i : Fin n, p (φ k) i * x (φ k) i) = fun _ ↦ mP :=
        funext fun k ↦ (ht_feas (φ k)).2.2.2.2.2.1
      have heq_all : ∑ i ∈ B, pInf i * xInf i = mP := by
        have h1 := tendsto_nhds_unique hlim_all (hconst_mp ▸ tendsto_const_nhds)
        simp only [Finset.sum_const_zero, add_zero] at h1
        exact h1
      rw [← heq_all, ← Finset.sum_coe_sort B (fun i ↦ pInf i * xInf i)]
      exact Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)
    have hmQB : ∑ j : Fin B.card, qB j * xB j = mQ := by
      have hlim_all : Tendsto (fun k ↦ ∑ i : Fin n, q (φ k) i * x (φ k) i) atTop
          (𝓝 ((∑ i ∈ B, qInf i * xInf i) + ∑ i ∈ Bᶜ, (0 : ℝ))) := by
        have hsplit : (fun k ↦ ∑ i : Fin n, q (φ k) i * x (φ k) i) =
            fun k ↦ (∑ i ∈ B, q (φ k) i * x (φ k) i) + ∑ i ∈ Bᶜ, q (φ k) i * x (φ k) i := by
          ext k; exact (Finset.sum_add_sum_compl B _).symm
        rw [hsplit]
        refine Tendsto.add (tendsto_finset_sum_real B fun i hi ↦ (hq_lim i).mul (hxB i hi))
          (tendsto_finset_sum_real Bᶜ fun i hi ↦ (hU_vanish i (Finset.mem_compl.mp hi)).2.2.2)
      have hconst_mq : (fun k ↦ ∑ i : Fin n, q (φ k) i * x (φ k) i) = fun _ ↦ mQ :=
        funext fun k ↦ (ht_feas (φ k)).2.2.2.2.2.2.2.1
      have heq_all : ∑ i ∈ B, qInf i * xInf i = mQ := by
        have h1 := tendsto_nhds_unique hlim_all (hconst_mq ▸ tendsto_const_nhds)
        simp only [Finset.sum_const_zero, add_zero] at h1
        exact h1
      rw [← heq_all, ← Finset.sum_coe_sort B (fun i ↦ qInf i * xInf i)]
      exact Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)
    have hsqPB_le : ∑ j : Fin B.card, pB j * xB j ^ 2 ≤ mP ^ 2 + σP ^ 2 := by
      have hlim_all : Tendsto (fun k ↦ ∑ i : Fin n, p (φ k) i * x (φ k) i ^ 2) atTop
          (𝓝 ((∑ i ∈ B, pInf i * xInf i ^ 2) + ∑ i ∈ Bᶜ, cInf i)) := by
        have hsplit : (fun k ↦ ∑ i : Fin n, p (φ k) i * x (φ k) i ^ 2) =
            fun k ↦ (∑ i ∈ B, p (φ k) i * x (φ k) i ^ 2) +
              ∑ i ∈ Bᶜ, p (φ k) i * x (φ k) i ^ 2 := by
          ext k; exact (Finset.sum_add_sum_compl B _).symm
        rw [hsplit]
        refine Tendsto.add
          (tendsto_finset_sum_real B fun i hi ↦ (hp_lim i).mul ((hxB i hi).pow 2))
          (tendsto_finset_sum_real Bᶜ fun i _ ↦ hc_lim i)
      have hconst_sp : (fun k ↦ ∑ i : Fin n, p (φ k) i * x (φ k) i ^ 2) =
          fun _ ↦ mP ^ 2 + σP ^ 2 :=
        funext fun k ↦ (ht_feas (φ k)).2.2.2.2.2.2.1
      have heq_sum := tendsto_nhds_unique hlim_all (hconst_sp ▸ tendsto_const_nhds)
      have hc_nn : 0 ≤ ∑ i ∈ Bᶜ, cInf i := Finset.sum_nonneg fun i _ ↦
        ge_of_tendsto' (hc_lim i) fun k ↦ mul_nonneg ((ht_feas (φ k)).2.1 i) (sq_nonneg _)
      have hB_eq : ∑ j : Fin B.card, pB j * xB j ^ 2 = ∑ i ∈ B, pInf i * xInf i ^ 2 := by
        rw [← Finset.sum_coe_sort B (fun i ↦ pInf i * xInf i ^ 2)]
        exact Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)
      linarith
    have hsqQB_le : ∑ j : Fin B.card, qB j * xB j ^ 2 ≤ mQ ^ 2 + σQ ^ 2 := by
      have hlim_all : Tendsto (fun k ↦ ∑ i : Fin n, q (φ k) i * x (φ k) i ^ 2) atTop
          (𝓝 ((∑ i ∈ B, qInf i * xInf i ^ 2) + ∑ i ∈ Bᶜ, dInf i)) := by
        have hsplit : (fun k ↦ ∑ i : Fin n, q (φ k) i * x (φ k) i ^ 2) =
            fun k ↦ (∑ i ∈ B, q (φ k) i * x (φ k) i ^ 2) +
              ∑ i ∈ Bᶜ, q (φ k) i * x (φ k) i ^ 2 := by
          ext k; exact (Finset.sum_add_sum_compl B _).symm
        rw [hsplit]
        refine Tendsto.add
          (tendsto_finset_sum_real B fun i hi ↦ (hq_lim i).mul ((hxB i hi).pow 2))
          (tendsto_finset_sum_real Bᶜ fun i _ ↦ hd_lim i)
      have hconst_sq : (fun k ↦ ∑ i : Fin n, q (φ k) i * x (φ k) i ^ 2) =
          fun _ ↦ mQ ^ 2 + σQ ^ 2 :=
        funext fun k ↦ (ht_feas (φ k)).2.2.2.2.2.2.2.2
      have heq_sum := tendsto_nhds_unique hlim_all (hconst_sq ▸ tendsto_const_nhds)
      have hd_nn : 0 ≤ ∑ i ∈ Bᶜ, dInf i := Finset.sum_nonneg fun i _ ↦
        ge_of_tendsto' (hd_lim i) fun k ↦ mul_nonneg ((ht_feas (φ k)).2.2.2.1 i) (sq_nonneg _)
      have hB_eq : ∑ j : Fin B.card, qB j * xB j ^ 2 = ∑ i ∈ B, qInf i * xInf i ^ 2 := by
        rw [← Finset.sum_coe_sort B (fun i ↦ qInf i * xInf i ^ 2)]
        exact Fintype.sum_bijective eB.symm eB.symm.bijective _ _ (fun _ ↦ rfl)
      linarith
    let PB := finiteAtomicMeasure pB xB
    let QB := finiteAtomicMeasure qB xB
    have hPB_prob := isProbabilityMeasure_finiteAtomicMeasure xB hpB_nn hpB_sum
    have hQB_prob := isProbabilityMeasure_finiteAtomicMeasure xB hqB_nn hqB_sum
    have hmPB_int : ∫ z, z ∂PB = mP := by
      rw [integral_finiteAtomicMeasure_real xB hpB_nn, hmPB]
    have hmQB_int : ∫ z, z ∂QB = mQ := by
      rw [integral_finiteAtomicMeasure_real xB hqB_nn, hmQB]
    have hvPB_eq : Var[id; PB] = (∑ j, pB j * xB j ^ 2) - mP ^ 2 := by
      rw [variance_finiteAtomicMeasure xB hpB_nn hpB_sum, hmPB]
    have hvQB_eq : Var[id; QB] = (∑ j, qB j * xB j ^ 2) - mQ ^ 2 := by
      rw [variance_finiteAtomicMeasure xB hqB_nn hqB_sum, hmQB]
    let σP' := √Var[id; PB]
    let σQ' := √Var[id; QB]
    have hσP'_le : σP' ≤ σP := by
      rw [← Real.sqrt_sq hσP]
      exact Real.sqrt_le_sqrt (by linarith [hvPB_eq])
    have hσQ'_le : σQ' ≤ σQ := by
      rw [← Real.sqrt_sq hσQ]
      exact Real.sqrt_le_sqrt (by linarith [hvQB_eq])
    have hmemB : (PB, QB) ∈ discretePairSet B.card ∩ momentPairSet mP σP' mQ σQ' :=
      ⟨mem_discretePairSet_iff.mpr
          ⟨xB, pB, qB, hpB_nn, hpB_sum, hqB_nn, hqB_sum, rfl, rfl⟩,
        mem_momentPairSet_iff.mpr
          ⟨hPB_prob, hQB_prob, memLp_finiteAtomicMeasure pB xB id 2,
            memLp_finiteAtomicMeasure qB xB id 2, hmPB_int, hmQB_int,
            Real.sqrt_nonneg _, Real.sqrt_nonneg _,
            (Real.sq_sqrt (variance_nonneg id PB)).symm,
            (Real.sq_sqrt (variance_nonneg id QB)).symm⟩⟩
    have hge_B := ih B.card hB_lt_n hm_ne hmemB
    have htv_B_le : probTvDist PB QB ≤ probTvDist P Q :=
      probTvDist_liminf_le_of_escape (fun k ↦ (ht_feas (φ k)).2.1)
        (fun k ↦ (ht_feas (φ k)).2.2.1) (fun k ↦ (ht_feas (φ k)).2.2.2.1)
        (fun k ↦ (ht_feas (φ k)).2.2.2.2.1) hxB hp_lim hq_lim
        (fun i hi ↦ (hU_vanish i hi).1) (fun i hi ↦ (hU_vanish i hi).2.1)
        (fun k ↦ ht_le (φ k))
    have hden_pos : 0 < (σP' + σQ') ^ 2 + (mP - mQ) ^ 2 := by positivity
    have hden_le : (σP' + σQ') ^ 2 + (mP - mQ) ^ 2 ≤ (σP + σQ) ^ 2 + (mP - mQ) ^ 2 := by
      have h1 : (σP' + σQ') ^ 2 ≤ (σP + σQ) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (add_le_add hσP'_le hσQ'_le) 2
      linarith
    have hbd_mono :
        (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ≤
          (mP - mQ) ^ 2 / ((σP' + σQ') ^ 2 + (mP - mQ) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    linarith

end Papers.arxiv_2212_05820

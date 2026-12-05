/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05431.MultiplicativeSystem
public import Papers.arxiv_2212_05431.StepApproximation

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Extreme Inequalities for Bounded Multiplicative Systems

Main results of `arXiv:2212.05431` (Sections 1–2):
- `isSeparatelyConvex_continuous`, `extreme_inequality_unitIco_of_isDMultiplicative`,
  `extreme_inequality_unitIco`, `extreme_inequality`, `extreme_inequality_of_eq_dim`,
- `extreme_inequality_rademacher`, `extreme_inequality_rademacher_of_eq_dim`,
- a.e.-bounded versions matching `‖φ_k‖_∞ ≤ 1`:
  `extreme_inequality_ae`, `extreme_inequality_of_eq_dim_ae`,
  `extreme_inequality_rademacher_ae`, `extreme_inequality_rademacher_of_eq_dim_ae`,
- Theorems A–C (`\eqref{x12}`, `\eqref{a50}`, `\eqref{a21}`):
  `oldTheoremA_linear_convex_domination`,
  `oldTheoremB_multiplicative_rademacher_domination`,
  `oldTheoremC_azuma_hoeffding`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2212_05431

private lemma tendsto_finset_sum_nhds {α ι : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_prod_apply {n : ℕ} (S : Finset (Fin n)) :
    Continuous (fun u : Fin n → ℝ ↦ ∏ j ∈ S, u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j S hj ih => simp only [Finset.prod_insert hj]; exact (continuous_apply j).mul ih

/-! ### Joint continuity of separately convex functions -/

private lemma convexOn_univ_abs_sub_le {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) {x₀ M : ℝ}
    (hM : |g (x₀ - 1)| ≤ M ∧ |g x₀| ≤ M ∧ |g (x₀ + 1)| ≤ M) {x : ℝ} (hx : |x - x₀| ≤ 1) :
    |g x - g x₀| ≤ 2 * M * |x - x₀| := by
  have hbnd : ∀ z ∈ ({x₀ - 1, x₀ + 1} : Set ℝ), |g z - g x₀| ≤ 2 * M := by
    rintro z (rfl | rfl) <;> [have h := abs_sub_le (g (x₀ - 1)) 0 (g x₀);
      have h := abs_sub_le (g (x₀ + 1)) 0 (g x₀)] <;>
      simp only [sub_zero, zero_sub, abs_neg] at h <;> linarith [hM.1, hM.2.1, hM.2.2]
  have hstep : ∀ u v, u ∈ ({x₀ - 1, x₀ + 1} : Set ℝ) → v ∈ ({x₀ - 1, x₀ + 1} : Set ℝ) →
      ∀ t, 0 ≤ t → t ≤ 1 → x - x₀ = t * (u - x₀) → x₀ - x = t * (v - x₀) →
      |g x - g x₀| ≤ 2 * M * t := by
    intro u v hu hv t ht0 ht1 hxu hxv
    have hc1 := hg.2 (Set.mem_univ x₀) (Set.mem_univ u) (sub_nonneg.mpr ht1) ht0
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, show (1 - t) * x₀ + t * u = x by linarith] at hc1
    have h1t : 0 < 1 + t := by linarith
    have hx2 : (1 / (1 + t)) * x + (t / (1 + t)) * v = x₀ := by
      have : x + t * v = (1 + t) * x₀ := by linarith
      field_simp [h1t.ne']; linarith
    have hc2 := hg.2 (Set.mem_univ x) (Set.mem_univ v) (div_nonneg zero_le_one h1t.le)
      (div_nonneg ht0 h1t.le) (by rw [← add_div, add_comm 1 t]; exact div_self (by linarith))
    simp only [smul_eq_mul, hx2] at hc2
    have hm := mul_le_mul_of_nonneg_left hc2 h1t.le
    rw [show (1 + t) * (1 / (1 + t) * g x + t / (1 + t) * g v) = g x + t * g v by
      field_simp [h1t.ne']] at hm
    have hu_le := (abs_le.mp (hbnd u hu)).2; have hv_le := (abs_le.mp (hbnd v hv)).2
    rw [abs_le]; constructor <;> nlinarith
  rcases le_total x₀ x with hle | hle
  · have ht0 : 0 ≤ x - x₀ := sub_nonneg.mpr hle; rw [abs_of_nonneg ht0] at hx ⊢
    exact hstep (x₀ + 1) (x₀ - 1) (Or.inr rfl) (Or.inl rfl) (x - x₀) ht0 hx (by ring) (by ring)
  · have ht0 : 0 ≤ x₀ - x := sub_nonneg.mpr hle
    rw [show |x - x₀| = x₀ - x by rw [abs_sub_comm, abs_of_nonneg ht0]] at hx ⊢
    exact hstep (x₀ - 1) (x₀ + 1) (Or.inl rfl) (Or.inr rfl) (x₀ - x) ht0 hx (by ring) (by ring)

/-- Every separately convex function `G : (Fin n → ℝ) → ℝ` is jointly continuous. -/
theorem isSeparatelyConvex_continuous {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : Convex.IsSeparatelyConvex G) : Continuous G := by
  induction n with
  | zero =>
    rw [Metric.continuous_iff]; intro v _ hε
    exact ⟨1, zero_lt_one, fun w _ ↦ by rw [Subsingleton.elim w v, dist_self]; exact hε⟩
  | succ n ih =>
    rw [Metric.continuous_iff]; intro v₀ ε hε
    let x₀ : ℝ := v₀ 0; let y₀ : Fin n → ℝ := Fin.tail v₀
    have hslice : ∀ x : ℝ, Continuous (fun y : Fin n → ℝ ↦ G (Fin.cons x y)) := fun x ↦
      ih (Convex.isSeparatelyConvex_iff.mpr fun y i ↦ by
        have heq : (fun t : ℝ ↦ G (Fin.cons x (Function.update y i t))) =
            fun t : ℝ ↦ G (Function.update (Fin.cons x y) i.succ t) := by
          ext t; congr 1; ext j; cases j using Fin.cases with
          | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
          | succ j => simp [Function.update_apply]
        rw [heq]; exact (Convex.isSeparatelyConvex_iff.mp hG) (Fin.cons x y) i.succ)
    obtain ⟨δm, hδm, hm_close⟩ := Metric.continuous_iff.mp (hslice (x₀ - 1)) y₀ 1 zero_lt_one
    obtain ⟨δ0, hδ0, h0_close⟩ := Metric.continuous_iff.mp (hslice x₀) y₀
      (min 1 (ε / 2)) (lt_min zero_lt_one (half_pos hε))
    obtain ⟨δp, hδp, hp_close⟩ := Metric.continuous_iff.mp (hslice (x₀ + 1)) y₀ 1 zero_lt_one
    let M : ℝ := |G (Fin.cons (x₀ - 1) y₀)| + |G (Fin.cons x₀ y₀)| + |G (Fin.cons (x₀ + 1) y₀)| + 2
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    let δ : ℝ := min 1 (min δm (min δ0 (min δp ((ε / 2) / (2 * M)))))
    have hδ_pos : 0 < δ := lt_min zero_lt_one
      (lt_min hδm (lt_min hδ0 (lt_min hδp (div_pos (half_pos hε) (by positivity)))))
    refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
    have hx_dist : |v 0 - x₀| < δ := by
      simpa [dist_eq_norm, Real.norm_eq_abs, x₀] using (norm_le_pi_norm (v - v₀) 0).trans_lt hv
    have hy_dist : dist (Fin.tail v) y₀ < δ := by
      rw [dist_pi_lt_iff hδ_pos]; intro i
      simpa [dist_eq_norm, y₀, Fin.tail] using (norm_le_pi_norm (v - v₀) i.succ).trans_lt hv
    have h1 := hm_close (a := Fin.tail v)
      (hy_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := h0_close (a := Fin.tail v) (hy_dist.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have h3 := hp_close (a := Fin.tail v) (hy_dist.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    rw [Real.dist_eq] at h1 h2 h3
    have hM_y : |G (Fin.cons (x₀ - 1) (Fin.tail v))| ≤ M ∧
        |G (Fin.cons x₀ (Fin.tail v))| ≤ M ∧ |G (Fin.cons (x₀ + 1) (Fin.tail v))| ≤ M := by
      dsimp only [M]; have h2' := h2.trans_le (min_le_left _ _)
      have htri : ∀ a b : ℝ, |a| ≤ |a - b| + |b| := fun a b ↦ by simpa using abs_sub_le a b 0
      refine ⟨?_, ?_, ?_⟩ <;> linarith [
        htri (G (Fin.cons (x₀ - 1) (Fin.tail v))) (G (Fin.cons (x₀ - 1) y₀)),
        htri (G (Fin.cons x₀ (Fin.tail v))) (G (Fin.cons x₀ y₀)),
        htri (G (Fin.cons (x₀ + 1) (Fin.tail v))) (G (Fin.cons (x₀ + 1) y₀)), h1, h2', h3,
        abs_nonneg (G (Fin.cons (x₀ - 1) y₀)), abs_nonneg (G (Fin.cons x₀ y₀)),
        abs_nonneg (G (Fin.cons (x₀ + 1) y₀))]
    have h1d_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ G (Fin.cons x (Fin.tail v))) := by
      have heq : (fun x : ℝ ↦ G (Fin.cons x (Fin.tail v))) =
          fun x : ℝ ↦ G (Function.update (Fin.cons x₀ (Fin.tail v)) 0 x) := by
        ext x; congr 1; ext j; cases j using Fin.cases with | zero => simp | succ j => simp
      rw [heq]; exact (Convex.isSeparatelyConvex_iff.mp hG) (Fin.cons x₀ (Fin.tail v)) 0
    have hlip := convexOn_univ_abs_sub_le h1d_conv hM_y (hx_dist.le.trans (min_le_left _ _))
    have hx_le : |v 0 - x₀| < (ε / 2) / (2 * M) := hx_dist.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hterm1 : 2 * M * |v 0 - x₀| < ε / 2 :=
      (mul_lt_mul_of_pos_left hx_le (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    rw [Real.dist_eq, show G v = G (Fin.cons (v 0) (Fin.tail v)) by rw [Fin.cons_self_tail],
      show G v₀ = G (Fin.cons x₀ y₀) by dsimp only [x₀, y₀]; rw [Fin.cons_self_tail]]
    linarith [abs_sub_le (G (Fin.cons (v 0) (Fin.tail v)))
      (G (Fin.cons x₀ (Fin.tail v))) (G (Fin.cons x₀ y₀)), h2.trans_le (min_le_right _ _)]

/-! ### Canonical partition functions and Theorem 1.1 on `[0, 1)` -/

private noncomputable def canonicalPartitionFun {n : ℕ} (A B : Fin n → ℝ)
    (p : Fin (2 ^ n + 1) → ℝ) (k : Fin n) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then
    ∑ r : Fin (2 ^ n), (if canonicalSignTable n r k then B k else A k) *
      (Set.Ico (p r.castSucc) (p r.succ)).indicator 1 x
  else A k

private lemma measurable_canonicalPartitionFun {n : ℕ} (A B : Fin n → ℝ)
    (p : Fin (2 ^ n + 1) → ℝ) (k : Fin n) : Measurable (canonicalPartitionFun A B p k) :=
  (Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Ico)).ite measurableSet_Ico
    measurable_const

private lemma mem_canonicalPartitionFun {n : ℕ} {A B : Fin n → ℝ} {p : Fin (2 ^ n + 1) → ℝ}
    (hp0 : p 0 = 0) (hplast : p (Fin.last (2 ^ n)) = 1) (hmono : Monotone p) (k : Fin n) (x : ℝ) :
    canonicalPartitionFun A B p k x ∈ ({A k, B k} : Set ℝ) := by
  unfold canonicalPartitionFun; split_ifs with hx
  · obtain ⟨r₀, hr₀, hr₀_uniq⟩ := exists_unique_subinterval hmono
      (by rwa [hp0, hplast] : x ∈ Set.Ico (p 0) (p (Fin.last (2 ^ n))))
    rw [Finset.sum_eq_single r₀]
    · simp only [Set.indicator_of_mem hr₀, Pi.one_apply, mul_one]
      cases canonicalSignTable n r₀ k <;> simp
    · intro r _ hne; simp [Set.indicator_of_notMem (fun h ↦ hne (hr₀_uniq r h))]
    · exact fun h ↦ absurd (Finset.mem_univ r₀) h
  · simp

private lemma integral_canonicalPartitionFun {n : ℕ} (A B : Fin n → ℝ)
    {p : Fin (2 ^ n + 1) → ℝ} (hp0 : p 0 = 0) (hplast : p (Fin.last (2 ^ n)) = 1)
    (hmono : Monotone p) (H : (Fin n → ℝ) → ℝ) :
    ∫ x, H (fun k ↦ canonicalPartitionFun A B p k x) ∂unitIcoMeasure =
      ∑ r : Fin (2 ^ n),
        H (fun k ↦ if canonicalSignTable n r k then B k else A k) * (p r.succ - p r.castSucc) := by
  rw [unitIcoMeasure_def, setIntegral_congr_fun measurableSet_Ico
    (fun _ hx ↦ (ite_mem_pos hx _ (0 : ℝ)).symm)]
  refine IsStepFunOn.integral_Ico
    (f := fun x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then H (fun k ↦ canonicalPartitionFun A B p k x) else 0)
    hp0 hplast hmono fun r x hx ↦ ?_
  have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := subinterval_subset_Ico hp0 hplast hmono r hx
  rw [ite_mem_pos hx01]; congr 1; ext k; unfold canonicalPartitionFun
  rw [ite_mem_pos hx01, Finset.sum_eq_single r]
  · simp [Set.indicator_of_mem hx]
  · intro r' _ hne
    have hdisj := pairwiseDisjoint_Ico_partition hmono hne
    rw [Function.onFun, Set.disjoint_left] at hdisj
    simp [Set.indicator_of_notMem (fun h ↦ hdisj h hx)]
  · exact fun h ↦ absurd (Finset.mem_univ r) h

private lemma exists_box_bound_of_continuous {n : ℕ} {A B : Fin n → ℝ}
    {G : (Fin n → ℝ) → ℝ} (hG_cont : Continuous G) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Set.pi Set.univ (fun k : Fin n ↦ Set.Icc (A k) (B k)), |G v| ≤ C := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).bddAbove_image hG_cont.norm.continuousOn
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun v hv ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (hM₀ ⟨v, hv, rfl⟩).trans (le_max_left M₀ 1)

private lemma tendsto_integral_comp_of_measure_conv {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {n : ℕ} {A B : Fin n → ℝ} {g_m : ℕ → Fin n → Ω → ℝ} {g : Fin n → Ω → ℝ}
    (hg_m_meas : ∀ m k, Measurable (g_m m k)) (hg_meas : ∀ k, Measurable (g k))
    (hg_m_mem : ∀ m k ω, g_m m k ω ∈ Set.Icc (A k) (B k))
    (hg_mem : ∀ k ω, g k ω ∈ Set.Icc (A k) (B k))
    {G : (Fin n → ℝ) → ℝ} (hG_cont : Continuous G)
    (hconv : ∀ η > 0, ∀ᶠ m in atTop, ∀ k, ν.real {ω | η < |g_m m k ω - g k ω|} < η) :
    Tendsto (fun m ↦ ∫ ω, G (fun k ↦ g_m m k ω) ∂ν) atTop (nhds (∫ ω, G (fun k ↦ g k ω) ∂ν)) := by
  obtain ⟨C_G, _, hG_bd⟩ := exists_box_bound_of_continuous (A := A) (B := B) hG_cont
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η₀, hη₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous
      hG_cont.continuousOn) (ε / 2) (half_pos hε)
  let η : ℝ := min (η₀ / 2) ((ε / 2) / (2 * C_G * (n : ℝ) + 1))
  have hη_pos : 0 < η := lt_min (half_pos hη₀) (div_pos (half_pos hε) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv η hη_pos)
  refine ⟨N, fun m hm ↦ ?_⟩
  let Bad : Set Ω := ⋃ k : Fin n, {ω | η < |g_m m k ω - g k ω|}
  have hBad_meas : MeasurableSet Bad := MeasurableSet.iUnion fun k ↦
    measurableSet_lt measurable_const ((hg_m_meas m k).sub (hg_meas k)).norm
  have hBad_vol : ν.real Bad ≤ (n : ℝ) * η := (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun k _ ↦ (hN m hm k).le).trans_eq (by simp [nsmul_eq_mul]))
  have hint : ∀ g₀ : Fin n → Ω → ℝ, (∀ k, Measurable (g₀ k)) →
      (∀ k ω, g₀ k ω ∈ Set.Icc (A k) (B k)) → Integrable (fun ω ↦ G (fun k ↦ g₀ k ω)) ν :=
    fun g₀ hm₀ hb₀ ↦ Integrable.of_bound
      (hG_cont.measurable.comp (measurable_pi_iff.mpr hm₀)).aestronglyMeasurable C_G
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hG_bd _ fun k _ ↦ hb₀ k ω)
  have hpoint : ∀ ω, |G (fun k ↦ g_m m k ω) - G (fun k ↦ g k ω)| ≤
      ε / 2 + (2 * C_G) * Bad.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω; by_cases hxB : ω ∈ Bad
    · rw [Set.indicator_of_mem hxB, mul_one]
      have htri := abs_sub_le (G (fun k ↦ g_m m k ω)) 0 (G (fun k ↦ g k ω))
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith [htri, hG_bd _ (fun k _ ↦ hg_m_mem m k ω),
        hG_bd _ (fun k _ ↦ hg_mem k ω), half_pos hε]
    · rw [Set.indicator_of_notMem hxB, mul_zero, add_zero]
      have hdist : dist (fun k ↦ g_m m k ω) (fun k ↦ g k ω) < η₀ := by
        rw [dist_pi_lt_iff hη₀]; intro k; rw [Real.dist_eq]
        have hle : |g_m m k ω - g k ω| ≤ η := not_lt.mp fun hlt ↦
          hxB (Set.mem_iUnion.mpr ⟨k, show ω ∈ {ω | η < |g_m m k ω - g k ω|} from hlt⟩)
        exact lt_of_le_of_lt (le_trans hle (min_le_left _ _)) (half_lt_self hη₀)
      have hu := hunif (x := fun k ↦ g_m m k ω) (y := fun k ↦ g k ω)
        (fun k _ ↦ hg_m_mem m k ω) (fun k _ ↦ hg_mem k ω) hdist
      rw [Real.dist_eq] at hu; exact hu.le
  rw [Real.dist_eq,
    ← integral_sub (hint (g_m m) (hg_m_meas m) (hg_m_mem m)) (hint g hg_meas hg_mem)]
  calc |∫ ω, (G (fun k ↦ g_m m k ω) - G (fun k ↦ g k ω)) ∂ν|
      ≤ ∫ ω, |G (fun k ↦ g_m m k ω) - G (fun k ↦ g k ω)| ∂ν := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm fun ω ↦ G (fun k ↦ g_m m k ω) - G (fun k ↦ g k ω)
    _ ≤ ∫ ω, (ε / 2 + (2 * C_G) * Bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂ν :=
        integral_mono ((hint _ (hg_m_meas m) (hg_m_mem m)).sub (hint _ hg_meas hg_mem)).norm
          ((integrable_const _).add (((integrable_const (1 : ℝ)).indicator hBad_meas).const_mul _))
          hpoint
    _ = ε / 2 + (2 * C_G) * ν.real Bad := by
        rw [integral_add (μ := ν) (integrable_const (ε / 2))
          (((integrable_const (1 : ℝ)).indicator hBad_meas).const_mul (2 * C_G)),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_indicator hBad_meas]; simp [smul_eq_mul]
    _ ≤ ε / 2 + (2 * C_G) * ((n : ℝ) * η) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hBad_vol (by positivity)) _
    _ < ε / 2 + ε / 2 := by
        have h1 : (2 * C_G * (n : ℝ) + 1) * η ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity))
        linarith [h1, hη_pos]
    _ = ε := add_halves ε

private lemma exists_subseq_canonicalPartitionFun {n d : ℕ} (hd : 1 ≤ d)
    {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) (p_m : ℕ → Fin (2 ^ n + 1) → ℝ)
    (hp0_m : ∀ m, p_m m 0 = 0) (hplast_m : ∀ m, p_m m (Fin.last (2 ^ n)) = 1)
    (hp_mono_m : ∀ m, Monotone (p_m m))
    (hmult_m : ∀ m, IsDMultiplicative d unitIcoMeasure (canonicalPartitionFun A B (p_m m))) :
    ∃ (p : Fin (2 ^ n + 1) → ℝ) (ψ : ℕ → ℕ),
      p 0 = 0 ∧ p (Fin.last (2 ^ n)) = 1 ∧ Monotone p ∧ StrictMono ψ ∧
      (∀ k, ∫ x, canonicalPartitionFun A B p k x ∂unitIcoMeasure = 0) ∧
      IsDIndependent d unitIcoMeasure (canonicalPartitionFun A B p) ∧
      ∀ H : (Fin n → ℝ) → ℝ,
        Tendsto (fun j ↦ ∫ x, H (fun k ↦ canonicalPartitionFun A B (p_m (ψ j)) k x) ∂unitIcoMeasure)
          atTop (nhds (∫ x, H (fun k ↦ canonicalPartitionFun A B p k x) ∂unitIcoMeasure)) := by
  let P_seq : ℕ → (Fin (2 ^ n + 1) → Set.Icc (0 : ℝ) 1) := fun m s ↦
    ⟨p_m m s, hp0_m m ▸ hp_mono_m m (Fin.zero_le s), hplast_m m ▸ hp_mono_m m (Fin.le_last s)⟩
  have hcomp : IsCompact (Set.univ : Set (Fin (2 ^ n + 1) → Set.Icc (0 : ℝ) 1)) := isCompact_univ
  obtain ⟨p_lim, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq (x := P_seq) fun _ ↦ Set.mem_univ _
  let p : Fin (2 ^ n + 1) → ℝ := fun s ↦ (p_lim s).1
  have hp_tendsto : ∀ s : Fin (2 ^ n + 1), Tendsto (fun j ↦ p_m (ψ j) s) atTop (nhds (p s)) :=
    fun s ↦ (continuous_subtype_val.continuousAt.tendsto).comp ((tendsto_pi_nhds.mp hψ_lim) s)
  have hp0 : p 0 = 0 := tendsto_nhds_unique (hp_tendsto 0) (by simp [hp0_m])
  have hplast : p (Fin.last (2 ^ n)) = 1 :=
    tendsto_nhds_unique (hp_tendsto (Fin.last (2 ^ n))) (by simp [hplast_m])
  have hp_mono : Monotone p := fun s₁ s₂ hs ↦ le_of_tendsto_of_tendsto (hp_tendsto s₁)
    (hp_tendsto s₂) (Eventually.of_forall fun j ↦ hp_mono_m (ψ j) hs)
  have hint_lim : ∀ H : (Fin n → ℝ) → ℝ,
      Tendsto (fun j ↦ ∫ x, H (fun k ↦ canonicalPartitionFun A B (p_m (ψ j)) k x) ∂unitIcoMeasure)
        atTop (nhds (∫ x, H (fun k ↦ canonicalPartitionFun A B p k x) ∂unitIcoMeasure)) := by
    intro H
    simp_rw [integral_canonicalPartitionFun A B (hp0_m _) (hplast_m _) (hp_mono_m _),
      integral_canonicalPartitionFun A B hp0 hplast hp_mono]
    exact tendsto_finset_sum_nhds Finset.univ fun r _ ↦
      tendsto_const_nhds.mul ((hp_tendsto r.succ).sub (hp_tendsto r.castSucc))
  have hξ_mult : IsDMultiplicative d unitIcoMeasure (canonicalPartitionFun A B p) := by
    intro S hSne hScard
    have hzero : (fun j ↦ ∫ x, ∏ i ∈ S, canonicalPartitionFun A B (p_m (ψ j)) i x
        ∂unitIcoMeasure) = fun _ ↦ 0 := funext fun j ↦ by
      simpa [prodSubset_def] using hmult_m (ψ j) S hSne hScard
    have hlim_S := hint_lim (fun u ↦ ∏ i ∈ S, u i); rw [hzero] at hlim_S
    simpa [prodSubset_def] using tendsto_nhds_unique hlim_S tendsto_const_nhds
  have hξ_mean : ∀ k, ∫ x, canonicalPartitionFun A B p k x ∂unitIcoMeasure = 0 := fun k ↦ by
    simpa [prodSubset_singleton] using hξ_mult {k} (Finset.singleton_nonempty k) (by simpa using hd)
  exact ⟨p, ψ, hp0, hplast, hp_mono, hψ_mono, hξ_mean,
    isDIndependent_of_twoValued_of_isDMultiplicative (measurable_canonicalPartitionFun A B p)
      (fun k ↦ ⟨(hAB k).1.ne, (hAB k).2.ne'⟩) (mem_canonicalPartitionFun hp0 hplast hp_mono)
      hξ_mult, hint_lim⟩

section UnitIcoExtreme

variable {n d : ℕ} (hd : 1 ≤ d) {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k)
  {φ : Fin n → ℝ → ℝ} (hφ_meas : ∀ k, Measurable (φ k))
  (hφ_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, φ k x ∈ Set.Icc (A k) (B k))
  {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G)

include hd hAB hφ_meas hφ_mem hG_conv

private lemma exists_partition_extreme_unitIco_of_isDMultiplicative
    (hφ_mult : IsDMultiplicative d unitIcoMeasure φ) :
    ∃ p : Fin (2 ^ n + 1) → ℝ, p 0 = 0 ∧ p (Fin.last (2 ^ n)) = 1 ∧ Monotone p ∧
      (∀ k, ∫ x, canonicalPartitionFun A B p k x ∂unitIcoMeasure = 0) ∧
      IsDIndependent d unitIcoMeasure (canonicalPartitionFun A B p) ∧
      ∫ x, G (fun k ↦ φ k x) ∂unitIcoMeasure ≤
        ∫ x, G (fun k ↦ canonicalPartitionFun A B p k x) ∂unitIcoMeasure := by
  classical
  let M : Finset (Finset (Fin n)) := Finset.univ.powerset.filter (fun S ↦ S.Nonempty ∧ S.card ≤ d)
  have hφ_orth : ∀ S ∈ M, S.Nonempty → ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, φ j x = 0 :=
    fun S hS hSne ↦ by
      simpa [unitIcoMeasure_def, prodSubset_def] using hφ_mult S hSne (Finset.mem_filter.mp hS).2.2
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  choose f hf_step hf_mem hf_close hf_orth using fun m : ℕ ↦
    exists_stepApprox_annihilating hAB hφ_meas hφ_mem M hφ_orth (by positivity : 0 < δ m)
  choose ξ_m p_m hp0_m hplast_m hp_mono_m hξ_on_m _ _ hξ_mom_m hξ_dom_m using fun m ↦
    exists_twoValued_step_dominating hAB (hf_step m) (hf_mem m) hG_conv
  have hint_same_m : ∀ (m : ℕ) (H : (Fin n → ℝ) → ℝ),
      ∫ x in Set.Ico (0 : ℝ) 1, H (fun k ↦ ξ_m m k x) =
        ∫ x, H (fun k ↦ canonicalPartitionFun A B (p_m m) k x) ∂unitIcoMeasure := fun m H ↦ by
    rw [integral_canonicalPartitionFun A B (hp0_m m) (hplast_m m) (hp_mono_m m) H,
      setIntegral_congr_fun measurableSet_Ico (fun _ hx ↦ (ite_mem_pos hx _ (0 : ℝ)).symm)]
    refine IsStepFunOn.integral_Ico
      (f := fun x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then H (fun k ↦ ξ_m m k x) else 0)
      (hp0_m m) (hplast_m m) (hp_mono_m m) fun r x hx ↦ ?_
    rw [ite_mem_pos (subinterval_subset_Ico (hp0_m m) (hplast_m m) (hp_mono_m m) r hx)]
    congr 1; ext k; exact hξ_on_m m r x hx k
  have hmult_m : ∀ m, IsDMultiplicative d unitIcoMeasure (canonicalPartitionFun A B (p_m m)) := by
    intro m S hSne hScard
    have hSM : S ∈ M :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hSne, hScard⟩
    simp only [prodSubset_def]
    rw [← hint_same_m m (fun u ↦ ∏ i ∈ S, u i), hξ_mom_m m S, hf_orth m S hSM hSne]
  obtain ⟨p, ψ, hp0, hplast, hp_mono, hψ_mono, hξ_mean, hξ_indep, hint_lim⟩ :=
    exists_subseq_canonicalPartitionFun hd hAB p_m hp0_m hplast_m hp_mono_m hmult_m
  let φ' : Fin n → ℝ → ℝ := fun k x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then φ k x else 0
  have hlim_f : Tendsto (fun m ↦ ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ f m k x))
      atTop (nhds (∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ φ k x))) := by
    have heq_φ : ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ φ k x) =
        ∫ x, G (fun k ↦ φ' k x) ∂unitIcoMeasure := by
      rw [unitIcoMeasure_def]; refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      congr 1; funext k; simp only [φ', ite_mem_pos hx]
    rw [heq_φ]
    refine tendsto_integral_comp_of_measure_conv (ν := unitIcoMeasure)
      (fun m k ↦ (hf_step m k).measurable)
      (fun k ↦ (hφ_meas k).ite measurableSet_Ico measurable_const)
      (fun m k x ↦ by
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
        · exact hf_mem m k x hx
        · rw [(hf_step m k).eq_zero_of_notMem hx]; exact ⟨(hAB k).1.le, (hAB k).2.le⟩)
      (fun k x ↦ by split_ifs with hx; exacts [hφ_mem k x hx, ⟨(hAB k).1.le, (hAB k).2.le⟩])
      (isSeparatelyConvex_continuous hG_conv) fun η hη ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine eventually_atTop.mpr ⟨N, fun m hm k ↦ ?_⟩
    have hδ_lt : δ m < η := by
      have h1 := (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hm))
      dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hsub : {x | η < |f m k x - φ' k x|} ∩ Set.Ico (0 : ℝ) 1 ⊆
        {x ∈ Set.Ico (0 : ℝ) 1 | δ m < |φ k x - f m k x|} := fun x ⟨hgt, hx01⟩ ↦ by
      simp only [φ', Set.mem_ofPred_eq, ite_mem_pos hx01] at hgt; rw [abs_sub_comm] at hgt
      exact ⟨hx01, hδ_lt.trans hgt⟩
    have hfin : volume {x ∈ Set.Ico (0 : ℝ) 1 | δ m < |φ k x - f m k x|} ≠ ⊤ :=
      ((measure_mono (Set.sep_subset _ _)).trans_lt measure_Ico_lt_top).ne
    have hmeas_set : MeasurableSet {x | η < |f m k x - φ' k x|} := measurableSet_lt measurable_const
      ((hf_step m k).measurable.sub ((hφ_meas k).ite measurableSet_Ico measurable_const)).norm
    have hle_m : unitIcoMeasure.real {x | η < |f m k x - φ' k x|} ≤
        volume.real {x ∈ Set.Ico (0 : ℝ) 1 | δ m < |φ k x - f m k x|} := by
      simp only [Measure.real, unitIcoMeasure_def, Measure.restrict_apply hmeas_set]
      exact ENNReal.toReal_mono hfin (measure_mono hsub)
    exact hle_m.trans_lt ((hf_close m k).trans hδ_lt)
  refine ⟨p, hp0, hplast, hp_mono, hξ_mean, hξ_indep, ?_⟩
  rw [unitIcoMeasure_def]
  refine le_of_tendsto_of_tendsto (hlim_f.comp hψ_mono.tendsto_atTop) (hint_lim G)
    (Eventually.of_forall fun j ↦ ?_)
  dsimp only [Function.comp_apply]; rw [← hint_same_m (ψ j) G]; exact hξ_dom_m (ψ j)

/-- **Theorem 1.1** in the `d`-multiplicative case on `[0, 1)`. -/
theorem extreme_inequality_unitIco_of_isDMultiplicative
    (hφ_mult : IsDMultiplicative d unitIcoMeasure φ) :
    ∃ ξ : Fin n → ℝ → ℝ, (∀ k, Measurable (ξ k)) ∧ (∀ k x, ξ k x ∈ ({A k, B k} : Set ℝ)) ∧
      (∀ k, ∫ x, ξ k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure ξ ∧
      ∫ x, G (fun k ↦ φ k x) ∂unitIcoMeasure ≤ ∫ x, G (fun k ↦ ξ k x) ∂unitIcoMeasure := by
  obtain ⟨p, hp0, hplast, hp_mono, hξ_mean, hξ_indep, hdom⟩ :=
    exists_partition_extreme_unitIco_of_isDMultiplicative hd hAB hφ_meas hφ_mem hG_conv hφ_mult
  exact ⟨canonicalPartitionFun A B p, measurable_canonicalPartitionFun A B p,
    mem_canonicalPartitionFun hp0 hplast hp_mono, hξ_mean, hξ_indep, hdom⟩

variable (hG_nonneg : ∀ v, 0 ≤ G v)
include hG_nonneg

private lemma exists_partition_extreme_unitIco :
    ∃ p : Fin (2 ^ n + 1) → ℝ, p 0 = 0 ∧ p (Fin.last (2 ^ n)) = 1 ∧ Monotone p ∧
      (∀ k, ∫ x, canonicalPartitionFun A B p k x ∂unitIcoMeasure = 0) ∧
      IsDIndependent d unitIcoMeasure (canonicalPartitionFun A B p) ∧
      ∫ x, G (fun k ↦ φ k x) ∂unitIcoMeasure ≤
        (1 + dMultError unitIcoMeasure A B φ d) *
          ∫ x, G (fun k ↦ canonicalPartitionFun A B p k x) ∂unitIcoMeasure := by
  let M : Finset (Finset (Fin n)) := Finset.univ.powerset.filter (fun S ↦ S.Nonempty ∧ S.card ≤ d)
  let μ : ℝ := dMultError unitIcoMeasure A B φ d
  have hμ_nonneg : 0 ≤ μ := dMultError_nonneg unitIcoMeasure hAB φ d
  have h1μ_pos : 0 < 1 + μ := by linarith
  obtain ⟨φExt, hφExt_eq, hφExt_step, hφExt_mem, hφExt_orth⟩ :=
    exists_stepExtension_annihilating hAB hφ_meas hφ_mem M
  have hμ_sum : 1 + ∑ S ∈ M with S.Nonempty, (∏ j ∈ S, ((fun k ↦ min (-A k) (B k)) j)⁻¹) *
      |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, φ j x| = 1 + μ := by
    simp [μ, M, dMultError_def, multErrorSet_def, unitIcoMeasure_def, prodSubset_def,
      truncScale_def]
  rw [hμ_sum] at hφExt_step hφExt_mem hφExt_orth
  have hφExt_meas_on : ∀ k,
      Measurable (fun u ↦ if u ∈ Set.Ico (0 : ℝ) (1 + μ) then φExt k u else 0) := fun k ↦ by
    have heq : (fun u ↦ if u ∈ Set.Ico (0 : ℝ) (1 + μ) then φExt k u else 0) =
        fun u ↦ if u ∈ Set.Ico (0 : ℝ) 1 then φ k u
          else if u ∈ Set.Ico 1 (1 + μ) then φExt k u else 0 := by
      ext u; by_cases hu01 : u ∈ Set.Ico (0 : ℝ) 1
      · have hu0μ : u ∈ Set.Ico (0 : ℝ) (1 + μ) := ⟨hu01.1, lt_of_lt_of_le hu01.2 (by linarith)⟩
        rw [ite_mem_pos hu0μ, ite_mem_pos hu01, hφExt_eq k u hu01]
      · rw [ite_mem_neg hu01]; by_cases hu1μ : u ∈ Set.Ico 1 (1 + μ)
        · rw [ite_mem_pos (⟨zero_le_one.trans hu1μ.1, hu1μ.2⟩ : u ∈ Set.Ico (0 : ℝ) (1 + μ)),
            ite_mem_pos hu1μ]
        · have hu0μ : u ∉ Set.Ico (0 : ℝ) (1 + μ) := fun h ↦
            if h1 : u < 1 then hu01 ⟨h.1, h1⟩ else hu1μ ⟨not_lt.mp h1, h.2⟩
          rw [ite_mem_neg hu0μ, ite_mem_neg hu1μ]
    rw [heq]; exact (hφ_meas k).ite measurableSet_Ico ((hφExt_step k).measurable)
  let ψ : Fin n → ℝ → ℝ := fun k x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then φExt k ((1 + μ) * x) else 0
  have hψ_meas : ∀ k, Measurable (ψ k) := fun k ↦ by
    have heq : ψ k = fun x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then
        (if (1 + μ) * x ∈ Set.Ico (0 : ℝ) (1 + μ) then φExt k ((1 + μ) * x) else 0) else 0 := by
      ext x; by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
      · have hxμ : (1 + μ) * x ∈ Set.Ico (0 : ℝ) (1 + μ) :=
          ⟨mul_nonneg h1μ_pos.le hx.1, by nlinarith [hx.2]⟩
        simp only [ψ, ite_mem_pos hx, ite_mem_pos hxμ]
      · simp only [ψ, ite_mem_neg hx]
    rw [heq]; exact ((hφExt_meas_on k).comp (measurable_const.mul measurable_id)).ite
      measurableSet_Ico measurable_const
  have hψ_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, ψ k x ∈ Set.Icc (A k) (B k) := fun k x hx ↦ by
    dsimp only [ψ]; rw [ite_mem_pos hx]
    exact hφExt_mem k _ ⟨mul_nonneg h1μ_pos.le hx.1, by nlinarith [hx.2]⟩
  have hψ_mult : IsDMultiplicative d unitIcoMeasure ψ := fun S hSne hScard ↦ by
    have hSM : S ∈ M :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hSne, hScard⟩
    have heq : Set.EqOn (fun x ↦ prodSubset ψ S x)
        (fun x ↦ ∏ j ∈ S, φExt j ((1 + μ) * x)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦
      Finset.prod_congr rfl fun j _ ↦ by dsimp only [ψ]; rw [ite_mem_pos hx]
    rw [unitIcoMeasure_def, setIntegral_congr_fun measurableSet_Ico heq,
      integral_Ico_mul_left h1μ_pos (fun u ↦ ∏ j ∈ S, φExt j u), hφExt_orth S hSM hSne, mul_zero]
  obtain ⟨p, hp0, hplast, hp_mono, hξ_mean, hξ_indep, hdom_ψ⟩ :=
    exists_partition_extreme_unitIco_of_isDMultiplicative hd hAB hψ_meas hψ_mem hG_conv hψ_mult
  have hG_cont : Continuous G := isSeparatelyConvex_continuous hG_conv
  obtain ⟨C_G, _, hG_bd⟩ := exists_box_bound_of_continuous (A := A) (B := B) hG_cont
  have hint_ext : IntegrableOn (fun u ↦ G (fun k ↦ φExt k u)) (Set.Ico (0 : ℝ) (1 + μ)) :=
    (IntegrableOn.of_bound measure_Ico_lt_top
      (hG_cont.measurable.comp (measurable_pi_iff.mpr hφExt_meas_on)).aestronglyMeasurable C_G
      (by filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
          rw [Real.norm_eq_abs]; refine hG_bd _ fun k _ ↦ ?_
          dsimp only; rw [ite_mem_pos hu]; exact hφExt_mem k u hu)).congr_fun
      (fun u hu ↦ by
        dsimp only [Function.comp_apply]; congr 1; funext k; exact ite_mem_pos hu _ _)
      measurableSet_Ico
  have hunion : Set.Ico (0 : ℝ) (1 + μ) = Set.Ico (0 : ℝ) 1 ∪ Set.Ico 1 (1 + μ) :=
    (Set.Ico_union_Ico_eq_Ico zero_le_one (by linarith)).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ico 1 (1 + μ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hφ_le_ext : ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ φ k x) ≤
      ∫ u in Set.Ico (0 : ℝ) (1 + μ), G (fun k ↦ φExt k u) := by
    rw [setIntegral_congr_fun measurableSet_Ico
        (fun x hx ↦ congrArg G (funext fun k ↦ (hφExt_eq k x hx).symm)), hunion,
      setIntegral_union hdisj measurableSet_Ico
        (hint_ext.mono_set (by rw [hunion]; exact Set.subset_union_left))
        (hint_ext.mono_set (by rw [hunion]; exact Set.subset_union_right))]
    exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ hG_nonneg _)
  have hext_eq_ψ : ∫ u in Set.Ico (0 : ℝ) (1 + μ), G (fun k ↦ φExt k u) =
      (1 + μ) * ∫ x in Set.Ico (0 : ℝ) 1, G (fun k ↦ ψ k x) := by
    have heq_ψ : Set.EqOn (fun x ↦ G (fun k ↦ ψ k x))
        (fun x ↦ G (fun k ↦ φExt k ((1 + μ) * x))) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only; congr 1; funext k; dsimp only [ψ]; rw [ite_mem_pos hx]
    rw [setIntegral_congr_fun measurableSet_Ico heq_ψ,
      integral_Ico_mul_left h1μ_pos (fun u ↦ G (fun k ↦ φExt k u)),
      ← mul_assoc, mul_inv_cancel₀ h1μ_pos.ne', one_mul]
  refine ⟨p, hp0, hplast, hp_mono, hξ_mean, hξ_indep, ?_⟩
  rw [unitIcoMeasure_def] at hdom_ψ ⊢
  exact (hφ_le_ext.trans_eq hext_eq_ψ).trans (mul_le_mul_of_nonneg_left hdom_ψ h1μ_pos.le)

/-- **Theorem 1.1** on `unitIcoMeasure` (`[0, 1)`). -/
theorem extreme_inequality_unitIco :
    ∃ ξ : Fin n → ℝ → ℝ, (∀ k, Measurable (ξ k)) ∧ (∀ k x, ξ k x ∈ ({A k, B k} : Set ℝ)) ∧
      (∀ k, ∫ x, ξ k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure ξ ∧
      ∫ x, G (fun k ↦ φ k x) ∂unitIcoMeasure ≤
        (1 + dMultError unitIcoMeasure A B φ d) * ∫ x, G (fun k ↦ ξ k x) ∂unitIcoMeasure := by
  obtain ⟨p, hp0, hplast, hp_mono, hξ_mean, hξ_indep, hdom⟩ :=
    exists_partition_extreme_unitIco hd hAB hφ_meas hφ_mem hG_conv hG_nonneg
  exact ⟨canonicalPartitionFun A B p, measurable_canonicalPartitionFun A B p,
    mem_canonicalPartitionFun hp0 hplast hp_mono, hξ_mean, hξ_indep, hdom⟩

end UnitIcoExtreme

/-! ### Theorem 1.1 and Corollary 1.1 on arbitrary probability spaces -/

private noncomputable def gridIdx (a b : ℝ) (m : ℕ) (y : ℝ) : Fin (m + 1) :=
  ⟨min m (Nat.floor ((y - a) / ((b - a) / ((m : ℝ) + 1)))), by omega⟩

private noncomputable def gridVal (a b : ℝ) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  a + (j : ℝ) * ((b - a) / ((m : ℝ) + 1))

private lemma measurable_natFloor {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun y ↦ Nat.floor (f y)) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · have hpre : (fun y ↦ Nat.floor (f y)) ⁻¹' {0} = f ⁻¹' Set.Iio 1 := by
      ext y; simp [Nat.floor_eq_zero]
    rw [hpre]; exact hf measurableSet_Iio
  · have hpre : (fun y ↦ Nat.floor (f y)) ⁻¹' {k} = f ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      refine ⟨fun h ↦ (Nat.floor_eq_iff ?_).mp h,
        fun h ↦ (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)).mpr h⟩
      by_contra hneg; push Not at hneg; rw [Nat.floor_of_nonpos hneg.le] at h; exact hk h.symm
    rw [hpre]; exact hf measurableSet_Ico

private lemma measurable_gridIdx (a b : ℝ) (m : ℕ) : Measurable (gridIdx a b m) :=
  (measurable_of_countable fun k : ℕ ↦ (⟨min m k, by omega⟩ : Fin (m + 1))).comp
    (measurable_natFloor ((measurable_id.sub_const a).div_const _))

private lemma gridVal_mem_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (j : Fin (m + 1)) :
    gridVal a b m j ∈ Set.Icc a b := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hstep : 0 ≤ (b - a) / ((m : ℝ) + 1) := div_nonneg (sub_nonneg.mpr hab) hm1.le
  dsimp only [gridVal]; refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep), ?_⟩
  have hj : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast j.2.le
  calc a + (j : ℝ) * ((b - a) / ((m : ℝ) + 1))
      ≤ a + ((m : ℝ) + 1) * ((b - a) / ((m : ℝ) + 1)) := by gcongr
    _ = b := by rw [mul_div_cancel₀ _ hm1.ne']; ring

private lemma abs_sub_gridVal_gridIdx_le {a b : ℝ} (hab : a < b) (m : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc a b) : |y - gridVal a b m (gridIdx a b m y)| ≤ (b - a) / ((m : ℝ) + 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set h : ℝ := (b - a) / ((m : ℝ) + 1)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hm1
  have hmh : ((m : ℝ) + 1) * h = b - a := mul_div_cancel₀ _ hm1.ne'
  let k : ℕ := Nat.floor ((y - a) / h)
  have hq0 : 0 ≤ (y - a) / h := div_nonneg (sub_nonneg.mpr hy.1) hh_pos.le
  have hfl1 : (k : ℝ) * h ≤ y - a := (le_div_iff₀ hh_pos).mp (Nat.floor_le hq0)
  have hfl2 : y - a < ((k : ℝ) + 1) * h :=
    (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((y - a) / h))
  dsimp only [gridVal, gridIdx]
  by_cases hkm : k ≤ m
  · rw [min_eq_right hkm, abs_of_nonneg (by linarith)]; linarith
  · have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_not_ge hkm)
    rw [min_eq_left (Nat.le_of_not_ge hkm), abs_of_nonneg (by nlinarith)]; linarith [hy.2]

private lemma integral_fiber_eq_sum {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {idx : Ω → ι} (hidx : Measurable idx) {F : Ω → ℝ} {c : ι → ℝ} (hF : ∀ ω, F ω = c (idx ω)) :
    ∫ ω, F ω ∂μ = ∑ α : ι, c α * μ.real (idx ⁻¹' {α}) := by
  classical
  have hFeq : F = fun ω ↦ c (idx ω) := funext hF
  have hF_int : Integrable F μ := Integrable.of_bound
    (by rw [hFeq]; exact ((measurable_of_countable c).comp hidx).aestronglyMeasurable)
    (∑ α : ι, |c α|) (Eventually.of_forall fun ω ↦ by
      rw [hFeq, Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun α : ι ↦ |c α|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ _))
  let E : ι → Set Ω := fun α ↦ idx ⁻¹' {α}
  have hE_meas : ∀ α, MeasurableSet (E α) := fun α ↦ hidx (measurableSet_singleton α)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun α β hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hE_union : (⋃ α ∈ (Finset.univ : Finset ι), E α) = Set.univ := by ext ω; simp [E]
  rw [show ∫ ω, F ω ∂μ = ∫ ω in ⋃ α ∈ (Finset.univ : Finset ι), E α, F ω ∂μ by
      rw [hE_union, Measure.restrict_univ],
    integral_biUnion_finset Finset.univ (fun _ _ ↦ hE_meas _) (fun _ _ _ _ h ↦ hE_disj h)
      (fun _ _ ↦ hF_int.integrableOn)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [setIntegral_congr_fun (hE_meas α) (fun ω (hω : idx ω = α) ↦ by rw [hF ω, hω]),
    setIntegral_const, smul_eq_mul, mul_comm]

/-- **Theorem 1.1** on an arbitrary probability space `(Ω, μ)`. -/
theorem extreme_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (hd : 1 ≤ d) {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k)
    {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k ω, φ k ω ∈ Set.Icc (A k) (B k))
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (hG_nonneg : ∀ v, 0 ≤ G v) :
    ∃ ξ : Fin n → ℝ → ℝ, (∀ k, Measurable (ξ k)) ∧ (∀ k x, ξ k x ∈ ({A k, B k} : Set ℝ)) ∧
      (∀ k, ∫ x, ξ k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure ξ ∧
      ∫ ω, G (fun k ↦ φ k ω) ∂μ ≤
        (1 + dMultError μ A B φ d) * ∫ x, G (fun k ↦ ξ k x) ∂unitIcoMeasure := by
  classical
  let idxOf : ∀ (m : ℕ) (ω : Ω) (k : Fin n), Fin (m + 1) :=
    fun m ω k ↦ gridIdx (A k) (B k) m (φ k ω)
  have hidx_meas : ∀ m, Measurable (idxOf m) := fun m ↦
    measurable_pi_iff.mpr fun k ↦ (measurable_gridIdx (A k) (B k) m).comp (hφ_meas k)
  let φ_disc : ℕ → Fin n → Ω → ℝ := fun m k ω ↦ gridVal (A k) (B k) m (idxOf m ω k)
  have hdisc_meas : ∀ m k, Measurable (φ_disc m k) := fun m k ↦
    (measurable_of_countable (gridVal (A k) (B k) m)).comp
      ((measurable_gridIdx (A k) (B k) m).comp (hφ_meas k))
  have hdisc_mem : ∀ m k ω, φ_disc m k ω ∈ Set.Icc (A k) (B k) := fun m k ω ↦
    gridVal_mem_Icc ((hAB k).1.trans (hAB k).2).le m (idxOf m ω k)
  let K_card : ℕ → ℕ := fun m ↦ Fintype.card (Fin n → Fin (m + 1))
  let e : ∀ m, Fin (K_card m) ≃ (Fin n → Fin (m + 1)) :=
    fun m ↦ (Fintype.equivFin (Fin n → Fin (m + 1))).symm
  let q : ∀ m, Fin (K_card m + 1) → ℝ := fun m s ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin (K_card m) ↦ i.1 < s.1), μ.real (idxOf m ⁻¹' {e m i})
  have hq0 : ∀ m, q m 0 = 0 := fun _ ↦ by simp [q]
  have hqlast : ∀ m, q m (Fin.last (K_card m)) = 1 := fun m ↦ by
    dsimp only [q, Fin.val_last]
    rw [show Finset.univ.filter (fun i : Fin (K_card m) ↦ i.1 < K_card m) = Finset.univ by
        ext i; simp, Equiv.sum_comp (e m) fun α ↦ μ.real (idxOf m ⁻¹' {α})]
    simpa [integral_const, probReal_univ] using
      (integral_fiber_eq_sum (μ := μ) (hidx_meas m) (F := 1) (c := fun _ ↦ 1) fun _ ↦ rfl).symm
  have hq_mono : ∀ m, Monotone (q m) := fun m s₁ s₂ hs ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hs⟩) (fun _ _ _ ↦ measureReal_nonneg)
  have hq_diff : ∀ m (i : Fin (K_card m)),
      q m i.succ - q m i.castSucc = μ.real (idxOf m ⁻¹' {e m i}) := fun m i ↦ by
    dsimp only [q, Fin.val_succ, Fin.val_castSucc]
    have hfilt : Finset.univ.filter (fun j : Fin (K_card m) ↦ j.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun j : Fin (K_card m) ↦ j.1 < i.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]; ring
  let φ_grid : ℕ → Fin n → ℝ → ℝ := fun m k x ↦ ∑ i : Fin (K_card m),
    gridVal (A k) (B k) m (e m i k) * (Set.Ico (q m i.castSucc) (q m i.succ)).indicator 1 x
  have hφ_grid_meas : ∀ m k, Measurable (φ_grid m k) := fun m k ↦ Finset.measurable_sum Finset.univ
    fun _ _ ↦ measurable_const.mul (measurable_const.indicator measurableSet_Ico)
  have hφ_grid_mem : ∀ m k, ∀ x ∈ Set.Ico (0 : ℝ) 1, φ_grid m k x ∈ Set.Icc (A k) (B k) := by
    intro m k x hx
    obtain ⟨i₀, hi₀, hi₀_uniq⟩ := exists_unique_subinterval (hq_mono m)
      (by rwa [hq0 m, hqlast m] : x ∈ Set.Ico (q m 0) (q m (Fin.last (K_card m))))
    dsimp only [φ_grid]; rw [Finset.sum_eq_single i₀]
    · simp only [Set.indicator_of_mem hi₀, Pi.one_apply, mul_one]
      exact gridVal_mem_Icc ((hAB k).1.trans (hAB k).2).le m (e m i₀ k)
    · intro i _ hne; simp [Set.indicator_of_notMem (fun h ↦ hne (hi₀_uniq i h))]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  have hint_bridge : ∀ (m : ℕ) (H : (Fin n → ℝ) → ℝ),
      ∫ x, H (fun k ↦ φ_grid m k x) ∂unitIcoMeasure = ∫ ω, H (fun k ↦ φ_disc m k ω) ∂μ := by
    intro m H
    rw [unitIcoMeasure_def, integral_fiber_eq_sum (hidx_meas m)
      (F := fun ω ↦ H (fun k ↦ φ_disc m k ω))
      (c := fun α : Fin n → Fin (m + 1) ↦ H (fun k ↦ gridVal (A k) (B k) m (α k))) (fun _ ↦ rfl),
      setIntegral_congr_fun measurableSet_Ico (fun _ hx ↦ (ite_mem_pos hx _ (0 : ℝ)).symm),
      IsStepFunOn.integral_Ico
        (f := fun x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then H (fun k ↦ φ_grid m k x) else 0)
        (v := fun i : Fin (K_card m) ↦ H (fun k ↦ gridVal (A k) (B k) m (e m i k)))
        (hq0 m) (hqlast m) (hq_mono m) fun i x hx ↦ ?_]
    · simp_rw [hq_diff m]
      exact Equiv.sum_comp (e m) fun α ↦ H (fun k ↦ gridVal (A k) (B k) m (α k)) *
        μ.real (idxOf m ⁻¹' {α})
    · rw [ite_mem_pos (subinterval_subset_Ico (hq0 m) (hqlast m) (hq_mono m) i hx)]
      congr 1; funext k; dsimp only [φ_grid]; rw [Finset.sum_eq_single i]
      · simp [Set.indicator_of_mem hx]
      · intro j _ hne; have hdisj := pairwiseDisjoint_Ico_partition (hq_mono m) hne
        rw [Function.onFun, Set.disjoint_left] at hdisj
        simp [Set.indicator_of_notMem (fun h ↦ hdisj h hx)]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
  choose p_m hp0_m hplast_m hp_mono_m hξ_mean_m hξ_indep_m hdom_m using fun m ↦
    exists_partition_extreme_unitIco hd hAB (hφ_grid_meas m) (hφ_grid_mem m) hG_conv hG_nonneg
  have hmult_m : ∀ m, IsDMultiplicative d unitIcoMeasure (canonicalPartitionFun A B (p_m m)) :=
    fun m ↦ IsDIndependent.isDMultiplicative (hξ_indep_m m)
      (measurable_canonicalPartitionFun A B _) (hξ_mean_m m)
  obtain ⟨p, ψ, hp0, hplast, hp_mono, hψ_mono, hξ_mean, hξ_indep, hint_lim⟩ :=
    exists_subseq_canonicalPartitionFun hd hAB p_m hp0_m hplast_m hp_mono_m hmult_m
  have hdisc_conv : ∀ η > 0, ∀ᶠ m in atTop, ∀ k, μ.real {ω | η < |φ_disc m k ω - φ k ω|} < η := by
    intro η hη; obtain ⟨N, hN⟩ := exists_nat_gt ((1 + ∑ k : Fin n, (B k - A k)) / η)
    refine eventually_atTop.mpr ⟨N, fun m hm k ↦ ?_⟩
    have hemp : {ω | η < |φ_disc m k ω - φ k ω|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h1 := (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hm))
      have hle : B k - A k ≤ 1 + ∑ i : Fin n, (B i - A i) := by
        linarith [Finset.single_le_sum (f := fun i : Fin n ↦ B i - A i)
          (fun i _ ↦ by linarith [(hAB i).1, (hAB i).2]) (Finset.mem_univ k)]
      have hrate : |φ_disc m k ω - φ k ω| ≤ (B k - A k) / ((m : ℝ) + 1) := by
        rw [abs_sub_comm]
        exact abs_sub_gridVal_gridIdx_le ((hAB k).1.trans (hAB k).2) m (hφ_mem k ω)
      exact hrate.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    simp [hemp, hη]
  have hlim_G : Tendsto (fun m ↦ ∫ x, G (fun k ↦ φ_grid m k x) ∂unitIcoMeasure)
      atTop (nhds (∫ ω, G (fun k ↦ φ k ω) ∂μ)) := by
    simp_rw [hint_bridge]; exact tendsto_integral_comp_of_measure_conv hdisc_meas hφ_meas hdisc_mem
      hφ_mem (isSeparatelyConvex_continuous hG_conv) hdisc_conv
  have hlim_err : Tendsto (fun m ↦ dMultError unitIcoMeasure A B (φ_grid m) d)
      atTop (nhds (dMultError μ A B φ d)) := by
    simp_rw [dMultError_def, multErrorSet_def]
    refine tendsto_finset_sum_nhds _ fun S _ ↦ Tendsto.const_mul _ ?_
    simp_rw [show ∀ m, ∫ x, prodSubset (φ_grid m) S x ∂unitIcoMeasure =
      ∫ ω, prodSubset (φ_disc m) S ω ∂μ from fun m ↦ hint_bridge m fun u ↦ ∏ j ∈ S, u j]
    exact continuous_abs.continuousAt.tendsto.comp
      (tendsto_integral_comp_of_measure_conv hdisc_meas hφ_meas hdisc_mem hφ_mem
        (continuous_finset_prod_apply S) hdisc_conv)
  exact ⟨canonicalPartitionFun A B p, measurable_canonicalPartitionFun A B p,
    mem_canonicalPartitionFun hp0 hplast hp_mono, hξ_mean, hξ_indep,
    le_of_tendsto_of_tendsto (hlim_G.comp hψ_mono.tendsto_atTop)
      ((tendsto_const_nhds.add (hlim_err.comp hψ_mono.tendsto_atTop)).mul (hint_lim G))
      (Eventually.of_forall fun j ↦ hdom_m (ψ j))⟩

private lemma prob_twoValued_eq_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {a b : ℝ} (hab_lt : a < 0 ∧ 0 < b) {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_val : ∀ ω, X ω ∈ ({a, b} : Set ℝ))
    (hX_mean : ∫ ω, X ω ∂ν = 0) (flag : Bool) :
    ν.real (X ⁻¹' {if flag then b else a}) = if flag then -a / (b - a) else b / (b - a) := by
  have hba : 0 < b - a := by linarith [hab_lt.1, hab_lt.2]
  have hab : a ≠ b := (hab_lt.1.trans hab_lt.2).ne
  have hma : MeasurableSet (X ⁻¹' {a}) := hX_meas (measurableSet_singleton _)
  have hmb : MeasurableSet (X ⁻¹' {b}) := hX_meas (measurableSet_singleton _)
  have hsum1 : ν.real (X ⁻¹' {a}) + ν.real (X ⁻¹' {b}) = 1 := by
    have hunion : X ⁻¹' {a} ∪ X ⁻¹' {b} = Set.univ := by
      ext ω; simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]; simpa using hX_val ω
    have hdisj : Disjoint (X ⁻¹' {a}) (X ⁻¹' {b}) :=
      Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
    rw [← measureReal_union hdisj hmb, hunion, probReal_univ]
  have hdec : X = fun ω ↦ a * (X ⁻¹' {a}).indicator (fun _ ↦ 1) ω +
      b * (X ⁻¹' {b}).indicator (fun _ ↦ 1) ω := by
    ext ω; rcases Set.mem_insert_iff.mp (hX_val ω) with hA | hB
    · rw [Set.indicator_of_mem (show ω ∈ X ⁻¹' {a} from hA),
        Set.indicator_of_notMem (show ω ∉ X ⁻¹' {b} from fun h ↦ hab (hA.symm.trans h))]; simp [hA]
    · rw [Set.mem_singleton_iff] at hB
      rw [Set.indicator_of_notMem (show ω ∉ X ⁻¹' {a} from fun h ↦ hab (h.symm.trans hB)),
        Set.indicator_of_mem (show ω ∈ X ⁻¹' {b} from hB)]; simp [hB]
  have hlin : a * ν.real (X ⁻¹' {a}) + b * ν.real (X ⁻¹' {b}) = 0 := by
    have h0 := hX_mean; rw [hdec] at h0
    rw [integral_add (((integrable_const (1 : ℝ)).indicator hma).const_mul _)
      (((integrable_const (1 : ℝ)).indicator hmb).const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator hma, integral_indicator hmb]
      at h0
    simpa [setIntegral_const, smul_eq_mul] using h0
  cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (eq_div_iff hba.ne').mpr (by linear_combination -hlin + b * hsum1)
  · exact (eq_div_iff hba.ne').mpr (by linear_combination hlin - a * hsum1)

private lemma integral_twoValued_eq_sum {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {n : ℕ} {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k)
    {Y : Fin n → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_val : ∀ k ω, Y k ω ∈ ({A k, B k} : Set ℝ)) (G : (Fin n → ℝ) → ℝ) :
    ∫ ω, G (fun k ↦ Y k ω) ∂ν =
      ∑ ε : Fin n → Bool, G (fun k ↦ if ε k then B k else A k) *
        ν.real (⋂ k : Fin n, Y k ⁻¹' {if ε k then B k else A k}) := by
  let valOf : (Fin n → Bool) → Fin n → ℝ := fun ε k ↦ if ε k then B k else A k
  let idxY : Ω → (Fin n → Bool) := fun ω k ↦ decide (Y k ω = B k)
  have hidxY : Measurable idxY := measurable_pi_iff.mpr fun k ↦ measurable_to_countable' fun b ↦ by
    cases b
    · rw [show (fun ω ↦ decide (Y k ω = B k)) ⁻¹' {false} = (Y k ⁻¹' {B k})ᶜ by ext; simp]
      exact (hY_meas k (measurableSet_singleton _)).compl
    · rw [show (fun ω ↦ decide (Y k ω = B k)) ⁻¹' {true} = Y k ⁻¹' {B k} by ext; simp]
      exact hY_meas k (measurableSet_singleton _)
  have hfib : ∀ ε : Fin n → Bool, idxY ⁻¹' {ε} = ⋂ k : Fin n, Y k ⁻¹' {valOf ε k} := by
    intro ε; ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, idxY,
      valOf, funext_iff]
    refine forall_congr' fun k ↦ ?_
    have hab : A k ≠ B k := ((hAB k).1.trans (hAB k).2).ne
    rcases Set.mem_insert_iff.mp (hY_val k ω) with hA | hB
    · cases ε k <;> simp [hA, hab]
    · rw [Set.mem_singleton_iff] at hB; cases ε k <;> simp [hB, hab.symm]
  change ∫ ω, G (fun k ↦ Y k ω) ∂ν =
    ∑ ε : Fin n → Bool, G (valOf ε) * ν.real (⋂ k : Fin n, Y k ⁻¹' {valOf ε k})
  simp_rw [← hfib]
  exact integral_fiber_eq_sum hidxY fun ω ↦ congrArg G (funext fun k ↦ by
    simp only [idxY, valOf]; rcases Set.mem_insert_iff.mp (hY_val k ω) with hA | hB
    · simp [hA, ((hAB k).1.trans (hAB k).2).ne]
    · rw [Set.mem_singleton_iff] at hB; simp [hB])

/-- **Theorem 1.1** in the equality case `d = n` (`1 ≤ n`), where the joint
distribution of `{A_k, B_k}`-valued mean-zero `n`-independent random variables `ξ_k` is unique on
any probability space `(Ω', μ')`. -/
theorem extreme_inequality_of_eq_dim {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k)
    {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k ω, φ k ω ∈ Set.Icc (A k) (B k))
    {ξ : Fin n → Ω' → ℝ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_val : ∀ k ω', ξ k ω' ∈ ({A k, B k} : Set ℝ))
    (hξ_mean : ∀ k, ∫ ω', ξ k ω' ∂μ' = 0) (hξ_indep : IsDIndependent n μ' ξ)
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (hG_nonneg : ∀ v, 0 ≤ G v) :
    ∫ ω, G (fun k ↦ φ k ω) ∂μ ≤ (1 + dMultError μ A B φ n) * ∫ ω', G (fun k ↦ ξ k ω') ∂μ' := by
  obtain ⟨ξ₀, hξ₀_meas, hξ₀_val, hξ₀_mean, hξ₀_indep, hdom⟩ :=
    extreme_inequality (μ := μ) hn hAB hφ_meas hφ_mem hG_conv hG_nonneg
  suffices heq : ∫ x, G (fun k ↦ ξ₀ k x) ∂unitIcoMeasure = ∫ ω', G (fun k ↦ ξ k ω') ∂μ' by
    rwa [← heq]
  let valOf : (Fin n → Bool) → Fin n → ℝ := fun ε k ↦ if ε k then B k else A k
  refine (integral_twoValued_eq_sum hAB hξ₀_meas hξ₀_val G).trans
    ((Finset.sum_congr rfl fun ε _ ↦ ?_).trans
      (integral_twoValued_eq_sum hAB hξ_meas hξ_val G).symm)
  have hp1 : unitIcoMeasure (⋂ k : Fin n, ξ₀ k ⁻¹' {valOf ε k}) =
      ∏ k : Fin n, unitIcoMeasure (ξ₀ k ⁻¹' {valOf ε k}) := by
    simpa using (hξ₀_indep id le_rfl Function.injective_id).measure_inter_preimage_eq_mul
      Finset.univ fun k _ ↦ measurableSet_singleton (valOf ε k)
  have hp2 : μ' (⋂ k : Fin n, ξ k ⁻¹' {valOf ε k}) = ∏ k : Fin n, μ' (ξ k ⁻¹' {valOf ε k}) := by
    simpa using (hξ_indep id le_rfl Function.injective_id).measure_inter_preimage_eq_mul
      Finset.univ fun k _ ↦ measurableSet_singleton (valOf ε k)
  congr 1; rw [Measure.real, hp1, ENNReal.toReal_prod, Measure.real, hp2, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  change unitIcoMeasure.real (ξ₀ k ⁻¹' {valOf ε k}) = μ'.real (ξ k ⁻¹' {valOf ε k})
  rw [prob_twoValued_eq_of_mean_zero (hAB k) (hξ₀_meas k) (hξ₀_val k) (hξ₀_mean k) (ε k),
    prob_twoValued_eq_of_mean_zero (hAB k) (hξ_meas k) (hξ_val k) (hξ_mean k) (ε k)]

/-- **Corollary 1.1** on an arbitrary probability space `(Ω, μ)`. -/
theorem extreme_inequality_rademacher {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} (hd : 1 ≤ d) {φ : Fin n → Ω → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k ω, |φ k ω| ≤ 1)
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (hG_nonneg : ∀ v, 0 ≤ G v) :
    ∃ r : Fin n → ℝ → ℝ, (∀ k, Measurable (r k)) ∧ (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, r k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure r ∧
      ∫ ω, G (fun k ↦ φ k ω) ∂μ ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) * ∫ x, G (fun k ↦ r k x) ∂unitIcoMeasure :=
  extreme_inequality (μ := μ) hd (fun _ ↦ ⟨by norm_num, by norm_num⟩) hφ_meas
    (fun k ω ↦ abs_le.mp (hφ_bd k ω)) hG_conv hG_nonneg

/-- **Corollary 1.1** in the equality case `d = n` (`1 ≤ n`) with any
independent Rademacher family `r` on `(Ω', μ')`. -/
theorem extreme_inequality_rademacher_of_eq_dim {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {n : ℕ} (hn : 1 ≤ n) {φ : Fin n → Ω → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k ω, |φ k ω| ≤ 1)
    {r : Fin n → Ω' → ℝ} (hr_meas : ∀ k, Measurable (r k))
    (hr_val : ∀ k ω', r k ω' ∈ ({-1, 1} : Set ℝ))
    (hr_mean : ∀ k, ∫ ω', r k ω' ∂μ' = 0) (hr_indep : IsDIndependent n μ' r)
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (hG_nonneg : ∀ v, 0 ≤ G v) :
    ∫ ω, G (fun k ↦ φ k ω) ∂μ ≤
      (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ n) * ∫ ω', G (fun k ↦ r k ω') ∂μ' :=
  extreme_inequality_of_eq_dim hn (fun _ ↦ ⟨by norm_num, by norm_num⟩) hφ_meas
    (fun k ω ↦ abs_le.mp (hφ_bd k ω)) hr_meas hr_val hr_mean hr_indep hG_conv hG_nonneg

/-! ### Almost-everywhere bounded versions (`‖φ_k‖_∞ ≤ 1`) -/

private lemma clamp_ae_eq_and_dMultError_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) {φ : Fin n → Ω → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k, ∀ᵐ ω ∂μ, φ k ω ∈ Set.Icc (A k) (B k)) :
    let φ' : Fin n → Ω → ℝ := fun k ω ↦ max (A k) (min (B k) (φ k ω))
    (∀ k, Measurable (φ' k)) ∧ (∀ k ω, φ' k ω ∈ Set.Icc (A k) (B k)) ∧
      (∀ᵐ ω ∂μ, ∀ k : Fin n, φ' k ω = φ k ω) ∧ dMultError μ A B φ' d = dMultError μ A B φ d := by
  intro φ'
  have hφ'_meas : ∀ k, Measurable (φ' k) :=
    fun k ↦ measurable_const.max (measurable_const.min (hφ_meas k))
  have hφ'_mem : ∀ k ω, φ' k ω ∈ Set.Icc (A k) (B k) := fun k ω ↦
    ⟨le_max_left _ _, max_le ((hAB k).1.trans (hAB k).2).le (min_le_left _ _)⟩
  have hall : ∀ᵐ ω ∂μ, ∀ k : Fin n, φ' k ω = φ k ω :=
    ae_all_iff.mpr fun k ↦ (hφ_mem k).mono fun ω hω ↦ by
      simp [φ', min_eq_right hω.2, max_eq_right hω.1]
  have herr_eq : dMultError μ A B φ' d = dMultError μ A B φ d := by
    simp only [dMultError_def, multErrorSet_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 2
    exact integral_congr_ae (hall.mono fun ω hω ↦ prodSubset_congr ω fun k _ ↦ hω k)
  exact ⟨hφ'_meas, hφ'_mem, hall, herr_eq⟩

/-- **Theorem 1.1** with a.e. two-sided bounds `A_k ≤ φ_k ≤ B_k`. -/
theorem extreme_inequality_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} (hd : 1 ≤ d) {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k, ∀ᵐ ω ∂μ, φ k ω ∈ Set.Icc (A k) (B k))
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (hG_nonneg : ∀ v, 0 ≤ G v) :
    ∃ ξ : Fin n → ℝ → ℝ, (∀ k, Measurable (ξ k)) ∧ (∀ k x, ξ k x ∈ ({A k, B k} : Set ℝ)) ∧
      (∀ k, ∫ x, ξ k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure ξ ∧
      ∫ ω, G (fun k ↦ φ k ω) ∂μ ≤
        (1 + dMultError μ A B φ d) * ∫ x, G (fun k ↦ ξ k x) ∂unitIcoMeasure := by
  obtain ⟨hφ'_meas, hφ'_mem, hall, herr_eq⟩ :=
    clamp_ae_eq_and_dMultError_eq (μ := μ) (d := d) hAB hφ_meas hφ_mem
  have hint_eq : ∫ ω, G (fun k ↦ max (A k) (min (B k) (φ k ω))) ∂μ =
      ∫ ω, G (fun k ↦ φ k ω) ∂μ :=
    integral_congr_ae (hall.mono fun ω hω ↦ congrArg G (funext hω))
  rw [← hint_eq, ← herr_eq]
  exact extreme_inequality hd hAB hφ'_meas hφ'_mem hG_conv hG_nonneg

/-- **Theorem 1.1** in the equality case `d = n` (`1 ≤ n`) with a.e. two-sided
bounds `A_k ≤ φ_k ≤ B_k`. -/
theorem extreme_inequality_of_eq_dim_ae {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k)
    {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k, ∀ᵐ ω ∂μ, φ k ω ∈ Set.Icc (A k) (B k))
    {ξ : Fin n → Ω' → ℝ} (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_val : ∀ k ω', ξ k ω' ∈ ({A k, B k} : Set ℝ))
    (hξ_mean : ∀ k, ∫ ω', ξ k ω' ∂μ' = 0) (hξ_indep : IsDIndependent n μ' ξ)
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (hG_nonneg : ∀ v, 0 ≤ G v) :
    ∫ ω, G (fun k ↦ φ k ω) ∂μ ≤ (1 + dMultError μ A B φ n) * ∫ ω', G (fun k ↦ ξ k ω') ∂μ' := by
  obtain ⟨hφ'_meas, hφ'_mem, hall, herr_eq⟩ :=
    clamp_ae_eq_and_dMultError_eq (μ := μ) (d := n) hAB hφ_meas hφ_mem
  have hint_eq : ∫ ω, G (fun k ↦ max (A k) (min (B k) (φ k ω))) ∂μ =
      ∫ ω, G (fun k ↦ φ k ω) ∂μ :=
    integral_congr_ae (hall.mono fun ω hω ↦ congrArg G (funext hω))
  rw [← hint_eq, ← herr_eq]
  exact extreme_inequality_of_eq_dim hn hAB hφ'_meas hφ'_mem hξ_meas hξ_val hξ_mean hξ_indep
    hG_conv hG_nonneg

/-- **Corollary 1.1** with a.e. uniform bound `‖φ_k‖_∞ ≤ 1`. -/
theorem extreme_inequality_rademacher_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} (hd : 1 ≤ d) {φ : Fin n → Ω → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k, ∀ᵐ ω ∂μ, |φ k ω| ≤ 1)
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (hG_nonneg : ∀ v, 0 ≤ G v) :
    ∃ r : Fin n → ℝ → ℝ, (∀ k, Measurable (r k)) ∧ (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, r k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure r ∧
      ∫ ω, G (fun k ↦ φ k ω) ∂μ ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) * ∫ x, G (fun k ↦ r k x) ∂unitIcoMeasure :=
  extreme_inequality_ae (μ := μ) hd (fun _ ↦ ⟨by norm_num, by norm_num⟩) hφ_meas
    (fun k ↦ (hφ_bd k).mono fun _ h ↦ abs_le.mp h) hG_conv hG_nonneg

/-- **Corollary 1.1** in the equality case `d = n` (`1 ≤ n`) with a.e. uniform
bound `‖φ_k‖_∞ ≤ 1` and any independent Rademacher family `r` on `(Ω', μ')`. -/
theorem extreme_inequality_rademacher_of_eq_dim_ae {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {n : ℕ} (hn : 1 ≤ n) {φ : Fin n → Ω → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k, ∀ᵐ ω ∂μ, |φ k ω| ≤ 1)
    {r : Fin n → Ω' → ℝ} (hr_meas : ∀ k, Measurable (r k))
    (hr_val : ∀ k ω', r k ω' ∈ ({-1, 1} : Set ℝ))
    (hr_mean : ∀ k, ∫ ω', r k ω' ∂μ' = 0) (hr_indep : IsDIndependent n μ' r)
    {G : (Fin n → ℝ) → ℝ} (hG_conv : Convex.IsSeparatelyConvex G) (hG_nonneg : ∀ v, 0 ≤ G v) :
    ∫ ω, G (fun k ↦ φ k ω) ∂μ ≤
      (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ n) * ∫ ω', G (fun k ↦ r k ω') ∂μ' :=
  extreme_inequality_of_eq_dim_ae hn (fun _ ↦ ⟨by norm_num, by norm_num⟩) hφ_meas
    (fun k ↦ (hφ_bd k).mono fun _ h ↦ abs_le.mp h) hr_meas hr_val hr_mean hr_indep hG_conv hG_nonneg

/-! ### Theorems A, B, and C (`\eqref{x12}`, `\eqref{a50}`, `\eqref{a21}`) -/

private lemma isSeparatelyConvex_comp_linearSum {n : ℕ} {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ Set.univ Φ) (a : Fin n → ℝ) :
    Convex.IsSeparatelyConvex (fun t : Fin n → ℝ ↦ Φ (∑ k : Fin n, a k * t k)) := by
  rw [Convex.isSeparatelyConvex_iff]; intro u i
  let L : AffineMap ℝ ℝ ℝ :=
    { toFun := fun s ↦ a i * s + ∑ k ∈ Finset.univ.erase i, a k * u k
      linear := a i • LinearMap.id
      map_vadd' := fun p v ↦ by simp; ring }
  have heq : (fun s : ℝ ↦ Φ (∑ k : Fin n, a k * Function.update u i s k)) = Φ ∘ L := by
    ext s
    simp only [Function.comp_apply, L, AffineMap.coe_mk]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [heq]
  exact hΦ_conv.comp_affineMap L

/-- **Theorem A (`\eqref{x12}`)**: Linear convex domination for bounded systems satisfying
`\eqref{a28}`. -/
theorem oldTheoremA_linear_convex_domination {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} (hd : 1 ≤ d) {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k, ∀ᵐ ω ∂μ, φ k ω ∈ Set.Icc (A k) (B k)) (a : Fin n → ℝ)
    {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ Set.univ Φ) (hΦ_nn : ∀ t, 0 ≤ Φ t) :
    ∃ ξ : Fin n → ℝ → ℝ, (∀ k, Measurable (ξ k)) ∧ (∀ k x, ξ k x ∈ ({A k, B k} : Set ℝ)) ∧
      (∀ k, ∫ x, ξ k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure ξ ∧
      ∫ ω, Φ (∑ k : Fin n, a k * φ k ω) ∂μ ≤
        (1 + dMultError μ A B φ d) * ∫ x, Φ (∑ k : Fin n, a k * ξ k x) ∂unitIcoMeasure :=
  extreme_inequality_ae hd hAB hφ_meas hφ_mem (isSeparatelyConvex_comp_linearSum hΦ_conv a)
    (fun _ ↦ hΦ_nn _)

/-- **Theorem B (`\eqref{a50}`)**: Extremal property of independent Rademacher random variables
for bounded multiplicative systems (`‖φ_k‖_∞ ≤ 1`). -/
theorem oldTheoremB_multiplicative_rademacher_domination {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {n : ℕ} {φ : Fin n → Ω → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k, ∀ᵐ ω ∂μ, |φ k ω| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem μ φ)
    {r : Fin n → Ω' → ℝ} (hr_meas : ∀ k, Measurable (r k))
    (hr_val : ∀ k ω', r k ω' ∈ ({-1, 1} : Set ℝ))
    (hr_mean : ∀ k, ∫ ω', r k ω' ∂μ' = 0) (hr_indep : IsDIndependent n μ' r)
    (a : Fin n → ℝ) {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ Set.univ Φ) (hΦ_nn : ∀ t, 0 ≤ Φ t) :
    ∫ ω, Φ (∑ k : Fin n, a k * φ k ω) ∂μ ≤ ∫ ω', Φ (∑ k : Fin n, a k * r k ω') ∂μ' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [integral_const, probReal_univ]
  · have herr0 : dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ n = 0 :=
      (dMultError_eq_zero_iff μ (fun _ ↦ ⟨by norm_num, by norm_num⟩) φ n).mpr
        ((isMultiplicativeSystem_iff_forall_isDMultiplicative μ φ).mp hφ_mult n)
    simpa [herr0] using extreme_inequality_rademacher_of_eq_dim_ae hn hφ_meas hφ_bd
      hr_meas hr_val hr_mean hr_indep (isSeparatelyConvex_comp_linearSum hΦ_conv a)
      (fun _ ↦ hΦ_nn _)

/-- **Theorem C (`\eqref{a21}`)**: Generalized Azuma–Hoeffding tail inequality for bounded systems
satisfying `\eqref{a28}`. -/
theorem oldTheoremC_azuma_hoeffding {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k, ∀ᵐ ω ∂μ, φ k ω ∈ Set.Icc (A k) (B k)) {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | lam < ∑ k : Fin n, φ k ω} ≤
      (1 + dMultError μ A B φ n) *
        Real.exp (-2 * lam ^ 2 / ∑ k : Fin n, (B k - A k) ^ 2) := by
  set V : ℝ := ∑ k : Fin n, (B k - A k) ^ 2
  have hV_pos : 0 < V := by
    let k₀ : Fin n := ⟨0, hn⟩
    have hk₀ : 0 < (B k₀ - A k₀) ^ 2 := sq_pos_of_pos (by linarith [(hAB k₀).1, (hAB k₀).2])
    exact lt_of_lt_of_le hk₀ (Finset.single_le_sum (fun k _ ↦ sq_nonneg (B k - A k))
      (Finset.mem_univ k₀))
  set s : ℝ := 4 * lam / V
  have hs_pos : 0 < s := div_pos (by positivity) hV_pos
  have hG_conv : Convex.IsSeparatelyConvex
      (fun t : Fin n → ℝ ↦ Real.exp (s * ∑ k : Fin n, t k)) := by
    have heq : (fun t : Fin n → ℝ ↦ Real.exp (s * ∑ k : Fin n, t k)) =
        fun t : Fin n → ℝ ↦ Real.exp (∑ k : Fin n, s * t k) := by
      ext t; rw [Finset.mul_sum]
    rw [heq]
    exact isSeparatelyConvex_comp_linearSum convexOn_exp (fun _ ↦ s)
  obtain ⟨ξ, hξ_meas, hξ_val, hξ_mean, hξ_indep, hdom⟩ :=
    extreme_inequality_ae (μ := μ) hn hAB hφ_meas hφ_mem hG_conv (fun _ ↦ (Real.exp_pos _).le)
  have hsubG_each : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ProbabilityTheory.HasSubgaussianMGF (ξ k) ((‖B k - A k‖₊ / 2) ^ 2) unitIcoMeasure :=
    fun k _ ↦ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hξ_meas k).aemeasurable (Eventually.of_forall fun x ↦ by
        rcases Set.mem_insert_iff.mp (hξ_val k x) with hA | hB
        · exact ⟨hA.ge, hA.le.trans ((hAB k).1.trans (hAB k).2).le⟩
        · rw [Set.mem_singleton_iff] at hB
          exact ⟨((hAB k).1.trans (hAB k).2).le.trans hB.ge, hB.le⟩)
      (hξ_mean k)
  have hsubG := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun
    (hξ_indep id le_rfl Function.injective_id) hsubG_each
  have hmgf_le := hsubG.mgf_le s
  have hc_val : ((∑ k : Fin n, (‖B k - A k‖₊ / 2) ^ 2 : NNReal) : ℝ) = V / 4 := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hba : 0 ≤ B k - A k := by linarith [(hAB k).1, (hAB k).2]
    rw [Real.norm_of_nonneg hba]; ring
  rw [ProbabilityTheory.mgf, hc_val] at hmgf_le
  have hφ_int : Integrable (fun ω ↦ Real.exp (s * ∑ k : Fin n, φ k ω)) μ := by
    have hmeas_exp : Measurable (fun ω ↦ Real.exp (s * ∑ k : Fin n, φ k ω)) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ hφ_meas k))
    refine Integrable.of_bound hmeas_exp.aestronglyMeasurable
      (Real.exp (s * ∑ k : Fin n, B k)) ?_
    filter_upwards [ae_all_iff.mpr hφ_mem] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ (hω k).2) hs_pos.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ (Real.exp_pos (s * ∑ k : Fin n, φ k ω)).le) hφ_int
    (Real.exp (s * lam))
  have hsub_set : {ω | lam < ∑ k : Fin n, φ k ω} ⊆
      {ω | Real.exp (s * lam) ≤ Real.exp (s * ∑ k : Fin n, φ k ω)} :=
    fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hs_pos.le)
  have hmeas_le : μ.real {ω | lam < ∑ k : Fin n, φ k ω} ≤
      μ.real {ω | Real.exp (s * lam) ≤ Real.exp (s * ∑ k : Fin n, φ k ω)} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_set)
  have htail : Real.exp (s * lam) * μ.real {ω | lam < ∑ k : Fin n, φ k ω} ≤
      (1 + dMultError μ A B φ n) * Real.exp (V / 4 * s ^ 2 / 2) :=
    calc Real.exp (s * lam) * μ.real {ω | lam < ∑ k : Fin n, φ k ω}
        ≤ Real.exp (s * lam) *
            μ.real {ω | Real.exp (s * lam) ≤ Real.exp (s * ∑ k : Fin n, φ k ω)} :=
          mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le
      _ ≤ ∫ ω, Real.exp (s * ∑ k : Fin n, φ k ω) ∂μ := hmarkov
      _ ≤ (1 + dMultError μ A B φ n) * ∫ x, Real.exp (s * ∑ k : Fin n, ξ k x) ∂unitIcoMeasure :=
          hdom
      _ ≤ (1 + dMultError μ A B φ n) * Real.exp (V / 4 * s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hmgf_le (by linarith [dMultError_nonneg μ hAB φ n])
  have hexp_eq : -(s * lam) + V / 4 * s ^ 2 / 2 = -2 * lam ^ 2 / V := by
    dsimp only [s]; field_simp [hV_pos.ne']; ring
  calc μ.real {ω | lam < ∑ k : Fin n, φ k ω}
      = Real.exp (-(s * lam)) *
          (Real.exp (s * lam) * μ.real {ω | lam < ∑ k : Fin n, φ k ω}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(s * lam)) *
          ((1 + dMultError μ A B φ n) * Real.exp (V / 4 * s ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    _ = (1 + dMultError μ A B φ n) * Real.exp (-2 * lam ^ 2 / V) := by
        rw [mul_left_comm, ← Real.exp_add, hexp_eq]

end Papers.arxiv_2212_05431

end

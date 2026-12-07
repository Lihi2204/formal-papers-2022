module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fissler, Hajo Holzmann,
   "Measurability of functionals and of ideal point forecasts", arXiv:2203.08635 (v1),
   https://arxiv.org/abs/2203.08635, DOI: https://doi.org/10.1214/22-EJS2062. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08635.MomentsAndQuantiles

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regulated Weight Functions and Riemann Approximation for Quantile Integrals

Supporting infrastructure for Example 3.5 (`main.tex`, lines 515–524):
regulated nonnegative weight functions `IsRegulatedWeight w`, boundedness and a.e. continuity of
regulated weights on `[0, 1]`, and Riemann-sum measurability of
`P ↦ ∫ γ in Set.Ioo a b, φ ((P.1 : Measure ℝ).quantile γ * w γ)` on subintervals
`(a, b) ⊂ (0, 1)`.
-/

public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

/-- A nonnegative measurable weight function `w : ℝ → ℝ` on `[0, 1]` whose left-sided limits
exist on `(0, 1]` and right-sided limits exist on `[0, 1)` (Example 3.5, line 516). -/
@[expose] def IsRegulatedWeight (w : ℝ → ℝ) : Prop :=
  (∀ γ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w γ) ∧
    Measurable w ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∃ l : ℝ, Tendsto w (𝓝[<] x) (𝓝 l)) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1, ∃ r : ℝ, Tendsto w (𝓝[>] x) (𝓝 r))

/-- Definitional unfolding of `IsRegulatedWeight`. -/
theorem isRegulatedWeight_def (w : ℝ → ℝ) :
    IsRegulatedWeight w =
      ((∀ γ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w γ) ∧
        Measurable w ∧
        (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∃ l : ℝ, Tendsto w (𝓝[<] x) (𝓝 l)) ∧
        (∀ x ∈ Set.Ico (0 : ℝ) 1, ∃ r : ℝ, Tendsto w (𝓝[>] x) (𝓝 r))) :=
  rfl

/-- Characterization of `IsRegulatedWeight`. -/
theorem isRegulatedWeight_iff {w : ℝ → ℝ} :
    IsRegulatedWeight w ↔
      (∀ γ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w γ) ∧
        Measurable w ∧
        (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∃ l : ℝ, Tendsto w (𝓝[<] x) (𝓝 l)) ∧
        (∀ x ∈ Set.Ico (0 : ℝ) 1, ∃ r : ℝ, Tendsto w (𝓝[>] x) (𝓝 r)) :=
  Iff.rfl

theorem isRegulatedWeight_bddAbove {w : ℝ → ℝ} (hw : IsRegulatedWeight w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Set.Icc (0 : ℝ) 1, w γ ≤ M := by
  have hloc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 x, ∃ C : ℝ,
      ∀ y ∈ U ∩ Set.Icc (0 : ℝ) 1, |w y| ≤ C := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · obtain ⟨r, hr⟩ := hw.2.2.2 0 ⟨le_rfl, zero_lt_one⟩
      obtain ⟨δ, hδ, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr 1 zero_lt_one
      refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, max (|w 0|) (|r| + 1), fun y hy ↦ ?_⟩
      rcases eq_or_lt_of_le hy.2.1 with rfl | hy0
      · exact le_max_left _ _
      · have h1 : |w y - r| < 1 := by simpa only [Real.dist_eq] using hR hy0 hy.1
        have h2 : |w y| ≤ |r| + 1 := by
          have := abs_sub_abs_le_abs_sub (w y) r
          linarith
        exact h2.trans (le_max_right _ _)
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · obtain ⟨l, hl⟩ := hw.2.2.1 1 ⟨zero_lt_one, le_rfl⟩
        obtain ⟨δ, hδ, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl 1 zero_lt_one
        refine ⟨Metric.ball 1 δ, Metric.ball_mem_nhds 1 hδ, max (|w 1|) (|l| + 1), fun y hy ↦ ?_⟩
        rcases eq_or_lt_of_le hy.2.2 with rfl | hy1
        · exact le_max_left _ _
        · have h1 : |w y - l| < 1 := by simpa only [Real.dist_eq] using hL hy1 hy.1
          have h2 : |w y| ≤ |l| + 1 := by
            have := abs_sub_abs_le_abs_sub (w y) l
            linarith
          exact h2.trans (le_max_right _ _)
      · obtain ⟨l, hl⟩ := hw.2.2.1 x ⟨hx0, hx1.le⟩
        obtain ⟨r, hr⟩ := hw.2.2.2 x ⟨hx0.le, hx1⟩
        obtain ⟨δ₁, hδ₁, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl 1 zero_lt_one
        obtain ⟨δ₂, hδ₂, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr 1 zero_lt_one
        refine ⟨Metric.ball x (min δ₁ δ₂), Metric.ball_mem_nhds x (lt_min hδ₁ hδ₂),
          max (|w x|) (max (|l| + 1) (|r| + 1)), fun y hy ↦ ?_⟩
        have hball := Metric.mem_ball.mp hy.1
        rw [Real.dist_eq] at hball
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · have hd : dist y x < δ₁ := by
            rw [Real.dist_eq]
            exact hball.trans_le (min_le_left _ _)
          have h1 : |w y - l| < 1 := by
            simpa only [Real.dist_eq] using hL hlt hd
          have h2 : |w y| ≤ |l| + 1 := by
            have := abs_sub_abs_le_abs_sub (w y) l
            linarith
          exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
        · exact le_max_left _ _
        · have hd : dist y x < δ₂ := by
            rw [Real.dist_eq]
            exact hball.trans_le (min_le_right _ _)
          have h1 : |w y - r| < 1 := by
            simpa only [Real.dist_eq] using hR hgt hd
          have h2 : |w y| ≤ |r| + 1 := by
            have := abs_sub_abs_le_abs_sub (w y) r
            linarith
          exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
  let U : ℝ → Set ℝ := fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then (hloc x hx).choose else Set.univ
  have hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, U x ∈ 𝓝 x := fun x hx ↦ by
    dsimp [U]; split_ifs; exact (hloc x hx).choose_spec.1
  let C : ℝ → ℝ := fun x ↦
    if hx : x ∈ Set.Icc (0 : ℝ) 1 then (hloc x hx).choose_spec.2.choose else 0
  have hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U x ∩ Set.Icc (0 : ℝ) 1, |w y| ≤ C x :=
    fun x hx y hy ↦ by
      dsimp [U, C] at hy ⊢
      split_ifs at hy ⊢
      exact (hloc x hx).choose_spec.2.choose_spec y hy
  obtain ⟨s, hs_sub, hs⟩ := isCompact_Icc.elim_nhds_subcover U hU
  refine ⟨∑ x ∈ s, max 0 (C x), Finset.sum_nonneg fun _ _ ↦ le_max_left _ _, fun γ hγ ↦ ?_⟩
  obtain ⟨x, hx_s, hγU⟩ := Set.mem_iUnion₂.mp (hs hγ)
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := hs_sub x hx_s
  have h1 : w γ ≤ C x := (le_abs_self (w γ)).trans (hC x hx_Icc γ ⟨hγU, hγ⟩)
  have h2 : C x ≤ max 0 (C x) := le_max_right _ _
  have h3 : max 0 (C x) ≤ ∑ y ∈ s, max 0 (C y) :=
    Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) hx_s
  exact h1.trans (h2.trans h3)

private lemma countable_not_continuousAt_of_regulated {w : ℝ → ℝ} (hw : IsRegulatedWeight w) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousAt w x}.Countable := by
  classical
  choose l hl using fun x : ↥(Set.Ioo (0 : ℝ) 1) ↦ hw.2.2.1 x.1 ⟨x.2.1, x.2.2.le⟩
  choose r hr using fun x : ↥(Set.Ioo (0 : ℝ) 1) ↦ hw.2.2.2 x.1 ⟨x.2.1.le, x.2.2⟩
  let EL : ℕ → Set ↥(Set.Ioo (0 : ℝ) 1) := fun k ↦
    {x | 1 / ((k : ℝ) + 1) < |l x - w x.1|}
  let ER : ℕ → Set ↥(Set.Ioo (0 : ℝ) 1) := fun k ↦
    {x | 1 / ((k : ℝ) + 1) < |r x - w x.1|}
  have hEL_count : ∀ k : ℕ, (EL k).Countable := by
    intro k
    set ε : ℝ := 1 / (3 * ((k : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have hδ : ∀ x : ↥(Set.Ioo (0 : ℝ) 1), ∃ δ > 0,
        ∀ y ∈ Set.Ioo (x.1 - δ) x.1, |w y - l x| < ε := by
      intro x
      obtain ⟨δ, hδ0, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hl x) ε hε
      refine ⟨δ, hδ0, fun y hy ↦ ?_⟩
      have hd : dist y x.1 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2), neg_sub]
        linarith [hy.1]
      simpa only [Real.dist_eq] using hball hy.2 hd
    choose δ hδ0 hδ_prop using hδ
    have hq : ∀ x : ↥(Set.Ioo (0 : ℝ) 1), ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo (x.1 - δ x) x.1 := fun x ↦
      exists_rat_btwn (sub_lt_self x.1 (hδ0 x))
    choose q hq_prop using hq
    refine Set.countable_coe_iff.mp
      (Function.Injective.countable (f := fun x : ↥(EL k) ↦ q x.1) fun x z hqxz ↦ ?_)
    by_contra hne
    have hxz_ne : x.1.1 ≠ z.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    suffices h_no : ∀ u ∈ EL k, ∀ v ∈ EL k, u.1 < v.1 → q u ≠ q v by
      rcases lt_or_gt_of_ne hxz_ne with hlt | hgt
      · exact h_no x.1 x.2 z.1 z.2 hlt hqxz
      · exact h_no z.1 z.2 x.1 x.2 hgt hqxz.symm
    intro u hu v hv huv hquv
    have hqu : (q u : ℝ) ∈ Set.Ioo (u.1 - δ u) u.1 := hq_prop u
    have hqv : (q v : ℝ) ∈ Set.Ioo (v.1 - δ v) v.1 := hq_prop v
    have hqv_eq : (q v : ℝ) = (q u : ℝ) := by exact_mod_cast hquv.symm
    have hu_in : u.1 ∈ Set.Ioo (v.1 - δ v) v.1 := ⟨by linarith [hqv.1, hqv_eq, hqu.2], huv⟩
    have h1 : |w u.1 - l v| < ε := hδ_prop v u.1 hu_in
    let a := max (v.1 - δ v) (u.1 - δ u)
    have ha_lt : a < u.1 := max_lt hu_in.1 (sub_lt_self u.1 (hδ0 u))
    obtain ⟨y, hya, hyu⟩ := exists_between ha_lt
    have hy_v : y ∈ Set.Ioo (v.1 - δ v) v.1 :=
      ⟨(le_max_left _ _).trans_lt hya, hyu.trans huv⟩
    have hy_u : y ∈ Set.Ioo (u.1 - δ u) u.1 := ⟨(le_max_right _ _).trans_lt hya, hyu⟩
    have h2 : |w y - l v| < ε := hδ_prop v y hy_v
    have h3 : |w y - l u| < ε := hδ_prop u y hy_u
    have htri : |l u - w u.1| ≤ |w y - l u| + |w y - l v| + |w u.1 - l v| := by
      have : l u - w u.1 = -(w y - l u) + (w y - l v) - (w u.1 - l v) := by ring
      rw [this]
      calc |-(w y - l u) + (w y - l v) - (w u.1 - l v)|
        _ ≤ |-(w y - l u) + (w y - l v)| + |w u.1 - l v| := abs_sub _ _
        _ ≤ |-(w y - l u)| + |w y - l v| + |w u.1 - l v| := by gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hu_lt : 1 / ((k : ℝ) + 1) < |l u - w u.1| := hu
    have hsum : ε + ε + ε = 1 / ((k : ℝ) + 1) := by dsimp [ε]; field_simp; norm_num
    linarith
  have hER_count : ∀ k : ℕ, (ER k).Countable := by
    intro k
    set ε : ℝ := 1 / (3 * ((k : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have hδ : ∀ x : ↥(Set.Ioo (0 : ℝ) 1), ∃ δ > 0,
        ∀ y ∈ Set.Ioo x.1 (x.1 + δ), |w y - r x| < ε := by
      intro x
      obtain ⟨δ, hδ0, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hr x) ε hε
      refine ⟨δ, hδ0, fun y hy ↦ ?_⟩
      have hd : dist y x.1 < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2]
      simpa only [Real.dist_eq] using hball hy.1 hd
    choose δ hδ0 hδ_prop using hδ
    have hq : ∀ x : ↥(Set.Ioo (0 : ℝ) 1), ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo x.1 (x.1 + δ x) := fun x ↦
      exists_rat_btwn (lt_add_of_pos_right x.1 (hδ0 x))
    choose q hq_prop using hq
    refine Set.countable_coe_iff.mp
      (Function.Injective.countable (f := fun x : ↥(ER k) ↦ q x.1) fun x z hqxz ↦ ?_)
    by_contra hne
    have hxz_ne : x.1.1 ≠ z.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    suffices h_no : ∀ u ∈ ER k, ∀ v ∈ ER k, u.1 < v.1 → q u ≠ q v by
      rcases lt_or_gt_of_ne hxz_ne with hlt | hgt
      · exact h_no x.1 x.2 z.1 z.2 hlt hqxz
      · exact h_no z.1 z.2 x.1 x.2 hgt hqxz.symm
    intro u hu v hv huv hquv
    have hqu : (q u : ℝ) ∈ Set.Ioo u.1 (u.1 + δ u) := hq_prop u
    have hqv : (q v : ℝ) ∈ Set.Ioo v.1 (v.1 + δ v) := hq_prop v
    have hqu_eq : (q u : ℝ) = (q v : ℝ) := by exact_mod_cast hquv
    have hv_in : v.1 ∈ Set.Ioo u.1 (u.1 + δ u) := ⟨huv, by linarith [hqv.1, hqu_eq, hqu.2]⟩
    have h1 : |w v.1 - r u| < ε := hδ_prop u v.1 hv_in
    let b := min (u.1 + δ u) (v.1 + δ v)
    have hv_lt : v.1 < b := lt_min hv_in.2 (lt_add_of_pos_right v.1 (hδ0 v))
    obtain ⟨y, hvy, hyb⟩ := exists_between hv_lt
    have hy_u : y ∈ Set.Ioo u.1 (u.1 + δ u) :=
      ⟨huv.trans hvy, hyb.trans_le (min_le_left _ _)⟩
    have hy_v : y ∈ Set.Ioo v.1 (v.1 + δ v) := ⟨hvy, hyb.trans_le (min_le_right _ _)⟩
    have h2 : |w y - r u| < ε := hδ_prop u y hy_u
    have h3 : |w y - r v| < ε := hδ_prop v y hy_v
    have htri : |r v - w v.1| ≤ |w y - r v| + |w y - r u| + |w v.1 - r u| := by
      have : r v - w v.1 = -(w y - r v) + (w y - r u) - (w v.1 - r u) := by ring
      rw [this]
      calc |-(w y - r v) + (w y - r u) - (w v.1 - r u)|
        _ ≤ |-(w y - r v) + (w y - r u)| + |w v.1 - r u| := abs_sub _ _
        _ ≤ |-(w y - r v)| + |w y - r u| + |w v.1 - r u| := by gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hv_lt' : 1 / ((k : ℝ) + 1) < |r v - w v.1| := hv
    have hsum : ε + ε + ε = 1 / ((k : ℝ) + 1) := by dsimp [ε]; field_simp; norm_num
    linarith
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousAt w x}.Countable ∨ True := Or.inr trivial
  have hsub' : {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousAt w x} ⊆
      Subtype.val '' ((⋃ k : ℕ, EL k) ∪ (⋃ k : ℕ, ER k)) := by
    rintro x ⟨hx, hnc⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    have hnot : ¬ (Tendsto w (𝓝[<] x) (𝓝 (w x)) ∧ Tendsto w (𝓝[>] x) (𝓝 (w x))) := by
      intro ⟨hlx, hrx⟩
      apply hnc
      rw [continuousAt_iff_continuous_left_right]
      exact ⟨(continuousWithinAt_Iio_iff_Iic).mp hlx, (continuousWithinAt_Ioi_iff_Ici).mp hrx⟩
    rw [not_and_or] at hnot
    rcases hnot with hnl | hnr
    · have hne : l ⟨x, hx⟩ ≠ w x := fun heq ↦ hnl (heq ▸ hl ⟨x, hx⟩)
      have hpos : 0 < |l ⟨x, hx⟩ - w x| := abs_sub_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      refine Or.inl (Set.mem_iUnion.mpr ⟨k, ?_⟩)
      simpa only [EL, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] using hk
    · have hne : r ⟨x, hx⟩ ≠ w x := fun heq ↦ hnr (heq ▸ hr ⟨x, hx⟩)
      have hpos : 0 < |r ⟨x, hx⟩ - w x| := abs_sub_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
      simpa only [ER, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] using hk
  exact (((Set.countable_iUnion hEL_count).union (Set.countable_iUnion hER_count)).image
    Subtype.val).mono hsub'

private lemma isRegulatedWeight_ae_continuousAt {w : ℝ → ℝ} (hw : IsRegulatedWeight w) :
    ∀ᵐ γ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ContinuousAt w γ := by
  have hc := countable_not_continuousAt_of_regulated hw
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hc.ae_notMem volume] with γ hγ hγ0
  by_contra hnc
  exact hγ ⟨hγ0, hnc⟩

/-- Riemann-sum measurability of `P ↦ ∫ γ in Set.Ioo a b, φ ((P.1 : Measure ℝ).quantile γ * w γ)`
on any subinterval `(a, b) ⊂ (0, 1)` for a regulated weight `w` and continuous sublinear map `φ`. -/
lemma measurable_setIntegral_Ioo_comp_quantile_mul {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bound : ∀ x : ℝ, |φ x| ≤ |x|)
    (S : Set (ProbabilityMeasure ℝ)) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Measurable (fun P : ↥S ↦
      ∫ γ in Set.Ioo a b, φ ((P.1 : Measure ℝ).quantile γ * w γ)) := by
  obtain ⟨M, hM0, hM⟩ := isRegulatedWeight_bddAbove hw
  let N : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  let I : ℕ → ℕ → Set ℝ := fun n k ↦
    Set.Ioo a b ∩ Set.Ioc ((k : ℝ) / N n) (((k : ℝ) + 1) / N n)
  let R : ℕ → ↥S → ℝ := fun n P ↦
    ∑ k ∈ Finset.Icc 1 (n + 1),
      (volume.real (I n k)) *
        φ (valueAtRiskFunctional ((k : ℝ) / N n) P.1 * w ((k : ℝ) / N n))
  have hR_meas : ∀ n : ℕ, Measurable (R n) := by
    intro n
    refine Finset.measurable_sum (Finset.Icc 1 (n + 1)) fun k _ ↦ ?_
    exact measurable_const.mul (hφ_cont.measurable.comp
      ((measurable_valueAtRiskFunctional_subtype S ((k : ℝ) / N n)).mul measurable_const))
  refine measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.mpr fun P ↦ ?_)
  let g : ℕ → ℝ → ℝ := fun n γ ↦
    ∑ k ∈ Finset.Icc 1 (n + 1),
      Set.indicator (I n k) (fun _ ↦
        φ ((P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n))) γ
  have hR_eq : ∀ n : ℕ, R n P = ∫ γ in Set.Ioo a b, g n γ := by
    intro n
    have hI_meas : ∀ k, MeasurableSet (I n k) := fun _ ↦ measurableSet_Ioo.inter measurableSet_Ioc
    have hint_k : ∀ k : ℕ, IntegrableOn
        (Set.indicator (I n k) (fun _ : ℝ ↦
          φ ((P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n))))
        (Set.Ioo a b) := fun k ↦
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator (hI_meas k)
    have hsum_int : ∀ s : Finset ℕ,
        IntegrableOn (fun γ ↦ ∑ k ∈ s,
          Set.indicator (I n k) (fun _ ↦
            φ ((P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n))) γ)
          (Set.Ioo a b) ∧
        (∫ γ in Set.Ioo a b, ∑ k ∈ s,
          Set.indicator (I n k) (fun _ ↦
            φ ((P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n))) γ) =
        ∑ k ∈ s, ∫ γ in Set.Ioo a b,
          Set.indicator (I n k) (fun _ ↦
            φ ((P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n))) γ := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨integrableOn_zero, by simp⟩
      | @insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ⟨(hint_k k).add ih.1,
          (integral_add (hint_k k) ih.1).trans (by rw [ih.2])⟩
    dsimp only [R, g]
    rw [(hsum_int _).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_indicator (hI_meas k),
      Set.inter_eq_right.mpr Set.inter_subset_left, setIntegral_const, smul_eq_mul,
      valueAtRiskFunctional_eq_quantile]
  simp_rw [hR_eq]
  let c : ℝ := min (a / 2) (1 / ((Nat.ceil (2 / a) : ℝ) + 2))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_lt1 : c < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let B : ℝ := max (|(P.1 : Measure ℝ).quantile c|)
      (|(P.1 : Measure ℝ).quantile ((b + 1) / 2)|) * M
  have hB_int : IntegrableOn (fun _ : ℝ ↦ B) (Set.Ioo a b) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun n ↦ (Finset.measurable_sum (Finset.Icc 1 (n + 1)) fun k _ ↦
      measurable_const.indicator (measurableSet_Ioo.inter measurableSet_Ioc)).aestronglyMeasurable)
    hB_int (fun n ↦ ?_) ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun γ hγ ↦ ?_
    dsimp only [g]
    by_cases hex : ∃ k ∈ Finset.Icc 1 (n + 1), γ ∈ I n k
    · obtain ⟨k₀, hk₀_mem, hγ_k₀⟩ := hex
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hγ_k₀, Real.norm_eq_abs]
        refine (hφ_bound _).trans ?_
        rw [abs_mul]
        have hk₀_range := Finset.mem_Icc.mp hk₀_mem
        have hN_pos : 0 < N n := by dsimp [N]; positivity
        have hkN_pos : 0 < (k₀ : ℝ) / N n := by
          have : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_range.1
          positivity
        have hkN_lt1 : (k₀ : ℝ) / N n < 1 := by
          rw [div_lt_one hN_pos]
          have : (k₀ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk₀_range.2
          dsimp [N]
          linarith
        have hle_γ : (k₀ : ℝ) / N n ≤ γ := hγ_k₀.2.1.le
        have hc_le_kN : c ≤ (k₀ : ℝ) / N n := by
          rcases le_or_gt n (Nat.ceil (2 / a)) with hle_n | hgt_n
          · have hN_le : N n ≤ (Nat.ceil (2 / a) : ℝ) + 2 := by
              dsimp [N]; gcongr
            have hinv : 1 / ((Nat.ceil (2 / a) : ℝ) + 2) ≤ 1 / N n :=
              one_div_le_one_div_of_le hN_pos hN_le
            have h1k : 1 / N n ≤ (k₀ : ℝ) / N n := by
              have : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_range.1
              exact div_le_div_of_nonneg_right this hN_pos.le
            exact (min_le_right _ _).trans (hinv.trans h1k)
          · have hceil_lt : (Nat.ceil (2 / a) : ℝ) < n := by exact_mod_cast hgt_n
            have h2a_lt : 2 / a < N n := by
              have hle := Nat.le_ceil (2 / a)
              dsimp [N]
              linarith
            have hN_inv : 1 / N n < a / 2 := by
              rw [div_lt_iff₀ hN_pos]
              have h2a : 2 < N n * a := (div_lt_iff₀ ha0).mp h2a_lt
              linarith
            have ha_lt_k1 : a < ((k₀ : ℝ) + 1) / N n := hγ.1.trans_le hγ_k₀.2.2
            have ha_sub : a - 1 / N n < (k₀ : ℝ) / N n := by
              have : ((k₀ : ℝ) + 1) / N n = (k₀ : ℝ) / N n + 1 / N n := add_div _ _ _
              linarith
            exact (min_le_left _ _).trans (by linarith)
        have hq_lo : (P.1 : Measure ℝ).quantile c ≤
            (P.1 : Measure ℝ).quantile ((k₀ : ℝ) / N n) :=
          (P.1 : Measure ℝ).monotoneOn_quantile ⟨hc_pos, hc_lt1⟩
            ⟨hkN_pos, hkN_lt1⟩ hc_le_kN
        have hq_hi : (P.1 : Measure ℝ).quantile ((k₀ : ℝ) / N n) ≤
            (P.1 : Measure ℝ).quantile ((b + 1) / 2) :=
          (P.1 : Measure ℝ).monotoneOn_quantile ⟨hkN_pos, hkN_lt1⟩
            ⟨by linarith, by linarith⟩ (hle_γ.trans (by linarith [hγ.2]))
        have hq_abs : |(P.1 : Measure ℝ).quantile ((k₀ : ℝ) / N n)| ≤
            max (|(P.1 : Measure ℝ).quantile c|)
              (|(P.1 : Measure ℝ).quantile ((b + 1) / 2)|) := by
          rw [abs_le]
          constructor
          · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hq_lo)
          · exact hq_hi.trans ((le_abs_self _).trans (le_max_right _ _))
        have hw_abs : |w ((k₀ : ℝ) / N n)| ≤ M := by
          rw [abs_of_nonneg (hw.1 _ ⟨hkN_pos.le, hkN_lt1.le⟩)]
          exact hM _ ⟨hkN_pos.le, hkN_lt1.le⟩
        exact mul_le_mul hq_abs hw_abs (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
      · intro k hk hne
        refine Set.indicator_of_notMem (fun hγk ↦ hne ?_) _
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk1 : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hN : 0 < N n := by dsimp [N]; positivity
          have := div_le_div_of_nonneg_right hk1 hN.le
          linarith [hγk.2.2, hγ_k₀.2.1]
        · have hk1 : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hgt
          have hN : 0 < N n := by dsimp [N]; positivity
          have := div_le_div_of_nonneg_right hk1 hN.le
          linarith [hγ_k₀.2.2, hγk.2.1]
      · intro hnot; exact absurd hk₀_mem hnot
    · push Not at hex
      have hzero : g n γ = 0 := Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _
      dsimp only [g] at hzero
      rw [hzero, norm_zero]
      exact mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hM0
  · have hwc : ∀ᵐ γ ∂(volume.restrict (Set.Ioo a b)), ContinuousAt w γ :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo ha0.le hb1.le)
        (isRegulatedWeight_ae_continuousAt hw)
    rw [ae_restrict_iff' measurableSet_Ioo] at hwc ⊢
    filter_upwards [hwc] with γ hwc_γ hγ
    have hγ_Ioo : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans hγ.1, hγ.2.trans hb1⟩
    have hq_cont : ContinuousWithinAt (P.1 : Measure ℝ).quantile (Set.Iio γ) γ := by
      have hlt_iff : ∀ {t : ℝ}, 0 < t → t < 1 → ∀ x : ℝ,
          x < (P.1 : Measure ℝ).quantile t ↔ (P.1 : Measure ℝ).real (Set.Iic x) < t := by
        intro t ht0 ht1 x
        refine Iff.trans EReal.coe_lt_coe_iff.symm ?_
        rw [← erealLowerQuantile_eq_quantile (P.1 : Measure ℝ) ht0 ht1]
        exact coe_lt_erealLowerQuantile_iff_measureReal (P.1 : Measure ℝ) ht0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set q : ℝ := (P.1 : Measure ℝ).quantile γ
      have hlt_cdf : (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2)) < γ :=
        (hlt_iff hγ_Ioo.1 hγ_Ioo.2 (q - ε / 2)).mp (sub_lt_self q (half_pos hε))
      refine ⟨min (γ / 2) (γ - (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2))),
        lt_min (half_pos hγ_Ioo.1) (sub_pos.mpr hlt_cdf), ?_⟩
      intro t ht hdist
      rw [Real.dist_eq, abs_lt] at hdist
      have ht_lt : t < γ := ht
      have ht0 : 0 < t := by
        linarith [min_le_left (γ / 2) (γ - (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2))),
          hγ_Ioo.1]
      have ht1 : t < 1 := ht_lt.trans hγ_Ioo.2
      have hcdf_lt : (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2)) < t := by
        linarith [min_le_right (γ / 2) (γ - (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2)))]
      have hqt_gt : q - ε / 2 < (P.1 : Measure ℝ).quantile t :=
        (hlt_iff ht0 ht1 (q - ε / 2)).mpr hcdf_lt
      have hqt_le : (P.1 : Measure ℝ).quantile t ≤ q :=
        (P.1 : Measure ℝ).monotoneOn_quantile ⟨ht0, ht1⟩ hγ_Ioo ht_lt.le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hqt_le), neg_sub]
      linarith
    let kn : ℕ → ℕ := fun n ↦ Nat.ceil (N n * γ) - 1
    have hkn_lt : ∀ n : ℕ, (kn n : ℝ) / N n < γ := by
      intro n
      have hN_pos : 0 < N n := by dsimp [N]; positivity
      have hNy_pos : 0 < N n * γ := mul_pos hN_pos hγ_Ioo.1
      have hceil_pos : 1 ≤ Nat.ceil (N n * γ) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hNy_pos).ne'
      rw [div_lt_iff₀ hN_pos, mul_comm]
      have hcast : (kn n : ℝ) = (Nat.ceil (N n * γ) : ℝ) - 1 := by
        dsimp [kn]
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have hceil_lt := Nat.ceil_lt_add_one hNy_pos.le
      linarith
    have hkn_tend : Tendsto (fun n : ℕ ↦ (kn n : ℝ) / N n) atTop (𝓝[<] γ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hkn_lt⟩
      have hN_pos : ∀ n : ℕ, 0 < N n := fun n ↦ by dsimp [N]; positivity
      have h_lo : ∀ n : ℕ, γ - 1 / N n ≤ (kn n : ℝ) / N n := fun n ↦ by
        have hNy_pos : 0 < N n * γ := mul_pos (hN_pos n) hγ_Ioo.1
        have hceil_pos : 1 ≤ Nat.ceil (N n * γ) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hNy_pos).ne'
        have hcast : (kn n : ℝ) = (Nat.ceil (N n * γ) : ℝ) - 1 := by
          dsimp [kn]
          rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        have h1 : N n * γ - 1 ≤ (kn n : ℝ) := by linarith [Nat.le_ceil (N n * γ)]
        rw [le_div_iff₀ (hN_pos n)]
        have : (γ - 1 / N n) * N n = N n * γ - 1 := by
          field_simp [(hN_pos n).ne']
        linarith
      have h_hi : ∀ n : ℕ, (kn n : ℝ) / N n ≤ γ := fun n ↦ (hkn_lt n).le
      have hN_tend : Tendsto (fun n : ℕ ↦ γ - 1 / N n) atTop (𝓝 γ) := by
        have ht : Tendsto (fun n : ℕ ↦ 1 / N n) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine this.congr fun n ↦ ?_
          dsimp [N]
          push_cast
          ring
        simpa only [sub_zero] using tendsto_const_nhds.sub ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hN_tend tendsto_const_nhds h_lo h_hi
    have hlim_prod : Tendsto
        (fun n : ℕ ↦ φ ((P.1 : Measure ℝ).quantile ((kn n : ℝ) / N n) * w ((kn n : ℝ) / N n)))
        atTop (𝓝 (φ ((P.1 : Measure ℝ).quantile γ * w γ))) :=
      hφ_cont.continuousAt.tendsto.comp
        ((hq_cont.tendsto.comp hkn_tend).mul
          ((hwc_γ hγ).continuousWithinAt.tendsto.comp hkn_tend))
    refine hlim_prod.congr' ?_
    have hev1 : ∀ᶠ n : ℕ in atTop, 1 < N n * γ := by
      have ht : Tendsto (fun n : ℕ ↦ N n * γ) atTop atTop :=
        Tendsto.atTop_mul_const hγ_Ioo.1
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ht.eventually_gt_atTop 1
    have hev2 : ∀ᶠ n : ℕ in atTop, N n * γ ≤ (n : ℝ) + 2 := by
      refine Eventually.of_forall fun n ↦ ?_
      have hN_pos : 0 < N n := by dsimp [N]; positivity
      dsimp [N]
      nlinarith [hγ_Ioo.2]
    filter_upwards [hev1, hev2] with n h1 h2
    have hceil_ge2 : 2 ≤ Nat.ceil (N n * γ) := by
      rw [Nat.succ_le_iff]
      exact Nat.lt_ceil.mpr (by exact_mod_cast h1)
    have hkn_ge1 : 1 ≤ kn n := Nat.le_sub_of_add_le hceil_ge2
    have hkn_le : kn n ≤ n + 1 := by
      have hle : Nat.ceil (N n * γ) ≤ n + 2 := Nat.ceil_le.mpr (by exact_mod_cast h2)
      dsimp [kn]
      omega
    have hkn_mem : kn n ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hkn_ge1, hkn_le⟩
    have hN_pos : 0 < N n := by dsimp [N]; positivity
    have hγ_in : γ ∈ I n (kn n) := by
      refine ⟨hγ, hkn_lt n, ?_⟩
      rw [le_div_iff₀ hN_pos, mul_comm]
      have hceil_pos : 1 ≤ Nat.ceil (N n * γ) := by omega
      have hcast : (kn n : ℝ) = (Nat.ceil (N n * γ) : ℝ) - 1 := by
        dsimp [kn]
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      linarith [Nat.le_ceil (N n * γ)]
    dsimp only [g]
    rw [Finset.sum_eq_single (kn n)]
    · rw [Set.indicator_of_mem hγ_in]
    · intro k _ hne
      refine Set.indicator_of_notMem (fun hγk ↦ hne ?_) _
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk1 : (k : ℝ) + 1 ≤ kn n := by exact_mod_cast Nat.succ_le_of_lt hlt
        have := div_le_div_of_nonneg_right hk1 hN_pos.le
        linarith [hγk.2.2, hγ_in.2.1]
      · have hk1 : (kn n : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hgt
        have := div_le_div_of_nonneg_right hk1 hN_pos.le
        linarith [hγ_in.2.2, hγk.2.1]
    · intro hnot; exact absurd hkn_mem hnot

end Papers.arxiv_2203_08635

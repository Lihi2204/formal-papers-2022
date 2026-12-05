module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Measure.Support

/-!
# Section 3 Uniqueness for Coupled ODE-MDE Semigroups

Formalizes Section 3 uniqueness for coupled ODE-MDE Lipschitz semigroups from Xiaoqian Gong and
Benedetto Piccoli, *A measure model for the spread of viral infections with mutations*
(`arXiv:2203.14515`): density of rational discrete measures `𝓜^D`, repaired Lemma 3.10
(`lem: uniqueness`), generic quadratic-close uniqueness on invariant domains, coupled Dirac germ
uniqueness, and Theorem 3.11. All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

variable {m n : ℕ}

/-! ### 1. Product state distance `stateDist` -/

/-- Product distance `‖p.1 - q.1‖ + W^g(p.2, q.2)` on `ℝ^m × 𝓜(ℝ^n)`. -/
noncomputable def stateDist (p q : Euc m × Measure (Euc n)) : ℝ := ‖p.1 - q.1‖ + gWassDist p.2 q.2

theorem stateDist_def (p q : Euc m × Measure (Euc n)) :
    stateDist p q = ‖p.1 - q.1‖ + gWassDist p.2 q.2 := by rfl

@[simp] theorem stateDist_nonneg (p q : Euc m × Measure (Euc n)) : 0 ≤ stateDist p q :=
  add_nonneg (norm_nonneg _) (gWassDist_nonneg _ _)

@[simp] theorem stateDist_self (p : Euc m × Measure (Euc n)) [IsFiniteMeasure p.2] :
    stateDist p p = 0 := by simp [stateDist]

theorem stateDist_comm (p q : Euc m × Measure (Euc n)) : stateDist p q = stateDist q p := by
  simp only [stateDist, norm_sub_rev]; rw [gWassDist_comm continuous_edist.measurable]

theorem stateDist_triangle (p q r : Euc m × Measure (Euc n)) [IsFiniteMeasure p.2]
    [IsFiniteMeasure q.2] [IsFiniteMeasure r.2] : stateDist p r ≤ stateDist p q + stateDist q r :=
  by simp only [stateDist]; linarith [norm_sub_le_norm_sub_add_norm_sub p.1 q.1 r.1,
       gWassDist_triangle continuous_edist.measurable p.2 q.2 r.2]

theorem stateDist_eq_zero_iff (p q : Euc m × Measure (Euc n))
    [IsFiniteMeasure p.2] [IsFiniteMeasure q.2] : stateDist p q = 0 ↔ p = q := by
  simp only [stateDist]; refine ⟨fun h ↦ Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp ?_))
      ((gWassDist_eq_zero_iff p.2 q.2).mp ?_), by rintro rfl; simp⟩ <;>
    linarith [norm_nonneg (p.1 - q.1), gWassDist_nonneg p.2 q.2]

/-! ### 2. Private metric and `liminf` helpers -/

private theorem abs_stateDist_sub_le (p₁ q₁ p₂ q₂ : Euc m × Measure (Euc n)) [IsFiniteMeasure p₁.2]
    [IsFiniteMeasure q₁.2] [IsFiniteMeasure p₂.2] [IsFiniteMeasure q₂.2] :
    |stateDist p₁ q₁ - stateDist p₂ q₂| ≤ stateDist p₁ p₂ + stateDist q₁ q₂ := abs_sub_le_iff.mpr
  ⟨by linarith [stateDist_triangle p₁ p₂ q₁, stateDist_comm q₂ q₁ ▸ stateDist_triangle p₂ q₂ q₁],
   by linarith [stateDist_triangle p₁ q₁ q₂, stateDist_comm p₂ p₁ ▸ stateDist_triangle p₂ p₁ q₂]⟩

private theorem lipschitzOnWith_of_norm_le {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    {s : Set ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ a ∈ s, ∀ b ∈ s, ‖f a - f b‖ ≤ K * |a - b|) :
    LipschitzOnWith ⟨K, hK⟩ f s := fun a ha b hb ↦ by
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
  exact (ENNReal.ofReal_le_ofReal (hf a ha b hb)).trans_eq
    (by rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_eq_coe_nnreal hK]; rfl)

private theorem exp_mul_radius_le {C τ T r : ℝ} (hC : 0 ≤ C) (hτT : τ ≤ T) :
    Real.exp (C * τ) * r ≤ Real.exp (C * T) * max r 1 :=
  (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτT hC))
      (zero_le_one.trans (le_max_right _ _)))

private theorem isCoboundedUnder_ge_of_eventually_le {l : Filter ℝ} [l.NeBot]
    {f : ℝ → ℝ} {B : ℝ} (hB : ∀ᶠ x in l, f x ≤ B) : l.IsCoboundedUnder (· ≥ ·) f :=
  ⟨B, fun _ ha ↦ let ⟨_, h1, h2⟩ := ((Filter.eventually_map.mp ha).and hB).exists; h1.trans h2⟩

private theorem deriv_le_mul_liminf_right {φ ψ : ℝ → ℝ} {τ d c B : ℝ} (hc : 0 < c)
    (hderiv : HasDerivAt φ d τ) (hle : ∀ᶠ h in 𝓝[>] 0, (φ (τ + h) - φ τ) / h ≤ c * ψ h)
    (hB : ∀ᶠ h in 𝓝[>] 0, ψ h ≤ B) : d ≤ c * Filter.liminf ψ (𝓝[>] 0) := by
  have hsc : Tendsto (fun h : ℝ ↦ (φ (τ + h) - φ τ) / (c * h)) (𝓝[>] 0) (𝓝 (d / c)) :=
    ((show Tendsto (fun h : ℝ ↦ (φ (τ + h) - φ τ) / h) (𝓝[>] 0) (𝓝 d) by
      simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right).div_const
      c).congr fun _ ↦ by ring
  linarith [(div_le_iff₀ hc).mp (hsc.liminf_eq ▸ Filter.liminf_le_liminf
    (by filter_upwards [hle, self_mem_nhdsWithin] with h hh hp
        rw [div_le_iff₀ (mul_pos hc hp)]; linarith [(div_le_iff₀ hp).mp hh])
    hsc.isBoundedUnder_ge (isCoboundedUnder_ge_of_eventually_le hB))]

private theorem measurable_liminf_defect {d : ℝ → ℝ → ℝ} {t B : ℝ}
    (hd_nn : ∀ τ ∈ Ioo 0 t, ∀ h ∈ Ioo 0 (t - τ), 0 ≤ d τ h)
    (hd_le : ∀ τ ∈ Ioo 0 t, ∀ h ∈ Ioo 0 (t - τ), d τ h ≤ B)
    (hd_ch : ∀ τ ∈ Ioo 0 t, ContinuousOn (d τ) (Ioo 0 (t - τ)))
    (hd_cτ : ∀ h > (0 : ℝ), ContinuousOn (fun τ ↦ d τ h) (Ioo 0 (t - h))) :
    AEStronglyMeasurable (fun τ ↦ Filter.liminf (d τ) (𝓝[>] 0)) (volume.restrict (Ioc 0 t)) := by
  let g : ℚ → ℝ → ℝ≥0∞ := fun q τ ↦ if τ ∈ Ioo 0 (t - (q : ℝ)) then ENNReal.ofReal (d τ q) else ⊤
  have hg_meas : ∀ q : ℚ, (0 : ℝ) < q → Measurable (g q) := fun q hq ↦
    measurable_of_isOpen fun U hU ↦ by
      have h1 := ((ENNReal.continuous_ofReal.comp_continuousOn
        (hd_cτ q hq)).isOpen_inter_preimage isOpen_Ioo hU).measurableSet
      by_cases htop : (⊤ : ℝ≥0∞) ∈ U
      · exact (h1.union (isOpen_Ioo (a := (0 : ℝ)) (b := t - (q : ℝ))).measurableSet.compl).congr <|
          by ext τ; simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff,
            Function.comp_apply, g]; split_ifs with h <;> simp [h, htop]
      · exact h1.congr <| by ext τ; simp only [mem_preimage, mem_inter_iff,
          Function.comp_apply, g]; split_ifs with h <;> simp [h, htop]
  let F : ℝ → ℝ≥0∞ := fun τ ↦
    ⨆ k : ℕ, ⨅ (q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < 1 / ((k : ℝ) + 1)}), g q.1 τ
  have hF : Measurable F := Measurable.iSup fun _ ↦ Measurable.iInf fun q ↦ hg_meas q.1 q.2.1
  refine hF.ennreal_toReal.aestronglyMeasurable.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with τ hne hmem
  have hτ : τ ∈ Ioo 0 t := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have hnhds : Ioo 0 (t - τ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr hτ.2)
  have hcobd := isCoboundedUnder_ge_of_eventually_le (Eventually.mono hnhds fun h ↦ hd_le τ hτ h)
  have hL_nn : 0 ≤ Filter.liminf (d τ) (𝓝[>] 0) :=
    Filter.le_liminf_of_le hcobd (Eventually.mono hnhds fun h ↦ hd_nn τ hτ h)
  suffices hEq : ENNReal.ofReal (Filter.liminf (d τ) (𝓝[>] 0)) = F τ by
    rw [← hEq, ENNReal.toReal_ofReal hL_nn]
  refine le_antisymm ?_ (iSup_le fun k ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  · by_cases htop : F τ = ⊤; · simp [htop]
    rw [← ENNReal.ofReal_toReal htop]; refine ENNReal.ofReal_le_ofReal ?_; rw [Filter.liminf_eq]
    refine csSup_le ⟨0, Eventually.mono hnhds fun h ↦ hd_nn τ hτ h⟩ fun a ha ↦ ?_
    by_cases ha0 : a ≤ 0; · exact ha0.trans ENNReal.toReal_nonneg
    push Not at ha0; obtain ⟨η, hη, hηa⟩ := Metric.mem_nhdsWithin_iff.mp ha
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hη (sub_pos.mpr hτ.2))
    have hle : ENNReal.ofReal a ≤ F τ := le_iSup_of_le k (le_iInf fun q ↦ by
      have := q.2.2.trans (lt_of_lt_of_le hk (min_le_right _ _))
      dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hτ.1, by linarith⟩ h]
      exact ENNReal.ofReal_le_ofReal (hηa ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos q.2.1]
        exact q.2.2.trans (lt_of_lt_of_le hk (min_le_left _ _)), q.2.1⟩))
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (by rwa [← ENNReal.ofReal_toReal htop] at hle)
  · have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (by positivity)
    obtain ⟨h, hh_lt, hh_int⟩ := ((Filter.frequently_lt_of_liminf_lt hcobd
      (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε))).and_eventually
      (Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hτ.2) hk1))).exists
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hh_int)
      (((hd_ch τ hτ).continuousAt (isOpen_Ioo.mem_nhds
        ⟨hh_int.1, lt_of_lt_of_le hh_int.2 (min_le_left _ _)⟩)).preimage_mem_nhds
        (isOpen_Iio.mem_nhds hh_lt)))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right h hρ)
    obtain ⟨hq_int, hq_lt⟩ := hball
      (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
    have hinf := iInf_le (fun r : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < 1 / ((k : ℝ) + 1)} ↦ g r.1 τ)
      ⟨q, hq_int.1, lt_of_lt_of_le hq_int.2 (min_le_right _ _)⟩
    have := lt_of_lt_of_le hq_int.2 (min_le_left _ _)
    dsimp only [g] at hinf; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hτ.1, by linarith⟩ h] at hinf
    exact hinf.trans ((ENNReal.ofReal_le_ofReal hq_lt.le).trans_eq
      (by rw [ENNReal.ofReal_add hL_nn (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]))

/-! ### 3. Density of rational discrete measures `𝓜^D` -/

/-- Every rational discrete measure has finite total mass and compact support. -/
theorem IsRationalDiscreteMeasure.isCompactFiniteMeasure {μ : Measure (Euc n)}
    (hμ : IsRationalDiscreteMeasure μ) : IsCompactFiniteMeasure μ :=
  let ⟨_, _, _, _, h⟩ := isRationalDiscreteMeasure_iff.mp hμ
  h ▸ isCompactFiniteMeasure_finset_sum Finset.univ fun _ _ ↦
    isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) ENNReal.ofReal_ne_top

private theorem gWassDist_finset_sum_le {ι X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [WeakPseudoEMetricSpace X] [MeasurableEq X] (s : Finset ι) (μ ν : ι → Measure X)
    (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) (hν : ∀ i ∈ s, IsFiniteMeasure (ν i)) :
    gWassDist (∑ i ∈ s, μ i) (∑ i ∈ s, ν i) ≤ ∑ i ∈ s, gWassDist (μ i) (ν i) := by
  suffices h : IsFiniteMeasure (∑ i ∈ s, μ i) ∧ IsFiniteMeasure (∑ i ∈ s, ν i) ∧
      gWassDist (∑ i ∈ s, μ i) (∑ i ∈ s, ν i) ≤ ∑ i ∈ s, gWassDist (μ i) (ν i) from h.2.2
  classical induction s using Finset.induction with
  | empty => exact ⟨by simp only [Finset.sum_empty]; infer_instance,
      by simp only [Finset.sum_empty]; infer_instance, by simp [gWassDist_self]⟩
  | insert a s ha ih =>
    have := hμ a (Finset.mem_insert_self _ _); have := hν a (Finset.mem_insert_self _ _)
    obtain ⟨_, _, hle⟩ := ih (fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hν i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact ⟨inferInstance, inferInstance, (gWassDist_add_le _ _ _ _).trans (add_le_add le_rfl hle)⟩

private theorem gWassDist_restrict_dirac_le {μ : Measure (Euc n)} [IsFiniteMeasure μ]
    {E : Set (Euc n)} (hE_meas : MeasurableSet E) {q : Euc n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : E ⊆ Metric.ball q δ) :
    gWassDist (μ.restrict E) (μ E • Measure.dirac q) ≤ δ * μ.real E := by
  have : IsFiniteMeasure (μ E • Measure.dirac q) := ⟨by simp [measure_lt_top]⟩
  rw [Measure.real, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ ENNReal.toReal_nonneg),
    ofReal_gWassDist, ENNReal.ofReal_mul hδ, ENNReal.ofReal_toReal (measure_ne_top μ E)]
  have hgw : genWassersteinEDist 1 1 1 (μ.restrict E) (μ E • Measure.dirac q) ≤
      TauCeti.wassersteinEDist 1 (μ.restrict E) (μ E • Measure.dirac q) := by
    simpa using genWassersteinEDist_le_mul_wassersteinEDist (1 : ℝ≥0∞) 1 1 (by simp)
      (μ := μ.restrict E) (ν := μ E • Measure.dirac q)
  have hw : TauCeti.wassersteinEDist 1 (μ.restrict E) (μ E • Measure.dirac q) ≤
      eLpNorm (fun x ↦ edist x q) 1 (μ.restrict E) := by
    simpa using TauCeti.wassersteinEDist_add_smul_dirac_le continuous_edist.measurable 1
      (0 : Measure (Euc n)) (μ.restrict E) q
  refine (hgw.trans hw).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (continuous_id'.edist continuous_const).aestronglyMeasurable]
  exact (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal δ) <| (ae_restrict_mem hE_meas).mono
    fun x hx ↦ by rw [eNorm_eq_self, edist_dist]
                  exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp (hE hx)).le).trans_eq (by simp)

/-- Density of rational discrete measures `𝓜^D` in open balls `B(0, R)` with non-increasing mass
with respect to the generalized Wasserstein distance `W^g`. -/
theorem exists_isRationalDiscreteMeasure_close {μ : Measure (Euc n)}
    (hμ : IsCompactFiniteMeasure μ) {R : ℝ} (hR : 0 < R) (hsupp : μ.support ⊆ Metric.ball 0 R)
    {ε : ℝ} (hε : 0 < ε) : ∃ ν : Measure (Euc n), IsRationalDiscreteMeasure ν ∧
      ν.support ⊆ Metric.ball 0 R ∧ ν.real univ ≤ μ.real univ ∧ gWassDist μ ν < ε := by
  have := hμ.isFiniteMeasure; by_cases hμ0 : μ = 0
  · exact ⟨0, isRationalDiscreteMeasure_iff.mpr ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i,
      by simp⟩, by simp, by simp [hμ0], by simpa [hμ0] using hε⟩
  obtain ⟨r, hr_lt, hsupp_r⟩ : ∃ r : ℝ, r < R ∧ μ.support ⊆ Metric.closedBall 0 r := by
    by_cases hne : μ.support.Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hμ.isCompact_support.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x₀‖, by simpa [Metric.mem_ball, dist_zero_right] using hsupp hx₀,
        fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hmax hx⟩
    · exact ⟨0, hR, by simp [Set.not_nonempty_iff_eq_empty.mp hne]⟩
  let r' : ℝ := (R + r) / 2; let δ : ℝ := min ((R - r) / 2) (ε / (4 * (μ.real univ + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
  let qPt : (Fin n → ℚ) → Euc n := fun q ↦ WithLp.toLp 2 fun c ↦ (q c : ℝ)
  have hcov : μ.support ⊆
      ⋃ (q : {q : Fin n → ℚ // qPt q ∈ Metric.closedBall 0 r'}), Metric.ball (qPt q.1) δ := by
    intro x hx; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    choose q hq using fun c : Fin n ↦ show ∃ q : ℚ, |(q : ℝ) - x c| < δ / ((n : ℝ) + 1) by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_self (x c) (div_pos hδ hn1))
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hdist : dist x (qPt q) < δ := by
      rw [dist_eq_norm, PiLp.norm_eq_of_L2]
      refine (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) <|
        (Finset.sum_le_sum (g := fun _ ↦ (δ / ((n : ℝ) + 1)) ^ 2) fun c _ ↦ by
          simp only [PiLp.sub_apply, qPt, Real.norm_eq_abs, abs_sub_comm]
          exact sq_le_sq' (by linarith [(hq c).le, abs_nonneg ((q c : ℝ) - x c)]) (hq c).le
        ).trans_lt (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hn1), mul_comm (δ ^ 2)]
          exact mul_lt_mul_of_pos_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
            (sq_pos_of_pos hδ))).trans_eq (Real.sqrt_sq hδ.le)
    refine mem_iUnion.mpr ⟨⟨q, ?_⟩, hdist⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [sub_add_cancel (qPt q) x ▸ norm_add_le (qPt q - x) x,
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hsupp_r hx : ‖x‖ ≤ r),
      (by rwa [dist_comm, dist_eq_norm] at hdist : ‖qPt q - x‖ < δ),
      min_le_left ((R - r) / 2) (ε / (4 * (μ.real univ + 1))), show r' = (R + r) / 2 from rfl]
  obtain ⟨s, hs⟩ := hμ.isCompact_support.elim_finite_subcover
    (fun q : {q : Fin n → ℚ // qPt q ∈ Metric.closedBall 0 r'} ↦ Metric.ball (qPt q.1) δ)
    (fun _ ↦ Metric.isOpen_ball) hcov
  let e : Fin s.card ≃ s := s.equivFin.symm; let k := s.card
  let q : Fin k → Fin n → ℚ := fun j ↦ (e j).1.1; let B : Fin k → Set (Euc n) := fun j ↦
    Metric.ball (qPt (q j)) δ
  have hB_cov : μ.support ⊆ ⋃ j : Fin k, B j := fun _ hx ↦
    let ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hs hx)
    mem_iUnion.mpr ⟨e.symm ⟨u, hu⟩, by simpa [B, q] using hxu⟩
  have hk_ne : k ≠ 0 := fun hk0 ↦ hμ0 (Measure.measure_univ_eq_zero.mp <| by
    simpa [Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
      let ⟨j, _⟩ := mem_iUnion.mp (hB_cov hx); Fin.elim0 (hk0 ▸ j)]
      using Measure.measure_compl_support (μ := μ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  let E : Fin k → Set (Euc n) := fun j ↦ B j \ ⋃ (i : Fin k) (_ : i < j), B i
  have hE_meas : ∀ j : Fin k, MeasurableSet (E j) := fun _ ↦ Metric.isOpen_ball.measurableSet.diff
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hi hj ↦ (lt_or_gt_of_ne hij).elim
      (fun h ↦ hj.2 (mem_iUnion₂.mpr ⟨i, h, hi.1⟩)) (fun h ↦ hi.2 (mem_iUnion₂.mpr ⟨j, h, hj.1⟩))
  have hE_union : (⋃ j : Fin k, E j) = ⋃ j : Fin k, B j :=
    Subset.antisymm (iUnion_mono fun _ ↦ sdiff_subset) fun x hx ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx; classical
      have hex : ∃ m : ℕ, ∃ h : m < k, x ∈ B ⟨m, h⟩ := ⟨j.1, j.2, hj⟩
      exact mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2,
        fun h ↦ let ⟨i, hi, hm⟩ := mem_iUnion₂.mp h; Nat.find_min hex hi ⟨i.2, hm⟩⟩
  have hμ_decomp : μ = ∑ j : Fin k, μ.restrict (E j) := by
    ext A hA; simp only [sum_apply, Measure.restrict_apply hA]
    rw [← measure_biUnion_finset (fun _ _ _ _ hij ↦ (hE_disj hij).mono inter_subset_right
      inter_subset_right) (fun i _ ↦ hA.inter (hE_meas i)),
      show (⋃ i ∈ (Finset.univ : Finset (Fin k)), A ∩ E i) = A ∩ ⋃ i : Fin k, E i by ext; simp]
    have hc : μ (A ∩ (⋃ i : Fin k, E i)ᶜ) = 0 := measure_mono_null (inter_subset_right.trans
      (hE_union ▸ compl_subset_compl.mpr hB_cov)) Measure.measure_compl_support
    conv_lhs => rw [(inter_union_compl A (⋃ i : Fin k, E i)).symm]
    rw [measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (hA.inter (MeasurableSet.iUnion hE_meas).compl), hc, add_zero]
  have hsum_mass : ∑ j : Fin k, μ.real (E j) = μ.real univ := by
    simp only [Measure.real, show μ univ = ∑ j : Fin k, μ (E j) by conv_lhs => rw [hμ_decomp]; simp]
    exact (ENNReal.toReal_sum fun j _ ↦ measure_ne_top μ (E j)).symm
  have hεk : 0 < ε / (2 * (k : ℝ)) := div_pos hε (mul_pos two_pos hk_pos)
  choose w hw0 hw_le hw_close using fun j : Fin k ↦ show ∃ w : ℚ,
      0 ≤ w ∧ (w : ℝ) ≤ μ.real (E j) ∧ μ.real (E j) - (w : ℝ) < ε / (2 * (k : ℝ)) by
    by_cases h0 : μ.real (E j) = 0
    · exact ⟨0, le_rfl, by simp [h0], by simpa [h0] using hεk⟩
    · obtain ⟨w, hw1, hw2⟩ := exists_rat_btwn (max_lt
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)) (sub_lt_self (μ.real (E j)) hεk))
      exact ⟨w, Rat.cast_nonneg.mp (le_trans (le_max_left _ _) hw1.le), hw2.le,
        by linarith [lt_of_le_of_lt (le_max_right _ _) hw1]⟩
  let νj : Fin k → Measure (Euc n) := fun j ↦ ENNReal.ofReal (w j : ℝ) • Measure.dirac (qPt (q j))
  refine ⟨∑ j : Fin k, νj j, isRationalDiscreteMeasure_iff.mpr ⟨k, w, q, hw0, rfl⟩, ?_, ?_, ?_⟩
  · refine Subset.trans (fun x hx ↦ ?_)
      (Metric.closedBall_subset_ball (by linarith [show r' = (R + r) / 2 from rfl] : r' < R))
    by_contra hnx; have ho := Metric.isClosed_closedBall (x := (0 : Euc n)) (ε := r').isOpen_compl
    exact ((Measure.mem_support_iff_forall x).mp hx _ (ho.mem_nhds hnx)).ne' (by
      simp only [sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
        have hj : qPt (q j) ∉ (Metric.closedBall 0 r')ᶜ := not_not.mpr (e j).1.2
        simp [νj, Measure.dirac_apply' _ ho.measurableSet, hj])
  · rw [Measure.real, show (∑ j : Fin k, νj j) univ = ∑ j : Fin k, ENNReal.ofReal (w j : ℝ) by
        simp [νj], ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top, ← hsum_mass]
    exact Finset.sum_le_sum fun j _ ↦
      (ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hw0 j))).le.trans (hw_le j)
  · have h1 : gWassDist μ (∑ j : Fin k, νj j) ≤ ∑ j : Fin k, gWassDist (μ.restrict (E j)) (νj j) :=
      by conv_lhs => rw [hμ_decomp]
         exact gWassDist_finset_sum_le Finset.univ _ _ (fun _ _ ↦ inferInstance)
           fun _ _ ↦ ⟨by simp [νj]⟩
    refine lt_of_le_of_lt (h1.trans (Finset.sum_le_sum (g := fun j ↦
        δ * μ.real (E j) + (μ.real (E j) - (w j : ℝ))) fun j _ ↦ ?_)) ?_
    · let ρ := μ (E j) • Measure.dirac (qPt (q j))
      let rem := (μ (E j) - ENNReal.ofReal (w j : ℝ)) • Measure.dirac (qPt (q j))
      have : IsFiniteMeasure ρ := ⟨by simp [ρ, measure_lt_top]⟩; have : IsFiniteMeasure (νj j) :=
        ⟨by simp [νj]⟩; have : IsFiniteMeasure rem := ⟨by simp [rem, tsub_le_self.trans_lt
          (measure_lt_top _ _)]⟩
      have hw_enn : ENNReal.ofReal (w j : ℝ) ≤ μ (E j) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ (E j))) ▸ ENNReal.ofReal_le_ofReal (hw_le j)
      have hstep := gWassDist_add_le (νj j) rem (νj j) 0
      rw [show νj j + rem = ρ by simp [ρ, νj, rem, ← add_smul, add_tsub_cancel_of_le hw_enn],
        add_zero, gWassDist_self, zero_add, gWassDist_zero_right] at hstep
      refine (gWassDist_triangle continuous_edist.measurable (μ.restrict (E j)) ρ (νj j)).trans
        (add_le_add (gWassDist_restrict_dirac_le (hE_meas j) hδ.le sdiff_subset) ?_)
      simpa [rem, Measure.real, ENNReal.toReal_sub_of_le hw_enn (measure_ne_top μ (E j)),
        ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hw0 j))] using hstep
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mass]
      have hpos : (0 : ℝ) < μ.real univ + 1 := by positivity
      have ht1 : δ * μ.real univ ≤ ε / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
        ENNReal.toReal_nonneg).trans ((show (ε / (4 * (μ.real univ + 1))) * μ.real univ =
          (ε / 4) * (μ.real univ / (μ.real univ + 1)) by field_simp [hpos.ne']).le.trans
          (by nlinarith [(div_le_one hpos).mpr (by linarith : μ.real univ ≤ μ.real univ + 1)]))
      have ht2 : ∑ j : Fin k, (μ.real (E j) - (w j : ℝ)) < ε / 2 :=
        (Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hk_ne⟩, Finset.mem_univ _⟩
          fun j _ ↦ hw_close j).trans_eq (by simp; field_simp [hk_pos.ne'])
      linarith

/-- A coupled Dirac germ for `ẋ = g(x, μ)`, `μ̇ = V[μ] + s[μ, x]` on discrete data `𝓜^D`. -/
structure CoupledDiracGerm {m n : ℕ}
    (g : Euc m → Measure (Euc n) → Euc m) (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n)) where
  /-- Time horizon `ε(x₀, μ₀) > 0` for each discrete initial datum. -/
  horizon : Euc m → Measure (Euc n) → ℝ
  /-- Coupled germ curve `γ_{x₀, μ₀}(t)` on `[0, ε(x₀, μ₀)]`. -/
  curve : Euc m → Measure (Euc n) → ℝ → Euc m × Measure (Euc n)
  /-- Uniform positivity of `ε(x₀, μ₀)` on bounded sets `(R, M)`. -/
  horizon_uniform_pos : ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x₀ : Euc m, ‖x₀‖ ≤ M → ∀ μ : Measure (Euc n), IsRationalDiscreteMeasure μ →
      μ.support ⊆ Metric.ball 0 R → μ.real univ ≤ M → δ ≤ horizon x₀ μ
  /-- Each germ curve is a weak coupled ODE-MDE solution on `[0, ε(x₀, μ₀)]`. -/
  isSolution : ∀ x₀ : Euc m, ∀ μ : Measure (Euc n), IsRationalDiscreteMeasure μ →
    IsODEMDESolution g V s (horizon x₀ μ) x₀ μ
      (fun t ↦ (curve x₀ μ t).1) (fun t ↦ (curve x₀ μ t).2)

/-! ### 4. Repaired Lemma 3.10 and semigroup uniqueness -/

section Semigroup

variable {g : Euc m → Measure (Euc n) → Euc m} {V : Measure (Euc n) → Measure (TangentEuc n)}
  {s : Measure (Euc n) → Euc m → Measure (Euc n)}
  {T Rbar : ℝ} {S S' : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)}

private theorem sg_cf (hS : IsLipschitzSemigroupWith g V s T Rbar S) (x : Euc m)
    {μ : Measure (Euc n)} (hμ : IsCompactFiniteMeasure μ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsCompactFiniteMeasure (S t x μ).2 := ((isODEMDESolution_iff.mp
  ((isLipschitzSemigroupWith_iff.mp hS).2.2.1 x μ hμ)).2.2.2.1.choose_spec.2 t ht).1

private theorem semigroup_traj_bounds (hS : IsLipschitzSemigroupWith g V s T Rbar S) {x₀ : Euc m}
    {μ₀ : Measure (Euc n)} (hμ₀ : IsCompactFiniteMeasure μ₀) : ∃ R₁ > (0 : ℝ), ∃ M₁ > (0 : ℝ),
    ∃ L ≥ (0 : ℝ), (∀ τ ∈ Icc 0 T, IsCompactFiniteMeasure (S τ x₀ μ₀).2) ∧
      (∀ τ ∈ Icc 0 T, ‖(S τ x₀ μ₀).1‖ ≤ M₁) ∧
      (∀ τ ∈ Icc 0 T, (S τ x₀ μ₀).2.support ⊆ Metric.ball 0 R₁) ∧
      (∀ τ ∈ Icc 0 T, (S τ x₀ μ₀).2.real univ ≤ M₁ / 2) ∧
      (∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, stateDist (S τ₁ x₀ μ₀) (S τ₂ x₀ μ₀) ≤ L * |τ₁ - τ₂|) := by
  have hS' := isLipschitzSemigroupWith_iff.mp hS
  obtain ⟨Cmass, _, hmass⟩ := (isODEMDESolution_iff.mp (hS'.2.2.1 x₀ μ₀ hμ₀)).2.2.2.1
  obtain ⟨R₀, hR₀, hsupp₀⟩ := hμ₀.exists_support_subset_ball
  let M₀ : ℝ := max (‖x₀‖ + 1) (2 * μ₀.real univ + 1)
  obtain ⟨C₀, hC₀, hbd⟩ := hS'.2.2.2 R₀ hR₀ M₀ (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  have hb := fun τ₁ h₁ τ₂ h₂ ↦ hbd x₀ x₀ μ₀ μ₀ hμ₀ hμ₀
    (by linarith [le_max_left (‖x₀‖ + 1) (2 * μ₀.real univ + 1)])
    (by linarith [le_max_left (‖x₀‖ + 1) (2 * μ₀.real univ + 1)]) hsupp₀ hsupp₀
    (by linarith [le_max_right (‖x₀‖ + 1) (2 * μ₀.real univ + 1)]) τ₁ h₁ τ₂ h₂
  exact ⟨max R₀ (Real.exp (C₀ * T) * max (R₀ + M₀ + Rbar + 1) 1), lt_of_lt_of_le hR₀
    (le_max_left _ _), max C₀ (2 * Cmass), lt_of_lt_of_le hC₀ (le_max_left _ _), C₀, hC₀.le,
    fun τ hτ ↦ (hmass τ hτ).1, fun τ hτ ↦ (hb τ hτ τ hτ).1.trans (le_max_left _ _),
    fun τ hτ ↦ (hb τ hτ τ hτ).2.1.trans (Metric.ball_subset_ball
      ((exp_mul_radius_le hC₀.le hτ.2).trans (le_max_right _ _))),
    fun τ hτ ↦ by linarith [(hmass τ hτ).2, le_max_right C₀ (2 * Cmass)],
    fun τ₁ h₁ τ₂ h₂ ↦ (hb τ₁ h₁ τ₂ h₂).2.2.2⟩

/-- Repaired Lemma 3.10 (`lem: uniqueness`): coupled Bressan semigroup error estimate for any
Lipschitz curve `(x, μ)` staying in a bounded ball `(R, M)` on `[0, T]`. -/
theorem lemma_3_10_repaired (hT : 0 ≤ T) (hS : IsLipschitzSemigroupWith g V s T Rbar S)
    {R M L : ℝ} (hR : 0 < R) (hM : 0 < M) (hL : 0 ≤ L)
    {x : ℝ → Euc m} {μ : ℝ → Measure (Euc n)}
    (hcf : ∀ τ ∈ Icc 0 T, IsCompactFiniteMeasure (μ τ))
    (hx : ∀ τ ∈ Icc 0 T, ‖x τ‖ ≤ M) (hsupp : ∀ τ ∈ Icc 0 T, (μ τ).support ⊆ Metric.ball 0 R)
    (hmass : ∀ τ ∈ Icc 0 T, (μ τ).real univ ≤ M / 2)
    (hlip : ∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, stateDist (x τ₁, μ τ₁) (x τ₂, μ τ₂) ≤ L * |τ₁ - τ₂|) :
    ∃ C > (0 : ℝ), ∀ t ∈ Icc 0 T, stateDist (S t (x 0) (μ 0)) (x t, μ t) ≤
      Real.exp (C * t) * ∫ τ in (0 : ℝ)..t, Filter.liminf
        (fun h : ℝ ↦ (1 / h) * stateDist (S h (x τ) (μ τ)) (x (τ + h), μ (τ + h))) (𝓝[>] 0) := by
  have hS' := isLipschitzSemigroupWith_iff.mp hS; obtain ⟨C₀, hC₀, hbd₀⟩ := hS'.2.2.2 R hR M hM
  let R₁ := max R (Real.exp (C₀ * T) * max (R + M + Rbar + 1) 1); let M₁ := max C₀ (M + C₀ * T)
  obtain ⟨C₁, hC₁, hbd₁⟩ := hS'.2.2.2 R₁ (lt_of_lt_of_le hR (le_max_left _ _))
    M₁ (lt_of_lt_of_le hC₀ (le_max_left _ _))
  have hfinμ : ∀ {τ}, τ ∈ Icc 0 T → IsFiniteMeasure (μ τ) := fun hτ ↦ (hcf _ hτ).isFiniteMeasure
  have hfinS : ∀ {τ h}, τ ∈ Icc 0 T → h ∈ Icc 0 T → IsFiniteMeasure (S h (x τ) (μ τ)).2 :=
    fun hτ hh ↦ (sg_cf hS _ (hcf _ hτ) hh).isFiniteMeasure
  have hbd_self := fun {τ} hτ {h₁} hh₁ {h₂} hh₂ ↦
    hbd₀ (x τ) (x τ) (μ τ) (μ τ) (hcf τ hτ) (hcf τ hτ) (hx τ hτ) (hx τ hτ)
      (hsupp τ hτ) (hsupp τ hτ) (by linarith [hmass τ hτ]) h₁ hh₁ h₂ hh₂
  have hS_step : ∀ {τ}, τ ∈ Icc 0 T → ∀ {h}, h ∈ Icc 0 T → ‖(S h (x τ) (μ τ)).1‖ ≤ M₁ ∧
      (S h (x τ) (μ τ)).2.support ⊆ Metric.ball 0 R₁ ∧ (S h (x τ) (μ τ)).2.real univ ≤
      M / 2 + C₀ * T ∧ stateDist (S h (x τ) (μ τ)) (x τ, μ τ) ≤ C₀ * h := fun {τ} hτ {h} hh ↦ by
    have hb := hbd_self hτ hh ⟨le_rfl, hT⟩; have := hfinS hτ hh; have := hfinμ hτ
    have hd0 : stateDist (S h (x τ) (μ τ)) (x τ, μ τ) ≤ C₀ * h := by
      simpa [stateDist, hS'.1 _ _ (hcf τ hτ), abs_of_nonneg hh.1] using hb.2.2.2
    refine ⟨hb.1.trans (le_max_left _ _), hb.2.1.trans (Metric.ball_subset_ball
      ((exp_mul_radius_le hC₀.le hh.2).trans (le_max_right _ _))), ?_, hd0⟩
    simp only [stateDist] at hd0
    linarith [norm_nonneg ((S h (x τ) (μ τ)).1 - x τ), hmass τ hτ,
      (le_abs_self _).trans (abs_measureReal_sub_le_gWassDist (S h (x τ) (μ τ)).2 (μ τ)),
      mul_le_mul_of_nonneg_left hh.2 hC₀.le]
  refine ⟨C₁, hC₁, fun t ht ↦ ?_⟩
  let φ : ℝ → ℝ := fun τ ↦ stateDist (S (t - τ) (x τ) (μ τ)) (S t (x 0) (μ 0))
  have hIccT : ∀ {a}, a ∈ Icc 0 t → a ∈ Icc 0 T := fun ha ↦ ⟨ha.1, ha.2.trans ht.2⟩
  have hremT : ∀ {a}, a ∈ Icc 0 t → t - a ∈ Icc 0 T := fun ha ↦
    ⟨sub_nonneg.mpr ha.2, (sub_le_self t ha.1).trans ht.2⟩
  have hI : ∀ {u v : ℝ}, u ∈ Ioo 0 t → v ∈ Ioo 0 (t - u) →
      u ∈ Icc 0 T ∧ v ∈ Icc 0 T ∧ u + v ∈ Icc 0 T := fun hu hv ↦
    ⟨⟨hu.1.le, hu.2.le.trans ht.2⟩, ⟨hv.1.le, by linarith [hu.1, hv.2, ht.2]⟩,
      ⟨by linarith [hu.1, hv.1], by linarith [hv.2, ht.2]⟩⟩
  have hstep : ∀ {τ₁}, τ₁ ∈ Icc 0 t → ∀ {τ₂}, τ₂ ∈ Icc 0 t → τ₁ ≤ τ₂ →
      stateDist (S (t - τ₂) (x τ₂) (μ τ₂)) (S (t - τ₁) (x τ₁) (μ τ₁)) ≤
        Real.exp (C₁ * (t - τ₂)) * stateDist (S (τ₂ - τ₁) (x τ₁) (μ τ₁)) (x τ₂, μ τ₂) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hle
    have hh : τ₂ - τ₁ ∈ Icc 0 T := ⟨sub_nonneg.mpr hle, by linarith [hτ₁.1, hτ₂.2, ht.2]⟩
    have hsm := hS'.2.1 (x τ₁) (μ τ₁) (hcf τ₁ (hIccT hτ₁)) (t - τ₂) (hremT hτ₂) (τ₂ - τ₁) hh
      (by linarith [hτ₁.1, ht.2])
    rw [show (t - τ₂) + (τ₂ - τ₁) = t - τ₁ by ring] at hsm; rw [← hsm, stateDist_comm _ (x τ₂, _)]
    have hst := hS_step (hIccT hτ₁) hh
    exact (hbd₁ (x τ₂) _ (μ τ₂) _ (hcf τ₂ (hIccT hτ₂)) (sg_cf hS (x τ₁) (hcf τ₁ (hIccT hτ₁)) hh)
      ((hx τ₂ (hIccT hτ₂)).trans (le_trans (by linarith [mul_nonneg hC₀.le hT]) (le_max_right _ _)))
      hst.1 ((hsupp τ₂ (hIccT hτ₂)).trans (Metric.ball_subset_ball (le_max_left _ _))) hst.2.1
      (by linarith [hmass τ₂ (hIccT hτ₂), hst.2.2.1, le_max_right C₀ (M + C₀ * T)])
      (t - τ₂) (hremT hτ₂) (t - τ₂) (hremT hτ₂)).2.2.1
  have hsd_step : ∀ {a}, a ∈ Icc 0 T → ∀ {h}, h ∈ Icc 0 T → a + h ∈ Icc 0 T →
      stateDist (S h (x a) (μ a)) (x (a + h), μ (a + h)) ≤ (C₀ + L) * h :=
    fun {a} ha {h} hh hah ↦ by
      have := hfinS ha hh; have := hfinμ ha; have := hfinμ hah; have hl := hlip a ha (a + h) hah
      rw [show a - (a + h) = -h by ring, abs_neg, abs_of_nonneg hh.1] at hl
      linarith [stateDist_triangle (S h (x a) (μ a)) (x a, μ a) (x (a + h), μ (a + h)),
        (hS_step ha hh).2.2.2]
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t := by
    refine (lipschitzOnWith_of_norm_le (K := Real.exp (C₁ * T) * (C₀ + L)) (by positivity)
      (s := uIcc 0 t) fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_).absolutelyContinuousOnInterval
    rw [uIcc_of_le ht.1] at hτ₁ hτ₂; rw [Real.norm_eq_abs]
    have haux : ∀ {a}, a ∈ Icc 0 t → ∀ {b}, b ∈ Icc 0 t → a ≤ b →
        |φ a - φ b| ≤ Real.exp (C₁ * T) * (C₀ + L) * (b - a) := fun {a} ha {b} hb hab ↦ by
      have := hfinS (hIccT ha) (hremT ha); have := hfinS (hIccT hb) (hremT hb)
      have := hfinS ⟨le_rfl, hT⟩ ht
      have hsd : stateDist (S (b - a) (x a) (μ a)) (x b, μ b) ≤ (C₀ + L) * (b - a) := by
        simpa [add_sub_cancel] using hsd_step (hIccT ha)
          ⟨sub_nonneg.mpr hab, by linarith [ha.1, hb.2, ht.2]⟩ (by simpa using hIccT hb)
      have hdiff : |φ a - φ b| ≤ stateDist (S (t - b) (x b) (μ b)) (S (t - a) (x a) (μ a)) := by
        simpa [φ, stateDist_comm] using abs_stateDist_sub_le (S (t - a) (x a) (μ a))
          (S t (x 0) (μ 0)) (S (t - b) (x b) (μ b)) (S t (x 0) (μ 0))
      exact (hdiff.trans (hstep ha hb hab)).trans ((mul_le_mul (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hb.1, ht.2] : t - b ≤ T) hC₁.le)) hsd
        (stateDist_nonneg _ _) (Real.exp_pos _).le).trans_eq (by ring))
    rcases le_total τ₁ τ₂ with hle | hle
    · rw [abs_sub_comm τ₁, abs_of_nonneg (sub_nonneg.mpr hle)]; exact haux hτ₁ hτ₂ hle
    · rw [abs_sub_comm (φ τ₁), abs_of_nonneg (sub_nonneg.mpr hle)]; exact haux hτ₂ hτ₁ hle
  let d : ℝ → ℝ → ℝ := fun τ h ↦ (1 / h) * stateDist (S h (x τ) (μ τ)) (x (τ + h), μ (τ + h))
  have hd_nn : ∀ τ ∈ Ioo 0 t, ∀ h ∈ Ioo 0 (t - τ), 0 ≤ d τ h :=
    fun _ _ _ hh ↦ mul_nonneg (one_div_nonneg.mpr hh.1.le) (stateDist_nonneg _ _)
  have hd_le : ∀ τ ∈ Ioo 0 t, ∀ h ∈ Ioo 0 (t - τ), d τ h ≤ C₀ + L := fun τ hτ h hh ↦
    let ⟨h1, h2, h3⟩ := hI hτ hh
    (mul_le_mul_of_nonneg_left (hsd_step h1 h2 h3) (one_div_nonneg.mpr hh.1.le)).trans_eq
      (by field_simp [hh.1.ne'])
  have hd_ch : ∀ τ ∈ Ioo 0 t, ContinuousOn (d τ) (Ioo 0 (t - τ)) := fun τ hτ ↦
    (continuousOn_const.div continuousOn_id fun _ (hh : _ ∈ Ioo 0 (t - τ)) ↦ hh.1.ne').mul
      (lipschitzOnWith_of_norm_le (K := C₀ + L) (by positivity) fun h₁ hh₁ h₂ hh₂ ↦ by
        obtain ⟨hτT, h1T, u1T⟩ := hI hτ hh₁; obtain ⟨_, h2T, u2T⟩ := hI hτ hh₂
        have := hfinS hτT h1T; have := hfinS hτT h2T; have := hfinμ u1T; have := hfinμ u2T
        have hS12 : stateDist _ _ ≤ C₀ * |h₁ - h₂| := (hbd_self hτT h1T h2T).2.2.2
        have hx12 := hlip _ u1T _ u2T; rw [add_sub_add_left_eq_sub] at hx12; rw [Real.norm_eq_abs]
        linarith [abs_stateDist_sub_le (S h₁ (x τ) (μ τ)) (x (τ + h₁), μ (τ + h₁))
          (S h₂ (x τ) (μ τ)) (x (τ + h₂), μ (τ + h₂))]).continuousOn
  have hd_cτ : ∀ h > (0 : ℝ), ContinuousOn (fun τ ↦ d τ h) (Ioo 0 (t - h)) := fun h hh ↦
    continuousOn_const.mul (lipschitzOnWith_of_norm_le (K := Real.exp (C₀ * T) * L + L)
      (by positivity) fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
        obtain ⟨h1T, hhT, u1T⟩ := hI ⟨hτ₁.1, by linarith [hτ₁.2]⟩ ⟨hh, by linarith [hτ₁.2]⟩
        obtain ⟨h2T, _, u2T⟩ := hI ⟨hτ₂.1, by linarith [hτ₂.2]⟩ ⟨hh, by linarith [hτ₂.2]⟩
        have := hfinS h1T hhT; have := hfinS h2T hhT; have := hfinμ u1T; have := hfinμ u2T
        have hS12 : stateDist (S h (x τ₁) (μ τ₁)) (S h (x τ₂) (μ τ₂)) ≤
            Real.exp (C₀ * T) * L * |τ₁ - τ₂| :=
          ((hbd₀ (x τ₁) (x τ₂) (μ τ₁) (μ τ₂) (hcf τ₁ h1T) (hcf τ₂ h2T) (hx τ₁ h1T) (hx τ₂ h2T)
            (hsupp τ₁ h1T) (hsupp τ₂ h2T) (by linarith [hmass τ₁ h1T, hmass τ₂ h2T])
            h hhT h hhT).2.2.1 : stateDist _ _ ≤ _).trans ((mul_le_mul (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hhT.2 hC₀.le)) (hlip τ₁ h1T τ₂ h2T) (stateDist_nonneg _ _)
            (Real.exp_pos _).le).trans_eq (by ring))
        have hx12 := hlip _ u1T _ u2T; rw [add_sub_add_right_eq_sub] at hx12; rw [Real.norm_eq_abs]
        linarith [abs_stateDist_sub_le (S h (x τ₁) (μ τ₁)) (x (τ₁ + h), μ (τ₁ + h))
          (S h (x τ₂) (μ τ₂)) (x (τ₂ + h), μ (τ₂ + h))]).continuousOn
  have hdef_int : IntervalIntegrable (fun τ ↦ Filter.liminf (d τ) (𝓝[>] 0)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_liminf_defect hd_nn hd_le hd_ch hd_cτ) (C₀ + L) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with τ hne hmem
    have hτo : τ ∈ Ioo 0 t := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    have hB := Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hτo.2)) fun h ↦ hd_le τ hτo h
    have hnn := Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hτo.2)) fun h ↦ hd_nn τ hτo h
    rw [Real.norm_eq_abs, abs_of_nonneg (Filter.le_liminf_of_le
      (isCoboundedUnder_ge_of_eventually_le hB) hnn), Filter.liminf_eq]
    exact csSup_le ⟨0, hnn⟩ fun _ ha ↦ let ⟨_, h1, h2⟩ := (ha.and hB).exists; h1.trans h2
  have hae_le : ∀ᵐ τ ∂(volume.restrict (Icc 0 t)),
      deriv φ τ ≤ Real.exp (C₁ * t) * Filter.liminf (d τ) (𝓝[>] 0) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hφ_ac.ae_differentiableAt, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton t)] with τ hdiff hne0 hnet hmem
    have hτo : τ ∈ Ioo 0 t := ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hnet⟩
    refine deriv_le_mul_liminf_right (Real.exp_pos (C₁ * t))
      (hdiff (by rw [uIcc_of_le ht.1]; exact ⟨hτo.1.le, hτo.2.le⟩)).hasDerivAt ?_
      (Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hτo.2)) fun h ↦ hd_le τ hτo h)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτo.2)] with h hh
    have hτh : τ + h ∈ Icc 0 t := ⟨by linarith [hτo.1, hh.1], by linarith [hh.2]⟩
    have := hfinS (hIccT hτh) (hremT hτh); have := hfinS (hIccT ⟨hτo.1.le, hτo.2.le⟩)
      (hremT ⟨hτo.1.le, hτo.2.le⟩); have := hfinS ⟨le_rfl, hT⟩ ht
    have hsd := hstep ⟨hτo.1.le, hτo.2.le⟩ hτh (by linarith [hh.1]); rw [add_sub_cancel_left] at hsd
    have hsub : φ (τ + h) - φ τ ≤ Real.exp (C₁ * (t - (τ + h))) *
        stateDist (S h (x τ) (μ τ)) (x (τ + h), μ (τ + h)) := by
      linarith [stateDist_triangle (S (t - (τ + h)) (x (τ + h)) (μ (τ + h)))
        (S (t - τ) (x τ) (μ τ)) (S t (x 0) (μ 0))]
    rw [div_le_iff₀ hh.1]
    exact (hsub.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [hτo.1, hh.1] : t - (τ + h) ≤ t) hC₁.le)) (stateDist_nonneg _ _))).trans_eq
      (by simp only [d]; field_simp [hh.1.ne'])
  have := hfinS ⟨le_rfl, hT⟩ ht
  refine ((show stateDist (S t (x 0) (μ 0)) (x t, μ t) = φ t - φ 0 by
      simp only [φ, sub_self, sub_zero, stateDist_self, hS'.1 (x t) (μ t) (hcf t ht)]
      exact stateDist_comm _ _).trans hφ_ac.integral_deriv_eq_sub.symm).trans_le
    ((intervalIntegral.integral_mono_ae_restrict ht.1 hφ_ac.intervalIntegrable_deriv
      (hdef_int.const_mul _) hae_le).trans_eq (intervalIntegral.integral_const_mul _ _))

/-- Zero-defect corollary of repaired Lemma 3.10: if the `liminf` semigroup defect vanishes on
`(0, t)`, then `S t (x 0) (μ 0) = (x t, μ t)`. -/
theorem eq_of_liminf_stateDist_eq_zero (hT : 0 ≤ T) (hS : IsLipschitzSemigroupWith g V s T Rbar S)
    {R M L : ℝ} (hR : 0 < R) (hM : 0 < M) (hL : 0 ≤ L)
    {x : ℝ → Euc m} {μ : ℝ → Measure (Euc n)}
    (hcf : ∀ τ ∈ Icc 0 T, IsCompactFiniteMeasure (μ τ))
    (hx : ∀ τ ∈ Icc 0 T, ‖x τ‖ ≤ M) (hsupp : ∀ τ ∈ Icc 0 T, (μ τ).support ⊆ Metric.ball 0 R)
    (hmass : ∀ τ ∈ Icc 0 T, (μ τ).real univ ≤ M / 2)
    (hlip : ∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, stateDist (x τ₁, μ τ₁) (x τ₂, μ τ₂) ≤ L * |τ₁ - τ₂|)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hzero : ∀ τ ∈ Ioo 0 t, Filter.liminf
      (fun h : ℝ ↦ (1 / h) * stateDist (S h (x τ) (μ τ)) (x (τ + h), μ (τ + h))) (𝓝[>] 0) = 0) :
    S t (x 0) (μ 0) = (x t, μ t) := by
  obtain ⟨_, _, hbound⟩ := lemma_3_10_repaired hT hS hR hM hL hcf hx hsupp hmass hlip
  have hle := hbound t ht
  rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with τ hne hmem
      exact hzero τ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩ :
        _ =ᵐ[volume.restrict (Ioc 0 t)] fun _ ↦ (0 : ℝ)), integral_zero, mul_zero] at hle
  have := (sg_cf hS (x 0) (hcf 0 ⟨le_rfl, hT⟩) ht).isFiniteMeasure
  have := (hcf t ht).isFiniteMeasure
  exact (stateDist_eq_zero_iff _ _).mp (le_antisymm hle (stateDist_nonneg _ _))

/-- Generic uniqueness criterion: if `S` and `S'` are Lipschitz semigroups, `D` is
forward-invariant under `S'`, and `stateDist (S h x ν) (S' h x ν) ≤ K * h²` on bounded balls
in `D`, then `S = S'` on `[0, T] × D`. -/
theorem eq_of_semigroup_quadratic_close (hT : 0 ≤ T)
    (hS : IsLipschitzSemigroupWith g V s T Rbar S) (hS' : IsLipschitzSemigroupWith g V s T Rbar S')
    (D : Set (Euc m × Measure (Euc n)))
    (hinv : ∀ p ∈ D, IsCompactFiniteMeasure p.2 → ∀ τ ∈ Icc 0 T, S' τ p.1 p.2 ∈ D)
    (hquad : ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ K > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x : Euc m, ∀ ν : Measure (Euc n), (x, ν) ∈ D → IsCompactFiniteMeasure ν →
        ‖x‖ ≤ M → ν.support ⊆ Metric.ball 0 R → ν.real univ ≤ M / 2 →
        ∀ h ∈ Icc 0 (min T δ), stateDist (S h x ν) (S' h x ν) ≤ K * h ^ 2) :
    ∀ t ∈ Icc 0 T, ∀ p ∈ D, IsCompactFiniteMeasure p.2 → S t p.1 p.2 = S' t p.1 p.2 := by
  intro t ht p hp hcf₀; have hS'' := isLipschitzSemigroupWith_iff.mp hS'
  obtain ⟨R₁, hR₁, M₁, hM₁, L, hL, hcf, hx, hsupp, hmass, hlip⟩ := semigroup_traj_bounds hS' hcf₀
  obtain ⟨K, _, δ, hδ, hq⟩ := hquad R₁ hR₁ M₁ hM₁
  suffices h : S t (S' 0 p.1 p.2).1 (S' 0 p.1 p.2).2 = S' t p.1 p.2 by
    simpa [hS''.1 p.1 p.2 hcf₀] using h
  refine eq_of_liminf_stateDist_eq_zero hT hS hR₁ hM₁ hL hcf hx hsupp hmass hlip ht fun τ hτ ↦ ?_
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
  have hsq : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ (1 / h) * stateDist (S h (S' τ p.1 p.2).1
      (S' τ p.1 p.2).2) (S' (τ + h) p.1 p.2) ∧ (1 / h) * stateDist (S h (S' τ p.1 p.2).1
      (S' τ p.1 p.2).2) (S' (τ + h) p.1 p.2) ≤ K * h := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hτ.2) hδ)] with h hh
    have hhT : h ∈ Icc 0 T := ⟨hh.1.le, by linarith [hh.2, min_le_left (t - τ) δ, hτ.1, ht.2]⟩
    rw [add_comm τ h, ← hS''.2.1 p.1 p.2 hcf₀ h hhT τ hτT
      (by linarith [hh.2, min_le_left (t - τ) δ, ht.2])]
    exact ⟨mul_nonneg (one_div_nonneg.mpr hh.1.le) (stateDist_nonneg _ _),
      (mul_le_mul_of_nonneg_left (hq _ _ (hinv p hp hcf₀ τ hτT) (hcf τ hτT) (hx τ hτT)
        (hsupp τ hτT) (hmass τ hτT) h ⟨hh.1.le, le_min hhT.2 (hh.2.le.trans (min_le_right _ _))⟩)
        (one_div_nonneg.mpr hh.1.le)).trans_eq (by field_simp [hh.1.ne'])⟩
  have hKh : Tendsto (fun h : ℝ ↦ K * h) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      ((continuous_const_mul K).continuousAt (x := (0 : ℝ)))
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKh
    (hsq.mono fun _ h ↦ h.1) (hsq.mono fun _ h ↦ h.2)).liminf_eq

private theorem eq_of_discrete_measure_quadratic_close
    (hlip_g : ∀ R > (0 : ℝ), ∃ L > (0 : ℝ), ∀ x y : Euc m, ∀ μ ν : Measure (Euc n),
      IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν → ‖x‖ ≤ R → ‖y‖ ≤ R →
      μ.support ⊆ Metric.ball 0 R → ν.support ⊆ Metric.ball 0 R →
      ‖g x μ - g y ν‖ ≤ L * (‖x - y‖ + gWassDist μ ν)) (hT : 0 ≤ T)
    (hS : IsLipschitzSemigroupWith g V s T Rbar S) (hS' : IsLipschitzSemigroupWith g V s T Rbar S')
    (hdisc : ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ Cm > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x : Euc m, ‖x‖ ≤ M → ∀ ν : Measure (Euc n), IsRationalDiscreteMeasure ν →
        ν.support ⊆ Metric.ball 0 R → ν.real univ ≤ M →
        ∀ h ∈ Icc 0 (min T δ), gWassDist (S h x ν).2 (S' h x ν).2 ≤ Cm * h ^ 2) :
    ∀ t ∈ Icc 0 T, ∀ x₀ : Euc m, ∀ μ₀ : Measure (Euc n),
      IsCompactFiniteMeasure μ₀ → S t x₀ μ₀ = S' t x₀ μ₀ := by
  have hS1 := isLipschitzSemigroupWith_iff.mp hS; have hS2 := isLipschitzSemigroupWith_iff.mp hS'
  have hmain := eq_of_semigroup_quadratic_close hT hS hS' Set.univ
    (fun _ _ _ _ _ ↦ trivial) fun R hR M hM ↦ ?_
  · exact fun t ht x₀ μ₀ hμ₀ ↦ hmain t ht (x₀, μ₀) trivial hμ₀
  · obtain ⟨Cm, hCm, δ, hδ, hdm⟩ := hdisc R hR M hM
    obtain ⟨CS, hCS, hbdS⟩ := hS1.2.2.2 R hR M hM; obtain ⟨CS', hCS', hbdS'⟩ := hS2.2.2.2 R hR M hM
    let Cm₀ := max CS CS'; let Rg := max Cm₀ (Real.exp (Cm₀ * T) * max (R + M + Rbar + 1) 1)
    obtain ⟨Lg, hLg, hglip⟩ := hlip_g Rg (lt_of_lt_of_le (lt_of_lt_of_le hCS (le_max_left _ _))
      (le_max_left _ _))
    refine ⟨Lg * (CS + CS') + Cm, by positivity, δ, hδ, fun x ν _ hν hx hsupp hmass h hh ↦ ?_⟩
    have hhT : h ∈ Icc 0 T := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩; have := hν.isFiniteMeasure
    have hode : ‖(S h x ν).1 - (S' h x ν).1‖ ≤ Lg * (CS + CS') * h ^ 2 := by
      have hU_ode : ∀ {U : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)} {CU : ℝ},
          IsLipschitzSemigroupWith g V s T Rbar U → 0 < CU → CU ≤ Cm₀ →
          (∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ‖(U τ₁ x ν).1‖ ≤ CU ∧
            (U τ₁ x ν).2.support ⊆ Metric.ball 0 (Real.exp (CU * τ₁) * (R + M + Rbar + 1)) ∧
            stateDist (U τ₁ x ν) (U τ₂ x ν) ≤ CU * |τ₁ - τ₂|) →
          (∀ τ ∈ Icc 0 T, ‖(U τ x ν).1‖ ≤ Rg ∧ (U τ x ν).2.support ⊆ Metric.ball 0 Rg) ∧
          IntervalIntegrable (fun τ ↦ g (U τ x ν).1 (U τ x ν).2) volume 0 h ∧
          (∀ τ ∈ Ioc 0 h, stateDist (U τ x ν) (x, ν) ≤ CU * τ) := fun {U} {CU} hU hCU hle bU ↦ by
        have hRg : ∀ τ ∈ Icc 0 T, ‖(U τ x ν).1‖ ≤ Rg ∧ (U τ x ν).2.support ⊆ Metric.ball 0 Rg :=
          fun τ hτ ↦ ⟨(bU τ hτ τ hτ).1.trans (hle.trans (le_max_left _ _)),
            (bU τ hτ τ hτ).2.1.trans (Metric.ball_subset_ball ((exp_mul_radius_le hCU.le hτ.2).trans
              ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hT))
                (zero_le_one.trans (le_max_right _ _))).trans (le_max_right _ _))))⟩
        refine ⟨hRg, (lipschitzOnWith_of_norm_le (s := uIcc 0 h) (K := Lg * CU) (by positivity)
          fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
            rw [uIcc_of_le hh.1] at hτ₁ hτ₂
            have h1 : τ₁ ∈ Icc 0 T := ⟨hτ₁.1, hτ₁.2.trans hhT.2⟩
            have h2 : τ₂ ∈ Icc 0 T := ⟨hτ₂.1, hτ₂.2.trans hhT.2⟩
            exact ((hglip _ _ _ _ (sg_cf hU x hν h1) (sg_cf hU x hν h2) (hRg _ h1).1 (hRg _ h2).1
              (hRg _ h1).2 (hRg _ h2).2).trans (mul_le_mul_of_nonneg_left (bU _ h1 _ h2).2.2
              hLg.le)).trans_eq (by ring)).continuousOn.intervalIntegrable, fun τ hτ ↦ by
          simpa [stateDist, (isLipschitzSemigroupWith_iff.mp hU).1 x ν hν, abs_of_nonneg hτ.1.le]
            using (bU τ ⟨hτ.1.le, hτ.2.trans hhT.2⟩ 0 ⟨le_rfl, hT⟩).2.2⟩
      obtain ⟨hRgS, hintS, h1⟩ := hU_ode hS hCS (le_max_left _ _) fun τ₁ h₁ τ₂ h₂ ↦
        let b := hbdS _ _ _ _ hν hν hx hx hsupp hsupp (by linarith) τ₁ h₁ τ₂ h₂
        ⟨b.1, b.2.1, b.2.2.2⟩
      obtain ⟨hRgS', hintS', h2⟩ := hU_ode hS' hCS' (le_max_right _ _) fun τ₁ h₁ τ₂ h₂ ↦
        let b := hbdS' _ _ _ _ hν hν hx hx hsupp hsupp (by linarith) τ₁ h₁ τ₂ h₂
        ⟨b.1, b.2.1, b.2.2.2⟩
      rw [(isODEMDESolution_iff.mp (hS1.2.2.1 x ν hν)).2.1 h hhT,
        (isODEMDESolution_iff.mp (hS2.2.2.1 x ν hν)).2.1 h hhT, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hintS hintS']
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Lg * (CS + CS') * h)
        fun τ hτ ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hh.1]; ring)
      rw [uIoc_of_le hh.1] at hτ; have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans hhT.2⟩
      have := (sg_cf hS x hν hτT).isFiniteMeasure; have := (sg_cf hS' x hν hτT).isFiniteMeasure
      exact ((hglip _ _ _ _ (sg_cf hS x hν hτT) (sg_cf hS' x hν hτT) (hRgS _ hτT).1
        (hRgS' _ hτT).1 (hRgS _ hτT).2 (hRgS' _ hτT).2).trans (mul_le_mul_of_nonneg_left
        ((stateDist_triangle _ (x, ν) _).trans (by
          linarith [h1 τ hτ, stateDist_comm (x, ν) (S' τ x ν) ▸ h2 τ hτ,
            mul_le_mul_of_nonneg_left hτ.2 (by positivity : 0 ≤ CS + CS')] : _ ≤ (CS + CS') * h))
        hLg.le)).trans_eq (by ring)
    have hmde : gWassDist (S h x ν).2 (S' h x ν).2 ≤ Cm * h ^ 2 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpos := add_pos (Real.exp_pos (CS * T)) (Real.exp_pos (CS' * T))
      obtain ⟨νb, hνb_rat, hνb_supp, hνb_mass, hνb_close⟩ :=
        exists_isRationalDiscreteMeasure_close hν hR hsupp (div_pos hε hpos)
      have hνb_cf := hνb_rat.isCompactFiniteMeasure
      have := (sg_cf hS x hν hhT).isFiniteMeasure; have := (sg_cf hS x hνb_cf hhT).isFiniteMeasure
      have := (sg_cf hS' x hνb_cf hhT).isFiniteMeasure; have := (sg_cf hS' x hν hhT).isFiniteMeasure
      let eε := ε / (Real.exp (CS * T) + Real.exp (CS' * T))
      have hlip_of : ∀ {U : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)} {CU : ℝ},
          0 < CU → ‖(U h x ν).1 - (U h x νb).1‖ + gWassDist (U h x ν).2 (U h x νb).2 ≤
            Real.exp (CU * h) * (‖x - x‖ + gWassDist ν νb) →
          gWassDist (U h x ν).2 (U h x νb).2 ≤ Real.exp (CU * T) * eε := fun hCU hb ↦
        (by simpa using (le_add_of_nonneg_left (norm_nonneg _)).trans hb :
          gWassDist _ _ ≤ Real.exp (_ * h) * gWassDist ν νb).trans (mul_le_mul
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhT.2 hCU.le)) hνb_close.le
            (gWassDist_nonneg _ _) (Real.exp_pos _).le)
      linarith [hlip_of hCS (hbdS _ _ _ _ hν hνb_cf hx hx hsupp hνb_supp (by linarith) _ hhT _
          hhT).2.2.1,
        hlip_of hCS' (hbdS' _ _ _ _ hν hνb_cf hx hx hsupp hνb_supp (by linarith) _ hhT _ hhT).2.2.1,
        hdm x hx νb hνb_rat hνb_supp (by linarith [ENNReal.toReal_nonneg (a := νb univ)]) h hh,
        show Real.exp (CS * T) * eε + Real.exp (CS' * T) * eε = ε by
          simp only [eε]; field_simp [hpos.ne'],
        gWassDist_triangle continuous_edist.measurable (S h x ν).2 (S h x νb).2 (S' h x ν).2,
        gWassDist_triangle continuous_edist.measurable (S h x νb).2 (S' h x νb).2 (S' h x ν).2,
        gWassDist_comm continuous_edist.measurable (S' h x νb).2 (S' h x ν).2]
    simp only [stateDist]; linarith

/-! ### 5. Coupled Dirac germ uniqueness and Theorem 3.11 -/

/-- Compatibility of a coupled semigroup `S` with a coupled Dirac germ `γ`. -/
def IsCompatibleWithCoupledGerm (γ : CoupledDiracGerm g V s) (T : ℝ)
    (S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)) : Prop :=
  ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x₀ : Euc m, ‖x₀‖ ≤ M →
    ∀ μ : Measure (Euc n), IsRationalDiscreteMeasure μ → μ.support ⊆ Metric.ball 0 R →
      μ.real univ ≤ M → ∀ t ∈ Icc 0 T, t ≤ γ.horizon x₀ μ →
        gWassDist (S t x₀ μ).2 (γ.curve x₀ μ t).2 ≤ C * t ^ 2

theorem isCompatibleWithCoupledGerm_iff {γ : CoupledDiracGerm g V s} :
    IsCompatibleWithCoupledGerm γ T S ↔
      ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x₀ : Euc m, ‖x₀‖ ≤ M →
        ∀ μ : Measure (Euc n), IsRationalDiscreteMeasure μ → μ.support ⊆ Metric.ball 0 R →
          μ.real univ ≤ M → ∀ t ∈ Icc 0 T, t ≤ γ.horizon x₀ μ →
            gWassDist (S t x₀ μ).2 (γ.curve x₀ μ t).2 ≤ C * t ^ 2 := Iff.rfl

private theorem gWassDist_le_add_of_germ {μ₁ μ₂ ν : Measure (Euc n)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν] {C₁ C₂ h : ℝ}
    (h1 : gWassDist μ₁ ν ≤ C₁ * h ^ 2) (h2 : gWassDist μ₂ ν ≤ C₂ * h ^ 2) :
    gWassDist μ₁ μ₂ ≤ (C₁ + C₂) * h ^ 2 := by
  linarith [gWassDist_triangle continuous_edist.measurable μ₁ ν μ₂,
    gWassDist_comm continuous_edist.measurable ν μ₂]

/-- Uniqueness of coupled Lipschitz semigroups compatible with a `CoupledDiracGerm` (applicable to
general coupled ODE-MDE systems with nonzero source `s`). -/
theorem uniqueness_of_coupled_germ_compatible
    (hlip_g : ∀ R > (0 : ℝ), ∃ L > (0 : ℝ), ∀ x y : Euc m, ∀ μ ν : Measure (Euc n),
      IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν → ‖x‖ ≤ R → ‖y‖ ≤ R →
      μ.support ⊆ Metric.ball 0 R → ν.support ⊆ Metric.ball 0 R →
      ‖g x μ - g y ν‖ ≤ L * (‖x - y‖ + gWassDist μ ν)) (hT : 0 ≤ T) (γ : CoupledDiracGerm g V s)
    (hS : IsLipschitzSemigroupWith g V s T Rbar S) (hS' : IsLipschitzSemigroupWith g V s T Rbar S')
    (hcompatS : IsCompatibleWithCoupledGerm γ T S)
    (hcompatS' : IsCompatibleWithCoupledGerm γ T S') :
    ∀ t ∈ Icc 0 T, ∀ x₀ : Euc m, ∀ μ₀ : Measure (Euc n),
      IsCompactFiniteMeasure μ₀ → S t x₀ μ₀ = S' t x₀ μ₀ := by
  refine eq_of_discrete_measure_quadratic_close hlip_g hT hS hS' fun R hR M hM ↦ ?_
  obtain ⟨δ, hδ, hhor⟩ := γ.horizon_uniform_pos R hR M hM
  obtain ⟨C₁, hC₁, hc1⟩ := isCompatibleWithCoupledGerm_iff.mp hcompatS R hR M hM
  obtain ⟨C₂, hC₂, hc2⟩ := isCompatibleWithCoupledGerm_iff.mp hcompatS' R hR M hM
  refine ⟨C₁ + C₂, by positivity, δ, hδ, fun x hx ν hν hsupp hmass h hh ↦ ?_⟩
  have hT' : h ∈ Icc 0 T := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hhor' := (hh.2.trans (min_le_right _ _)).trans (hhor x hx ν hν hsupp hmass)
  have := (sg_cf hS x hν.isCompactFiniteMeasure hT').isFiniteMeasure
  have := (sg_cf hS' x hν.isCompactFiniteMeasure hT').isFiniteMeasure
  have := ((isODEMDESolution_iff.mp (γ.isSolution x ν hν)).2.2.2.1.choose_spec.2 h
    ⟨hh.1, hhor'⟩).1.isFiniteMeasure
  exact gWassDist_le_add_of_germ (hc1 x hx ν hν hsupp hmass h hT' hhor')
    (hc2 x hx ν hν hsupp hmass h hT' hhor')

/-- Theorem 3.11 (uniqueness of a Lipschitz semigroup compatible with a Dirac germ `γ`), valid for
any source-support offset `Rbar`. -/
theorem theorem_3_11_uniqueness_literal (hA : ODEMDEAssumptionsLiteral g V s) (hT : 0 < T)
    (γ : DiracGerm V) (hS : IsLipschitzSemigroupWith g V s T Rbar S)
    (hS' : IsLipschitzSemigroupWith g V s T Rbar S') (hcompatS : IsCompatibleWithDiracGerm γ T S)
    (hcompatS' : IsCompatibleWithDiracGerm γ T S') :
    ∀ t ∈ Icc 0 T, ∀ x₀ : Euc m, ∀ μ₀ : Measure (Euc n),
      IsCompactFiniteMeasure μ₀ → S t x₀ μ₀ = S' t x₀ μ₀ := by
  refine eq_of_discrete_measure_quadratic_close hA.lip_g hT.le hS hS' fun R hR M hM ↦ ?_
  obtain ⟨δ, hδ, hhor⟩ := γ.horizon_uniform_pos R hR
  obtain ⟨C₁, hC₁, hc1⟩ := isCompatibleWithDiracGerm_iff.mp hcompatS R hR M hM
  obtain ⟨C₂, hC₂, hc2⟩ := isCompatibleWithDiracGerm_iff.mp hcompatS' R hR M hM
  refine ⟨C₁ + C₂, by positivity, δ, hδ, fun x hx ν hν hsupp hmass h hh ↦ ?_⟩
  have hT' : h ∈ Icc 0 T := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hhor' := (hh.2.trans (min_le_right _ _)).trans (hhor ν hν hsupp)
  have := (sg_cf hS x hν.isCompactFiniteMeasure hT').isFiniteMeasure
  have := (sg_cf hS' x hν.isCompactFiniteMeasure hT').isFiniteMeasure
  have := ((isMDESolution_iff.mp (γ.isSolution ν hν)).2.1 h ⟨hh.1, hhor'⟩).1.isFiniteMeasure
  exact gWassDist_le_add_of_germ (hc1 x hx ν hν hsupp hmass h hT' hhor')
    (hc2 x hx ν hν hsupp hmass h hT' hhor')

/-- Specialization of Theorem 3.11 to literal Definition 3.3 (`Rbar = 0`). -/
theorem theorem_3_11_uniqueness_literal_zero (hA : ODEMDEAssumptionsLiteral g V s) (hT : 0 < T)
    (γ : DiracGerm V) (hS : IsLipschitzSemigroupLiteral g V s T S)
    (hS' : IsLipschitzSemigroupLiteral g V s T S') (hcompatS : IsCompatibleWithDiracGerm γ T S)
    (hcompatS' : IsCompatibleWithDiracGerm γ T S') : ∀ t ∈ Icc 0 T, ∀ x₀ : Euc m,
      ∀ μ₀ : Measure (Euc n), IsCompactFiniteMeasure μ₀ → S t x₀ μ₀ = S' t x₀ μ₀ :=
  theorem_3_11_uniqueness_literal hA hT γ (isLipschitzSemigroupLiteral_iff.mp hS)
    (isLipschitzSemigroupLiteral_iff.mp hS') hcompatS hcompatS'

end Semigroup
end
end Papers.arxiv_2203_14515

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2209_02108.WeakSolutions
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Very Weak Solutions (Base Infrastructure) for the 1D Degenerate Wave Equation

This module formalizes the base infrastructure for very weak solutions (solutions by
transposition) of `u_{tt} - (x^\alpha u_x)_x = g` on `(0, T) × (0, 1)` (`arXiv:2209.02108`):
- The Volterra time-integration operator on `L^1(0, T; L^2(0, 1))`.
- Test functions on `Q = (0, T) × (0, 1)`, Definition 3 (`IsVeryWeakSolution`), and uniqueness of
  very weak solutions (`isVeryWeakSolution_unique_ae`, `isVeryWeakSolution_unique_continuousOn`).
- The skew-symmetric operator `B` on `Y = L^2(0, 1) × H^{-1}_\alpha` and m-dissipativity of `-B`.
- The single time-integration lifting `Φ`, canonical very weak solution `(veryWeakSol,
  veryWeakSolDeriv)`, continuity, initial values, linearity, and `C^1([0, T]; H^{-1}_\alpha)`
  differentiability (`veryWeakSol_hasDerivWithinAt`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped Distributions ENNReal InnerProductSpace ContDiff

/-! ### Private Measure, Continuity, and Calculus Helpers -/

private lemma isFiniteMeasure_timeIoo (T : ℝ) : IsFiniteMeasure (volume.restrict (timeIoo T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_unitIoo : IsFiniteMeasure (volume.restrict unitIoo) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma memLp_two_of_continuousOn {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 T)) :
    MemLp g 2 (volume.restrict (timeIoo T)) := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound
    ((hg.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Set.Ioo_subset_Icc_self ht)

private lemma hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g t) (Set.Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hg t ht) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with x hx_ball hx_mem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))]
  by_cases hxt : x = t
  · subst hxt; simp [hε]
  · have hpos : 0 < ‖x - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxt)
    have h0t : IntervalIntegrable g volume 0 t :=
      (hg.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have htx : IntervalIntegrable g volume t x := by
      rcases le_total t x with hle | hle
      · exact (hg.mono (Set.Icc_subset_Icc ht.1 hx_mem.2)).intervalIntegrable_of_Icc hle
      · exact ((hg.mono (Set.Icc_subset_Icc hx_mem.1 ht.2)).intervalIntegrable_of_Icc hle).symm
    have hdiff : (∫ s in (0 : ℝ)..x, g s) - (∫ s in (0 : ℝ)..t, g s) - (x - t) • g t =
        ∫ s in t..x, (g s - g t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals h0t htx, add_sub_cancel_left,
        ← intervalIntegral.integral_const (a := t) (b := x) (c := g t),
        intervalIntegral.integral_sub htx intervalIntegrable_const]
    have hbound : ‖∫ s in t..x, (g s - g t)‖ ≤ (ε / 2) * |x - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have hs_Icc : s ∈ Set.Icc 0 T := by
        rcases le_total t x with hle | hle
        · rw [Set.uIoc_of_le hle] at hs; exact ⟨ht.1.trans hs.1.le, hs.2.trans hx_mem.2⟩
        · rw [Set.uIoc_of_ge hle] at hs; exact ⟨hx_mem.1.trans hs.1.le, hs.2.trans ht.2⟩
      have hs_dist : dist s t < δ := by
        rw [Metric.mem_ball, Real.dist_eq] at hx_ball; rw [Real.dist_eq]
        rcases le_total t x with hle | hle
        · rw [Set.uIoc_of_le hle] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hx_ball; linarith [hs.2]
        · rw [Set.uIoc_of_ge hle] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hx_ball; linarith [hs.1]
      exact (dist_eq_norm (g s) (g t) ▸ hδ_ball hs_Icc hs_dist).le
    rw [hdiff]
    calc ‖x - t‖⁻¹ * ‖∫ s in t..x, (g s - g t)‖
        ≤ ‖x - t‖⁻¹ * ((ε / 2) * |x - t|) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
      _ = ε / 2 := by rw [Real.norm_eq_abs]; field_simp [hpos.ne']
      _ < ε := half_lt_self hε

/-- Continuity of an `L^2(0, 1)`-valued curve represented a.e. by a jointly continuous kernel. -/
theorem continuous_toLp_of_continuous_prod {G : ℝ → ℝ → ℝ}
    (hG : Continuous (Function.uncurry G)) {f : ℝ → L2Unit}
    (hf : ∀ t, (f t : ℝ → ℝ) =ᵐ[volume.restrict unitIoo] G t) :
    Continuous f := by
  have _ : IsFiniteMeasure (volume.restrict unitIoo) := isFiniteMeasure_unitIoo
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  let K : Set (ℝ × ℝ) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG.continuousOn)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun t ht => ?_⟩
  have ht_dist : dist t t₀ < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_Icc : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
    have h1 : dist t t₀ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    rw [Real.dist_eq, abs_lt] at h1; exact ⟨by linarith, by linarith⟩
  have hsq : ‖f t - f t₀‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : ∀ᵐ x ∂volume.restrict unitIoo,
        ⟪(f t - f t₀ : L2Unit) x, (f t - f t₀ : L2Unit) x⟫_ℝ = (G t x - G t₀ x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (f t) (f t₀), hf t, hf t₀] with x hsub h1 h2
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, h1, h2, sq]
    rw [integral_congr_ae hae]
    have hle : ∫ x in unitIoo, (G t x - G t₀ x) ^ 2 ≤ ∫ _ in unitIoo, (ε / 2) ^ 2 := by
      refine integral_mono_ae ((L2.integrable_inner (f t - f t₀) (f t - f t₀)).congr hae)
        (integrableOn_const (by rw [Real.volume_Ioo]; simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hdist : dist (t, x) (t₀, x) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact ht_dist
      have hpt : |G t x - G t₀ x| < ε / 2 := by
        simpa [Real.dist_eq] using hδ₁_spec (t, x) ⟨ht_Icc, ⟨hx.1.le, hx.2.le⟩⟩
          (t₀, x) ⟨⟨by linarith, by linarith⟩, ⟨hx.1.le, hx.2.le⟩⟩ hdist
      calc (G t x - G t₀ x) ^ 2 = |G t x - G t₀ x| ^ 2 := (sq_abs _).symm
        _ ≤ (ε / 2) ^ 2 := by nlinarith [abs_nonneg (G t x - G t₀ x)]
    refine le_trans hle ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_mul]
  rw [dist_eq_norm]
  linarith [le_of_sq_le_sq hsq (half_pos hε).le]

/-- Uniform classical-data approximation on `[0, T]` with quantitative error sequence `δ n → 0`. -/
theorem exists_classical_approx_unif {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    ∃ (d : ℕ → ClassicalWaveData α hα0 hα2 T) (δ : ℕ → ℝ),
      Tendsto (fun n => (d n).f) atTop (𝓝 f) ∧
      Tendsto (fun n => (d n).u₀) atTop (𝓝 u₀) ∧
      Tendsto (fun n => (d n).u₁) atTop (𝓝 u₁) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ n, 0 ≤ δ n) ∧
      (∀ n, ∀ s ∈ Set.Icc 0 T,
        ‖weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - weakSolDeriv hα0 hα2 f u₀ u₁ s‖ ≤ δ n ∧
        ‖(weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - weakSol hα0 hα2 f u₀ u₁ s).wDeriv‖ ≤
          δ n) := by
  obtain ⟨d, hfd, hu₀d, hu₁d⟩ := exists_classicalWaveData_approx hα0 hα2 hT f u₀ u₁
  let δ : ℕ → ℝ := fun n =>
    ‖(WithLp.toLp 2 (⟨(d n).u₀ - u₀⟩, (d n).u₁ - u₁) : WaveState α hα0 hα2)‖ + ‖(d n).f - f‖
  refine ⟨d, δ, hfd, hu₀d, hu₁d, ?_, fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  · have h1 : Tendsto (fun n => (d n).u₀ - u₀) atTop (𝓝 0) := by
      simpa [sub_self] using hu₀d.sub (tendsto_const_nhds (x := u₀))
    have h2 : Tendsto (fun n => (d n).u₁ - u₁) atTop (𝓝 0) := by
      simpa [sub_self] using hu₁d.sub (tendsto_const_nhds (x := u₁))
    have h3 : Tendsto (fun n => (d n).f - f) atTop (𝓝 0) := by
      simpa [sub_self] using hfd.sub (tendsto_const_nhds (x := f))
    have hmk : Continuous (fun p : WeightedH1 α × L2Unit =>
        (WithLp.toLp 2 (⟨p.1⟩, p.2) : WaveState α hα0 hα2)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).symm.continuous.comp
        ((EnergyH1.toWeightedH1CLE.symm.continuous.comp continuous_fst).prodMk
          continuous_snd)).congr fun p => by simp [EnergyH1.toWeightedH1CLE_symm_apply]
    have hstate : Tendsto
        (fun n => (WithLp.toLp 2 (⟨(d n).u₀ - u₀⟩, (d n).u₁ - u₁) : WaveState α hα0 hα2))
        atTop (𝓝 0) := by
      have h0 : (WithLp.toLp 2 (⟨(0 : WeightedH1 α)⟩, (0 : L2Unit)) : WaveState α hα0 hα2) = 0 :=
        rfl
      simpa only [Function.comp_def, h0] using hmk.continuousAt.tendsto.comp (h1.prodMk_nhds h2)
    simpa [δ] using hstate.norm.add h3.norm
  · intro n s hs
    set dU := waveDuhamel hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - waveDuhamel hα0 hα2 f u₀ u₁ s
    have hle : ‖dU‖ ≤ δ n := by
      have h := norm_waveDuhamel_le hα0 hα2 ((d n).f - f) ((d n).u₀ - u₀) ((d n).u₁ - u₁) hs.1 hs.2
      rwa [waveDuhamel_sub hα0 hα2 (d n).f f (d n).u₀ u₀ (d n).u₁ u₁ hs.2] at h
    have hfst : ‖WithLp.fst dU‖ =
        ‖(weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - weakSol hα0 hα2 f u₀ u₁ s).wDeriv‖ := by
      rw [EnergyH1.norm_eq]
      have h : (WithLp.fst dU).toH1 =
          weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - weakSol hα0 hα2 f u₀ u₁ s := by
        simp only [dU, waveDuhamel_eq_mk_weakSol]; rfl
      rw [h]
    have hsnd : ‖WithLp.snd dU‖ =
        ‖weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - weakSolDeriv hα0 hα2 f u₀ u₁ s‖ := by
      have h : WithLp.snd dU =
          weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - weakSolDeriv hα0 hα2 f u₀ u₁ s := by
        simp only [dU, waveDuhamel_eq_mk_weakSol]; rfl
      rw [h]
    have hsq :
        ‖(weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - weakSol hα0 hα2 f u₀ u₁ s).wDeriv‖ ^ 2 +
        ‖weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s - weakSolDeriv hα0 hα2 f u₀ u₁ s‖ ^ 2 =
        ‖dU‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd]
    have hδ0 : 0 ≤ δ n := add_nonneg (norm_nonneg _) (norm_nonneg _)
    refine ⟨le_of_sq_le_sq ?_ hδ0, le_of_sq_le_sq ?_ hδ0⟩
    · nlinarith [sq_nonneg ‖(weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s -
        weakSol hα0 hα2 f u₀ u₁ s).wDeriv‖, norm_nonneg dU]
    · nlinarith [sq_nonneg ‖weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s -
        weakSolDeriv hα0 hα2 f u₀ u₁ s‖, norm_nonneg dU]

/-! ### Section 1: Volterra Time-Integration Operator on `L^1(0, T; L^2(0, 1))` -/

/-- Pointwise Volterra time-integration operator `(V g)(t) = ∫_0^t g(s) ds` in `L^2(0, 1)`. -/
def volterraFun {T : ℝ} (g : L1L2Space T) (t : ℝ) : L2Unit :=
  ∫ s in (0 : ℝ)..t, g s

theorem volterraFun_def {T : ℝ} (g : L1L2Space T) (t : ℝ) :
    volterraFun g t = ∫ s in (0 : ℝ)..t, g s := by rfl

@[simp]
theorem volterraFun_zero {T : ℝ} (g : L1L2Space T) : volterraFun g 0 = 0 :=
  intervalIntegral.integral_same

theorem continuousOn_volterraFun {T : ℝ} (hT : 0 < T) (g : L1L2Space T) :
    ContinuousOn (volterraFun g) (Set.Icc 0 T) := by
  have hint : IntegrableOn (g : ℝ → L2Unit) (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioo]
    exact (Lp.memLp g).integrable le_rfl
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rwa [Set.uIcc_of_le hT.le] at hc

theorem norm_volterraFun_le {T : ℝ} (g : L1L2Space T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖volterraFun g t‖ ≤ ‖g‖ := by
  rw [volterraFun_def, intervalIntegral.integral_of_le ht.1]
  have hint : IntegrableOn (fun s => ‖g s‖) (timeIoo T) volume :=
    ((Lp.memLp g).integrable le_rfl).norm
  calc ‖∫ s in Set.Ioc 0 t, g s‖
      ≤ ∫ s in Set.Ioc 0 t, ‖g s‖ := norm_integral_le_integral_norm _
    _ = ∫ s in Set.Ioo 0 t, ‖g s‖ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    _ ≤ ∫ s in timeIoo T, ‖g s‖ :=
        setIntegral_mono_set hint (ae_of_all _ fun _ => norm_nonneg _)
          (Eventually.of_forall (Set.Ioo_subset_Ioo_right ht.2))
    _ = ‖g‖ := (L1.norm_eq_integral_norm g).symm

theorem volterraFun_add {T : ℝ} (g₁ g₂ : L1L2Space T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    volterraFun (g₁ + g₂) t = volterraFun g₁ t + volterraFun g₂ t := by
  rw [volterraFun_def, volterraFun_def, volterraFun_def,
    intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub : Set.Ioo 0 t ⊆ timeIoo T := Set.Ioo_subset_Ioo_right ht.2
  have hg₁ : IntegrableOn (g₁ : ℝ → L2Unit) (timeIoo T) volume := (Lp.memLp g₁).integrable le_rfl
  have hg₂ : IntegrableOn (g₂ : ℝ → L2Unit) (timeIoo T) volume := (Lp.memLp g₂).integrable le_rfl
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add g₁ g₂))]
  exact integral_add (hg₁.mono_set hsub) (hg₂.mono_set hsub)

theorem volterraFun_smul {T : ℝ} (c : ℝ) (g : L1L2Space T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    volterraFun (c • g) t = c • volterraFun g t := by
  rw [volterraFun_def, volterraFun_def, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rw [integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) (Lp.coeFn_smul c g))]
  exact integral_smul c _

private lemma volterraFun_memLp_one {T : ℝ} (hT : 0 < T) (g : L1L2Space T) :
    MemLp (volterraFun g) 1 (volume.restrict (timeIoo T)) := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
  refine MemLp.of_bound
    (((continuousOn_volterraFun hT g).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) ‖g‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_volterraFun_le g (Set.Ioo_subset_Icc_self ht)

private lemma norm_toLp_volterraFun_le {T : ℝ} (hT : 0 < T) (g : L1L2Space T) :
    ‖(volterraFun_memLp_one hT g).toLp (volterraFun g)‖ ≤ T * ‖g‖ := by
  rw [L1.norm_eq_integral_norm]
  have hae : ∀ᵐ t ∂volume.restrict (timeIoo T),
      ‖((volterraFun_memLp_one hT g).toLp (volterraFun g) : L1L2Space T) t‖ =
        ‖volterraFun g t‖ := by
    filter_upwards [(volterraFun_memLp_one hT g).coeFn_toLp] with t ht; rw [ht]
  rw [integral_congr_ae hae]
  have hle : ∫ t in timeIoo T, ‖volterraFun g t‖ ≤ ∫ _ in timeIoo T, ‖g‖ := by
    refine integral_mono_ae ((volterraFun_memLp_one hT g).integrable le_rfl).norm
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact norm_volterraFun_le g (Set.Ioo_subset_Icc_self ht)
  refine le_trans hle ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hT.le]

/-- Continuous linear Volterra operator `L^1(0, T; L^2(0, 1)) →L[ℝ] L^1(0, T; L^2(0, 1))`. -/
def volterraL1L2L (T : ℝ) (hT : 0 < T) : L1L2Space T →L[ℝ] L1L2Space T := by
  let L : L1L2Space T →ₗ[ℝ] L1L2Space T :=
    { toFun := fun g => (volterraFun_memLp_one hT g).toLp (volterraFun g)
      map_add' := fun g₁ g₂ => by
        refine Lp.ext ?_
        filter_upwards [(volterraFun_memLp_one hT (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((volterraFun_memLp_one hT g₁).toLp (volterraFun g₁))
            ((volterraFun_memLp_one hT g₂).toLp (volterraFun g₂)),
          (volterraFun_memLp_one hT g₁).coeFn_toLp,
          (volterraFun_memLp_one hT g₂).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t h1 hadd h2 h3 ht
        rw [h1, hadd, Pi.add_apply, h2, h3]
        exact volterraFun_add g₁ g₂ (Set.Ioo_subset_Icc_self ht)
      map_smul' := fun c g => by
        refine Lp.ext ?_
        filter_upwards [(volterraFun_memLp_one hT (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((volterraFun_memLp_one hT g).toLp (volterraFun g)),
          (volterraFun_memLp_one hT g).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t h1 hsmul h2 ht
        rw [h1, RingHom.id_apply, hsmul, Pi.smul_apply, h2]
        exact volterraFun_smul c g (Set.Ioo_subset_Icc_self ht) }
  exact L.mkContinuous T (norm_toLp_volterraFun_le hT)

theorem volterraL1L2L_ae {T : ℝ} (hT : 0 < T) (g : L1L2Space T) :
    ∀ᵐ t ∂volume.restrict (timeIoo T), volterraL1L2L T hT g t = volterraFun g t :=
  (volterraFun_memLp_one hT g).coeFn_toLp

theorem norm_volterraL1L2L_le {T : ℝ} (hT : 0 < T) (g : L1L2Space T) :
    ‖volterraL1L2L T hT g‖ ≤ T * ‖g‖ :=
  norm_toLp_volterraFun_le hT g

theorem volterraFun_volterraL1L2L {T : ℝ} (hT : 0 < T) (g : L1L2Space T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    volterraFun (volterraL1L2L T hT g) t = ∫ s in (0 : ℝ)..t, volterraFun g s := by
  rw [volterraFun_def, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) (volterraL1L2L_ae hT g))

/-! ### Section 2: Test Functions on `Q = (0, T) × (0, 1)` and Definition 3 -/

private lemma testFunSlice_memLp {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) :
    MemLp (fun x : ℝ => F (t, x)) 2 (volume.restrict unitIoo) := by
  have _ : IsFiniteMeasure (volume.restrict unitIoo) := isFiniteMeasure_unitIoo
  have hc : ContinuousOn (fun x : ℝ => F (t, x)) (Set.Icc 0 1) :=
    (F.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine MemLp.of_bound
    ((hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

/-- Spatial slice `x ↦ F (t, x)` in `L^2(0, 1)` for a test function `F ∈ 𝓓(Q)`. -/
def testFunSlice {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) : L2Unit :=
  (testFunSlice_memLp F t).toLp (fun x => F (t, x))

theorem testFunSlice_ae {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) :
    ∀ᵐ x ∂volume.restrict unitIoo, testFunSlice F t x = F (t, x) :=
  (testFunSlice_memLp F t).coeFn_toLp

theorem continuous_testFunSlice {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) :
    Continuous (testFunSlice F) :=
  continuous_toLp_of_continuous_prod (G := fun t x => F (t, x)) F.continuous
    (fun t => testFunSlice_ae F t)

private lemma testFunSlice_memLp_one {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) :
    MemLp (testFunSlice F) 1 (volume.restrict (timeIoo T)) :=
  (memLp_two_of_continuousOn (continuous_testFunSlice F).continuousOn).mono_exponent one_le_two

/-- Embed a test function `F ∈ 𝓓(Q)` into `L^1(0, T; L^2(0, 1))`. -/
def testFunToL1L2 {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) : L1L2Space T :=
  (testFunSlice_memLp_one F).toLp (testFunSlice F)

theorem testFunToL1L2_ae {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) :
    ∀ᵐ t ∂volume.restrict (timeIoo T), testFunToL1L2 F t = testFunSlice F t :=
  (testFunSlice_memLp_one F).coeFn_toLp

/-- Backward weak solution `θ(t)` solving `θ_{tt} - (x^\alpha θ_x)_x = F` with vanishing
terminal data `θ(T) = 0, θ_t(T) = 0` (`arXiv:2209.02108`, Definition 3, lines 455-467). -/
def transpositionTestSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) : WeightedH1 α :=
  weakSol hα0 hα2 (timeReverseL1 T (testFunToL1L2 F)) 0 0 (T - t)

/-- Time derivative `θ_t(t)` of the backward test solution `transpositionTestSol`. -/
def transpositionTestSolDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) : L2Unit :=
  -weakSolDeriv hα0 hα2 (timeReverseL1 T (testFunToL1L2 F)) 0 0 (T - t)

theorem transpositionTestSol_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) :
    transpositionTestSol hα0 hα2 F t =
      weakSol hα0 hα2 (timeReverseL1 T (testFunToL1L2 F)) 0 0 (T - t) := by rfl

theorem transpositionTestSolDeriv_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) :
    transpositionTestSolDeriv hα0 hα2 F t =
      -weakSolDeriv hα0 hα2 (timeReverseL1 T (testFunToL1L2 F)) 0 0 (T - t) := by rfl

theorem transpositionTestSol_isWeakSolution {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (F : 𝓓(OpenCylinder T, ℝ)) :
    IsWeakSolution hα0 hα2 (timeReverseL1 T (testFunToL1L2 F)) 0 0
      (fun s => transpositionTestSol hα0 hα2 F (T - s))
      (fun s => -transpositionTestSolDeriv hα0 hα2 F (T - s)) := by
  simpa only [transpositionTestSol_def, transpositionTestSolDeriv_def, sub_sub_cancel, neg_neg]
    using weakSol_isWeakSolution hα0 hα2 hT (timeReverseL1 T (testFunToL1L2 F)) 0 0

/-- Definition 3 (`\label{trans}`, `arXiv:2209.02108`, lines 449-469): very weak solution
(solution by transposition) in `L^\infty(0, T; L^2(0, 1))`. -/
def IsVeryWeakSolution {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (z : ℝ → L2Unit) : Prop :=
  MemLp z ∞ (volume.restrict (timeIoo T)) ∧
  ∀ F : 𝓓(OpenCylinder T, ℝ),
    ∫ t in timeIoo T, ⟪z t, testFunSlice F t⟫_ℝ =
      -⟪z₀, transpositionTestSolDeriv hα0 hα2 F 0⟫_ℝ +
      z₁.pair (transpositionTestSol hα0 hα2 F 0) +
      ∫ t in timeIoo T, ⟪g t, (transpositionTestSol hα0 hα2 F t).val⟫_ℝ

theorem isVeryWeakSolution_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (z : ℝ → L2Unit) :
    IsVeryWeakSolution hα0 hα2 g z₀ z₁ z =
      (MemLp z ∞ (volume.restrict (timeIoo T)) ∧
        ∀ F : 𝓓(OpenCylinder T, ℝ),
          ∫ t in timeIoo T, ⟪z t, testFunSlice F t⟫_ℝ =
            -⟪z₀, transpositionTestSolDeriv hα0 hα2 F 0⟫_ℝ +
            z₁.pair (transpositionTestSol hα0 hα2 F 0) +
            ∫ t in timeIoo T, ⟪g t, (transpositionTestSol hα0 hα2 F t).val⟫_ℝ) := by
  rw [IsVeryWeakSolution]

@[simp]
theorem isVeryWeakSolution_iff {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} {T : ℝ}
    {g : L1L2Space T} {z₀ : L2Unit} {z₁ : WeightedHNeg1 α hα0 hα2} {z : ℝ → L2Unit} :
    IsVeryWeakSolution hα0 hα2 g z₀ z₁ z ↔
      MemLp z ∞ (volume.restrict (timeIoo T)) ∧
      ∀ F : 𝓓(OpenCylinder T, ℝ),
        ∫ t in timeIoo T, ⟪z t, testFunSlice F t⟫_ℝ =
          -⟪z₀, transpositionTestSolDeriv hα0 hα2 F 0⟫_ℝ +
          z₁.pair (transpositionTestSol hα0 hα2 F 0) +
          ∫ t in timeIoo T, ⟪g t, (transpositionTestSol hα0 hα2 F t).val⟫_ℝ :=
  Iff.rfl

private def prodTestFun {T : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ timeIoo T)
    (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ unitIoo) :
    𝓓(OpenCylinder T, ℝ) where
  toFun p := φ p.1 * ψ p.2
  contDiff' := (hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (hφ_supp.prod hψ_supp) ?_
    rintro ⟨t, x⟩ hne
    exact ⟨subset_tsupport φ (left_ne_zero_of_mul hne),
      subset_tsupport ψ (right_ne_zero_of_mul hne)⟩
  tsupport_subset' := by
    refine (closure_minimal ?_ (hφ_supp.isClosed.prod hψ_supp.isClosed)).trans
      (Set.prod_mono hφ_sub hψ_sub)
    rintro ⟨t, x⟩ hne
    exact ⟨subset_tsupport φ (left_ne_zero_of_mul hne),
      subset_tsupport ψ (right_ne_zero_of_mul hne)⟩

/-- Uniqueness of very weak solutions almost everywhere on `(0, T)`. -/
theorem isVeryWeakSolution_unique_ae {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} {T : ℝ}
    {g : L1L2Space T} {z₀ : L2Unit} {z₁ : WeightedHNeg1 α hα0 hα2}
    {z₁' z₂' : ℝ → L2Unit}
    (hz₁ : IsVeryWeakSolution hα0 hα2 g z₀ z₁ z₁')
    (hz₂ : IsVeryWeakSolution hα0 hα2 g z₀ z₁ z₂') :
    z₁' =ᵐ[volume.restrict (timeIoo T)] z₂' := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
  have _ : IsFiniteMeasure (volume.restrict unitIoo) := isFiniteMeasure_unitIoo
  let w : ℝ → L2Unit := fun t => z₁' t - z₂' t
  have hw_int : IntegrableOn w (timeIoo T) volume := (hz₁.1.sub hz₂.1).integrable le_top
  have hw_orth : ∀ F : 𝓓(OpenCylinder T, ℝ), ∫ t in timeIoo T, ⟪w t, testFunSlice F t⟫_ℝ = 0 := by
    intro F
    have hF2 := memLp_two_of_continuousOn (continuous_testFunSlice F).continuousOn (T := T)
    have hint_of : ∀ {z : ℝ → L2Unit}, MemLp z ∞ (volume.restrict (timeIoo T)) →
        IntegrableOn (fun t => ⟪z t, testFunSlice F t⟫_ℝ) (timeIoo T) volume := fun {z} hz =>
      ((hz.mono_exponent (p := 2) le_top).norm.integrable_mul hF2.norm).mono'
        ((hz.mono_exponent (p := 2) le_top).aestronglyMeasurable.inner hF2.aestronglyMeasurable)
        (ae_of_all _ fun _ => abs_real_inner_le_norm _ _)
    have hsub : ∫ t in timeIoo T, ⟪w t, testFunSlice F t⟫_ℝ =
        (∫ t in timeIoo T, ⟪z₁' t, testFunSlice F t⟫_ℝ) -
          ∫ t in timeIoo T, ⟪z₂' t, testFunSlice F t⟫_ℝ := by
      rw [← integral_sub (hint_of hz₁.1) (hint_of hz₂.1)]
      exact integral_congr_ae (ae_of_all _ fun _ => inner_sub_left _ _ _)
    rw [hsub, hz₁.2 F, hz₂.2 F, sub_self]
  have hae0 : ∀ᵐ t ∂volume, t ∈ timeIoo T → w t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_int.locallyIntegrableOn ?_
    intro φ hφ hφ_supp hφ_sub
    have heq_int : ∫ t, φ t • w t = ∫ t in timeIoo T, φ t • w t := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases ht : t ∈ timeIoo T
      · simp [ht]
      · simp [ht, image_eq_zero_of_notMem_tsupport fun hmem => ht (hφ_sub hmem)]
    rw [heq_int]
    set v : L2Unit := ∫ t in timeIoo T, φ t • w t
    have hv_int : IntegrableOn (v : ℝ → ℝ) unitIoo volume := (Lp.memLp v).integrable one_le_two
    have hv_ae : ∀ᵐ x ∂volume, x ∈ unitIoo → v x = 0 := by
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hv_int.locallyIntegrableOn ?_
      intro ψ hψ hψ_supp hψ_sub
      let F := prodTestFun hφ hφ_supp hφ_sub hψ hψ_supp hψ_sub
      have hψ_mem : MemLp ψ 2 (volume.restrict unitIoo) := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          hψ.continuous.continuousOn (s := Set.Icc 0 1)
        refine MemLp.of_bound
          (hψ.continuous.continuousOn.aestronglyMeasurable measurableSet_Ioo) C ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hC x (Set.Ioo_subset_Icc_self hx)
      let ψLp : L2Unit := hψ_mem.toLp ψ
      have hslice : ∀ t, testFunSlice F t = φ t • ψLp := fun t => by
        refine Lp.ext ?_
        filter_upwards [testFunSlice_ae F t, Lp.coeFn_smul (φ t) ψLp, hψ_mem.coeFn_toLp]
          with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl
      have hint_φw : IntegrableOn (fun t => φ t • w t) (timeIoo T) volume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          hφ.continuous.continuousOn (s := Set.Icc 0 T)
        refine (hw_int.norm.const_mul C).mono'
          ((hφ.continuous.continuousOn.aestronglyMeasurable measurableSet_Ioo).smul
            hw_int.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _)
      have hinner_v : ∫ x, ψ x • v x = ⟪v, ψLp⟫_ℝ := by
        have h1 : ∫ x, ψ x • v x = ∫ x in unitIoo, ψ x * v x := by
          rw [← integral_indicator measurableSet_Ioo]
          congr 1; ext x
          by_cases hx : x ∈ unitIoo
          · simp [hx]
          · simp [hx, image_eq_zero_of_notMem_tsupport fun hmem => hx (hψ_sub hmem)]
        rw [h1, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_mem.coeFn_toLp] with x hx
        change ψ x * v x = ⟪v x, ψLp x⟫_ℝ
        rw [RCLike.inner_apply, conj_trivial, hx]
      rw [hinner_v, real_inner_comm]
      have hcomm := (innerSL ℝ ψLp).integral_comp_comm hint_φw
      simp only [innerSL_apply_apply] at hcomm
      rw [← hcomm]
      have heq_in : ∫ t in timeIoo T, ⟪ψLp, φ t • w t⟫_ℝ =
          ∫ t in timeIoo T, ⟪w t, testFunSlice F t⟫_ℝ :=
        setIntegral_congr_fun measurableSet_Ioo fun t _ => by
          rw [hslice t, inner_smul_right, inner_smul_right, real_inner_comm]
      rw [heq_in, hw_orth F]
    refine Lp.ext ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 hv_ae,
      Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)] with x hx hz
    exact hx.trans hz.symm
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 hae0] with t ht
  exact sub_eq_zero.mp ht

/-- Uniqueness of continuous very weak solutions on `[0, T]`. -/
theorem isVeryWeakSolution_unique_continuousOn {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {T : ℝ} (hT : 0 < T) {g : L1L2Space T} {z₀ : L2Unit} {z₁ : WeightedHNeg1 α hα0 hα2}
    {z₁' z₂' : ℝ → L2Unit}
    (hz₁ : IsVeryWeakSolution hα0 hα2 g z₀ z₁ z₁')
    (hz₂ : IsVeryWeakSolution hα0 hα2 g z₀ z₁ z₂')
    (hc₁ : ContinuousOn z₁' (Set.Icc 0 T)) (hc₂ : ContinuousOn z₂' (Set.Icc 0 T)) :
    Set.EqOn z₁' z₂' (Set.Icc 0 T) := by
  have hae := isVeryWeakSolution_unique_ae hz₁ hz₂
  have hIoo : Set.EqOn z₁' z₂' (timeIoo T) := by
    intro t ht
    by_contra hne
    have hopen : IsOpen { s ∈ timeIoo T | z₁' s - z₂' s ≠ 0 } :=
      ((hc₁.sub hc₂).mono Set.Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_ne
    have hpos : 0 < volume { s ∈ timeIoo T | z₁' s - z₂' s ≠ 0 } :=
      hopen.measure_pos volume ⟨t, ht, sub_ne_zero.mpr hne⟩
    have hzero : volume { s | s ∈ timeIoo T ∧ z₁' s ≠ z₂' s } = 0 := by
      have h1 := (ae_restrict_iff' measurableSet_Ioo).1 hae
      rw [ae_iff] at h1
      convert h1 using 2; ext s; simp only [Set.mem_ofPred_eq]; tauto
    have hsub : { s ∈ timeIoo T | z₁' s - z₂' s ≠ 0 } ⊆ { s | s ∈ timeIoo T ∧ z₁' s ≠ z₂' s } :=
      fun _ ⟨h1, h2⟩ => ⟨h1, sub_ne_zero.mp h2⟩
    exact hpos.ne' (measure_mono_null hsub hzero)
  exact Set.EqOn.of_subset_closure hIoo hc₁ hc₂ Set.Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])

/-! ### Section 3: Operator `B` on `Y = L^2(0, 1) × H^{-1}_\alpha` and Very Weak Solution -/

/-- The very weak phase space `Y = L^2(0, 1) × H^{-1}_\alpha` (`arXiv:2209.02108`, line 561). -/
abbrev VeryWeakState (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) : Type :=
  WithLp 2 (L2Unit × WeightedHNeg1 α hα0 hα2)

/-- The elliptic dual operator `u ↦ -(x^\alpha u_x)_x ∈ H^{-1}_\alpha` defined by
`⟨-(x^\alpha u_x)_x, v⟩ = ∫_0^1 x^\alpha u_x v_x dx` (`arXiv:2209.02108`, line 560). -/
def negEllipticDual {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : WeightedH1 α) :
    WeightedHNeg1 α hα0 hα2 :=
  ⟨energyBilin α u⟩

@[simp]
theorem toDual_negEllipticDual {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (u : WeightedH1 α) : (negEllipticDual hα0 hα2 u).toDual = energyBilin α u := by
  rfl

theorem pair_negEllipticDual {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (u v : WeightedH1 α) : (negEllipticDual hα0 hα2 u).pair v = energyBilin α u v := by
  rw [WeightedHNeg1.pair_apply, toDual_negEllipticDual]

@[simp]
theorem rieszRep_negEllipticDual {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (u : WeightedH1 α) :
    (negEllipticDual hα0 hα2 u).rieszRep = u := by
  have h : negEllipticDual hα0 hα2 u =
      (WeightedHNeg1.toEnergyH1LI (α := α) (hα0 := hα0) (hα2 := hα2)).symm ⟨u⟩ := by
    rw [WeightedHNeg1.toEnergyH1LI_symm_apply]; rfl
  rw [← WeightedHNeg1.toEnergyH1LI_apply, h, LinearIsometryEquiv.apply_symm_apply]

theorem norm_negEllipticDual {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (u : WeightedH1 α) :
    ‖negEllipticDual hα0 hα2 u‖ = ‖u.wDeriv‖ := by
  rw [WeightedHNeg1.norm_eq, rieszRep_negEllipticDual]

@[simp]
theorem negEllipticDual_zero {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} :
    negEllipticDual hα0 hα2 (0 : WeightedH1 α) = 0 := by
  apply WeightedHNeg1.ext; ext v
  rw [← WeightedHNeg1.pair_apply, pair_negEllipticDual]; simp

@[simp]
theorem negEllipticDual_add {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (u v : WeightedH1 α) :
    negEllipticDual hα0 hα2 (u + v) =
      negEllipticDual hα0 hα2 u + negEllipticDual hα0 hα2 v := by
  apply WeightedHNeg1.ext; ext w
  rw [WeightedHNeg1.toDual_add, add_apply, ← WeightedHNeg1.pair_apply, ← WeightedHNeg1.pair_apply,
    ← WeightedHNeg1.pair_apply, pair_negEllipticDual, pair_negEllipticDual, pair_negEllipticDual]
  simp

@[simp]
theorem negEllipticDual_neg {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (u : WeightedH1 α) :
    negEllipticDual hα0 hα2 (-u) = -negEllipticDual hα0 hα2 u := by
  apply WeightedHNeg1.ext; ext w
  rw [WeightedHNeg1.toDual_neg, neg_apply, ← WeightedHNeg1.pair_apply, ← WeightedHNeg1.pair_apply,
    pair_negEllipticDual, pair_negEllipticDual]
  simp

@[simp]
theorem negEllipticDual_sub {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (u v : WeightedH1 α) :
    negEllipticDual hα0 hα2 (u - v) =
      negEllipticDual hα0 hα2 u - negEllipticDual hα0 hα2 v := by
  rw [sub_eq_add_neg, negEllipticDual_add, negEllipticDual_neg, ← sub_eq_add_neg]

@[simp]
theorem negEllipticDual_smul {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (c : ℝ) (u : WeightedH1 α) :
    negEllipticDual hα0 hα2 (c • u) = c • negEllipticDual hα0 hα2 u := by
  apply WeightedHNeg1.ext; ext w
  rw [WeightedHNeg1.toDual_smul, smul_apply, ← WeightedHNeg1.pair_apply,
    ← WeightedHNeg1.pair_apply, pair_negEllipticDual, pair_negEllipticDual]
  simp

/-- Continuous linear map version of `negEllipticDual`. -/
def negEllipticDualL {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    WeightedH1 α →L[ℝ] WeightedHNeg1 α hα0 hα2 :=
  (WeightedHNeg1.toEnergyH1LI (α := α) (hα0 := hα0)
    (hα2 := hα2)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (EnergyH1.toWeightedH1CLE (α := α) (hα0 := hα0) (hα2 := hα2)).symm.toContinuousLinearMap

@[simp]
theorem negEllipticDualL_apply {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (u : WeightedH1 α) :
    negEllipticDualL hα0 hα2 u = negEllipticDual hα0 hα2 u := by
  simp only [negEllipticDualL, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, EnergyH1.toWeightedH1CLE_symm_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WeightedHNeg1.toEnergyH1LI_symm_apply]
  rfl

theorem ofL2L_opApply {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (u : opDomain α) :
    WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (opApply hα0 u) =
      negEllipticDual hα0 hα2 u.1 := by
  apply WeightedHNeg1.ext; ext v
  rw [← WeightedHNeg1.pair_apply, ← WeightedHNeg1.pair_apply,
    WeightedHNeg1.pair_ofL2L, pair_negEllipticDual, opApply_spec hα0 u v]

private lemma ofL2L_injective {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} :
    Function.Injective (WeightedHNeg1.ofL2L (α := α) (hα0 := hα0) (hα2 := hα2)) := by
  intro v₁ v₂ h
  suffices v₁ - v₂ = 0 from sub_eq_zero.mp this
  refine l2Unit_eq_zero_of_inner_weightedH1 hα0 fun w => ?_
  rw [inner_sub_left, ← WeightedHNeg1.pair_ofL2L (hα0 := hα0) (hα2 := hα2),
    ← WeightedHNeg1.pair_ofL2L (hα0 := hα0) (hα2 := hα2), h, sub_self]

private def veryWeakOpBDomain (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    Submodule ℝ (VeryWeakState α hα0 hα2) where
  carrier := { U | (∃ u : WeightedH1 α, u.val = WithLp.fst U) ∧
    (∃ v : L2Unit, WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) v = WithLp.snd U) }
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro U₁ U₂ ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩
    exact ⟨⟨u₁ + u₂, by simp [hu₁, hu₂]⟩, ⟨v₁ + v₂, by simp [hv₁, hv₂]⟩⟩
  smul_mem' := by
    rintro c U ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨⟨c • u, by simp [hu]⟩, ⟨c • v, by simp [hv]⟩⟩

private def veryWeakDomFst {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : veryWeakOpBDomain α hα0 hα2) : WeightedH1 α :=
  Classical.choose U.2.1

private lemma veryWeakDomFst_val {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : veryWeakOpBDomain α hα0 hα2) :
    (veryWeakDomFst U).val = WithLp.fst (U : VeryWeakState α hα0 hα2) :=
  Classical.choose_spec U.2.1

private def veryWeakDomSnd {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : veryWeakOpBDomain α hα0 hα2) : L2Unit :=
  Classical.choose U.2.2

private lemma veryWeakDomSnd_ofL2 {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : veryWeakOpBDomain α hα0 hα2) :
    WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (veryWeakDomSnd U) =
      WithLp.snd (U : VeryWeakState α hα0 hα2) :=
  Classical.choose_spec U.2.2

/-- The operator `B(u, v) = (-v, -(x^\alpha u_x)_x)` on `Y = L^2(0, 1) × H^{-1}_\alpha` with
domain `D(B) = H^1_\alpha × L^2(0, 1)` (`arXiv:2209.02108`, line 561). -/
def veryWeakOpB (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    VeryWeakState α hα0 hα2 →ₗ.[ℝ] VeryWeakState α hα0 hα2 where
  domain := veryWeakOpBDomain α hα0 hα2
  toFun :=
    { toFun := fun U =>
        WithLp.toLp 2 (-veryWeakDomSnd U, negEllipticDual hα0 hα2 (veryWeakDomFst U))
      map_add' := fun U₁ U₂ => by
        have h1 : veryWeakDomFst (U₁ + U₂) = veryWeakDomFst U₁ + veryWeakDomFst U₂ :=
          weightedH1_val_injective (by
            rw [WeightedH1.val_add, veryWeakDomFst_val, veryWeakDomFst_val, veryWeakDomFst_val]
            rfl)
        have h2 : veryWeakDomSnd (U₁ + U₂) = veryWeakDomSnd U₁ + veryWeakDomSnd U₂ :=
          ofL2L_injective (by
            rw [map_add, veryWeakDomSnd_ofL2, veryWeakDomSnd_ofL2, veryWeakDomSnd_ofL2]; rfl)
        apply (WithLp.ofLp_injective 2)
        refine Prod.ext ?_ ?_
        · change -veryWeakDomSnd (U₁ + U₂) = -veryWeakDomSnd U₁ + -veryWeakDomSnd U₂
          rw [h2, neg_add]
        · change negEllipticDual hα0 hα2 (veryWeakDomFst (U₁ + U₂)) =
            negEllipticDual hα0 hα2 (veryWeakDomFst U₁) +
              negEllipticDual hα0 hα2 (veryWeakDomFst U₂)
          rw [h1, negEllipticDual_add]
      map_smul' := fun c U => by
        have h1 : veryWeakDomFst (c • U) = c • veryWeakDomFst U :=
          weightedH1_val_injective (by
            rw [WeightedH1.val_smul, veryWeakDomFst_val, veryWeakDomFst_val]; rfl)
        have h2 : veryWeakDomSnd (c • U) = c • veryWeakDomSnd U :=
          ofL2L_injective (by
            rw [map_smul, veryWeakDomSnd_ofL2, veryWeakDomSnd_ofL2]; rfl)
        apply (WithLp.ofLp_injective 2)
        refine Prod.ext ?_ ?_
        · change -veryWeakDomSnd (c • U) = c • (-veryWeakDomSnd U)
          rw [h2, smul_neg]
        · change negEllipticDual hα0 hα2 (veryWeakDomFst (c • U)) =
            c • negEllipticDual hα0 hα2 (veryWeakDomFst U)
          rw [h1, negEllipticDual_smul] }

theorem mem_veryWeakOpB_domain_iff {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : VeryWeakState α hα0 hα2} :
    U ∈ (veryWeakOpB α hα0 hα2).domain ↔
      (∃ u : WeightedH1 α, u.val = WithLp.fst U) ∧
      (∃ v : L2Unit, WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) v = WithLp.snd U) :=
  Iff.rfl

theorem veryWeakOpB_apply {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : (veryWeakOpB α hα0 hα2).domain) {u : WeightedH1 α} {v : L2Unit}
    (hu : u.val = WithLp.fst (U : VeryWeakState α hα0 hα2))
    (hv : WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) v =
      WithLp.snd (U : VeryWeakState α hα0 hα2)) :
    veryWeakOpB α hα0 hα2 U = WithLp.toLp 2 (-v, negEllipticDual hα0 hα2 u) := by
  have hu_eq : veryWeakDomFst U = u :=
    weightedH1_val_injective ((veryWeakDomFst_val U).trans hu.symm)
  have hv_eq : veryWeakDomSnd U = v := ofL2L_injective ((veryWeakDomSnd_ofL2 U).trans hv.symm)
  apply (WithLp.ofLp_injective 2)
  exact Prod.ext (by change -veryWeakDomSnd U = -v; rw [hv_eq])
    (by change negEllipticDual hα0 hα2 (veryWeakDomFst U) = negEllipticDual hα0 hα2 u; rw [hu_eq])

/-- Skew-symmetry of `B`: `(B U, U)_Y = 0` for all `U ∈ D(B)` (`arXiv:2209.02108`, line 561). -/
theorem inner_veryWeakOpB_self {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (U : (veryWeakOpB α hα0 hα2).domain) :
    ⟪veryWeakOpB α hα0 hα2 U, (U : VeryWeakState α hα0 hα2)⟫_ℝ = 0 := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := mem_veryWeakOpB_domain_iff.mp U.2
  rw [veryWeakOpB_apply U hu hv, WithLp.prod_inner_apply]
  change ⟪-v, WithLp.fst (U : VeryWeakState α hα0 hα2)⟫_ℝ +
    ⟪negEllipticDual hα0 hα2 u, WithLp.snd (U : VeryWeakState α hα0 hα2)⟫_ℝ = 0
  rw [← hu, ← hv, inner_neg_left, WeightedHNeg1.inner_eq, rieszRep_negEllipticDual,
    ← energyBilin_apply, energyBilin_symm, WeightedHNeg1.rieszRep_spec, WeightedHNeg1.pair_ofL2L,
    neg_add_cancel]

/-- `-B` is m-dissipative (equivalently `B` is m-accretive) on `Y = L^2(0, 1) × H^{-1}_\alpha`
(`arXiv:2209.02108`, line 561). -/
theorem isMDissipative_neg_veryWeakOpB (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    TauCeti.Semigroups.IsMDissipative (-veryWeakOpB α hα0 hα2) := by
  have hdiss : TauCeti.Semigroups.IsDissipative (-veryWeakOpB α hα0 hα2) := by
    rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
    intro U
    change ⟪-(veryWeakOpB α hα0 hα2 U), (U : VeryWeakState α hα0 hα2)⟫_ℝ ≤ 0
    rw [inner_neg_left, inner_veryWeakOpB_self hα0 hα2 U, neg_zero]
  refine hdiss.isMDissipative zero_lt_one fun Y => ?_
  let f : L2Unit := WithLp.fst Y
  let g : WeightedHNeg1 α hα0 hα2 := WithLp.snd Y
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  let ℓ : StrongDual ℝ (WeightedH1 α) := g.toDual + (innerSL ℝ f).comp WeightedH1.valL
  let u : WeightedH1 α := (InnerProductSpace.toDual ℝ (WeightedH1 α)).symm ℓ
  have hu_spec : ∀ w : WeightedH1 α,
      ⟪u.val, w.val⟫_ℝ + energyBilin α u w = g.pair w + ⟪f, w.val⟫_ℝ := fun w => by
    have hriesz : ⟪u, w⟫_ℝ = ℓ w := by
      rw [show u = (InnerProductSpace.toDual ℝ (WeightedH1 α)).symm ℓ from rfl,
        InnerProductSpace.toDual_symm_apply]
    rw [WeightedH1.inner_eq, ← energyBilin_apply] at hriesz
    simpa [ℓ, WeightedHNeg1.pair_apply] using hriesz
  let v : L2Unit := u.val - f
  let U : VeryWeakState α hα0 hα2 := WithLp.toLp 2 (u.val, WeightedHNeg1.ofL2L v)
  have hU_dom : U ∈ (-veryWeakOpB α hα0 hα2).domain :=
    mem_veryWeakOpB_domain_iff.mpr ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  refine ⟨⟨U, hU_dom⟩, ?_⟩
  dsimp only
  rw [one_smul]
  change U - -(veryWeakOpB α hα0 hα2 ⟨U, hU_dom⟩) = Y
  rw [sub_neg_eq_add, veryWeakOpB_apply ⟨U, hU_dom⟩ (u := u) (v := v) rfl rfl]
  apply (WithLp.ofLp_injective 2)
  refine Prod.ext (by change u.val + -v = f; simp [v]) ?_
  change WeightedHNeg1.ofL2L v + negEllipticDual hα0 hα2 u = g
  apply WeightedHNeg1.ext; ext w
  rw [WeightedHNeg1.toDual_add, add_apply, ← WeightedHNeg1.pair_apply, ← WeightedHNeg1.pair_apply,
    ← WeightedHNeg1.pair_apply, WeightedHNeg1.pair_ofL2L, pair_negEllipticDual]
  simp only [v, inner_sub_left]; linarith [hu_spec w]

/-- Initial datum `Φ⁰ ∈ H^1_\alpha` solving `(x^\alpha Φ⁰_x)_x = z^1` (`arXiv:2209.02108`,
line 856). -/
def liftedInit {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (z₁ : WeightedHNeg1 α hα0 hα2) :
    WeightedH1 α :=
  -z₁.rieszRep

theorem liftedInit_def {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (z₁ : WeightedHNeg1 α hα0 hα2) :
    liftedInit hα0 hα2 z₁ = -z₁.rieszRep := by rfl

@[simp]
theorem liftedInit_zero {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} :
    liftedInit hα0 hα2 (0 : WeightedHNeg1 α hα0 hα2) = 0 := by
  simp [liftedInit]

theorem liftedInit_add {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (z₁ z₂ : WeightedHNeg1 α hα0 hα2) :
    liftedInit hα0 hα2 (z₁ + z₂) = liftedInit hα0 hα2 z₁ + liftedInit hα0 hα2 z₂ := by
  have h1 : (z₁ + z₂).rieszRep = z₁.rieszRep + z₂.rieszRep := by simp
  rw [liftedInit_def, liftedInit_def, liftedInit_def, h1, neg_add]

theorem liftedInit_smul {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (c : ℝ) (z₁ : WeightedHNeg1 α hα0 hα2) :
    liftedInit hα0 hα2 (c • z₁) = c • liftedInit hα0 hα2 z₁ := by
  have h1 : (c • z₁).rieszRep = c • z₁.rieszRep := by simp
  rw [liftedInit_def, liftedInit_def, h1, smul_neg]

theorem norm_wDeriv_liftedInit {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (z₁ : WeightedHNeg1 α hα0 hα2) :
    ‖(liftedInit hα0 hα2 z₁).wDeriv‖ = ‖z₁‖ := by
  rw [liftedInit_def, WeightedH1.wDeriv_neg, norm_neg, WeightedHNeg1.norm_eq]

theorem negEllipticDual_liftedInit {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (z₁ : WeightedHNeg1 α hα0 hα2) :
    negEllipticDual hα0 hα2 (liftedInit hα0 hα2 z₁) = -z₁ := by
  apply WeightedHNeg1.ext; ext v
  rw [WeightedHNeg1.toDual_neg, neg_apply, ← WeightedHNeg1.pair_apply, ← WeightedHNeg1.pair_apply,
    pair_negEllipticDual, liftedInit, map_neg, neg_apply, z₁.rieszRep_spec v]

theorem energyBilin_liftedInit {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (z₁ : WeightedHNeg1 α hα0 hα2) (v : WeightedH1 α) :
    -energyBilin α (liftedInit hα0 hα2 z₁) v = z₁.pair v := by
  simp only [liftedInit, map_neg, neg_apply, neg_neg, z₁.rieszRep_spec]

/-- Single time-integration lifted weak solution `Φ` solving `Φ_{tt} - (x^\alpha Φ_x)_x = V g`
with `Φ(0) = Φ⁰` and `Φ_t(0) = z⁰` (`arXiv:2209.02108`, lines 855-862). -/
def liftedWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) : WeightedH1 α :=
  weakSol hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ t

theorem liftedWeakSol_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) :
    liftedWeakSol hα0 hα2 hT g z₀ z₁ t =
      weakSol hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ t := by rfl

theorem continuousOn_liftedWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    ContinuousOn (liftedWeakSol hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) :=
  continuousOn_weakSol hα0 hα2 hT (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀

@[simp]
theorem liftedWeakSol_zero_time {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    liftedWeakSol hα0 hα2 hT g z₀ z₁ 0 = liftedInit hα0 hα2 z₁ :=
  weakSol_zero_time hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀

/-- Canonical very weak solution `z(t) = Φ_t(t) ∈ L^2(0, 1)`. -/
def veryWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) : L2Unit :=
  weakSolDeriv hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ t

theorem veryWeakSol_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) :
    veryWeakSol hα0 hα2 hT g z₀ z₁ t =
      weakSolDeriv hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ t := by rfl

theorem veryWeakSol_add {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g₁ g₂ : L1L2Space T) (z₀₁ z₀₂ : L2Unit) (z₁₁ z₁₂ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (htT : t ≤ T) :
    veryWeakSol hα0 hα2 hT (g₁ + g₂) (z₀₁ + z₀₂) (z₁₁ + z₁₂) t =
      veryWeakSol hα0 hα2 hT g₁ z₀₁ z₁₁ t + veryWeakSol hα0 hα2 hT g₂ z₀₂ z₁₂ t := by
  simp only [veryWeakSol, map_add, liftedInit_add]
  exact weakSolDeriv_add hα0 hα2 _ _ _ _ _ _ htT

theorem veryWeakSol_smul {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (c : ℝ) (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (htT : t ≤ T) :
    veryWeakSol hα0 hα2 hT (c • g) (c • z₀) (c • z₁) t =
      c • veryWeakSol hα0 hα2 hT g z₀ z₁ t := by
  simp only [veryWeakSol, map_smul, liftedInit_smul]
  exact weakSolDeriv_smul hα0 hα2 c _ _ _ htT

theorem norm_veryWeakSol_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖veryWeakSol hα0 hα2 hT g z₀ z₁ t‖ ≤ ‖z₁‖ + ‖z₀‖ + T * ‖g‖ := by
  have hduh := norm_waveDuhamel_le hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀
    ht.1 ht.2
  have hle_snd : ‖veryWeakSol hα0 hα2 hT g z₀ z₁ t‖ ≤
      ‖waveDuhamel hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ t‖ := by
    have hsq : ‖veryWeakSol hα0 hα2 hT g z₀ z₁ t‖ ^ 2 ≤
        ‖waveDuhamel hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ t‖ ^ 2 := by
      rw [waveDuhamel_eq_mk_weakSol, WithLp.prod_norm_sq_eq_of_L2]
      have hs : ‖(WithLp.toLp 2 (⟨weakSol hα0 hα2 (volterraL1L2L T hT g)
          (liftedInit hα0 hα2 z₁) z₀ t⟩, weakSolDeriv hα0 hα2 (volterraL1L2L T hT g)
          (liftedInit hα0 hα2 z₁) z₀ t) : WaveState α hα0 hα2).snd‖ =
          ‖veryWeakSol hα0 hα2 hT g z₀ z₁ t‖ := rfl
      rw [hs]
      linarith [sq_nonneg ‖(WithLp.toLp 2 (⟨weakSol hα0 hα2 (volterraL1L2L T hT g)
        (liftedInit hα0 hα2 z₁) z₀ t⟩, weakSolDeriv hα0 hα2 (volterraL1L2L T hT g)
        (liftedInit hα0 hα2 z₁) z₀ t) : WaveState α hα0 hα2).fst‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hinit_le : ‖(WithLp.toLp 2 (⟨liftedInit hα0 hα2 z₁⟩, z₀) : WaveState α hα0 hα2)‖ ≤
      ‖z₁‖ + ‖z₀‖ := by
    have hsq : ‖(WithLp.toLp 2 (⟨liftedInit hα0 hα2 z₁⟩, z₀) : WaveState α hα0 hα2)‖ ^ 2 ≤
        (‖z₁‖ + ‖z₀‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hfst : ‖(WithLp.toLp 2 (⟨liftedInit hα0 hα2 z₁⟩, z₀) : WaveState α hα0 hα2).fst‖ =
          ‖z₁‖ := by
        rw [EnergyH1.norm_eq]
        exact norm_wDeriv_liftedInit z₁
      have hsnd : ‖(WithLp.toLp 2 (⟨liftedInit hα0 hα2 z₁⟩, z₀) : WaveState α hα0 hα2).snd‖ =
          ‖z₀‖ := rfl
      rw [hfst, hsnd]; nlinarith [norm_nonneg z₁, norm_nonneg z₀]
    exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg z₁) (norm_nonneg z₀))
  linarith [norm_volterraL1L2L_le hT g]

/-- Time derivative `z_t(t) = (V g)(t) + (x^\alpha Φ_x)_x(t) ∈ H^{-1}_\alpha`. -/
def veryWeakSolDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) :
    WeightedHNeg1 α hα0 hα2 :=
  WeightedHNeg1.ofL2L (volterraFun g t) -
    negEllipticDual hα0 hα2 (liftedWeakSol hα0 hα2 hT g z₀ z₁ t)

theorem veryWeakSolDeriv_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) :
    veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t =
      WeightedHNeg1.ofL2L (volterraFun g t) -
        negEllipticDual hα0 hα2 (liftedWeakSol hα0 hα2 hT g z₀ z₁ t) := by rfl

theorem liftedWeakSol_eq_integral {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val =
      (liftedInit hα0 hα2 z₁).val + ∫ s in (0 : ℝ)..t, veryWeakSol hα0 hα2 hT g z₀ z₁ s :=
  (isWeakSolution_iff.mp
    (weakSol_isWeakSolution hα0 hα2 hT (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀)).2.2.1
    t ht

theorem continuousOn_veryWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    ContinuousOn (veryWeakSol hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) :=
  continuousOn_weakSolDeriv hα0 hα2 hT (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀

theorem continuousOn_veryWeakSolDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    ContinuousOn (veryWeakSolDeriv hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) := by
  have h1 := WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2)
    |>.continuous.comp_continuousOn (continuousOn_volterraFun hT g)
  have h2 : ContinuousOn
      (fun t => negEllipticDual hα0 hα2 (liftedWeakSol hα0 hα2 hT g z₀ z₁ t)) (Set.Icc 0 T) :=
    ((negEllipticDualL hα0 hα2).continuous.comp_continuousOn
      (continuousOn_weakSol hα0 hα2 hT (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀)).congr
      fun t _ => (negEllipticDualL_apply (liftedWeakSol hα0 hα2 hT g z₀ z₁ t)).symm
  exact h1.sub h2

@[simp]
theorem veryWeakSol_zero_time {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    veryWeakSol hα0 hα2 hT g z₀ z₁ 0 = z₀ :=
  weakSolDeriv_zero_time hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀

@[simp]
theorem veryWeakSolDeriv_zero_time {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ 0 = z₁ := by
  simp only [veryWeakSolDeriv, volterraFun_zero, map_zero, zero_sub, liftedWeakSol,
    weakSol_zero_time, negEllipticDual_liftedInit, neg_neg]

/-- Integrated `H^{-1}_\alpha`-valued equation for the weak solution velocity `weakSolDeriv`. -/
theorem weakSolDeriv_integral_identity {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (weakSolDeriv hα0 hα2 f u₀ u₁ t) =
      WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) u₁ +
      WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (volterraFun f t) -
      ∫ s in (0 : ℝ)..t, negEllipticDual hα0 hα2 (weakSol hα0 hα2 f u₀ u₁ s) := by
  have hclass : ∀ d : ClassicalWaveData α hα0 hα2 T,
      WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t) =
        WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) d.u₁ +
        WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (volterraFun d.f t) -
        ∫ s in (0 : ℝ)..t, negEllipticDual hα0 hα2 (weakSol hα0 hα2 d.f d.u₀ d.u₁ s) := fun d => by
    let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
    let F : ℝ → WaveState α hα0 hα2 := fun s => WithLp.toLp 2 (0, (d.fw s).val)
    let U : ℝ → WaveState α hα0 hα2 := S.duhamel F (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁))
    have hU := classicalWaveData_isClassicalSolution hα0 hα2 d
    rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hU
    obtain ⟨_, U', hU'_cont, hU_deriv⟩ := hU
    have heqU : Set.EqOn (waveDuhamel hα0 hα2 d.f d.u₀ d.u₁) U (Set.Icc 0 T) :=
      fun s hs => waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 d hs
    let L : WaveState α hα0 hα2 →L[ℝ] WeightedHNeg1 α hα0 hα2 :=
      WeightedHNeg1.ofL2L.comp (WithLp.sndL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit)
    have hL_eq : ∀ s ∈ Set.Icc 0 T,
        L (U s) = WeightedHNeg1.ofL2L (weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ s) := fun s hs => by
      have hw : WithLp.snd (U s) = weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ s := by
        rw [← heqU hs, waveDuhamel_eq_mk_weakSol]; rfl
      simp [L, hw]
    have hL'_eq : ∀ s ∈ Set.Icc 0 T,
        L (U' s) = WeightedHNeg1.ofL2L (d.fw s).val -
          negEllipticDual hα0 hα2 (weakSol hα0 hα2 d.f d.u₀ d.u₁ s) := fun s hs => by
      obtain ⟨hus, _, hU's⟩ := hU_deriv s hs.1
      obtain ⟨hu_dom, v, hv⟩ := mem_waveGenerator_domain_iff.mp hus
      have hUs : U s = waveDuhamel hα0 hα2 d.f d.u₀ d.u₁ s := (heqU hs).symm
      have hsnd : WithLp.snd (U' s) = -opApply hα0 ⟨(WithLp.fst (U s)).toH1, hu_dom⟩ +
          (d.fw s).val := by
        have h1 : U' s = waveGenerator α hα0 hα2 ⟨U s, hus⟩ + F s := hU's
        rw [h1, waveGenerator_apply ⟨U s, hus⟩ hv]; rfl
      have hfst : (WithLp.fst (U s)).toH1 = weakSol hα0 hα2 d.f d.u₀ d.u₁ s := by
        rw [hUs, waveDuhamel_eq_mk_weakSol]; rfl
      change WeightedHNeg1.ofL2L (WithLp.snd (U' s)) = _
      rw [hsnd, map_add, map_neg, ofL2L_opApply]; simp only [hfst]; abel
    have hcont : ContinuousOn (fun s => L (U s)) (Set.Icc 0 t) :=
      (WeightedHNeg1.ofL2L.continuous.comp_continuousOn
        ((continuousOn_weakSolDeriv hα0 hα2 hT d.f d.u₀ d.u₁).mono
          (Set.Icc_subset_Icc_right ht.2))).congr
        fun s hs => hL_eq s ⟨hs.1, hs.2.trans ht.2⟩
    have hcont' : ContinuousOn (fun s => L (U' s)) (Set.Icc 0 t) :=
      L.continuous.comp_continuousOn (hU'_cont.mono fun _ hs => hs.1)
    have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r => L (U r)) (L (U' s)) s := fun s hs => by
      obtain ⟨_, hd, _⟩ := hU_deriv s hs.1.le
      exact L.hasFDerivAt.comp_hasDerivAt s (hd.hasDerivAt (Ici_mem_nhds hs.1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv
      (hcont'.intervalIntegrable_of_Icc ht.1)
    have hfw_cont : ContinuousOn (fun s => (d.fw s).val) (Set.Icc 0 t) :=
      (WeightedH1.valL.continuous.comp d.hfw_cont).continuousOn.congr
        fun _ _ => (WeightedH1.valL_apply _).symm
    have hneg_cont : ContinuousOn
        (fun s => negEllipticDual hα0 hα2 (weakSol hα0 hα2 d.f d.u₀ d.u₁ s)) (Set.Icc 0 t) :=
      ((negEllipticDualL hα0 hα2).continuous.comp_continuousOn
        ((continuousOn_weakSol hα0 hα2 hT d.f d.u₀ d.u₁).mono
          (Set.Icc_subset_Icc_right ht.2))).congr fun _ _ => (negEllipticDualL_apply _).symm
    have hfw_int : IntervalIntegrable
        (fun s => WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (d.fw s).val) volume 0 t :=
      (WeightedHNeg1.ofL2L.continuous.comp_continuousOn hfw_cont).intervalIntegrable_of_Icc ht.1
    have hint_eq : ∫ s in (0 : ℝ)..t, L (U' s) =
        (∫ s in (0 : ℝ)..t, WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (d.fw s).val) -
          ∫ s in (0 : ℝ)..t, negEllipticDual hα0 hα2 (weakSol hα0 hα2 d.f d.u₀ d.u₁ s) := by
      rw [← intervalIntegral.integral_sub hfw_int (hneg_cont.intervalIntegrable_of_Icc ht.1)]
      exact intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le ht.1] at hs; exact hL'_eq s ⟨hs.1, hs.2.trans ht.2⟩
    have hcomm : ∫ s in (0 : ℝ)..t, WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (d.fw s).val =
        WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (volterraFun d.f t) := by
      rw [WeightedHNeg1.ofL2L.intervalIntegral_comp_comm (hfw_cont.intervalIntegrable_of_Icc ht.1)]
      congr 1
      rw [volterraFun_def, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) d.hf_ae)).symm
    rw [hL_eq t ht, hL_eq 0 ⟨le_rfl, hT.le⟩, weakSolDeriv_zero_time, hint_eq, hcomm] at hftc
    rw [add_sub_assoc]
    exact eq_add_of_sub_eq' hftc.symm
  obtain ⟨d, δ, hfd, _, hu₁d, hδ, _, hdiff⟩ := exists_classical_approx_unif hα0 hα2 hT f u₀ u₁
  have hlim_lhs : Tendsto (fun n => WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2)
      (weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t)) atTop
      (𝓝 (WeightedHNeg1.ofL2L (weakSolDeriv hα0 hα2 f u₀ u₁ t))) :=
    WeightedHNeg1.ofL2L.continuous.continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hdiff n t ht).1) hδ))
  have hlim_u1 : Tendsto (fun n => WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (d n).u₁) atTop
      (𝓝 (WeightedHNeg1.ofL2L u₁)) :=
    WeightedHNeg1.ofL2L.continuous.continuousAt.tendsto.comp hu₁d
  have hlim_V : Tendsto (fun n => WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2)
      (volterraFun (d n).f t)) atTop (𝓝 (WeightedHNeg1.ofL2L (volterraFun f t))) := by
    refine WeightedHNeg1.ofL2L.continuous.continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa [sub_self] using (hfd.sub (tendsto_const_nhds (x := f))).norm)
    have hsub : volterraFun (d n).f t - volterraFun f t = volterraFun ((d n).f - f) t := by
      have h1 := volterraFun_add ((d n).f - f) f ht
      rw [sub_add_cancel] at h1
      exact (eq_sub_of_add_eq h1.symm).symm
    rw [hsub]; exact norm_volterraFun_le _ ht
  have hlim_int : Tendsto (fun n => ∫ s in (0 : ℝ)..t,
      negEllipticDual hα0 hα2 (weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, negEllipticDual hα0 hα2 (weakSol hα0 hα2 f u₀ u₁ s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hδ.const_mul t)
    have hint_of : ∀ (f' : L1L2Space T) (u₀' : WeightedH1 α) (u₁' : L2Unit),
        IntervalIntegrable (fun s => negEllipticDual hα0 hα2 (weakSol hα0 hα2 f' u₀' u₁' s))
          volume 0 t := fun f' u₀' u₁' =>
      (((negEllipticDualL hα0 hα2).continuous.comp_continuousOn
        ((continuousOn_weakSol hα0 hα2 hT f' u₀' u₁').mono
          (Set.Icc_subset_Icc_right ht.2))).congr
        fun _ _ => (negEllipticDualL_apply _).symm).intervalIntegrable_of_Icc ht.1
    rw [← intervalIntegral.integral_sub (hint_of _ _ _) (hint_of _ _ _)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ n)
      (f := fun s => negEllipticDual hα0 hα2 (weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ s) -
        negEllipticDual hα0 hα2 (weakSol hα0 hα2 f u₀ u₁ s)) (a := 0) (b := t) fun s hs => by
        rw [Set.uIoc_of_le ht.1] at hs
        rw [← negEllipticDual_sub, norm_negEllipticDual]
        exact (hdiff n s ⟨hs.1.le, hs.2.trans ht.2⟩).2
    simpa [abs_of_nonneg ht.1, mul_comm] using hle
  simp_rw [hclass] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs ((hlim_u1.add hlim_V).sub hlim_int)

/-- `z ∈ C^1([0, T]; H^{-1}_\alpha)` with derivative `veryWeakSolDeriv` (`arXiv:2209.02108`,
Proposition 2.3). -/
theorem veryWeakSol_hasDerivWithinAt {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt
      (fun s => WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (veryWeakSol hα0 hα2 hT g z₀ z₁ s))
      (veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t) (Set.Icc 0 T) t := by
  have hint_id : ∀ s ∈ Set.Icc 0 T,
      WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (veryWeakSol hα0 hα2 hT g z₀ z₁ s) =
        WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) z₀ +
          ∫ r in (0 : ℝ)..s, veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ r := fun s hs => by
    have hid := weakSolDeriv_integral_identity hα0 hα2 hT (volterraL1L2L T hT g)
      (liftedInit hα0 hα2 z₁) z₀ hs
    change WeightedHNeg1.ofL2L (veryWeakSol hα0 hα2 hT g z₀ z₁ s) =
      WeightedHNeg1.ofL2L z₀ + WeightedHNeg1.ofL2L (volterraFun (volterraL1L2L T hT g) s) -
      ∫ r in (0 : ℝ)..s, negEllipticDual hα0 hα2 (liftedWeakSol hα0 hα2 hT g z₀ z₁ r) at hid
    have hV : WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2)
        (volterraFun (volterraL1L2L T hT g) s) =
        ∫ r in (0 : ℝ)..s, WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (volterraFun g r) := by
      rw [volterraFun_volterraL1L2L hT g hs]
      exact (WeightedHNeg1.ofL2L.intervalIntegral_comp_comm
        (((continuousOn_volterraFun hT g).mono
          (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)).symm
    have hint1 : IntervalIntegrable
        (fun r => WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (volterraFun g r)) volume 0 s :=
      (WeightedHNeg1.ofL2L.continuous.comp_continuousOn
        ((continuousOn_volterraFun hT g).mono
          (Set.Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
    have hint2 : IntervalIntegrable
        (fun r => negEllipticDual hα0 hα2 (liftedWeakSol hα0 hα2 hT g z₀ z₁ r)) volume 0 s :=
      (((negEllipticDualL hα0 hα2).continuous.comp_continuousOn
        ((continuousOn_weakSol hα0 hα2 hT (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀).mono
          (Set.Icc_subset_Icc_right hs.2))).congr
        fun _ _ => (negEllipticDualL_apply _).symm).intervalIntegrable_of_Icc hs.1
    rw [hid, hV, add_sub_assoc, ← intervalIntegral.integral_sub hint1 hint2]; rfl
  have hd := (hasDerivWithinAt_const t (Set.Icc 0 T)
    (WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) z₀)).add
    (hasDerivWithinAt_integral_Icc (continuousOn_veryWeakSolDeriv hα0 hα2 hT g z₀ z₁) ht)
  rw [zero_add] at hd
  exact hd.congr (fun s hs => hint_id s hs) (hint_id t ht)

end Papers.arxiv_2209_02108

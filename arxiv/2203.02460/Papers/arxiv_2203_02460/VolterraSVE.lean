module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.PredictableMod

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import TauCeti.Probability.Process.Predictable.Basic

/-!
# General Lipschitz Stochastic Volterra Equations: Uniqueness and Picard Solver

Establishes $L^2$-uniqueness via fractional Gronwall and $L^{2k}$ Picard existence with
almost-surely continuous integral paths for general Lipschitz stochastic Volterra equations
driven by a Brownian motion on $[0, T]$.

## Main declarations

* `Papers.«arxiv-2203.02460».IsGeneralVolterraSolution`: solution predicate for
  $X_t = F_t + \int_0^t (t - s)^\alpha b(s, X_s)\,dW_s$ on $[0, T]$.
* `Papers.«arxiv-2203.02460».isGeneralVolterraSolution_ae_eq`: $L^2$-uniqueness via
  `fractional_gronwall_Icc_of_intervalIntegrable`.
* `Papers.«arxiv-2203.02460».exists_generalVolterraSVE_of_memLp`: existence and uniform
  $L^{2k}(P)$ bounds via $\lambda$-weighted Picard iteration and Kolmogorov–Chentsov.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v2`):
  - Generic Lipschitz Volterra integral equations used for `\eqref{volterra}` (`L107–111`),
    `\eqref{reformed_error}` (`L422–424`), and `\eqref{prop45}` (`L1621`).
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-- A process `X` solves the general Lipschitz stochastic Volterra equation on `[0, T]`,
$X_t = F_t + \int_0^t (t - s)^\alpha b(s, X_s)\,dW_s$, if it is strongly predictable, uniformly
$L^2$-bounded on `[0, T]`, and satisfies the integral identity `P`-a.e. for each `t ≤ T`. -/
structure IsGeneralVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ) (T : ℝ≥0)
    (F : ℝ≥0 → Ω → ℝ) (b : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  stronglyPredictable : IsStronglyPredictable ℱ X
  memLp_two : ∀ t ≤ T, MemLp (X t) 2 P
  eLpNorm_two_bdd : ∃ M : ℝ, ∀ t ≤ T, (eLpNorm (X t) 2 P).toReal ≤ M
  eq_ae : ∀ t ≤ T, X t =ᵐ[P] fun ω ↦ F t ω +
    hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (X s ω')) t ω

theorem memLp_b_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {b : ℝ≥0 → Ω → ℝ → ℝ}
    (hb_pred : ∀ Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Z →
      IsStronglyPredictable ℱ (fun s ω ↦ b s ω (Z s ω)))
    {L_b : ℝ≥0} (hb_lip : ∀ s ω x y, |b s ω x - b s ω y| ≤ (L_b : ℝ) * |x - y|)
    {k : ℕ} (hk : 1 ≤ k) {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    {s : ℝ≥0} (hb0_lp : MemLp (fun ω ↦ b s ω 0) (2 * k : ℕ) P)
    (hZ_lp : MemLp (Z s) (2 * k : ℕ) P) :
    MemLp (fun ω ↦ b s ω (Z s ω)) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ b s ω (Z s ω)) (2 * k : ℕ) P).toReal ≤
        (eLpNorm (fun ω ↦ b s ω 0) (2 * k : ℕ) P).toReal +
          (L_b : ℝ) * (eLpNorm (Z s) (2 * k : ℕ) P).toReal := by
  have hbZ_pred := hb_pred Z hZ_pred
  have hbZ_aesm : AEStronglyMeasurable (fun ω ↦ b s ω (Z s ω)) P :=
    ((hbZ_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
  have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have hpt : ∀ ω : Ω, ‖b s ω (Z s ω)‖ ≤ |b s ω 0| + (L_b : ℝ) * |Z s ω| := fun ω ↦ by
    rw [Real.norm_eq_abs]
    have h2 : |b s ω (Z s ω) - b s ω 0| ≤ (L_b : ℝ) * |Z s ω| := by
      simpa only [sub_zero] using hb_lip s ω (Z s ω) 0
    linarith [abs_sub_abs_le_abs_sub (b s ω (Z s ω)) (b s ω 0)]
  have hg_lp : MemLp (fun ω ↦ |b s ω 0| + (L_b : ℝ) * |Z s ω|) (2 * k : ℕ) P :=
    (hb0_lp.abs).add ((hZ_lp.abs).const_mul (L_b : ℝ))
  have hmem : MemLp (fun ω ↦ b s ω (Z s ω)) (2 * k : ℕ) P :=
    hg_lp.mono' hbZ_aesm (.of_forall hpt)
  have he_le : eLpNorm (fun ω ↦ b s ω (Z s ω)) (2 * k : ℕ) P ≤
      eLpNorm (fun ω ↦ |b s ω 0| + (L_b : ℝ) * |Z s ω|) (2 * k : ℕ) P :=
    eLpNorm_mono_real hbZ_aesm hpt
  have hsmul : (fun ω ↦ (L_b : ℝ) * |Z s ω|) = (L_b : ℝ) • fun ω ↦ |Z s ω| := by
    ext ω; simp [smul_eq_mul]
  have he_rhs : (eLpNorm (fun ω ↦ |b s ω 0| + (L_b : ℝ) * |Z s ω|) (2 * k : ℕ) P).toReal ≤
      (eLpNorm (fun ω ↦ b s ω 0) (2 * k : ℕ) P).toReal +
        (L_b : ℝ) * (eLpNorm (Z s) (2 * k : ℕ) P).toReal := by
    have htri := eLpNorm_add_toReal_le h1_le_2k hb0_lp.abs ((hZ_lp.abs).const_mul (L_b : ℝ))
    have habs_fn : ∀ u : Ω → ℝ, AEStronglyMeasurable u P →
        (eLpNorm (fun ω ↦ |u ω|) (2 * k : ℕ) P).toReal = (eLpNorm u (2 * k : ℕ) P).toReal :=
      fun u hu ↦ by
      have hnorm : (fun ω ↦ |u ω|) = fun ω ↦ ‖u ω‖ := by
        ext ω; exact (Real.norm_eq_abs (u ω)).symm
      rw [hnorm, eLpNorm_norm u hu]
    have habs0 := habs_fn (fun ω ↦ b s ω 0) hb0_lp.aestronglyMeasurable
    have habsZ : (eLpNorm (fun ω ↦ (L_b : ℝ) * |Z s ω|) (2 * k : ℕ) P).toReal =
        (L_b : ℝ) * (eLpNorm (Z s) (2 * k : ℕ) P).toReal := by
      rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg L_b.coe_nonneg,
        habs_fn (Z s) hZ_lp.aestronglyMeasurable]
    change (eLpNorm (fun ω ↦ |b s ω 0| + (L_b : ℝ) * |Z s ω|) (2 * k : ℕ) P).toReal ≤
      (eLpNorm (fun ω ↦ |b s ω 0|) (2 * k : ℕ) P).toReal +
        (eLpNorm (fun ω ↦ (L_b : ℝ) * |Z s ω|) (2 * k : ℕ) P).toReal at htri
    linarith
  exact ⟨hmem, (ENNReal.toReal_mono hg_lp.eLpNorm_ne_top he_le).trans he_rhs⟩

/-- Fractional-Gronwall $L^2$-uniqueness for `IsGeneralVolterraSolution` on `[0, T]`. -/
theorem isGeneralVolterraSolution_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → ℝ → ℝ}
    (hb_pred : ∀ Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Z →
      IsStronglyPredictable ℱ (fun s ω ↦ b s ω (Z s ω)))
    {L_b : ℝ≥0} (hb_lip : ∀ s ω x y, |b s ω x - b s ω y| ≤ (L_b : ℝ) * |x - y|)
    (hb0_lp : ∀ s ≤ T, MemLp (fun ω ↦ b s ω 0) 2 P)
    {M₀ : ℝ} (hb0_le : ∀ s ≤ T, (eLpNorm (fun ω ↦ b s ω 0) 2 P).toReal ≤ M₀)
    {X₁ X₂ : ℝ≥0 → Ω → ℝ}
    (hX₁ : IsGeneralVolterraSolution ℱ P hW α T F b X₁)
    (hX₂ : IsGeneralVolterraSolution ℱ P hW α T F b X₂) :
    ∀ t ≤ T, X₁ t =ᵐ[P] X₂ t := by
  obtain ⟨M₁_raw, hM₁_raw⟩ := hX₁.eLpNorm_two_bdd
  obtain ⟨M₂_raw, hM₂_raw⟩ := hX₂.eLpNorm_two_bdd
  let M₁ : ℝ := max M₁_raw 0
  let M₂ : ℝ := max M₂_raw 0
  have hM₁ : ∀ t ≤ T, (eLpNorm (X₁ t) 2 P).toReal ≤ M₁ := fun t ht ↦
    (hM₁_raw t ht).trans (le_max_left _ _)
  have hM₂ : ∀ t ≤ T, (eLpNorm (X₂ t) 2 P).toReal ≤ M₂ := fun t ht ↦
    (hM₂_raw t ht).trans (le_max_left _ _)
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hM₀_nn : 0 ≤ M₀ := (hb0_le 0 bot_le).trans' ENNReal.toReal_nonneg
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hbi_X : ∀ (t : ℝ≥0), t ≤ T → ∀ (X : ℝ≥0 → Ω → ℝ) (M : ℝ),
      IsStronglyPredictable ℱ X → (∀ s ≤ T, MemLp (X s) 2 P) →
      (∀ s ≤ T, (eLpNorm (X s) 2 P).toReal ≤ M) → 0 ≤ M →
      BrownianIntegrable ℱ P (fun s ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω (X s ω)) := by
    intro t ht X M hX_pred hX_lp hX_le hM_nn
    refine brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) (hb_pred X hX_pred) (k := 1)
      le_rfl (fun s hs ↦ ?_) (M := M₀ + (L_b : ℝ) * M) (fun s hs ↦ ?_)
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
    · have hsT : s ≤ T := hs.2.trans ht
      exact (memLp_b_of_memLp hb_pred hb_lip (k := 1) le_rfl hX_pred
        (h2_eq ▸ hb0_lp s hsT) (h2_eq ▸ hX_lp s hsT)).1
    · have hsT : s ≤ T := hs.2.trans ht
      have hle := (memLp_b_of_memLp hb_pred hb_lip (k := 1) le_rfl hX_pred
        (h2_eq ▸ hb0_lp s hsT) (h2_eq ▸ hX_lp s hsT)).2
      rw [← h2_eq] at hle
      exact hle.trans (add_le_add (hb0_le s hsT)
        (mul_le_mul_of_nonneg_left (hX_le s hsT) L_b.coe_nonneg))
  have h0_eq : X₁ 0 =ᵐ[P] X₂ 0 := by
    have hbi1 := hbi_X 0 bot_le X₁ M₁ hX₁.stronglyPredictable hX₁.memLp_two hM₁ hM₁_nn
    have hbi2 := hbi_X 0 bot_le X₂ M₂ hX₂.stronglyPredictable hX₂.memLp_two hM₂ hM₂_nn
    filter_upwards [hX₁.eq_ae 0 bot_le, hX₂.eq_ae 0 bot_le,
      hW.itoIntegral_zero_ae_eq hc hbi1, hW.itoIntegral_zero_ae_eq hc hbi2] with ω h1 h2 h3 h4
    simp only [h3, h4] at h1 h2
    exact h1.trans h2.symm
  let u_nn : ℝ≥0 → ℝ := fun s ↦ (eLpNorm (fun ω ↦ X₁ s ω - X₂ s ω) 2 P).toReal
  let u : ℝ → ℝ := fun r ↦ (u_nn (Real.toNNReal r)) ^ 2
  have hdiff_pred : IsStronglyPredictable ℱ (fun s ω ↦ X₁ s ω - X₂ s ω) :=
    hX₁.stronglyPredictable.sub hX₂.stronglyPredictable
  have hu_nn_meas : Measurable u_nn := by
    simpa only [u_nn, show ((2 * 1 : ℕ) : ℝ≥0∞) = 2 by norm_num] using
      measurable_eLpNorm_toReal_of_isStronglyPredictable (P := P) hdiff_pred (k := 1) le_rfl
  have hu_meas : Measurable u :=
    (hu_nn_meas.comp continuous_real_toNNReal.measurable).pow_const 2
  have hu_bdd : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), u r ≤ (M₁ + M₂) ^ 2 := fun r hr ↦ by
    let s : ℝ≥0 := Real.toNNReal r
    have hsT : s ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hle_s : u_nn s ≤ M₁ + M₂ :=
      (eLpNorm_sub_toReal_le (by norm_num) (hX₁.memLp_two s hsT) (hX₂.memLp_two s hsT)).trans
        (add_le_add (hM₁ s hsT) (hM₂ s hsT))
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle_s 2
  have hu_int : IntervalIntegrable u volume 0 (T : ℝ) := by
    refine (intervalIntegrable_const (c := (M₁ + M₂) ^ 2)).mono_fun'
      hu_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le T.coe_nonneg] at hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu_bdd r ⟨hr.1.le, hr.2⟩
  have hgron_step : ∀ r ∈ Ioc (0 : ℝ) (T : ℝ),
      u r ≤ 0 + (L_b : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, (r - s) ^ ((2 * α + 1) - 1) * u s := by
    intro r hr
    let t : ℝ≥0 := Real.toNNReal r
    have ht_coe : (t : ℝ) = r := Real.coe_toNNReal r hr.1.le
    have htT : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hbi1 := hbi_X t htT X₁ M₁ hX₁.stronglyPredictable hX₁.memLp_two hM₁ hM₁_nn
    have hbi2 := hbi_X t htT X₂ M₂ hX₂.stronglyPredictable hX₂.memLp_two hM₂ hM₂_nn
    let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ b s ω (X₁ s ω) - b s ω (X₂ s ω)
    have hG_pred : IsStronglyPredictable ℱ G :=
      (hb_pred X₁ hX₁.stronglyPredictable).sub (hb_pred X₂ hX₂.stronglyPredictable)
    have hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * 1 : ℕ) P := fun s hs ↦ by
      have hsT : s ≤ T := hs.2.trans htT
      have hb1 := (memLp_b_of_memLp hb_pred hb_lip (k := 1) le_rfl hX₁.stronglyPredictable
        (h2_eq ▸ hb0_lp s hsT) (h2_eq ▸ hX₁.memLp_two s hsT)).1
      have hb2 := (memLp_b_of_memLp hb_pred hb_lip (k := 1) le_rfl hX₂.stronglyPredictable
        (h2_eq ▸ hb0_lp s hsT) (h2_eq ▸ hX₂.memLp_two s hsT)).1
      exact hb1.sub hb2
    let B : ℝ → ℝ := fun s ↦ (L_b : ℝ) * u_nn (Real.toNNReal s)
    have hB_meas : Measurable B :=
      measurable_const.mul (hu_nn_meas.comp continuous_real_toNNReal.measurable)
    have hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ B (s : ℝ) := by
      intro s hs
      have hsT : s ≤ T := hs.2.trans htT
      have hG_aesm : AEStronglyMeasurable (G s) P :=
        ((hG_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
      have hpt : ∀ ω : Ω, ‖G s ω‖ ≤ (L_b : ℝ) * |X₁ s ω - X₂ s ω| := fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hb_lip s ω (X₁ s ω) (X₂ s ω)
      have he_le : eLpNorm (G s) (2 * 1 : ℕ) P ≤
          eLpNorm (fun ω ↦ (L_b : ℝ) * |X₁ s ω - X₂ s ω|) (2 * 1 : ℕ) P :=
        eLpNorm_mono_real hG_aesm hpt
      have hdiff_mem : MemLp (fun ω ↦ X₁ s ω - X₂ s ω) (2 * 1 : ℕ) P :=
        h2_eq ▸ (hX₁.memLp_two s hsT).sub (hX₂.memLp_two s hsT)
      have hsmul_lp := (hdiff_mem.abs).const_mul (L_b : ℝ)
      have he_eq : (eLpNorm (fun ω ↦ (L_b : ℝ) * |X₁ s ω - X₂ s ω|) (2 * 1 : ℕ) P).toReal =
          B (s : ℝ) := by
        have hsm : (fun ω ↦ (L_b : ℝ) * |X₁ s ω - X₂ s ω|) =
            (L_b : ℝ) • fun ω ↦ |X₁ s ω - X₂ s ω| := by ext ω; simp [smul_eq_mul]
        have hnorm : (fun ω ↦ |X₁ s ω - X₂ s ω|) = fun ω ↦ ‖X₁ s ω - X₂ s ω‖ := by
          ext ω; exact (Real.norm_eq_abs (X₁ s ω - X₂ s ω)).symm
        rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg L_b.coe_nonneg, hnorm,
          eLpNorm_norm _ hdiff_mem.aestronglyMeasurable]
        simp [B, u_nn]
      exact (ENNReal.toReal_mono hsmul_lp.eLpNorm_ne_top he_le).trans_eq he_eq
    have hB_int : IntervalIntegrable (fun s ↦ (volterraKernel α (t : ℝ) s * B s) ^ 2)
        volume 0 (t : ℝ) := by
      have hmeas_fb : Measurable (fun s ↦ (volterraKernel α (t : ℝ) s * B s) ^ 2) :=
        ((measurable_volterraKernel α (t : ℝ)).mul hB_meas).pow_const 2
      refine ((intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg).const_mul
        (((L_b : ℝ) * (M₁ + M₂)) ^ 2)).mono_fun' hmeas_fb.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le t.coe_nonneg] at hs
      have hs_nn_le : Real.toNNReal s ≤ T :=
        Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (ht_coe ▸ hr.2))
      have hu_le : u_nn (Real.toNNReal s) ≤ M₁ + M₂ :=
        (eLpNorm_sub_toReal_le (by norm_num) (hX₁.memLp_two _ hs_nn_le)
          (hX₂.memLp_two _ hs_nn_le)).trans (add_le_add (hM₁ _ hs_nn_le) (hM₂ _ hs_nn_le))
      have hB_abs : |B s| ≤ (L_b : ℝ) * (M₁ + M₂) := by
        rw [abs_of_nonneg (mul_nonneg L_b.coe_nonneg ENNReal.toReal_nonneg)]
        exact mul_le_mul_of_nonneg_left hu_le L_b.coe_nonneg
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm (((L_b : ℝ) * (M₁ + M₂)) ^ 2) _]
      refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg _)
      simpa [abs_of_nonneg (mul_nonneg L_b.coe_nonneg (add_nonneg hM₁_nn hM₂_nn))] using hB_abs
    have hbd := eLpNorm_kernel_itoIntegral_two_mul_le_of_le hW hc (k := 1) le_rfl
      (measurable_volterraKernel α (t : ℝ)) (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
      hG_pred hG_lp hB_meas hB_le hB_int
    have hae_sub : (fun ω ↦ X₁ t ω - X₂ t ω) =ᵐ[P]
        hW.itoIntegral (fun s ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω) t := by
      have hsub_i := (hW.itoIntegral_sub_indist hc hbi1 hbi2).ae_eq_eval t
      have hsub_eq : (fun s : ℝ≥0 ↦ fun ω ↦
          volterraKernel α (t : ℝ) (s : ℝ) * b s ω (X₁ s ω)) -
          (fun s : ℝ≥0 ↦ fun ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω (X₂ s ω)) =
          fun (s : ℝ≥0) ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω := by
        ext s ω; simp [G, mul_sub]
      rw [hsub_eq] at hsub_i
      filter_upwards [hX₁.eq_ae t htT, hX₂.eq_ae t htT, hsub_i] with ω h1 h2 h3
      simp only [h1, h2, add_sub_add_left_eq_sub]
      simp only [Pi.sub_apply] at h3
      exact h3.symm
    have hbd_sq : u r ≤ ∫ s in (0 : ℝ)..r, (volterraKernel α r s * B s) ^ 2 := by
      have hnorm_le : u_nn t ≤ Real.sqrt (∫ s in (0 : ℝ)..r, (volterraKernel α r s * B s) ^ 2) := by
        have hsq1 : Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) = 1 := by norm_num
        dsimp only [u_nn]
        rw [eLpNorm_congr_ae hae_sub, h2_eq]
        simpa only [ht_coe, hsq1, one_mul] using hbd
      have hsq_le := pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm_le 2
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..r, (volterraKernel α r s * B s) ^ 2 :=
        intervalIntegral.integral_nonneg hr.1.le fun _ _ ↦ sq_nonneg _
      calc u r = (u_nn t) ^ 2 := rfl
        _ ≤ (Real.sqrt (∫ s in (0 : ℝ)..r, (volterraKernel α r s * B s) ^ 2)) ^ 2 := hsq_le
        _ = ∫ s in (0 : ℝ)..r, (volterraKernel α r s * B s) ^ 2 := Real.sq_sqrt hint_nn
    have hint_eq : ∫ s in (0 : ℝ)..r, (volterraKernel α r s * B s) ^ 2 =
        (L_b : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, (r - s) ^ ((2 * α + 1) - 1) * u s := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hrs : 0 ≤ r - s := sub_nonneg.mpr hs.2.le
      rw [volterraKernel_def, ite_eq_left hs.2]
      dsimp only [B, u]
      rw [mul_pow, mul_pow, ← Real.rpow_two, ← Real.rpow_mul hrs]
      have hexp : α * 2 = 2 * α + 1 - 1 := by ring
      rw [hexp]
      ring
    linarith [hbd_sq, hint_eq]
  have hu0 : u 0 ≤ 0 := by
    have h0_nn : u_nn 0 = 0 := by
      dsimp only [u_nn]
      rw [eLpNorm_congr_ae (h0_eq.mono fun ω hω ↦ sub_eq_zero.mpr hω)]
      change (eLpNorm (0 : Ω → ℝ) 2 P).toReal = 0
      simp
    simp [u, h0_nn]
  have hu_zero_on : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), u r ≤ 0 := fun r hr ↦ by
    have hgr := fractional_gronwall_Icc_of_intervalIntegrable (β := 2 * α + 1) (b := (T : ℝ))
      (a := fun _ ↦ (0 : ℝ)) (u := u) (g := fun _ ↦ (L_b : ℝ) ^ 2) (by linarith)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ sq_nonneg _) intervalIntegrable_const hu_int
      (fun _ _ ↦ sq_nonneg _) (fun _ _ _ _ _ ↦ le_rfl) hu0 hgron_step hr
      (fun k _ ↦ by simpa only [mul_zero] using intervalIntegrable_const)
    simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using hgr
  intro t ht
  have hut : u (t : ℝ) = 0 := le_antisymm (hu_zero_on (t : ℝ) ⟨t.coe_nonneg, ht⟩) (sq_nonneg _)
  have hunn_0 : u_nn t = 0 := by
    have hsq : (u_nn t) ^ 2 = 0 := by simpa [u, Real.toNNReal_coe] using hut
    exact sq_eq_zero_iff.mp hsq
  have he0 : eLpNorm (fun ω ↦ X₁ t ω - X₂ t ω) 2 P = 0 := by
    have hmem : MemLp (fun ω ↦ X₁ t ω - X₂ t ω) 2 P := (hX₁.memLp_two t ht).sub (hX₂.memLp_two t ht)
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    simp only [u_nn] at hunn_0
    rw [hunn_0, ENNReal.ofReal_zero]
  have hae0 := (eLpNorm_eq_zero_iff (by norm_num)).mp he0
  exact hae0.mono fun ω hω ↦ sub_eq_zero.mp hω

private lemma picard_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) (hq : 1 < 2 * (k : ℝ) * (α + 1 / 2))
    {b : ℝ≥0 → Ω → ℝ → ℝ}
    (hb_pred : ∀ Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Z →
      IsStronglyPredictable ℱ (fun s ω ↦ b s ω (Z s ω)))
    {L_b : ℝ≥0} (hb_lip : ∀ s ω x y, |b s ω x - b s ω y| ≤ (L_b : ℝ) * |x - y|)
    (hb0_lp : ∀ s ≤ T, MemLp (fun ω ↦ b s ω 0) (2 * k : ℕ) P)
    {M₀ : ℝ} (hb0_le : ∀ s ≤ T, (eLpNorm (fun ω ↦ b s ω 0) (2 * k : ℕ) P).toReal ≤ M₀)
    {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_lp : ∀ t ≤ T, MemLp (Z t) (2 * k : ℕ) P)
    {M_Z : ℝ} (hM_Z : 0 ≤ M_Z) (hZ_le : ∀ t ≤ T, (eLpNorm (Z t) (2 * k : ℕ) P).toReal ≤ M_Z) :
    ∃ J : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ J ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ J t ω)) ∧
      (∀ t ≤ T, MemLp (J t) (2 * k : ℕ) P) ∧
      (∃ M_J : ℝ, 0 ≤ M_J ∧ ∀ t ≤ T, (eLpNorm (J t) (2 * k : ℕ) P).toReal ≤ M_J) ∧
      (∀ t ≤ T, J t =ᵐ[P] fun ω ↦ hW.itoIntegral
        (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (Z s ω')) t ω) := by
  obtain ⟨C_inc, hC_inc_pos, hker_inc⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc
    hα_lo hα_hi
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ b s ω (Z s ω)
  have hG_pred : IsStronglyPredictable ℱ G := hb_pred Z hZ_pred
  have hG_lp : ∀ s ∈ Ioc 0 T, MemLp (G s) (2 * k : ℕ) P := fun s hs ↦
    (memLp_b_of_memLp hb_pred hb_lip hk hZ_pred (hb0_lp s hs.2) (hZ_lp s hs.2)).1
  let M_G : ℝ := M₀ + (L_b : ℝ) * M_Z
  have hM_G_nn : 0 ≤ M_G := by
    have hM₀_nn : 0 ≤ M₀ := (hb0_le 0 bot_le).trans' ENNReal.toReal_nonneg
    exact add_nonneg hM₀_nn (mul_nonneg L_b.coe_nonneg hM_Z)
  have hG_le : ∀ s ∈ Ioc 0 T, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M_G := fun s hs ↦ by
    have hmb := memLp_b_of_memLp hb_pred hb_lip hk hZ_pred (hb0_lp s hs.2) (hZ_lp s hs.2)
    exact hmb.2.trans (add_le_add (hb0_le s hs.2)
      (mul_le_mul_of_nonneg_left (hZ_le s hs.2) L_b.coe_nonneg))
  have hI_bi : ∀ t ≤ T, BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') := fun t ht ↦
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred hk
      (fun s hs ↦ hG_lp s ⟨hs.1, hs.2.trans ht⟩)
      (fun s hs ↦ hG_le s ⟨hs.1, hs.2.trans ht⟩)
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  let I_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if t ≤ T then hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t ω
    else 0
  have hI_adapt : StronglyAdapted ℱ I_raw := fun t ↦ by
    by_cases ht : t ≤ T
    · have heq : I_raw t =
          hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by
        ext ω; simp [I_raw, ht]
      rw [heq]
      exact (hW.isStronglyPredictable_itoIntegral hc (hI_bi t ht)).stronglyAdapted t
    · have heq : I_raw t = 0 := by ext ω; simp [I_raw, ht]
      rw [heq]
      exact stronglyMeasurable_const
  have hI_lp : ∀ t ≤ T, MemLp (I_raw t) (2 * k : ℕ) P := fun t ht ↦ by
    have heq : I_raw t =
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by
      ext ω; simp [I_raw, ht]
    rw [heq]
    refine memLp_kernel_itoIntegral_two_mul_of_le hW hc hk (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred
      (fun s hs ↦ hG_lp s ⟨hs.1, hs.2.trans ht⟩) measurable_const
      (fun s hs ↦ hG_le s ⟨hs.1, hs.2.trans ht⟩) ?_
    simpa only [mul_pow] using (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg).mul_const
      (M_G ^ 2)
  let C_mod_r : ℝ := Real.sqrt (k * (2 * k - 1)) * M_G * Real.sqrt C_inc
  have hC_mod_nn : 0 ≤ C_mod_r := by positivity
  let C_mod : ℝ≥0 := ⟨C_mod_r, hC_mod_nn⟩
  have hI_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ I_raw t ω - I_raw s ω) (2 * k : ℕ) P).toReal ≤
        (C_mod : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := fun s t hst ht ↦ by
    have hsT : s ≤ T := hst.trans ht
    have hfun : (fun ω ↦ I_raw t ω - I_raw s ω) = fun ω ↦
        hW.itoIntegral (fun r ω' ↦ volterraKernel α (t : ℝ) (r : ℝ) * G r ω') t ω -
        hW.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * G r ω') s ω := by
      ext ω; simp [I_raw, ht, hsT]
    rw [hfun]
    exact hker_inc hk hst hG_pred (fun r hr ↦ hG_lp r ⟨hr.1, hr.2.trans ht⟩) hM_G_nn
      (fun r hr ↦ hG_le r ⟨hr.1, hr.2.trans ht⟩)
  obtain ⟨J, hJ_pred, hJ_cont, hJ_mod⟩ :=
    exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le hI_adapt hk hq hI_lp hI_inc
  have hJ_eq : ∀ t ≤ T, J t =ᵐ[P] fun ω ↦ hW.itoIntegral
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (Z s ω')) t ω := fun t ht ↦ by
    filter_upwards [hJ_mod t ht] with ω hω
    simpa [I_raw, ht, G] using hω
  let M_J : ℝ := C_mod_r * (T : ℝ) ^ (α + 1 / 2)
  have hM_J_nn : 0 ≤ M_J := mul_nonneg hC_mod_nn (Real.rpow_nonneg T.coe_nonneg _)
  have hJ_bdd : ∀ t ≤ T, (eLpNorm (J t) (2 * k : ℕ) P).toReal ≤ M_J := fun t ht ↦ by
    have h0_eq : I_raw 0 =ᵐ[P] 0 := by
      have heq0 : I_raw 0 =
          hW.itoIntegral (fun s ω' ↦ volterraKernel α (0 : ℝ) (s : ℝ) * G s ω') 0 := by
        ext ω; simp [I_raw]
      rw [heq0]
      exact hW.itoIntegral_zero_ae_eq hc (hI_bi 0 bot_le)
    have hsub0 : J t =ᵐ[P] fun ω ↦ I_raw t ω - I_raw 0 ω := by
      filter_upwards [hJ_mod t ht, h0_eq] with ω h1 h2
      simp only [Pi.zero_apply] at h2
      linarith
    rw [eLpNorm_congr_ae hsub0]
    refine (hI_inc 0 t bot_le ht).trans ?_
    have hdt : (t : ℝ) - ((0 : ℝ≥0) : ℝ) = (t : ℝ) := by simp
    rw [hdt]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow t.coe_nonneg (by exact_mod_cast ht) (by linarith)) hC_mod_nn
  exact ⟨J, hJ_pred, hJ_cont, fun t ht ↦ (hI_lp t ht).ae_eq (hJ_mod t ht).symm,
    ⟨M_J, hM_J_nn, hJ_bdd⟩, hJ_eq⟩

private structure PicardNode {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ≥0) (k : ℕ) where
  inc : ℝ≥0 → Ω → ℝ
  inc_pred : IsStronglyPredictable ℱ inc
  inc_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ inc t ω)
  inc_lp : ∀ t ≤ T, MemLp (inc t) (2 * k : ℕ) P
  inc_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, (eLpNorm (inc t) (2 * k : ℕ) P).toReal ≤ M

/-- Existence of a general Lipschitz stochastic Volterra solution on `[0, T]` with continuous
integral part and uniform `L^{2k}` bounds via $\lambda$-weighted Picard iteration. -/
theorem exists_generalVolterraSVE_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) (hq : 1 < 2 * (k : ℝ) * (α + 1 / 2))
    {F : ℝ≥0 → Ω → ℝ} (hF_pred : IsStronglyPredictable ℱ F)
    (hF_lp : ∀ t ≤ T, MemLp (F t) (2 * k : ℕ) P)
    {M_F : ℝ} (hF_le : ∀ t ≤ T, (eLpNorm (F t) (2 * k : ℕ) P).toReal ≤ M_F)
    {b : ℝ≥0 → Ω → ℝ → ℝ}
    (hb_pred : ∀ Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Z →
      IsStronglyPredictable ℱ (fun s ω ↦ b s ω (Z s ω)))
    {L_b : ℝ≥0} (hb_lip : ∀ s ω x y, |b s ω x - b s ω y| ≤ (L_b : ℝ) * |x - y|)
    (hb0_lp : ∀ s ≤ T, MemLp (fun ω ↦ b s ω 0) (2 * k : ℕ) P)
    {M₀ : ℝ} (hb0_le : ∀ s ≤ T, (eLpNorm (fun ω ↦ b s ω 0) (2 * k : ℕ) P).toReal ≤ M₀) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      IsGeneralVolterraSolution ℱ P hW α T F b X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω - F t ω)) ∧
      (∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, (eLpNorm (X t) (2 * k : ℕ) P).toReal ≤ M) := by
  have hM_F_nn : 0 ≤ M_F := (hF_le 0 bot_le).trans' ENNReal.toReal_nonneg
  have hM₀_nn : 0 ≤ M₀ := (hb0_le 0 bot_le).trans' ENNReal.toReal_nonneg
  have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have h2_le_2k : (2 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  obtain ⟨C_inc_raw, hC_inc_pos, hker_inc⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc
    hα_lo hα_hi
  let K_wt : ℝ := (k : ℝ) * (2 * (k : ℝ) - 1) * (L_b : ℝ) ^ 2
  have hK_wt_nn : 0 ≤ K_wt := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    positivity
  obtain ⟨l, hl_pos, hl_int⟩ := exists_exp_weight_integral_le hα_lo T.coe_nonneg hK_wt_nn
  let node₀ : PicardNode ℱ P T k :=
    { inc := fun _ _ ↦ 0
      inc_pred := stronglyMeasurable_const
      inc_cont := .of_forall fun _ ↦ continuous_const
      inc_lp := fun _ _ ↦ MemLp.zero
      inc_bdd := ⟨0, le_rfl, fun _ _ ↦ by simp⟩ }
  have hStep : ∀ q : PicardNode ℱ P T k, ∃ q' : PicardNode ℱ P T k,
      ∀ t ≤ T, q'.inc t =ᵐ[P] fun ω ↦ hW.itoIntegral
        (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (F s ω' + q.inc s ω')) t ω := by
    intro q
    obtain ⟨M_q, hM_q_nn, hq_le⟩ := q.inc_bdd
    let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ F s ω + q.inc s ω
    have hZ_pred : IsStronglyPredictable ℱ Z := hF_pred.add q.inc_pred
    have hZ_lp : ∀ t ≤ T, MemLp (Z t) (2 * k : ℕ) P := fun t ht ↦ (hF_lp t ht).add (q.inc_lp t ht)
    have hZ_le : ∀ t ≤ T, (eLpNorm (Z t) (2 * k : ℕ) P).toReal ≤ M_F + M_q := fun t ht ↦
      (eLpNorm_add_toReal_le h1_le_2k (hF_lp t ht) (q.inc_lp t ht)).trans
        (add_le_add (hF_le t ht) (hq_le t ht))
    obtain ⟨J, hJ_pred, hJ_cont, hJ_lp, hJ_bdd, hJ_eq⟩ := picard_step hW hc hα_lo hα_hi hk hq
      hb_pred hb_lip hb0_lp hb0_le hZ_pred hZ_lp (add_nonneg hM_F_nn hM_q_nn) hZ_le
    exact ⟨⟨J, hJ_pred, hJ_cont, hJ_lp, hJ_bdd⟩, hJ_eq⟩
  let seq : ℕ → PicardNode ℱ P T k := Nat.rec node₀ fun _ q ↦ Classical.choose (hStep q)
  have hseq_eq : ∀ m : ℕ, ∀ t ≤ T, (seq (m + 1)).inc t =ᵐ[P] fun ω ↦ hW.itoIntegral
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        b s ω' (F s ω' + (seq m).inc s ω')) t ω := fun m ↦
    Classical.choose_spec (hStep (seq m))
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := (seq 1).inc_bdd
  have hwt_int : IntervalIntegrable (fun v : ℝ ↦ v ^ (2 * α) * Real.exp (-l * v))
      volume 0 (T : ℝ) := by
    have hmeas : Measurable (fun v : ℝ ↦ v ^ (2 * α) * Real.exp (-l * v)) :=
      (measurable_id.pow_const _).mul ((measurable_const.mul measurable_id).exp)
    refine (intervalIntegral.intervalIntegrable_rpow' (r := 2 * α) (by linarith)).mono_fun'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [uIoc_of_le T.coe_nonneg] at hv
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hv.1.le _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl_pos.le) hv.1.le))
  have hbi_seq : ∀ m : ℕ, ∀ t ≤ T, BrownianIntegrable ℱ P (fun s ω' ↦
      volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (F s ω' + (seq m).inc s ω')) := by
    intro m t ht
    obtain ⟨M_m, hM_m_nn, hm_le⟩ := (seq m).inc_bdd
    let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ F s ω + (seq m).inc s ω
    have hZ_pred : IsStronglyPredictable ℱ Z := hF_pred.add (seq m).inc_pred
    have hZ_lp : ∀ s ≤ T, MemLp (Z s) (2 * k : ℕ) P :=
      fun s hs ↦ (hF_lp s hs).add ((seq m).inc_lp s hs)
    have hZ_le : ∀ s ≤ T, (eLpNorm (Z s) (2 * k : ℕ) P).toReal ≤ M_F + M_m := fun s hs ↦
      (eLpNorm_add_toReal_le h1_le_2k (hF_lp s hs) ((seq m).inc_lp s hs)).trans
        (add_le_add (hF_le s hs) (hm_le s hs))
    refine brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) (hb_pred Z hZ_pred) hk
      (fun s hs ↦ (memLp_b_of_memLp hb_pred hb_lip hk hZ_pred (hb0_lp s (hs.2.trans ht))
        (hZ_lp s (hs.2.trans ht))).1)
      (M := M₀ + (L_b : ℝ) * (M_F + M_m))
      (fun s hs ↦ by
        have hsT : s ≤ T := hs.2.trans ht
        exact (memLp_b_of_memLp hb_pred hb_lip hk hZ_pred (hb0_lp s hsT) (hZ_lp s hsT)).2.trans
          (add_le_add (hb0_le s hsT) (mul_le_mul_of_nonneg_left (hZ_le s hsT) L_b.coe_nonneg)))
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hcontract : ∀ m : ℕ, ∀ t ≤ T,
      (eLpNorm (fun ω ↦ (seq (m + 1)).inc t ω - (seq m).inc t ω) (2 * k : ℕ) P).toReal ≤
        M₁ * (1 / 2 : ℝ) ^ m * Real.exp (l * (t : ℝ) / 2) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      have hsub0 : (fun ω ↦ (seq 1).inc t ω - (seq 0).inc t ω) = (seq 1).inc t := by
        ext ω; simp [seq, node₀]
      rw [show (0 + 1 : ℕ) = 1 from rfl, hsub0, pow_zero, mul_one]
      calc (eLpNorm ((seq 1).inc t) (2 * k : ℕ) P).toReal
          ≤ M₁ := hM₁ t ht
        _ = M₁ * 1 := (mul_one M₁).symm
        _ ≤ M₁ * Real.exp (l * (t : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) hM₁_nn
    | succ m ih =>
      intro t ht
      let R_m : ℝ := M₁ * (1 / 2 : ℝ) ^ m
      have hR_m_nn : 0 ≤ R_m := by positivity
      let Z₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ F s ω + (seq (m + 1)).inc s ω
      let Z₀ : ℝ≥0 → Ω → ℝ := fun s ω ↦ F s ω + (seq m).inc s ω
      have hZ₁_pred : IsStronglyPredictable ℱ Z₁ := hF_pred.add (seq (m + 1)).inc_pred
      have hZ₀_pred : IsStronglyPredictable ℱ Z₀ := hF_pred.add (seq m).inc_pred
      let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ b s ω (Z₁ s ω) - b s ω (Z₀ s ω)
      have hG_pred : IsStronglyPredictable ℱ G :=
        (hb_pred Z₁ hZ₁_pred).sub (hb_pred Z₀ hZ₀_pred)
      have hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * k : ℕ) P := fun s hs ↦ by
        have hsT : s ≤ T := hs.2.trans ht
        have hb1 := (memLp_b_of_memLp hb_pred hb_lip hk hZ₁_pred (hb0_lp s hsT)
          ((hF_lp s hsT).add ((seq (m + 1)).inc_lp s hsT))).1
        have hb0 := (memLp_b_of_memLp hb_pred hb_lip hk hZ₀_pred (hb0_lp s hsT)
          ((hF_lp s hsT).add ((seq m).inc_lp s hsT))).1
        exact hb1.sub hb0
      let B : ℝ → ℝ := fun s ↦ (L_b : ℝ) * R_m * Real.exp (l * s / 2)
      have hB_meas : Measurable B :=
        measurable_const.mul ((measurable_const.mul measurable_id).div_const 2).exp
      have hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ B (s : ℝ) := fun s hs ↦ by
        have hsT : s ≤ T := hs.2.trans ht
        have hG_aesm : AEStronglyMeasurable (G s) P :=
          ((hG_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
        have hdiff_s : (fun ω ↦ Z₁ s ω - Z₀ s ω) =
            fun ω ↦ (seq (m + 1)).inc s ω - (seq m).inc s ω := by
          ext ω; dsimp only [Z₁, Z₀]; ring
        have hpt : ∀ ω : Ω, ‖G s ω‖ ≤ (L_b : ℝ) * |(seq (m + 1)).inc s ω - (seq m).inc s ω| :=
          fun ω ↦ by
          rw [Real.norm_eq_abs]
          refine (hb_lip s ω (Z₁ s ω) (Z₀ s ω)).trans_eq ?_
          congr 1; simp [Z₁, Z₀]
        have he_le : eLpNorm (G s) (2 * k : ℕ) P ≤
            eLpNorm (fun ω ↦ (L_b : ℝ) * |(seq (m + 1)).inc s ω - (seq m).inc s ω|)
              (2 * k : ℕ) P :=
          eLpNorm_mono_real hG_aesm hpt
        have hdiff_mem : MemLp (fun ω ↦ (seq (m + 1)).inc s ω - (seq m).inc s ω) (2 * k : ℕ) P :=
          ((seq (m + 1)).inc_lp s hsT).sub ((seq m).inc_lp s hsT)
        have hsmul_lp := (hdiff_mem.abs).const_mul (L_b : ℝ)
        have he_eq : (eLpNorm (fun ω ↦ (L_b : ℝ) * |(seq (m + 1)).inc s ω - (seq m).inc s ω|)
            (2 * k : ℕ) P).toReal =
            (L_b : ℝ) * (eLpNorm (fun ω ↦ (seq (m + 1)).inc s ω - (seq m).inc s ω)
              (2 * k : ℕ) P).toReal := by
          have hsm : (fun ω ↦ (L_b : ℝ) * |(seq (m + 1)).inc s ω - (seq m).inc s ω|) =
              (L_b : ℝ) • fun ω ↦ |(seq (m + 1)).inc s ω - (seq m).inc s ω| := by
            ext ω; simp [smul_eq_mul]
          have hnorm : (fun ω ↦ |(seq (m + 1)).inc s ω - (seq m).inc s ω|) =
              fun ω ↦ ‖(seq (m + 1)).inc s ω - (seq m).inc s ω‖ := by
            ext ω; exact (Real.norm_eq_abs _).symm
          rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
            ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg L_b.coe_nonneg, hnorm,
            eLpNorm_norm _ hdiff_mem.aestronglyMeasurable]
        calc (eLpNorm (G s) (2 * k : ℕ) P).toReal
            ≤ (eLpNorm (fun ω ↦ (L_b : ℝ) * |(seq (m + 1)).inc s ω - (seq m).inc s ω|)
                (2 * k : ℕ) P).toReal :=
              ENNReal.toReal_mono hsmul_lp.eLpNorm_ne_top he_le
          _ = (L_b : ℝ) * (eLpNorm (fun ω ↦ (seq (m + 1)).inc s ω - (seq m).inc s ω)
                (2 * k : ℕ) P).toReal := he_eq
          _ ≤ (L_b : ℝ) * (R_m * Real.exp (l * (s : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (ih s hsT) L_b.coe_nonneg
          _ = B (s : ℝ) := by dsimp only [B]; ring
      have hB_int : IntervalIntegrable (fun s ↦ (volterraKernel α (t : ℝ) s * B s) ^ 2)
          volume 0 (t : ℝ) := by
        have hmeas_fb : Measurable (fun s ↦ (volterraKernel α (t : ℝ) s * B s) ^ 2) :=
          ((measurable_volterraKernel α (t : ℝ)).mul hB_meas).pow_const 2
        refine ((intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg).const_mul
          (((L_b : ℝ) * R_m * Real.exp (l * (t : ℝ) / 2)) ^ 2)).mono_fun'
          hmeas_fb.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [uIoc_of_le t.coe_nonneg] at hs
        have hB_le_t : |B s| ≤ (L_b : ℝ) * R_m * Real.exp (l * (t : ℝ) / 2) := by
          rw [abs_of_nonneg (by dsimp only [B]; positivity)]
          dsimp only [B]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (mul_nonneg L_b.coe_nonneg hR_m_nn)
          nlinarith [hl_pos, show s ≤ (t : ℝ) from hs.2]
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow,
          mul_comm (((L_b : ℝ) * R_m * Real.exp (l * (t : ℝ) / 2)) ^ 2) _]
        refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg _)
        simpa [abs_of_nonneg (by positivity : 0 ≤ (L_b : ℝ) * R_m * Real.exp (l * (t : ℝ) / 2))]
          using hB_le_t
      have hbd := eLpNorm_kernel_itoIntegral_two_mul_le_of_le hW hc hk
        (measurable_volterraKernel α (t : ℝ))
        (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
        hG_pred hG_lp hB_meas hB_le hB_int
      have hae_step : (fun ω ↦ (seq (m + 2)).inc t ω - (seq (m + 1)).inc t ω) =ᵐ[P]
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω) t := by
        have hsub_i :=
          (hW.itoIntegral_sub_indist hc (hbi_seq (m + 1) t ht) (hbi_seq m t ht)).ae_eq_eval t
        have hsub_eq : (fun s : ℝ≥0 ↦ fun ω ↦
            volterraKernel α (t : ℝ) (s : ℝ) * b s ω (F s ω + (seq (m + 1)).inc s ω)) -
            (fun s : ℝ≥0 ↦ fun ω ↦
            volterraKernel α (t : ℝ) (s : ℝ) * b s ω (F s ω + (seq m).inc s ω)) =
            fun (s : ℝ≥0) ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω := by
          ext s ω; simp [G, Z₁, Z₀, mul_sub]
        rw [hsub_eq] at hsub_i
        filter_upwards [hseq_eq (m + 1) t ht, hseq_eq m t ht, hsub_i] with ω h1 h2 h3
        rw [h1, h2]
        simp only [Pi.sub_apply] at h3
        exact h3.symm
      have hint_rewrite : ∫ s in (0 : ℝ)..(t : ℝ), (volterraKernel α (t : ℝ) s * B s) ^ 2 =
          R_m ^ 2 * Real.exp (l * (t : ℝ)) * (L_b : ℝ) ^ 2 *
            ∫ v in (0 : ℝ)..(t : ℝ), v ^ (2 * α) * Real.exp (-l * v) := by
        have hcov : ∫ v in (0 : ℝ)..(t : ℝ), v ^ (2 * α) * Real.exp (-l * v) =
            ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (2 * α) * Real.exp (-l * ((t : ℝ) - s)) := by
          have hc_sub := intervalIntegral.integral_comp_sub_left
            (fun v ↦ v ^ (2 * α) * Real.exp (-l * v)) (t : ℝ) (a := (0 : ℝ)) (b := (t : ℝ))
          simpa using hc_sub.symm
        rw [hcov, ← intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_of_le t.coe_nonneg,
          intervalIntegral.integral_of_le t.coe_nonneg,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2.le
        rw [volterraKernel_def, ite_eq_left hs.2]
        dsimp only [B]
        rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_two, ← Real.rpow_mul hts, mul_comm α 2,
          ← Real.exp_nat_mul]
        have hexp_mul : Real.exp (l * (t : ℝ)) * Real.exp (-l * ((t : ℝ) - s)) =
            Real.exp ((2 : ℕ) * (l * s / 2)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        calc ((t : ℝ) - s) ^ (2 * α) * ((L_b : ℝ) ^ 2 * R_m ^ 2 * Real.exp (↑(2 : ℕ) * (l * s / 2)))
            = R_m ^ 2 * (L_b : ℝ) ^ 2 * ((t : ℝ) - s) ^ (2 * α) *
                (Real.exp (l * (t : ℝ)) * Real.exp (-l * ((t : ℝ) - s))) := by
              rw [hexp_mul]; ring
          _ = R_m ^ 2 * Real.exp (l * (t : ℝ)) * (L_b : ℝ) ^ 2 *
                (((t : ℝ) - s) ^ (2 * α) * Real.exp (-l * ((t : ℝ) - s))) := by ring
      have hint_mono : ∫ v in (0 : ℝ)..(t : ℝ), v ^ (2 * α) * Real.exp (-l * v) ≤
          ∫ v in (0 : ℝ)..(T : ℝ), v ^ (2 * α) * Real.exp (-l * v) := by
        refine intervalIntegral.integral_mono_interval le_rfl t.coe_nonneg
          (by exact_mod_cast ht) ?_ hwt_int
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        exact mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.exp_pos _).le
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (2 * (k : ℝ) - 1) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
        positivity
      have hsq_bound : ((k : ℝ) * (2 * (k : ℝ) - 1)) *
          ∫ s in (0 : ℝ)..(t : ℝ), (volterraKernel α (t : ℝ) s * B s) ^ 2 ≤
          R_m ^ 2 * Real.exp (l * (t : ℝ)) * (1 / 4 : ℝ) := by
        rw [hint_rewrite]
        calc ((k : ℝ) * (2 * (k : ℝ) - 1)) *
              (R_m ^ 2 * Real.exp (l * (t : ℝ)) * (L_b : ℝ) ^ 2 *
                ∫ v in (0 : ℝ)..(t : ℝ), v ^ (2 * α) * Real.exp (-l * v))
            = R_m ^ 2 * Real.exp (l * (t : ℝ)) *
                (K_wt * ∫ v in (0 : ℝ)..(t : ℝ), v ^ (2 * α) * Real.exp (-l * v)) := by
              dsimp only [K_wt]; ring
          _ ≤ R_m ^ 2 * Real.exp (l * (t : ℝ)) *
                (K_wt * ∫ v in (0 : ℝ)..(T : ℝ), v ^ (2 * α) * Real.exp (-l * v)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hint_mono hK_wt_nn) (by positivity)
          _ ≤ R_m ^ 2 * Real.exp (l * (t : ℝ)) * (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hl_int (by positivity)
      rw [eLpNorm_congr_ae hae_step]
      refine hbd.trans ?_
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), (volterraKernel α (t : ℝ) s * B s) ^ 2 :=
        intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _
      calc Real.sqrt (k * (2 * k - 1)) *
            Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (volterraKernel α (t : ℝ) s * B s) ^ 2)
          = Real.sqrt (((k : ℝ) * (2 * (k : ℝ) - 1)) *
              ∫ s in (0 : ℝ)..(t : ℝ), (volterraKernel α (t : ℝ) s * B s) ^ 2) :=
            (Real.sqrt_mul hk_nn _).symm
        _ ≤ Real.sqrt (R_m ^ 2 * Real.exp (l * (t : ℝ)) * (1 / 4 : ℝ)) :=
            Real.sqrt_le_sqrt hsq_bound
        _ = R_m * Real.exp (l * (t : ℝ) / 2) * (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg R_m),
              Real.sqrt_sq hR_m_nn, ← Real.exp_half]
            have hhalf : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
              rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [hhalf]
        _ = M₁ * (1 / 2 : ℝ) ^ (m + 1) * Real.exp (l * (t : ℝ) / 2) := by
            dsimp only [R_m]; rw [pow_succ]; ring
  let R : ℝ := M₁ * Real.exp (l * (T : ℝ) / 2)
  have hR_nn : 0 ≤ R := by positivity
  have hsub_R : ∀ m : ℕ, ∀ t ≤ T,
      (eLpNorm (fun ω ↦ (seq (m + 1)).inc t ω - (seq m).inc t ω) (2 * k : ℕ) P).toReal ≤
        R * (1 / 2 : ℝ) ^ m := fun m t ht ↦ by
    refine (hcontract m t ht).trans ?_
    have hexp_le : Real.exp (l * (t : ℝ) / 2) ≤ Real.exp (l * (T : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hl_pos, show (t : ℝ) ≤ (T : ℝ) from ht])
    calc M₁ * (1 / 2 : ℝ) ^ m * Real.exp (l * (t : ℝ) / 2)
        ≤ M₁ * (1 / 2 : ℝ) ^ m * Real.exp (l * (T : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = R * (1 / 2 : ℝ) ^ m := by dsimp only [R]; ring
  have hlim_ex : ∀ t ≤ T, ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧ MemLp g (2 * k : ℕ) P ∧
      ∀ m : ℕ, (eLpNorm (fun ω ↦ g ω - (seq m).inc t ω) (2 * k : ℕ) P).toReal ≤
        2 * R * (1 / 2 : ℝ) ^ m := fun t ht ↦
    exists_stronglyMeasurable_tendsto_eLpNorm_of_sub_le (ℱ t) (ℱ.le t) hk hR_nn
      (fun m ↦ ((seq m).inc_pred.stronglyAdapted t))
      (fun m ↦ (seq m).inc_lp t ht)
      (fun m ↦ hsub_R m t ht)
  let J_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if ht : t ≤ T then Classical.choose (hlim_ex t ht) ω else 0
  have hJ_raw_adapt : StronglyAdapted ℱ J_raw := fun t ↦ by
    by_cases ht : t ≤ T
    · have heq : J_raw t = Classical.choose (hlim_ex t ht) := by
        ext ω; simp [J_raw, ht]
      rw [heq]
      exact (Classical.choose_spec (hlim_ex t ht)).1
    · have heq : J_raw t = 0 := by ext ω; simp [J_raw, ht]
      rw [heq]
      exact stronglyMeasurable_const
  have hJ_raw_lp : ∀ t ≤ T, MemLp (J_raw t) (2 * k : ℕ) P := fun t ht ↦ by
    have heq : J_raw t = Classical.choose (hlim_ex t ht) := by ext ω; simp [J_raw, ht]
    rw [heq]
    exact (Classical.choose_spec (hlim_ex t ht)).2.1
  have hJ_raw_rate : ∀ t ≤ T, ∀ m : ℕ,
      (eLpNorm (fun ω ↦ J_raw t ω - (seq m).inc t ω) (2 * k : ℕ) P).toReal ≤
        2 * R * (1 / 2 : ℝ) ^ m := fun t ht m ↦ by
    have heq : J_raw t = Classical.choose (hlim_ex t ht) := by ext ω; simp [J_raw, ht]
    rw [heq]
    exact (Classical.choose_spec (hlim_ex t ht)).2.2 m
  have hJ_raw_le : ∀ t ≤ T, (eLpNorm (J_raw t) (2 * k : ℕ) P).toReal ≤ 2 * R := fun t ht ↦ by
    have h0 : (fun ω ↦ J_raw t ω - (seq 0).inc t ω) = J_raw t := by
      ext ω; simp [seq, node₀]
    simpa [h0] using hJ_raw_rate t ht 0
  have hseq_unif : ∀ m : ℕ, ∀ t ≤ T, (eLpNorm ((seq m).inc t) (2 * k : ℕ) P).toReal ≤ 4 * R := by
    intro m t ht
    have hsplit : (seq m).inc t = fun ω ↦ ((seq m).inc t ω - J_raw t ω) + J_raw t ω := by
      ext ω; ring
    have hneg : (fun ω ↦ (seq m).inc t ω - J_raw t ω) =
        fun ω ↦ -(J_raw t ω - (seq m).inc t ω) := by
      ext ω; ring
    have hdiff_lp : MemLp (fun ω ↦ (seq m).inc t ω - J_raw t ω) (2 * k : ℕ) P :=
      ((seq m).inc_lp t ht).sub (hJ_raw_lp t ht)
    have hdiff_le : (eLpNorm (fun ω ↦ (seq m).inc t ω - J_raw t ω) (2 * k : ℕ) P).toReal ≤
        2 * R * (1 / 2 : ℝ) ^ m := by
      rw [hneg]
      change (eLpNorm (-(fun ω ↦ J_raw t ω - (seq m).inc t ω)) (2 * k : ℕ) P).toReal ≤
        2 * R * (1 / 2) ^ m
      rw [eLpNorm_neg]
      exact hJ_raw_rate t ht m
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hsplit]
    calc (eLpNorm (fun ω ↦ ((seq m).inc t ω - J_raw t ω) + J_raw t ω) (2 * k : ℕ) P).toReal
        ≤ (eLpNorm (fun ω ↦ (seq m).inc t ω - J_raw t ω) (2 * k : ℕ) P).toReal +
            (eLpNorm (J_raw t) (2 * k : ℕ) P).toReal :=
          eLpNorm_add_toReal_le h1_le_2k hdiff_lp (hJ_raw_lp t ht)
      _ ≤ 2 * R * (1 / 2 : ℝ) ^ m + 2 * R := add_le_add hdiff_le (hJ_raw_le t ht)
      _ ≤ 2 * R * 1 + 2 * R :=
          add_le_add (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg zero_le_two hR_nn)) le_rfl
      _ = 4 * R := by ring
  let M_unif_G : ℝ := M₀ + (L_b : ℝ) * (M_F + 4 * R)
  have hM_unif_G_nn : 0 ≤ M_unif_G := by positivity
  let C_unif_r : ℝ := Real.sqrt (k * (2 * k - 1)) * M_unif_G * Real.sqrt C_inc_raw
  have hC_unif_nn : 0 ≤ C_unif_r := by positivity
  let C_unif : ℝ≥0 := ⟨C_unif_r, hC_unif_nn⟩
  have hJ_raw_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ J_raw t ω - J_raw s ω) (2 * k : ℕ) P).toReal ≤
        (C_unif : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := by
    intro s t hst ht
    have hsT : s ≤ T := hst.trans ht
    have hlim_rhs : Tendsto (fun m : ℕ ↦ (C_unif : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) +
        4 * R * (1 / 2 : ℝ) ^ (m + 1)) atTop
        (𝓝 ((C_unif : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2))) := by
      have hp0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hp1 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
        hp0.comp (tendsto_add_atTop_nat 1)
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (hp1.const_mul (4 * R))
    refine ge_of_tendsto hlim_rhs (Eventually.of_forall fun m ↦ ?_)
    let Z_m : ℝ≥0 → Ω → ℝ := fun r ω ↦ F r ω + (seq m).inc r ω
    have hZ_m_pred : IsStronglyPredictable ℱ Z_m := hF_pred.add (seq m).inc_pred
    let G_m : ℝ≥0 → Ω → ℝ := fun r ω ↦ b r ω (Z_m r ω)
    have hG_m_pred : IsStronglyPredictable ℱ G_m := hb_pred Z_m hZ_m_pred
    have hG_m_lp : ∀ r ∈ Ioc 0 t, MemLp (G_m r) (2 * k : ℕ) P := fun r hr ↦
      (memLp_b_of_memLp hb_pred hb_lip hk hZ_m_pred (hb0_lp r (hr.2.trans ht))
        ((hF_lp r (hr.2.trans ht)).add ((seq m).inc_lp r (hr.2.trans ht)))).1
    have hG_m_le : ∀ r ∈ Ioc 0 t, (eLpNorm (G_m r) (2 * k : ℕ) P).toReal ≤ M_unif_G := fun r hr ↦ by
      have hrT : r ≤ T := hr.2.trans ht
      have hZ_le_r : (eLpNorm (Z_m r) (2 * k : ℕ) P).toReal ≤ M_F + 4 * R :=
        (eLpNorm_add_toReal_le h1_le_2k (hF_lp r hrT) ((seq m).inc_lp r hrT)).trans
          (add_le_add (hF_le r hrT) (hseq_unif m r hrT))
      exact (memLp_b_of_memLp hb_pred hb_lip hk hZ_m_pred (hb0_lp r hrT)
        ((hF_lp r hrT).add ((seq m).inc_lp r hrT))).2.trans
        (add_le_add (hb0_le r hrT) (mul_le_mul_of_nonneg_left hZ_le_r L_b.coe_nonneg))
    have hseq_inc : (eLpNorm (fun ω ↦ (seq (m + 1)).inc t ω - (seq (m + 1)).inc s ω)
        (2 * k : ℕ) P).toReal ≤ (C_unif : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := by
      have hae_sub : (fun ω ↦ (seq (m + 1)).inc t ω - (seq (m + 1)).inc s ω) =ᵐ[P] fun ω ↦
          hW.itoIntegral (fun r ω' ↦ volterraKernel α (t : ℝ) (r : ℝ) * G_m r ω') t ω -
          hW.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * G_m r ω') s ω := by
        filter_upwards [hseq_eq m t ht, hseq_eq m s hsT] with ω h1 h2
        simp [G_m, Z_m, h1, h2]
      rw [eLpNorm_congr_ae hae_sub]
      exact hker_inc hk hst hG_m_pred hG_m_lp hM_unif_G_nn hG_m_le
    have hdecomp : (fun ω ↦ J_raw t ω - J_raw s ω) = fun ω ↦
        (J_raw t ω - (seq (m + 1)).inc t ω) +
          (((seq (m + 1)).inc t ω - (seq (m + 1)).inc s ω) +
            ((seq (m + 1)).inc s ω - J_raw s ω)) := by
      ext ω; ring
    have hneg_s : (fun ω ↦ (seq (m + 1)).inc s ω - J_raw s ω) =
        fun ω ↦ -(J_raw s ω - (seq (m + 1)).inc s ω) := by
      ext ω; ring
    have hs_err : (eLpNorm (fun ω ↦ (seq (m + 1)).inc s ω - J_raw s ω) (2 * k : ℕ) P).toReal ≤
        2 * R * (1 / 2 : ℝ) ^ (m + 1) := by
      rw [hneg_s]
      change (eLpNorm (-(fun ω ↦ J_raw s ω - (seq (m + 1)).inc s ω)) (2 * k : ℕ) P).toReal ≤
        2 * R * (1 / 2) ^ (m + 1)
      rw [eLpNorm_neg]
      exact hJ_raw_rate s hsT (m + 1)
    have ht_lp := (hJ_raw_lp t ht).sub ((seq (m + 1)).inc_lp t ht)
    have hmid_lp := ((seq (m + 1)).inc_lp t ht).sub ((seq (m + 1)).inc_lp s hsT)
    have hs_lp := ((seq (m + 1)).inc_lp s hsT).sub (hJ_raw_lp s hsT)
    rw [hdecomp]
    calc (eLpNorm (fun ω ↦ (J_raw t ω - (seq (m + 1)).inc t ω) +
            (((seq (m + 1)).inc t ω - (seq (m + 1)).inc s ω) +
              ((seq (m + 1)).inc s ω - J_raw s ω))) (2 * k : ℕ) P).toReal
        ≤ (eLpNorm (fun ω ↦ J_raw t ω - (seq (m + 1)).inc t ω) (2 * k : ℕ) P).toReal +
            (eLpNorm (fun ω ↦ ((seq (m + 1)).inc t ω - (seq (m + 1)).inc s ω) +
              ((seq (m + 1)).inc s ω - J_raw s ω)) (2 * k : ℕ) P).toReal :=
          eLpNorm_add_toReal_le h1_le_2k ht_lp (hmid_lp.add hs_lp)
      _ ≤ (eLpNorm (fun ω ↦ J_raw t ω - (seq (m + 1)).inc t ω) (2 * k : ℕ) P).toReal +
            ((eLpNorm (fun ω ↦ (seq (m + 1)).inc t ω - (seq (m + 1)).inc s ω)
              (2 * k : ℕ) P).toReal +
              (eLpNorm (fun ω ↦ (seq (m + 1)).inc s ω - J_raw s ω) (2 * k : ℕ) P).toReal) :=
          add_le_add le_rfl (eLpNorm_add_toReal_le h1_le_2k hmid_lp hs_lp)
      _ ≤ 2 * R * (1 / 2 : ℝ) ^ (m + 1) +
            ((C_unif : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) +
              2 * R * (1 / 2 : ℝ) ^ (m + 1)) :=
          add_le_add (hJ_raw_rate t ht (m + 1)) (add_le_add hseq_inc hs_err)
      _ = (C_unif : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) + 4 * R * (1 / 2 : ℝ) ^ (m + 1) := by
          ring
  obtain ⟨J, hJ_pred, hJ_cont, hJ_mod⟩ :=
    exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le hJ_raw_adapt hk hq hJ_raw_lp hJ_raw_inc
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ F t ω + J t ω
  have hX_pred : IsStronglyPredictable ℱ X := hF_pred.add hJ_pred
  have hX_lp : ∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P := fun t ht ↦
    (hF_lp t ht).add ((hJ_raw_lp t ht).ae_eq (hJ_mod t ht).symm)
  have hX_le : ∀ t ≤ T, (eLpNorm (X t) (2 * k : ℕ) P).toReal ≤ M_F + 2 * R := fun t ht ↦ by
    have hJ_lp_t : MemLp (J t) (2 * k : ℕ) P := (hJ_raw_lp t ht).ae_eq (hJ_mod t ht).symm
    have hJ_le_t : (eLpNorm (J t) (2 * k : ℕ) P).toReal ≤ 2 * R := by
      rw [eLpNorm_congr_ae (hJ_mod t ht)]
      exact hJ_raw_le t ht
    exact (eLpNorm_add_toReal_le h1_le_2k (hF_lp t ht) hJ_lp_t).trans
      (add_le_add (hF_le t ht) hJ_le_t)
  have hX_lp2 : ∀ t ≤ T, MemLp (X t) 2 P := fun t ht ↦ (hX_lp t ht).mono_exponent h2_le_2k
  have hX_le2 : ∀ t ≤ T, (eLpNorm (X t) 2 P).toReal ≤ M_F + 2 * R := fun t ht ↦
    (ENNReal.toReal_mono (hX_lp t ht).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le h2_le_2k)).trans (hX_le t ht)
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hbi_X : ∀ t ≤ T, BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (X s ω')) := fun t ht ↦ by
    refine brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) (hb_pred X hX_pred) hk
      (fun s hs ↦ (memLp_b_of_memLp hb_pred hb_lip hk hX_pred (hb0_lp s (hs.2.trans ht))
        (hX_lp s (hs.2.trans ht))).1)
      (M := M₀ + (L_b : ℝ) * (M_F + 2 * R))
      (fun s hs ↦ by
        have hsT : s ≤ T := hs.2.trans ht
        exact (memLp_b_of_memLp hb_pred hb_lip hk hX_pred (hb0_lp s hsT) (hX_lp s hsT)).2.trans
          (add_le_add (hb0_le s hsT) (mul_le_mul_of_nonneg_left (hX_le s hsT) L_b.coe_nonneg)))
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hX_eq_ae : ∀ t ≤ T, X t =ᵐ[P] fun ω ↦ F t ω +
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (X s ω')) t ω := by
    intro t ht
    let D : Ω → ℝ := fun ω ↦ X t ω - (F t ω +
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (X s ω')) t ω)
    have hD_lp : MemLp D 2 P :=
      (hX_lp2 t ht).sub ((hF_lp t ht).mono_exponent h2_le_2k |>.add
        (hW.memLp_itoIntegral hc (hbi_X t ht) t))
    let C_err : ℝ := R + (L_b : ℝ) * (2 * R) *
      Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (volterraKernel α (t : ℝ) s) ^ 2)
    have hC_err_nn : 0 ≤ C_err := by positivity
    have hD_le : ∀ m : ℕ, (eLpNorm D 2 P).toReal ≤ C_err * (1 / 2 : ℝ) ^ m := fun m ↦ by
      let Z_m : ℝ≥0 → Ω → ℝ := fun r ω ↦ F r ω + (seq m).inc r ω
      have hZ_m_pred : IsStronglyPredictable ℱ Z_m := hF_pred.add (seq m).inc_pred
      let G_m : ℝ≥0 → Ω → ℝ := fun r ω ↦ b r ω (Z_m r ω) - b r ω (X r ω)
      have hG_m_pred : IsStronglyPredictable ℱ G_m :=
        (hb_pred Z_m hZ_m_pred).sub (hb_pred X hX_pred)
      have hG_m_lp : ∀ s ∈ Ioc 0 t, MemLp (G_m s) (2 * 1 : ℕ) P := fun s hs ↦ by
        have hsT : s ≤ T := hs.2.trans ht
        have hb_zm := (memLp_b_of_memLp hb_pred hb_lip hk hZ_m_pred (hb0_lp s hsT)
          ((hF_lp s hsT).add ((seq m).inc_lp s hsT))).1.mono_exponent h2_le_2k
        have hb_x := (memLp_b_of_memLp hb_pred hb_lip hk hX_pred (hb0_lp s hsT)
          (hX_lp s hsT)).1.mono_exponent h2_le_2k
        exact h2_eq ▸ (hb_zm.sub hb_x)
      have hG_m_le : ∀ s ∈ Ioc 0 t,
          (eLpNorm (G_m s) (2 * 1 : ℕ) P).toReal ≤ (L_b : ℝ) * (2 * R * (1 / 2 : ℝ) ^ m) := by
        intro s hs
        have hsT : s ≤ T := hs.2.trans ht
        have hG_aesm : AEStronglyMeasurable (G_m s) P :=
          ((hG_m_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
        have hdiff_s : (fun ω ↦ Z_m s ω - X s ω) = fun ω ↦ (seq m).inc s ω - J s ω := by
          ext ω; dsimp only [Z_m, X]; ring
        have hpt : ∀ ω : Ω, ‖G_m s ω‖ ≤ (L_b : ℝ) * |(seq m).inc s ω - J s ω| := fun ω ↦ by
          rw [Real.norm_eq_abs]
          refine (hb_lip s ω (Z_m s ω) (X s ω)).trans_eq ?_
          congr 1; simp [Z_m, X]
        have he_le : eLpNorm (G_m s) (2 * 1 : ℕ) P ≤
            eLpNorm (fun ω ↦ (L_b : ℝ) * |(seq m).inc s ω - J s ω|) (2 * 1 : ℕ) P :=
          eLpNorm_mono_real hG_aesm hpt
        have hdiff_2k : MemLp (fun ω ↦ (seq m).inc s ω - J s ω) (2 * k : ℕ) P :=
          ((seq m).inc_lp s hsT).sub ((hJ_raw_lp s hsT).ae_eq (hJ_mod s hsT).symm)
        have hdiff_2 : MemLp (fun ω ↦ (seq m).inc s ω - J s ω) (2 * 1 : ℕ) P :=
          h2_eq ▸ (hdiff_2k.mono_exponent h2_le_2k)
        have hsmul_lp := (hdiff_2.abs).const_mul (L_b : ℝ)
        have he_eq :
            (eLpNorm (fun ω ↦ (L_b : ℝ) * |(seq m).inc s ω - J s ω|) (2 * 1 : ℕ) P).toReal =
            (L_b : ℝ) * (eLpNorm (fun ω ↦ (seq m).inc s ω - J s ω) (2 * 1 : ℕ) P).toReal := by
          have hsm : (fun ω ↦ (L_b : ℝ) * |(seq m).inc s ω - J s ω|) =
              (L_b : ℝ) • fun ω ↦ |(seq m).inc s ω - J s ω| := by ext ω; simp [smul_eq_mul]
          have hnorm : (fun ω ↦ |(seq m).inc s ω - J s ω|) = fun ω ↦ ‖(seq m).inc s ω - J s ω‖ := by
            ext ω; exact (Real.norm_eq_abs _).symm
          rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
            ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg L_b.coe_nonneg, hnorm,
            eLpNorm_norm _ hdiff_2.aestronglyMeasurable]
        have hdiff_bound : (eLpNorm (fun ω ↦ (seq m).inc s ω - J s ω) (2 * 1 : ℕ) P).toReal ≤
            2 * R * (1 / 2 : ℝ) ^ m := by
          have hae_s : (fun ω ↦ (seq m).inc s ω - J s ω) =ᵐ[P]
              fun ω ↦ -(J_raw s ω - (seq m).inc s ω) := by
            filter_upwards [hJ_mod s hsT] with ω hω
            rw [hω]; ring
          have h2_le := ENNReal.toReal_mono hdiff_2k.eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le h2_le_2k)
          rw [← h2_eq]
          refine h2_le.trans ?_
          rw [eLpNorm_congr_ae hae_s]
          change (eLpNorm (-(fun ω ↦ J_raw s ω - (seq m).inc s ω)) (2 * k : ℕ) P).toReal ≤
            2 * R * (1 / 2) ^ m
          rw [eLpNorm_neg]
          exact hJ_raw_rate s hsT m
        calc (eLpNorm (G_m s) (2 * 1 : ℕ) P).toReal
            ≤ (eLpNorm (fun ω ↦ (L_b : ℝ) * |(seq m).inc s ω - J s ω|) (2 * 1 : ℕ) P).toReal :=
              ENNReal.toReal_mono hsmul_lp.eLpNorm_ne_top he_le
          _ = (L_b : ℝ) * (eLpNorm (fun ω ↦ (seq m).inc s ω - J s ω) (2 * 1 : ℕ) P).toReal := he_eq
          _ ≤ (L_b : ℝ) * (2 * R * (1 / 2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hdiff_bound L_b.coe_nonneg
      have hbd_ito := eLpNorm_kernel_itoIntegral_two_mul_le_const hW hc (k := 1) le_rfl
        (measurable_volterraKernel α (t : ℝ))
        (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
        hG_m_pred hG_m_lp (by positivity) hG_m_le
        (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
      have hae_D : D =ᵐ[P] fun ω ↦ (J_raw t ω - (seq (m + 1)).inc t ω) +
          hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_m s ω') t ω := by
        have hsub_i := (hW.itoIntegral_sub_indist hc (hbi_seq m t ht) (hbi_X t ht)).ae_eq_eval t
        have hsub_eq : (fun s : ℝ≥0 ↦ fun ω ↦
            volterraKernel α (t : ℝ) (s : ℝ) * b s ω (F s ω + (seq m).inc s ω)) -
            (fun s : ℝ≥0 ↦ fun ω ↦
            volterraKernel α (t : ℝ) (s : ℝ) * b s ω (X s ω)) =
            fun (s : ℝ≥0) ω ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_m s ω := by
          ext s ω; simp [G_m, Z_m, mul_sub]
        rw [hsub_eq] at hsub_i
        filter_upwards [hJ_mod t ht, hseq_eq m t ht, hsub_i] with ω hJ_t hseq_t hsub_t
        dsimp only [D, X]
        rw [hJ_t]
        change (F t ω + J_raw t ω) - (F t ω +
          hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * b s ω' (X s ω')) t ω) =
          (J_raw t ω - (seq (m + 1)).inc t ω) +
            hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_m s ω') t ω
        simp only [Pi.sub_apply] at hsub_t
        rw [hsub_t, ← hseq_t]
        ring
      have hterm1_lp : MemLp (fun ω ↦ J_raw t ω - (seq (m + 1)).inc t ω) 2 P :=
        ((hJ_raw_lp t ht).sub ((seq (m + 1)).inc_lp t ht)).mono_exponent h2_le_2k
      have hterm1_le : (eLpNorm (fun ω ↦ J_raw t ω - (seq (m + 1)).inc t ω) 2 P).toReal ≤
          R * (1 / 2 : ℝ) ^ m := by
        have h2_le := ENNReal.toReal_mono
          ((hJ_raw_lp t ht).sub ((seq (m + 1)).inc_lp t ht)).eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le h2_le_2k)
        refine h2_le.trans ((hJ_raw_rate t ht (m + 1)).trans_eq ?_)
        rw [pow_succ]; ring
      have hterm2_lp : MemLp
          (hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_m s ω') t) 2 P := by
        have hbi_Gm : BrownianIntegrable ℱ P
            (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_m s ω') :=
          brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
            (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
            hG_m_pred le_rfl hG_m_lp hG_m_le
            (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
        exact hW.memLp_itoIntegral hc hbi_Gm t
      have hsq1 : Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) = 1 := by norm_num
      have hterm2_le : (eLpNorm
          (hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_m s ω') t) 2 P).toReal ≤
          (L_b : ℝ) * (2 * R) *
            Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (volterraKernel α (t : ℝ) s) ^ 2) *
            (1 / 2 : ℝ) ^ m := by
        rw [h2_eq]
        refine hbd_ito.trans_eq ?_
        rw [hsq1, one_mul]
        ring
      rw [eLpNorm_congr_ae hae_D]
      refine (eLpNorm_add_toReal_le (by norm_num) hterm1_lp hterm2_lp).trans ?_
      calc (eLpNorm (fun ω ↦ J_raw t ω - (seq (m + 1)).inc t ω) 2 P).toReal +
            (eLpNorm (hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_m s ω') t)
              2 P).toReal
          ≤ R * (1 / 2 : ℝ) ^ m + (L_b : ℝ) * (2 * R) *
              Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (volterraKernel α (t : ℝ) s) ^ 2) *
              (1 / 2 : ℝ) ^ m := add_le_add hterm1_le hterm2_le
        _ = C_err * (1 / 2 : ℝ) ^ m := by dsimp only [C_err]; ring
    have hD_lim : Tendsto (fun m : ℕ ↦ C_err * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have hp0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using hp0.const_mul C_err
    have hD_0 : (eLpNorm D 2 P).toReal = 0 :=
      le_antisymm (ge_of_tendsto hD_lim (Eventually.of_forall hD_le)) ENNReal.toReal_nonneg
    have he0 : eLpNorm D 2 P = 0 := by
      rw [← ENNReal.ofReal_toReal hD_lp.eLpNorm_ne_top, hD_0, ENNReal.ofReal_zero]
    have hae0 := (eLpNorm_eq_zero_iff (by norm_num)).mp he0
    exact hae0.mono fun ω hω ↦ sub_eq_zero.mp hω
  refine ⟨X, ⟨hX_pred, hX_lp2, ⟨M_F + 2 * R, hX_le2⟩, hX_eq_ae⟩, ?_, hX_lp,
    ⟨M_F + 2 * R, by positivity, hX_le⟩⟩
  filter_upwards [hJ_cont] with ω hω
  simpa only [X, add_sub_cancel_left] using hω

end

end

end Papers.arxiv_2203_02460

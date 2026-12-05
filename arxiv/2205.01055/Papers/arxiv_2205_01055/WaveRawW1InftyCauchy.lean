module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineMultiplier
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2205_01055.WaveTentCounterexample
public import TauCeti.Analysis.PDE.Wave.DAlembert
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sets.Opens
import Papers.arxiv_2205_01055.WaveLocalContraction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Mild Existence in Raw $W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$

Constructs a local-in-time mild Duhamel solution with $U : [0, t_0) \to W^{1,\infty}(\mathbb{R})$
and uniformly bounded Duhamel representatives $(u, v)$ for arbitrary $\alpha \in \mathbb{R}$ and
arbitrary raw initial data $(U_0, G_0) \in W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$
without requiring $BUC^1 \times BUC$ continuity (`exists_raw_w1p_lp_mild_sol`). Uses a Banach
fixed-point contraction on $L^\infty([0, t_0] \times \mathbb{R})$ via characteristic shear
measure-preservation, then lifts the Duhamel formula pointwise on $[0, t_0) \times \mathbb{R}$
via Fubini's theorem and `TauCeti.W1p.ofRealLineW1Infty`.

Instantiating this existence theorem on `(tentW1Infty, 0)` and applying
`not_continuousWithinAt_w1p_tent_data` proves both existence of a raw $W^{1,\infty} \times
L^\infty$ mild solution from `(tentW1Infty, 0)` and failure of strong $W^{1,\infty}(\mathbb{R})$
time-continuity at $t = 0$ for every $\alpha \in \mathbb{R}$
(`exists_raw_tent_mild_sol_not_continuousWithinAt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace intervalIntegral
open scoped ENNReal Interval NNReal Topology

/-! ### 1. Representative Extraction and Basic Measurability Helpers -/

section RawRepresentatives

private lemma clamp_abs_le {A : ℝ} (hA : 0 ≤ A) (y : ℝ) : |max (-A) (min A y)| ≤ A := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp_eq_of_abs_le {A y : ℝ} (hy : |y| ≤ A) : max (-A) (min A y) = y := by
  rcases abs_le.1 hy with ⟨h1, h2⟩
  rw [min_eq_right h2, max_eq_right h1]

private lemma intervalIntegrable_of_measurable_bound {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) (C : ℝ) (hC : ∀ y : ℝ, |g y| ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  have hm : MemLp g ⊤ (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact memLp_top_of_bound hg C
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC y)
  exact hm.integrableOn_of_subset le_top (subset_univ _) (by simp [Real.volume_uIoc])

private lemma extract_w1Infty_reps (U₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤) :
    ∃ f₀ f₀' : ℝ → ℝ, Continuous f₀ ∧ Measurable f₀' ∧
      (W1p.value U₀ : ℝ → ℝ) =ᵐ[volume] f₀ ∧ (W1p.gradient U₀ : ℝ → ℝ) =ᵐ[volume] f₀' ∧
      (∀ x : ℝ, |f₀ x| ≤ ‖W1p.value U₀‖) ∧ (∀ x : ℝ, |f₀' x| ≤ ‖W1p.gradient U₀‖) ∧
      (∀ a b : ℝ, a ≤ b → f₀ b - f₀ a = ∫ y in a..b, f₀' y) := by
  obtain ⟨f₀, hf₀_lip, hf₀_ae, hf₀_bd⟩ := TauCeti.W1p.exists_lipschitz_ae_eq_of_w1Infty U₀
  let A : ℝ := ‖W1p.gradient U₀‖
  let f₀' : ℝ → ℝ := fun x ↦ max (-A) (min A ((W1p.gradient U₀ : ℝ → ℝ) x))
  have hf₀'_meas : Measurable f₀' :=
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable (W1p.gradient U₀)).measurable)
  have hf₀'_bd : ∀ x : ℝ, |f₀' x| ≤ A := fun x ↦ clamp_abs_le (norm_nonneg _) _
  have hf₀'_ae : (W1p.gradient U₀ : ℝ → ℝ) =ᵐ[volume] f₀' := by
    have hbd : ∀ᵐ x ∂volume, |(W1p.gradient U₀ : ℝ → ℝ) x| ≤ A := by
      simpa [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs] using
        Lp.ae_norm_le_norm_top (W1p.gradient U₀)
    filter_upwards [hbd] with x hx
    exact (clamp_eq_of_abs_le hx).symm
  have hftc : ∀ a b : ℝ, a ≤ b → f₀ b - f₀ a = ∫ y in a..b, f₀' y := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    have hwd := ((TauCeti.W1p.hasWeakFDerivOn U₀).hasWeakLineDerivOn 1).mono
      (le_top : ⟨Ioo a b, isOpen_Ioo⟩ ≤ ⊤)
    have hint_grad : IntegrableOn (fun x ↦ innerSL ℝ (W1p.gradient U₀ x) (1 : ℝ)) (Ioo a b) := by
      have hm : MemLp (W1p.gradient U₀) ⊤ (volume.restrict (univ : Set ℝ)) := by
        simpa [Opens.coe_top] using Lp.memLp (W1p.gradient U₀)
      have hmem : IntegrableOn (W1p.gradient U₀) (Ioo a b) :=
        hm.integrableOn_of_subset le_top (subset_univ _) (by simp [Real.volume_Ioo])
      exact ((innerSL ℝ (1 : ℝ)).integrable_comp hmem).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm])
    have hsub_ae : (W1p.value U₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f₀ :=
      ae_mono Measure.restrict_le_self hf₀_ae
    have h1 := hwd.integral_eq_sub hint_grad hf₀_lip.continuous.continuousOn hsub_ae
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    have h2 : ∫ r in a..b, innerSL ℝ (W1p.gradient U₀ r) (1 : ℝ) = ∫ y in a..b, f₀' y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hf₀'_ae] with y hy _
      rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul, hy]
    linarith
  exact ⟨f₀, f₀', hf₀_lip.continuous, hf₀'_meas, hf₀_ae, hf₀'_ae, hf₀_bd, hf₀'_bd, hftc⟩

private lemma extract_lp_rep (G₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∃ g₀ : ℝ → ℝ, Measurable g₀ ∧ (G₀ : ℝ → ℝ) =ᵐ[volume] g₀ ∧ ∀ x : ℝ, |g₀ x| ≤ ‖G₀‖ := by
  let B : ℝ := ‖G₀‖
  let g₀ : ℝ → ℝ := fun x ↦ max (-B) (min B ((G₀ : ℝ → ℝ) x))
  refine ⟨g₀, measurable_const.max (measurable_const.min (Lp.stronglyMeasurable G₀).measurable), ?_,
    fun x ↦ clamp_abs_le (norm_nonneg _) _⟩
  have hbd : ∀ᵐ x ∂volume, |(G₀ : ℝ → ℝ) x| ≤ B := by
    simpa [Real.norm_eq_abs] using Lp.ae_norm_le_norm_top G₀
  filter_upwards [hbd] with x hx
  exact (clamp_eq_of_abs_le hx).symm

end RawRepresentatives

/-! ### 2. Measurable Slab Measure, Characteristic Shears, and Contraction -/

section RawContraction

private def slabμ (t₀ : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).restrict (Icc 0 t₀ ×ˢ (univ : Set ℝ))

private lemma slabμ_eq_prod (t₀ : ℝ) :
    slabμ t₀ = (volume.restrict (Icc 0 t₀)).prod volume := by
  rw [slabμ, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma measurePreserving_shearPlus (t : ℝ) :
    MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, q.2 + t - q.1)) volume volume := by
  rw [Measure.volume_eq_prod]
  have hskew : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, q.2 + (t - q.1)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.add (measurable_const.sub measurable_fst))
      (Eventually.of_forall fun s ↦ (measurePreserving_add_right volume (t - s)).map_eq)
  simpa [add_sub_assoc] using hskew

private lemma measurePreserving_shearMinus (t : ℝ) :
    MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, q.2 - t + q.1)) volume volume := by
  rw [Measure.volume_eq_prod]
  have hskew : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, q.2 + (q.1 - t)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.add (measurable_fst.sub measurable_const))
      (Eventually.of_forall fun s ↦ (measurePreserving_add_right volume (s - t)).map_eq)
  simpa [sub_add_eq_add_sub, add_sub_assoc] using hskew

private def rawDuhVel (α : ℝ) (w : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  (α / 2) * ∫ s in (0 : ℝ)..t, ((w (s, x + t - s)) ^ 2 - (w (s, x - t + s)) ^ 2)

private def rawPhiFn (α : ℝ) (f' g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  linVel f' g p.1 p.2 + rawDuhVel α w p.1 p.2

private def rawDuhVelKernel (α t₀ : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (α / 2) * ∫ s in Ioc 0 t₀,
    if s ≤ p.1 then (w (s, p.2 + p.1 - s)) ^ 2 - (w (s, p.2 - p.1 + s)) ^ 2 else 0

private lemma measurable_rawDuhVelKernel (α t₀ : ℝ) {w : ℝ × ℝ → ℝ} (hw : Measurable w) :
    Measurable (rawDuhVelKernel α t₀ w) := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    if q.2 ≤ q.1.1 then
      (w (q.2, q.1.2 + q.1.1 - q.2)) ^ 2 - (w (q.2, q.1.2 - q.1.1 + q.2)) ^ 2
    else 0
  have hH_meas : StronglyMeasurable H := by
    refine (Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      ?_ measurable_const).stronglyMeasurable
    have hplus : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        (q.2, q.1.2 + q.1.1 - q.2)) :=
      measurable_snd.prodMk (((measurable_snd.comp measurable_fst).add
        (measurable_fst.comp measurable_fst)).sub measurable_snd)
    have hminus : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        (q.2, q.1.2 - q.1.1 + q.2)) :=
      measurable_snd.prodMk (((measurable_snd.comp measurable_fst).sub
        (measurable_fst.comp measurable_fst)).add measurable_snd)
    exact ((hw.comp hplus).pow_const 2).sub ((hw.comp hminus).pow_const 2)
  exact measurable_const.mul hH_meas.integral_prod_right'.measurable

private lemma rawDuhVel_eq_kernel {α t₀ : ℝ} {w : ℝ × ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (x : ℝ) :
    rawDuhVel α w t x = rawDuhVelKernel α t₀ w (t, x) := by
  dsimp [rawDuhVel, rawDuhVelKernel]
  congr 1
  have hset : Ioc 0 t = Ioc 0 t₀ ∩ Iic t := by
    ext s; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [intervalIntegral.integral_of_le ht.1, hset, ← setIntegral_indicator measurableSet_Iic]
  congr 1

private lemma measurable_linVel {f' g : ℝ → ℝ} (hf' : Measurable f') (hg : Measurable g) :
    Measurable (uncurry (linVel f' g)) := by
  have heq : uncurry (linVel f' g) = fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (f' (p.2 + p.1) + f' (p.2 - p.1) + g (p.2 + p.1) - g (p.2 - p.1)) := by
    ext ⟨t, x⟩; exact linVel_apply f' g t x
  rw [heq]
  exact measurable_const.mul ((((hf'.comp (measurable_snd.add measurable_fst)).add
    (hf'.comp (measurable_snd.sub measurable_fst))).add
    (hg.comp (measurable_snd.add measurable_fst))).sub
    (hg.comp (measurable_snd.sub measurable_fst)))

private lemma aestronglyMeasurable_rawPhiFn {α t₀ : ℝ} {f' g : ℝ → ℝ} (hf' : Measurable f')
    (hg : Measurable g) {w : ℝ × ℝ → ℝ} (hw : Measurable w) :
    AEStronglyMeasurable (rawPhiFn α f' g w) (slabμ t₀) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ linVel f' g p.1 p.2 + rawDuhVelKernel α t₀ w p
  have hψ_meas : Measurable ψ :=
    (measurable_linVel hf' hg).add (measurable_rawDuhVelKernel α t₀ hw)
  refine hψ_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  dsimp [ψ, rawPhiFn]
  rw [rawDuhVel_eq_kernel hp.1 p.2]

private lemma abs_rawDuhVel_le {α t₀ : ℝ} {w : ℝ × ℝ → ℝ} {M : ℝ}
    (hwb : ∀ q : ℝ × ℝ, |w q| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 t₀) (x : ℝ) :
    |rawDuhVel α w t x| ≤ |α| * M ^ 2 * t₀ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwb (0, 0))
  rw [rawDuhVel, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), ← Real.norm_eq_abs]
  have hint : ‖∫ s in (0 : ℝ)..t, ((w (s, x + t - s)) ^ 2 - (w (s, x - t + s)) ^ 2)‖ ≤
      2 * M ^ 2 * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
      rw [Real.norm_eq_abs]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hwb (s, x + t - s)) 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (hwb (s, x - t + s)) 2
      exact (abs_sub _ _).trans (by rw [abs_pow, abs_pow]; linarith)
  rw [sub_zero, abs_of_nonneg ht.1] at hint
  have hint2 : ‖∫ s in (0 : ℝ)..t, ((w (s, x + t - s)) ^ 2 - (w (s, x - t + s)) ^ 2)‖ ≤
      2 * M ^ 2 * t₀ :=
    hint.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  calc (|α| / 2) * ‖∫ s in (0 : ℝ)..t, _‖ ≤ (|α| / 2) * (2 * M ^ 2 * t₀) := by gcongr
    _ = |α| * M ^ 2 * t₀ := by ring

private lemma rawPhiFn_contraction_ae {α t₀ R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d)
    {f' g : ℝ → ℝ} (hf'm : Measurable f') (hgm : Measurable g)
    {w₁ w₂ : ℝ × ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁b : ∀ q, |w₁ q| ≤ R) (hw₂b : ∀ q, |w₂ q| ≤ R)
    (hdiff : ∀ᵐ q ∂slabμ t₀, |w₁ q - w₂ q| ≤ d) :
    ∀ᵐ p ∂slabμ t₀, |rawPhiFn α f' g w₁ p - rawPhiFn α f' g w₂ p| ≤ 2 * |α| * R * t₀ * d := by
  let Bad : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Icc 0 t₀ ∧ d < |w₁ q - w₂ q|}
  have hBad_meas : MeasurableSet Bad :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hw₁.sub hw₂)))
  have hBad_null : (volume : Measure (ℝ × ℝ)) Bad = 0 := by
    have hsub : Bad ⊆ Icc 0 t₀ ×ˢ (univ : Set ℝ) := fun q hq ↦ ⟨hq.1, trivial⟩
    have h1 : slabμ t₀ Bad = 0 := by
      have hbad_ae : ∀ᵐ q ∂slabμ t₀, q ∉ Bad := by
        filter_upwards [hdiff] with q hq hmem
        exact (not_lt_of_ge hq) hmem.2
      rw [ae_iff] at hbad_ae
      have hmono : slabμ t₀ Bad ≤ slabμ t₀ {q | ¬ q ∉ Bad} :=
        measure_mono fun q hq ↦ by simpa using hq
      exact le_antisymm (hmono.trans hbad_ae.le) zero_le
    rwa [slabμ, Measure.restrict_apply hBad_meas, inter_eq_left.2 hsub] at h1
  have hslice_ae : ∀ t ∈ Icc 0 t₀, ∀ᵐ x ∂volume,
      |rawPhiFn α f' g w₁ (t, x) - rawPhiFn α f' g w₂ (t, x)| ≤ 2 * |α| * R * t₀ * d := by
    intro t ht
    have hp1 : ∀ᵐ x ∂volume, ∀ᵐ s ∂volume, (s, x + t - s) ∉ Bad := by
      have hnull1 : (volume : Measure (ℝ × ℝ)) ((fun q : ℝ × ℝ ↦ (q.1, q.2 + t - q.1)) ⁻¹' Bad) =
          0 := (measurePreserving_shearPlus t).preimage_null hBad_null
      have hnull2 : ((volume : Measure ℝ).prod volume)
          (Prod.swap ⁻¹' ((fun q : ℝ × ℝ ↦ (q.1, q.2 + t - q.1)) ⁻¹' Bad)) = 0 := by
        rw [← Measure.volume_eq_prod]
        exact Measure.measurePreserving_swap.preimage_null (by rwa [← Measure.volume_eq_prod])
      have hae : ∀ᵐ p ∂((volume : Measure ℝ).prod volume), (p.2, p.1 + t - p.2) ∉ Bad := by
        rw [ae_iff]; simpa [preimage] using hnull2
      exact Measure.ae_ae_of_ae_prod hae
    have hp2 : ∀ᵐ x ∂volume, ∀ᵐ s ∂volume, (s, x - t + s) ∉ Bad := by
      have hnull1 : (volume : Measure (ℝ × ℝ)) ((fun q : ℝ × ℝ ↦ (q.1, q.2 - t + q.1)) ⁻¹' Bad) =
          0 := (measurePreserving_shearMinus t).preimage_null hBad_null
      have hnull2 : ((volume : Measure ℝ).prod volume)
          (Prod.swap ⁻¹' ((fun q : ℝ × ℝ ↦ (q.1, q.2 - t + q.1)) ⁻¹' Bad)) = 0 := by
        rw [← Measure.volume_eq_prod]
        exact Measure.measurePreserving_swap.preimage_null (by rwa [← Measure.volume_eq_prod])
      have hae : ∀ᵐ p ∂((volume : Measure ℝ).prod volume), (p.2, p.1 - t + p.2) ∉ Bad := by
        rw [ae_iff]; simpa [preimage] using hnull2
      exact Measure.ae_ae_of_ae_prod hae
    filter_upwards [hp1, hp2] with x hx1 hx2
    dsimp [rawPhiFn]
    rw [add_sub_add_left_eq_sub, rawDuhVel, rawDuhVel, ← mul_sub]
    have hi : ∀ {w : ℝ × ℝ → ℝ}, Measurable w → (∀ q, |w q| ≤ R) →
        IntervalIntegrable (fun s ↦ (w (s, x + t - s)) ^ 2 - (w (s, x - t + s)) ^ 2)
          volume 0 t := fun {w} hw hwb ↦
      intervalIntegrable_of_measurable_bound
        ((((hw.comp (measurable_id.prodMk ((measurable_const.add measurable_const).sub
          measurable_id))).pow_const 2).sub
          ((hw.comp (measurable_id.prodMk ((measurable_const.sub measurable_const).add
            measurable_id))).pow_const 2)).aestronglyMeasurable)
        (2 * R ^ 2) (fun s ↦ by
          dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_def, id_eq]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hwb (s, x + t - s)) 2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) (hwb (s, x - t + s)) 2
          exact (abs_sub _ _).trans (by rw [abs_pow, abs_pow]; linarith)) 0 t
    rw [← intervalIntegral.integral_sub (hi hw₁ hw₁b) (hi hw₂ hw₂b), abs_mul, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2), ← Real.norm_eq_abs]
    have hbd_ae : ∀ᵐ s ∂volume, s ∈ Ι 0 t →
        ‖((w₁ (s, x + t - s)) ^ 2 - (w₁ (s, x - t + s)) ^ 2) -
          ((w₂ (s, x + t - s)) ^ 2 - (w₂ (s, x - t + s)) ^ 2)‖ ≤ 4 * R * d := by
      filter_upwards [hx1, hx2] with s hs1 hs2 hmem
      rw [uIoc_of_le ht.1] at hmem
      have hsIcc : s ∈ Icc 0 t₀ := ⟨hmem.1.le, hmem.2.trans ht.2⟩
      have hle1 : |w₁ (s, x + t - s) - w₂ (s, x + t - s)| ≤ d :=
        not_lt.1 fun hlt ↦ hs1 ⟨hsIcc, hlt⟩
      have hle2 : |w₁ (s, x - t + s) - w₂ (s, x - t + s)| ≤ d :=
        not_lt.1 fun hlt ↦ hs2 ⟨hsIcc, hlt⟩
      have hsq : ∀ q : ℝ × ℝ, |w₁ q - w₂ q| ≤ d → |w₁ q ^ 2 - w₂ q ^ 2| ≤ 2 * R * d :=
        fun q hqd ↦ by
          rw [sq_sub_sq, abs_mul]
          have hs : |w₁ q + w₂ q| ≤ 2 * R := by
            linarith [abs_add_le (w₁ q) (w₂ q), hw₁b q, hw₂b q]
          exact (mul_le_mul hs hqd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [Real.norm_eq_abs]
      have heq : (w₁ (s, x + t - s) ^ 2 - w₁ (s, x - t + s) ^ 2) -
          (w₂ (s, x + t - s) ^ 2 - w₂ (s, x - t + s) ^ 2) =
          (w₁ (s, x + t - s) ^ 2 - w₂ (s, x + t - s) ^ 2) -
            (w₁ (s, x - t + s) ^ 2 - w₂ (s, x - t + s) ^ 2) := by ring
      rw [heq]
      exact (abs_sub _ _).trans (by
        linarith [hsq (s, x + t - s) hle1, hsq (s, x - t + s) hle2])
    have hint := (intervalIntegral.norm_integral_le_of_norm_le_const_ae hbd_ae).trans_eq
      (by rw [sub_zero, abs_of_nonneg ht.1])
    have hint2 : ‖∫ s in (0 : ℝ)..t, _‖ ≤ 4 * R * d * t₀ :=
      hint.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    calc (|α| / 2) * ‖∫ s in (0 : ℝ)..t, _‖ ≤ (|α| / 2) * (4 * R * d * t₀) := by gcongr
      _ = 2 * |α| * R * t₀ * d := by ring
  let φ₁ : ℝ × ℝ → ℝ := fun p ↦ linVel f' g p.1 p.2 + rawDuhVelKernel α t₀ w₁ p
  let φ₂ : ℝ × ℝ → ℝ := fun p ↦ linVel f' g p.1 p.2 + rawDuhVelKernel α t₀ w₂ p
  have hφ₁ : Measurable φ₁ := (measurable_linVel hf'm hgm).add (measurable_rawDuhVelKernel α t₀ hw₁)
  have hφ₂ : Measurable φ₂ := (measurable_linVel hf'm hgm).add (measurable_rawDuhVelKernel α t₀ hw₂)
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | 2 * |α| * R * t₀ * d < |φ₁ p - φ₂ p|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hφ₁.sub hφ₂))
  have hE_slice : (fun t ↦ volume (Prod.mk t ⁻¹' E)) =ᵐ[volume.restrict (Icc 0 t₀)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hae : ∀ᵐ x ∂volume, (t, x) ∉ E := by
      filter_upwards [hslice_ae t ht] with x hx hmem
      have h1 : φ₁ (t, x) = rawPhiFn α f' g w₁ (t, x) := by
        dsimp [φ₁, rawPhiFn]; rw [rawDuhVel_eq_kernel ht x]
      have h2 : φ₂ (t, x) = rawPhiFn α f' g w₂ (t, x) := by
        dsimp [φ₂, rawPhiFn]; rw [rawDuhVel_eq_kernel ht x]
      change 2 * |α| * R * t₀ * d < |φ₁ (t, x) - φ₂ (t, x)| at hmem
      rw [h1, h2] at hmem
      exact (not_lt_of_ge hx) hmem
    rw [ae_iff] at hae
    simpa [preimage] using hae
  have hE_null : slabμ t₀ E = 0 := by
    rw [slabμ_eq_prod]
    exact Measure.measure_prod_null_of_ae_null hE_meas hE_slice
  have hφ_ae : ∀ᵐ p ∂slabμ t₀, |φ₁ p - φ₂ p| ≤ 2 * |α| * R * t₀ * d := by
    rw [ae_iff]
    simpa [E, not_le] using hE_null
  filter_upwards [hφ_ae, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)]
    with p hp hmem
  have h1 : φ₁ p = rawPhiFn α f' g w₁ p := by
    dsimp [φ₁, rawPhiFn]; rw [rawDuhVel_eq_kernel hmem.1 p.2]
  have h2 : φ₂ p = rawPhiFn α f' g w₂ p := by
    dsimp [φ₂, rawPhiFn]; rw [rawDuhVel_eq_kernel hmem.1 p.2]
  rwa [← h1, ← h2]

private def rawRep (t₀ : ℝ) (V : Lp ℝ ⊤ (slabμ t₀)) (p : ℝ × ℝ) : ℝ :=
  max (-‖V‖) (min ‖V‖ (V p))

private lemma measurable_rawRep (t₀ : ℝ) (V : Lp ℝ ⊤ (slabμ t₀)) : Measurable (rawRep t₀ V) :=
  measurable_const.max (measurable_const.min (Lp.stronglyMeasurable V).measurable)

private lemma abs_rawRep_le (t₀ : ℝ) (V : Lp ℝ ⊤ (slabμ t₀)) (p : ℝ × ℝ) :
    |rawRep t₀ V p| ≤ ‖V‖ :=
  clamp_abs_le (norm_nonneg V) _

private lemma rawRep_ae_eq (t₀ : ℝ) (V : Lp ℝ ⊤ (slabμ t₀)) :
    (V : ℝ × ℝ → ℝ) =ᵐ[slabμ t₀] rawRep t₀ V := by
  have hbd : ∀ᵐ p ∂slabμ t₀, |(V : ℝ × ℝ → ℝ) p| ≤ ‖V‖ := by
    simpa [Real.norm_eq_abs] using Lp.ae_norm_le_norm_top V
  filter_upwards [hbd] with p hp
  exact (clamp_eq_of_abs_le hp).symm

private lemma exists_fixedPoint_rawPhi {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f' g : ℝ → ℝ} (hf'm : Measurable f') (hgm : Measurable g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) :
    let R : ℝ := 2 * (A + B) + 1
    let t₀ : ℝ := 1 / (8 * (|α| + 1) * R)
    ∃ w₀ : ℝ × ℝ → ℝ, Measurable w₀ ∧ (∀ q, |w₀ q| ≤ R) ∧
      w₀ =ᵐ[slabμ t₀] rawPhiFn α f' g w₀ := by
  intro R t₀
  have hR : 0 < R := by dsimp [R]; positivity
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hAB : A + B ≤ R / 2 := by dsimp [R]; linarith
  have ht₀_le : |α| * R * t₀ ≤ 1 / 8 := by
    have h1 : |α| ≤ |α| + 1 := by linarith
    have h2 : |α| * R * t₀ ≤ (|α| + 1) * R * t₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hR.le) ht₀.le
    have h3 : (|α| + 1) * R * t₀ = 1 / 8 := by dsimp [t₀]; field_simp
    linarith
  have hmem : ∀ V : Lp ℝ ⊤ (slabμ t₀),
      MemLp (rawPhiFn α f' g (rawRep t₀ V)) ⊤ (slabμ t₀) := fun V ↦ by
    refine memLp_top_of_bound
      (aestronglyMeasurable_rawPhiFn hf'm hgm (measurable_rawRep t₀ V))
      (A + B + |α| * ‖V‖ ^ 2 * t₀) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    rw [Real.norm_eq_abs]; dsimp [rawPhiFn]
    exact (abs_add_le _ _).trans (add_le_add (abs_linVel_le hf'b hgb p.1 p.2)
      (abs_rawDuhVel_le (abs_rawRep_le t₀ V) hp.1 p.2))
  let Φ : Lp ℝ ⊤ (slabμ t₀) → Lp ℝ ⊤ (slabμ t₀) := fun V ↦
    (hmem V).toLp (rawPhiFn α f' g (rawRep t₀ V))
  have hmaps : MapsTo Φ (closedBall 0 R) (closedBall 0 R) := by
    intro V hV; rw [mem_closedBall, dist_zero_right] at hV ⊢
    refine Lp.norm_top_le_of_ae_bound hR.le ?_
    filter_upwards [(hmem V).coeFn_toLp,
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp hmem_p
    rw [Real.norm_eq_abs, hp]; dsimp [rawPhiFn]
    have h1 : |linVel f' g p.1 p.2| ≤ A + B := abs_linVel_le hf'b hgb p.1 p.2
    have h2 : |rawDuhVel α (rawRep t₀ V) p.1 p.2| ≤ |α| * R ^ 2 * t₀ :=
      abs_rawDuhVel_le (fun q ↦ (abs_rawRep_le t₀ V q).trans hV) hmem_p.1 p.2
    have h3 : |α| * R ^ 2 * t₀ ≤ R / 8 := by
      have heq : |α| * R ^ 2 * t₀ = (|α| * R * t₀) * R := by ring
      rw [heq]; nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Φ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩ ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right] at hV₁ hV₂
    change dist (Φ V₁) (Φ V₂) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist V₁ V₂
    rw [dist_eq_norm, dist_eq_norm]
    refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
    have hdiff_ae : ∀ᵐ q ∂slabμ t₀, |rawRep t₀ V₁ q - rawRep t₀ V₂ q| ≤ ‖V₁ - V₂‖ := by
      have hsub : (V₁ - V₂ : Lp ℝ ⊤ (slabμ t₀)) =ᵐ[slabμ t₀] fun q ↦ V₁ q - V₂ q :=
        Lp.coeFn_sub V₁ V₂
      have hbd : ∀ᵐ q ∂slabμ t₀, |(V₁ - V₂ : Lp ℝ ⊤ (slabμ t₀)) q| ≤ ‖V₁ - V₂‖ := by
        simpa [Real.norm_eq_abs] using Lp.ae_norm_le_norm_top (V₁ - V₂)
      filter_upwards [rawRep_ae_eq t₀ V₁, rawRep_ae_eq t₀ V₂, hsub, hbd] with q hq₁ hq₂ hs hbq
      rw [← hq₁, ← hq₂, ← hs]; exact hbq
    have hphi_ae := rawPhiFn_contraction_ae (α := α) (t₀ := t₀) hR.le (norm_nonneg _)
      hf'm hgm (measurable_rawRep t₀ V₁) (measurable_rawRep t₀ V₂)
      (fun q ↦ (abs_rawRep_le t₀ V₁ q).trans hV₁)
      (fun q ↦ (abs_rawRep_le t₀ V₂ q).trans hV₂) hdiff_ae
    have hsub_phi : (Φ V₁ - Φ V₂ : Lp ℝ ⊤ (slabμ t₀)) =ᵐ[slabμ t₀]
        fun p ↦ Φ V₁ p - Φ V₂ p := Lp.coeFn_sub (Φ V₁) (Φ V₂)
    filter_upwards [hsub_phi, (hmem V₁).coeFn_toLp, (hmem V₂).coeFn_toLp, hphi_ae]
      with p hsp hp₁ hp₂ hph
    rw [Real.norm_eq_abs, hsp, hp₁, hp₂]
    have h2 : 2 * |α| * R * t₀ * ‖V₁ - V₂‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖V₁ - V₂‖ := by
      norm_num; nlinarith [norm_nonneg (V₁ - V₂)]
    exact hph.trans h2
  let Vstar : Lp ℝ ⊤ (slabμ t₀) :=
    hcontr.efixedPoint' Φ isClosed_closedBall.isComplete hmaps 0 (mem_closedBall_self hR.le)
      (edist_ne_top _ _)
  have hVstar_mem : ‖Vstar‖ ≤ R := by
    dsimp only [Vstar]
    simpa [mem_closedBall, dist_zero_right] using
      hcontr.efixedPoint_mem' isClosed_closedBall.isComplete hmaps (mem_closedBall_self hR.le)
        (edist_ne_top _ _)
  have hVstar_eq : Φ Vstar = Vstar := by
    dsimp only [Vstar]
    exact hcontr.efixedPoint_isFixedPt' isClosed_closedBall.isComplete hmaps
      (mem_closedBall_self hR.le) (edist_ne_top _ _)
  have hfp_ae : rawRep t₀ Vstar =ᵐ[slabμ t₀] rawPhiFn α f' g (rawRep t₀ Vstar) := by
    have h1 := (rawRep_ae_eq t₀ Vstar).symm
    have h2 : (Vstar : ℝ × ℝ → ℝ) =ᵐ[slabμ t₀] (Φ Vstar : ℝ × ℝ → ℝ) := by rw [hVstar_eq]
    have h3 := (hmem Vstar).coeFn_toLp
    exact h1.trans (h2.trans h3)
  exact ⟨rawRep t₀ Vstar, measurable_rawRep t₀ Vstar,
    fun q ↦ (abs_rawRep_le t₀ Vstar q).trans hVstar_mem, hfp_ae⟩

end RawContraction

/-! ### 3. Pointwise Fubini Properties and Main Raw $W^{1,\infty}$ Cauchy Theorems -/

section RawCauchyMain

private lemma dAlembert_ftc_of_measurable {A B : ℝ} {f₀ f₀' g₀ : ℝ → ℝ}
    (hf₀_ftc : ∀ a b : ℝ, a ≤ b → f₀ b - f₀ a = ∫ y in a..b, f₀' y)
    (hf'm : Measurable f₀') (hgm : Measurable g₀)
    (hf'b : ∀ x, |f₀' x| ≤ A) (hgb : ∀ x, |g₀ x| ≤ B) (t a b : ℝ) (hab : a ≤ b) :
    dAlembert f₀ g₀ t b - dAlembert f₀ g₀ t a = ∫ y in a..b, linVel f₀' g₀ t y := by
  rw [dAlembert_def, dAlembert_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hf_add : f₀ (b + t) - f₀ (a + t) = ∫ y in a..b, f₀' (y + t) := by
    rw [hf₀_ftc (a + t) (b + t) (by linarith), ← intervalIntegral.integral_comp_add_right]
  have hf_sub : f₀ (b - t) - f₀ (a - t) = ∫ y in a..b, f₀' (y - t) := by
    rw [hf₀_ftc (a - t) (b - t) (by linarith), ← intervalIntegral.integral_comp_sub_right]
  have hg_int : ∀ u₁ u₂ : ℝ, IntervalIntegrable g₀ volume u₁ u₂ :=
    intervalIntegrable_of_measurable_bound hgm.aestronglyMeasurable B hgb
  have hg_diff : (∫ z in (b - t)..(b + t), g₀ z) - ∫ z in (a - t)..(a + t), g₀ z =
      (∫ y in a..b, g₀ (y + t)) - ∫ y in a..b, g₀ (y - t) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_int (a - t) (b - t)) (hg_int (b - t) (b + t))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_int (a - t) (a + t)) (hg_int (a + t) (b + t))
    rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right]
    linarith
  have hi1 : IntervalIntegrable (fun y ↦ f₀' (y + t)) volume a b :=
    intervalIntegrable_of_measurable_bound
      (hf'm.comp (measurable_id.add_const t)).aestronglyMeasurable A (fun y ↦ hf'b _) a b
  have hi2 : IntervalIntegrable (fun y ↦ f₀' (y - t)) volume a b :=
    intervalIntegrable_of_measurable_bound
      (hf'm.comp (measurable_id.sub_const t)).aestronglyMeasurable A (fun y ↦ hf'b _) a b
  have hi3 : IntervalIntegrable (fun y ↦ g₀ (y + t)) volume a b :=
    intervalIntegrable_of_measurable_bound
      (hgm.comp (measurable_id.add_const t)).aestronglyMeasurable B (fun y ↦ hgb _) a b
  have hi4 : IntervalIntegrable (fun y ↦ g₀ (y - t)) volume a b :=
    intervalIntegrable_of_measurable_bound
      (hgm.comp (measurable_id.sub_const t)).aestronglyMeasurable B (fun y ↦ hgb _) a b
  have hlin : (fun y ↦ linVel f₀' g₀ t y) =
      fun y ↦ (2 : ℝ)⁻¹ * (((f₀' (y + t) + f₀' (y - t)) + g₀ (y + t)) - g₀ (y - t)) := by
    ext y; rw [linVel_apply]; norm_num
  rw [hlin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  linarith

private lemma intervalIntegrable_cone_of_measurable_bound {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (uncurry F)) {C : ℝ} (hC : ∀ s y : ℝ, |F s y| ≤ C)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ ∫ y in (x - t + s)..(x + t - s), F s y) volume 0 t := by
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | x - t + p.1 < p.2 ∧ p.2 ≤ x + t - p.1}
  have hA : MeasurableSet A :=
    (measurableSet_lt ((measurable_const.sub measurable_const).add measurable_fst)
      measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_const.add measurable_const).sub measurable_fst))
  have hφm : Measurable (A.indicator (uncurry F)) := hF_meas.indicator hA
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let ν : Measure ℝ := volume.restrict (Icc (x - t) (x + t))
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hi : Integrable (A.indicator (uncurry F)) (μ.prod ν) := by
    refine Integrable.of_bound hφm.aestronglyMeasurable C (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [indicator]; split_ifs
    · exact hC p.1 p.2
    · simpa using hC0
  have hpl := hi.integral_prod_left
  have heq : (fun s ↦ ∫ y in (x - t + s)..(x + t - s), F s y) =ᵐ[μ]
      fun s ↦ ∫ y, (A.indicator (uncurry F)) (s, y) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hle : x - t + s ≤ x + t - s := by linarith [hs.2]
    have hset : Ioc (x - t + s) (x + t - s) = (Icc (x - t) (x + t)) ∩
        Ioc (x - t + s) (x + t - s) := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      exact ⟨fun h ↦ ⟨⟨by linarith [h.1, hs.1], by linarith [h.2, hs.1]⟩, h⟩, fun h ↦ h.2⟩
    have hind : ∀ y, (A.indicator (uncurry F)) (s, y) =
        (Ioc (x - t + s) (x + t - s)).indicator (F s) y := fun y ↦ by
      simp [A, indicator, mem_Ioc]
    calc ∫ y in (x - t + s)..(x + t - s), F s y
        = ∫ y in Ioc (x - t + s) (x + t - s), F s y := intervalIntegral.integral_of_le hle
      _ = ∫ y in (Icc (x - t) (x + t)) ∩ Ioc (x - t + s) (x + t - s), F s y := by rw [← hset]
      _ = ∫ y, (Ioc (x - t + s) (x + t - s)).indicator (F s) y ∂ν := by
          change _ = ∫ y in Icc (x - t) (x + t),
            (Ioc (x - t + s) (x + t - s)).indicator (F s) y
          rw [setIntegral_indicator measurableSet_Ioc]
      _ = ∫ y, (A.indicator (uncurry F)) (s, y) ∂ν :=
          integral_congr_ae (Eventually.of_forall fun y ↦ (hind y).symm)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  change Integrable (fun s ↦ ∫ y in (x - t + s)..(x + t - s), F s y) μ
  exact hpl.congr heq.symm

private lemma rawDuhVel_ftc_of_measurable {α R : ℝ} {w₀ : ℝ × ℝ → ℝ} (hw₀ : Measurable w₀)
    (hw₀b : ∀ q, |w₀ q| ≤ R) {t : ℝ} (ht : 0 ≤ t) {a b : ℝ} (hab : a ≤ b) :
    (α / 2) * (∫ s in (0 : ℝ)..t, ∫ z in (b - t + s)..(b + t - s), (w₀ (s, z)) ^ 2) -
      (α / 2) * (∫ s in (0 : ℝ)..t, ∫ z in (a - t + s)..(a + t - s), (w₀ (s, z)) ^ 2) =
      ∫ y in a..b, rawDuhVel α w₀ t y := by
  let F : ℝ → ℝ → ℝ := fun s z ↦ (w₀ (s, z)) ^ 2
  have hF_meas : Measurable (uncurry F) := hw₀.pow_const 2
  have hF_bd : ∀ s z : ℝ, |F s z| ≤ R ^ 2 := fun s z ↦ by
    dsimp [F]; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₀b (s, z)) 2
  have hF_int : ∀ s u₁ u₂ : ℝ, IntervalIntegrable (F s) volume u₁ u₂ := fun s u₁ u₂ ↦
    intervalIntegrable_of_measurable_bound
      ((hw₀.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      (R ^ 2) (fun z ↦ hF_bd s z) u₁ u₂
  have hinner : ∀ s : ℝ,
      (∫ z in (b - t + s)..(b + t - s), F s z) - ∫ z in (a - t + s)..(a + t - s), F s z =
        ∫ y in a..b, ((w₀ (s, y + t - s)) ^ 2 - (w₀ (s, y - t + s)) ^ 2) := fun s ↦ by
    have h1 : (∫ z in (b - t + s)..(b + t - s), F s z) -
        ∫ z in (a - t + s)..(a + t - s), F s z =
        (∫ z in (a + t - s)..(b + t - s), F s z) - ∫ z in (a - t + s)..(b - t + s), F s z := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_int s (a - t + s) (b - t + s)) (hF_int s (b - t + s) (b + t - s))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_int s (a - t + s) (a + t - s)) (hF_int s (a + t - s) (b + t - s))
      linarith
    have hp : IntervalIntegrable (fun y ↦ (w₀ (s, y + t - s)) ^ 2) volume a b :=
      intervalIntegrable_of_measurable_bound
        ((hw₀.comp (measurable_const.prodMk ((measurable_id.add_const t).sub_const
          s))).pow_const 2).aestronglyMeasurable
        (R ^ 2) (fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₀b _) 2) a b
    have hm : IntervalIntegrable (fun y ↦ (w₀ (s, y - t + s)) ^ 2) volume a b :=
      intervalIntegrable_of_measurable_bound
        ((hw₀.comp (measurable_const.prodMk ((measurable_id.sub_const t).add_const
          s))).pow_const 2).aestronglyMeasurable
        (R ^ 2) (fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₀b _) 2) a b
    rw [h1, intervalIntegral.integral_sub hp hm]
    have hcp : ∫ y in a..b, (w₀ (s, y + t - s)) ^ 2 = ∫ z in (a + t - s)..(b + t - s), F s z := by
      have heq : (fun y ↦ (w₀ (s, y + t - s)) ^ 2) = fun y ↦ F s (y + (t - s)) := by
        ext y; dsimp [F]; ring_nf
      rw [heq, intervalIntegral.integral_comp_add_right]
      congr 1 <;> ring
    have hcm : ∫ y in a..b, (w₀ (s, y - t + s)) ^ 2 = ∫ z in (a - t + s)..(b - t + s), F s z := by
      have heq : (fun y ↦ (w₀ (s, y - t + s)) ^ 2) = fun y ↦ F s (y + (-t + s)) := by
        ext y; dsimp [F]; ring_nf
      rw [heq, intervalIntegral.integral_comp_add_right]
      congr 1 <;> ring
    rw [hcp, hcm]
  let G : ℝ → ℝ → ℝ := fun s y ↦ (w₀ (s, y + t - s)) ^ 2 - (w₀ (s, y - t + s)) ^ 2
  have hG_meas : Measurable (uncurry G) :=
    ((hw₀.comp (measurable_fst.prodMk ((measurable_snd.add measurable_const).sub
      measurable_fst))).pow_const 2).sub
      ((hw₀.comp (measurable_fst.prodMk ((measurable_snd.sub measurable_const).add
        measurable_fst))).pow_const 2)
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hG_int : Integrable (uncurry G) (μ.prod ν) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable (2 * R ^ 2)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [uncurry, G]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hw₀b (p.1, p.2 + t - p.1)) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hw₀b (p.1, p.2 - t + p.1)) 2
    exact (abs_sub _ _).trans (by rw [abs_pow, abs_pow]; linarith)
  have hout1 := intervalIntegrable_cone_of_measurable_bound hF_meas hF_bd b ht
  have hout2 := intervalIntegrable_cone_of_measurable_bound hF_meas hF_bd a ht
  rw [← mul_sub, ← intervalIntegral.integral_sub hout1 hout2]
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le ht]
  simp_rw [intervalIntegral.integral_of_le hab]
  have hswap := MeasureTheory.integral_integral_swap hG_int
  change (α / 2) * ∫ s, ∫ y, G s y ∂ν ∂μ = _
  rw [hswap]
  have h1 : ∫ y, (∫ s, G s y ∂μ) ∂ν = ∫ y in a..b, ∫ s in (0 : ℝ)..t, G s y := by
    rw [intervalIntegral.integral_of_le hab]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [intervalIntegral.integral_of_le ht]
  rw [h1, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]; rfl

/-- Local-in-time existence of a mild Duhamel solution in raw $W^{1,\infty}(\mathbb{R}) \times
L^\infty(\mathbb{R})$ for arbitrary $\alpha \in \mathbb{R}$ and arbitrary raw initial data
$(U_0, G_0) \in W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ without requiring
$BUC^1 \times BUC$ continuity. -/
theorem exists_raw_w1p_lp_mild_sol (α : ℝ) (U₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤)
    (G₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∃ t₀ > 0, ∃ U : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤, ∃ u v : ℝ → ℝ → ℝ,
      ∃ f₀ g₀ : ℝ → ℝ,
        Continuous f₀ ∧ (W1p.value U₀ : ℝ → ℝ) =ᵐ[volume] f₀ ∧ (G₀ : ℝ → ℝ) =ᵐ[volume] g₀ ∧
        U 0 = U₀ ∧
        (∀ t ∈ Ico 0 t₀,
          (W1p.value (U t) : ℝ → ℝ) =ᵐ[volume] u t ∧
          (W1p.gradient (U t) : ℝ → ℝ) =ᵐ[volume] v t) ∧
        (∀ s ∈ Ico 0 t₀, AEStronglyMeasurable (v s) volume) ∧
        (∃ R : ℝ, ∀ s ∈ Ico 0 t₀, ∀ y : ℝ, |v s y| ≤ R) ∧
        (∀ x : ℝ, ∀ t ∈ Ico 0 t₀,
          IntervalIntegrable
            (fun s ↦ ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2) volume 0 t) ∧
        (∀ t ∈ Ico 0 t₀, ∀ x : ℝ, u t x =
          dAlembert f₀ g₀ t x +
            (α / 2) * ∫ s in (0 : ℝ)..t,
              ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2) ∧
        (∀ t ∈ Ico 0 t₀, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, v t y) := by
  obtain ⟨f₀, f₀', hf₀_cont, hf₀'_meas, hf₀_ae, _, hf₀_bd, hf₀'_bd, hf₀_ftc⟩ :=
    extract_w1Infty_reps U₀
  obtain ⟨g₀, hg₀_meas, hg₀_ae, hg₀_bd⟩ := extract_lp_rep G₀
  let A : ℝ := ‖W1p.gradient U₀‖
  let B : ℝ := ‖G₀‖
  let R : ℝ := 2 * (A + B) + 1
  let t₀ : ℝ := 1 / (8 * (|α| + 1) * R)
  have hR : 0 < R := by dsimp [R]; positivity
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hAB : A + B ≤ R / 2 := by dsimp [R]; linarith
  obtain ⟨w₀, hw₀_meas, hw₀_bd, hw₀_fp⟩ :=
    exists_fixedPoint_rawPhi (α := α) (norm_nonneg _) (norm_nonneg _)
      hf₀'_meas hg₀_meas hf₀'_bd hg₀_bd
  let v : ℝ → ℝ → ℝ := fun t x ↦ rawPhiFn α f₀' g₀ w₀ (t, x)
  let u : ℝ → ℝ → ℝ := fun t x ↦
    dAlembert f₀ g₀ t x +
      (α / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (w₀ (s, y)) ^ 2
  have hv_eq_duh : ∀ t ∈ Ico 0 t₀, ∀ x : ℝ,
      (∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (w₀ (s, y)) ^ 2) =
        ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2 := by
    intro t ht x
    have hfp' : w₀ =ᵐ[(volume.restrict (Icc 0 t₀)).prod volume] uncurry v := by
      have hw₀' : w₀ =ᵐ[slabμ t₀] rawPhiFn α f₀' g₀ w₀ := hw₀_fp
      rwa [slabμ_eq_prod] at hw₀'
    have hae_s : ∀ᵐ s ∂(volume.restrict (Icc 0 t₀)), ∀ᵐ y ∂volume, w₀ (s, y) = v s y :=
      Measure.ae_ae_of_ae_prod hfp'
    have hsub : Ioc 0 t ⊆ Icc 0 t₀ := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2.le⟩
    have hae_s' : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → ∀ᵐ y ∂volume, w₀ (s, y) = v s y :=
      (ae_restrict_iff' measurableSet_Ioc).1
        (ae_mono (Measure.restrict_mono hsub le_rfl) hae_s)
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    filter_upwards [hae_s'] with s hs hmem
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hs hmem] with y hy _
    rw [hy]
  have hv_bd : ∀ s ∈ Ico 0 t₀, ∀ y : ℝ, |v s y| ≤ R := by
    intro s hs y
    have hs_Icc : s ∈ Icc 0 t₀ := ⟨hs.1, hs.2.le⟩
    have h1 : |linVel f₀' g₀ s y| ≤ A + B := abs_linVel_le hf₀'_bd hg₀_bd s y
    have h2 : |rawDuhVel α w₀ s y| ≤ |α| * R ^ 2 * t₀ :=
      abs_rawDuhVel_le hw₀_bd hs_Icc y
    have h3 : |α| * R ^ 2 * t₀ ≤ R / 8 := by
      have h1' : |α| ≤ |α| + 1 := by linarith
      have h2' : |α| * R ^ 2 * t₀ ≤ (|α| + 1) * R ^ 2 * t₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1' (sq_nonneg R)) ht₀.le
      have h3' : (|α| + 1) * R ^ 2 * t₀ = R / 8 := by dsimp [t₀]; field_simp
      linarith
    dsimp [v, rawPhiFn]
    exact (abs_add_le _ _).trans (by linarith)
  let vc_slab : ℝ → ℝ → ℝ := fun s y ↦
    if s ∈ Ico 0 t₀ then linVel f₀' g₀ s y + rawDuhVelKernel α t₀ w₀ (s, y) else 0
  have hvc_meas : Measurable (uncurry vc_slab) :=
    Measurable.ite (measurableSet_Ico.preimage measurable_fst)
      ((measurable_linVel hf₀'_meas hg₀_meas).add (measurable_rawDuhVelKernel α t₀ hw₀_meas))
      measurable_const
  have hv_meas_Ico : ∀ s ∈ Ico 0 t₀, AEStronglyMeasurable (v s) volume := by
    intro s hs
    have heq : v s = fun y ↦ vc_slab s y := by
      ext y; dsimp [v, rawPhiFn, vc_slab]
      split_ifs
      rw [rawDuhVel_eq_kernel ⟨hs.1, hs.2.le⟩ y]
    rw [heq]
    exact (hvc_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hv_int : ∀ x : ℝ, ∀ t ∈ Ico 0 t₀,
      IntervalIntegrable (fun s ↦ ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2) volume 0 t := by
    intro x t ht
    have hvc_bd : ∀ s y : ℝ, |(vc_slab s y) ^ 2| ≤ R ^ 2 := fun s y ↦ by
      rw [abs_pow]
      dsimp [vc_slab]; split_ifs with hs
      · have heq : linVel f₀' g₀ s y + rawDuhVelKernel α t₀ w₀ (s, y) = v s y := by
          dsimp [v, rawPhiFn]; rw [rawDuhVel_eq_kernel ⟨hs.1, hs.2.le⟩ y]
        rw [heq]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd s hs y) 2
      · simpa using sq_nonneg R
    have hmain := intervalIntegrable_cone_of_measurable_bound (hvc_meas.pow_const 2) hvc_bd x ht.1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hmain ⊢
    refine hmain.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    have hs_Ico : s ∈ Ico 0 t₀ := ⟨hs.1.le, hs.2.trans_lt ht.2⟩
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [vc_slab]; split_ifs
    have heq : linVel f₀' g₀ s y + rawDuhVelKernel α t₀ w₀ (s, y) = v s y := by
      dsimp [v, rawPhiFn]; rw [rawDuhVel_eq_kernel ⟨hs_Ico.1, hs_Ico.2.le⟩ y]
    rw [heq]
  have hftc : ∀ t ∈ Ico 0 t₀, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, v t y := by
    intro t ht a b hab
    have hlin := dAlembert_ftc_of_measurable hf₀_ftc hf₀'_meas hg₀_meas hf₀'_bd hg₀_bd t a b hab
    have hduh := rawDuhVel_ftc_of_measurable (α := α) hw₀_meas hw₀_bd ht.1 hab
    have hi_lin : IntervalIntegrable (linVel f₀' g₀ t) volume a b :=
      intervalIntegrable_of_measurable_bound
        ((measurable_linVel hf₀'_meas hg₀_meas).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (A + B) (fun y ↦ abs_linVel_le hf₀'_bd hg₀_bd t y) a b
    have hi_duh_meas : AEStronglyMeasurable (rawDuhVel α w₀ t) volume :=
      (((measurable_rawDuhVelKernel α t₀ hw₀_meas).comp
        ((measurable_const : Measurable fun _ : ℝ ↦ t).prodMk measurable_id)
        ).aestronglyMeasurable.congr
        (Eventually.of_forall fun y ↦ (rawDuhVel_eq_kernel ⟨ht.1, ht.2.le⟩ y).symm))
    have hi_duh : IntervalIntegrable (rawDuhVel α w₀ t) volume a b :=
      intervalIntegrable_of_measurable_bound hi_duh_meas (|α| * R ^ 2 * t₀)
        (fun y ↦ abs_rawDuhVel_le hw₀_bd ⟨ht.1, ht.2.le⟩ y) a b
    dsimp [u]
    rw [add_sub_add_comm, hlin, hduh, ← intervalIntegral.integral_add hi_lin hi_duh]; rfl
  have hu_cont : ∀ t ∈ Ico 0 t₀, Continuous (u t) := fun t ht ↦ by
    have hbd_int : ∀ x y : ℝ, x ≤ y → |u t y - u t x| ≤ R * (y - x) := fun x y hxy ↦ by
      rw [hftc t ht x y hxy, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) fun z _ ↦ ?_).trans_eq
        ?_
      · rw [Real.norm_eq_abs]; exact hv_bd t ht z
      · rw [abs_of_nonneg (sub_nonneg.2 hxy), mul_comm]
    let K : ℝ≥0 := ⟨R, hR.le⟩
    have hK : (K : ℝ) = R := rfl
    refine (LipschitzWith.of_dist_le_mul (K := K) fun y x ↦ ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, hK]
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; exact hbd_int x y hxy
    · rw [abs_sub_comm (u t y), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact hbd_int y x hxy
  have hu_bdd : ∀ t ∈ Ico 0 t₀, ∃ M : ℝ, ∀ x : ℝ, |u t x| ≤ M := by
    intro t ht
    refine ⟨‖W1p.value U₀‖ + t₀ * B + |α| * t₀ ^ 2 * R ^ 2, fun x ↦ ?_⟩
    have hdA : |dAlembert f₀ g₀ t x| ≤ ‖W1p.value U₀‖ + t₀ * B := by
      have hda := norm_dAlembert_le (f := f₀) (g := g₀) (t := t) (x := x)
        (M := ‖W1p.value U₀‖) (N := B) (fun y _ ↦ by simpa [Real.norm_eq_abs] using hf₀_bd y)
        (fun y _ ↦ by simpa [Real.norm_eq_abs] using hg₀_bd y)
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1] at hda
      have hB : 0 ≤ B := norm_nonneg G₀
      exact hda.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2.le hB))
    have hnl : |(α / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), w₀ (s, y) ^ 2| ≤
        |α| * t₀ ^ 2 * R ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), ← Real.norm_eq_abs]
      have h_in : ∀ s ∈ Ι 0 t,
          ‖∫ y in (x - t + s)..(x + t - s), w₀ (s, y) ^ 2‖ ≤ 2 * t₀ * R ^ 2 := fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R ^ 2)
          fun y _ ↦ ?_).trans ?_
        · rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₀_bd _) 2
        · have hlen : |(x + t - s) - (x - t + s)| = 2 * (t - s) := by
            rw [show (x + t - s) - (x - t + s) =
              2 * (t - s) by ring, abs_of_nonneg (by linarith [hs.2])]
          rw [hlen]
          nlinarith [hs.1, ht.2, sq_nonneg R]
      have h_out := (intervalIntegral.norm_integral_le_of_norm_le_const h_in).trans_eq
        (by rw [sub_zero, abs_of_nonneg ht.1])
      have h_out2 : ‖∫ s in (0 : ℝ)..t, _‖ ≤ 2 * t₀ * R ^ 2 * t₀ :=
        h_out.trans (mul_le_mul_of_nonneg_left ht.2.le (by positivity))
      calc (|α| / 2) * ‖∫ s in (0 : ℝ)..t, _‖ ≤ (|α| / 2) * (2 * t₀ * R ^ 2 * t₀) := by gcongr
        _ = |α| * t₀ ^ 2 * R ^ 2 := by ring
    exact (abs_add_le _ _).trans (add_le_add hdA hnl)
  let U : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤ := fun t ↦
    if ht : t ∈ Ico 0 t₀ then
      TauCeti.W1p.ofRealLineW1Infty (hu_cont t ht) (hu_bdd t ht) ⟨R, hv_bd t ht⟩
        (hv_meas_Ico t ht) (hftc t ht)
    else U₀
  refine ⟨t₀, ht₀, U, u, v, f₀, g₀, hf₀_cont, hf₀_ae, hg₀_ae, ?_, ?_, hv_meas_Ico, ⟨R, hv_bd⟩,
    hv_int, ?_, hftc⟩
  · refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have ht0 : (0 : ℝ) ∈ Ico 0 t₀ := ⟨le_rfl, ht₀⟩
    have hval := TauCeti.W1p.value_ofRealLineW1Infty_ae (hu_cont 0 ht0) (hu_bdd 0 ht0)
      ⟨R, hv_bd 0 ht0⟩ (hv_meas_Ico 0 ht0) (hftc 0 ht0)
    have hU0 : (W1p.value (U 0) : ℝ → ℝ) =ᵐ[volume] f₀ := by
      dsimp only [U]; split_ifs
      filter_upwards [hval] with x hx
      simpa [u, dAlembert_time_zero] using hx
    simpa [Opens.coe_top, Measure.restrict_univ] using hU0.trans hf₀_ae.symm
  · intro t ht
    dsimp only [U]; split_ifs
    exact ⟨TauCeti.W1p.value_ofRealLineW1Infty_ae _ _ _ _ _,
      TauCeti.W1p.gradient_ofRealLineW1Infty_ae _ _ _ _ _⟩
  · intro t ht x
    dsimp [u]
    rw [hv_eq_duh t ht x]

/-- Instantiating `exists_raw_w1p_lp_mild_sol` on raw tent data `(tentW1Infty, 0)` yields a local
mild $W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ solution that fails strong
$W^{1,\infty}(\mathbb{R})$ time-continuity at $t = 0$ for every $\alpha \in \mathbb{R}$. -/
theorem exists_raw_tent_mild_sol_not_continuousWithinAt (α : ℝ) :
    ∃ t₀ > 0, ∃ U : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤, ∃ u v : ℝ → ℝ → ℝ,
      U 0 = tentW1Infty ∧
      (∀ t ∈ Ico 0 t₀,
        (W1p.value (U t) : ℝ → ℝ) =ᵐ[volume] u t ∧
        (W1p.gradient (U t) : ℝ → ℝ) =ᵐ[volume] v t) ∧
      (∀ s ∈ Ico 0 t₀, AEStronglyMeasurable (v s) volume) ∧
      (∃ R : ℝ, ∀ s ∈ Ico 0 t₀, ∀ y : ℝ, |v s y| ≤ R) ∧
      (∀ x : ℝ, ∀ t ∈ Ico 0 t₀,
        IntervalIntegrable
          (fun s ↦ ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2) volume 0 t) ∧
      (∀ t ∈ Ico 0 t₀, ∀ x : ℝ, u t x =
        dAlembert fTent 0 t x +
          (α / 2) * ∫ s in (0 : ℝ)..t,
            ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2) ∧
      (∀ t ∈ Ico 0 t₀, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, v t y) ∧
      ¬ ContinuousWithinAt U (Ici 0) 0 := by
  obtain ⟨t₀, ht₀, U, u, v, f₀, g₀, hf₀_cont, hf₀_ae, hg₀_ae, hU₀, hU_rep, hv_meas, ⟨R, hv_bd⟩,
    hv_int, hduh, hftc⟩ := exists_raw_w1p_lp_mild_sol α tentW1Infty 0
  have hf₀_eq : f₀ = fTent :=
    (Continuous.ae_eq_iff_eq (μ := volume) hf₀_cont continuous_fTent).1
      (hf₀_ae.symm.trans tentW1Infty_value_ae)
  have hg₀_ae0 : g₀ =ᵐ[volume] (0 : ℝ → ℝ) := hg₀_ae.symm.trans (Lp.coeFn_zero ℝ ⊤ volume)
  have hdA_eq : ∀ t x : ℝ, dAlembert f₀ g₀ t x = dAlembert fTent 0 t x := fun t x ↦ by
    rw [dAlembert_def, dAlembert_def, hf₀_eq]
    congr 2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hg₀_ae0] with y hy _
    exact hy
  have hduh' : ∀ t ∈ Ico 0 t₀, ∀ x : ℝ, u t x =
      dAlembert fTent 0 t x +
        (α / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2 :=
    fun t ht x ↦ by rw [hduh t ht x, hdA_eq t x]
  have hU_tent : ∀ t ∈ Ico 0 t₀, (W1p.value (U t) : ℝ → ℝ) =ᵐ[volume] fun x ↦
      dAlembert fTent 0 t x +
        (α / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2 := by
    intro t ht
    filter_upwards [(hU_rep t ht).1] with x hx
    rw [hx, hduh' t ht x]
  exact ⟨t₀, ht₀, U, u, v, hU₀, hU_rep, hv_meas, ⟨R, hv_bd⟩, hv_int, hduh', hftc,
    not_continuousWithinAt_w1p_tent_data ht₀ hv_meas hv_int hv_bd U hU_tent⟩

end RawCauchyMain

end Papers.arxiv_2205_01055

end

end

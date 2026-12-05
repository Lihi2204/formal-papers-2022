module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2206_02174.Existence.Estimates

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Measure.ProdApproximation
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 3: Weak-`L²(Π)` Sequential Compactness and Local Green Quadratic Continuity

Establishes weak sequential compactness of norm-bounded sequences in
`Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)`, preservation of almost-everywhere nonnegativity and
weighted `L¹(Π)` moment bounds under weak `L²(Π)` convergence, and sequential continuity of local
Green quadratic forms `u ↦ ∫_{x ∈ B} ∫_{y ∈ B} u(x) G_Π(x, y) u(y) dy dx` on bounded measurable
subsets `B ⊆ PDE.upperHalfPlane`, for Section 3 (`\label{sect2}`) and Section 5 (`\label{sect4}`) of
Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations* (`main.tex`,
`arXiv:2206.02174v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».exists_tendsto_subseq_toWeakSpace_lp_two`: every norm-bounded sequence
  in `Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)` admits a weakly convergent subsequence.
* `Papers.«arxiv-2206.02174».tendsto_local_green_quadratic_of_weak`: weak-`L²(Π)` sequential
  continuity of `∫_{x ∈ B} ∫_{y ∈ B} u(x) G_Π(x, y) u(y) dy dx` on bounded measurable
  `B ⊆ PDE.upperHalfPlane` (reused in Section 5 concentration-compactness).
* `Papers.«arxiv-2206.02174».ae_nonneg_of_weak_nonneg`,
  `Papers.«arxiv-2206.02174».integrableOn_weight_mul_and_le_of_weak`: preservation of `a.e.`
  nonnegativity and weighted `L¹(Π)` upper bounds under weak `L²(Π)` convergence.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`, Section 3 / `\label{sect2}`):
  - Proof of Lemma `3.6` (`\label{lm2.5}`, lines 703–733, weak `L²(Π)` subsequence, moment bounds,
    and `G_Π ∈ L²_{loc}` convergence on bounded subsets):
    `exists_tendsto_subseq_toWeakSpace_lp_two`, `tendsto_local_green_quadratic_of_weak`,
    `ae_nonneg_of_weak_nonneg`, `integrableOn_weight_mul_and_le_of_weak`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric PDE Set
open scoped ENNReal InnerProductSpace Real symmDiff Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Weak-`L²(Π)` Sequential Compactness and Local Green Quadratic Continuity -/

/-- Every norm-bounded sequence in `Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)` admits a weakly
convergent subsequence. -/
theorem exists_tendsto_subseq_toWeakSpace_lp_two
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u (φ k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim)) := by
  let H := Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hK : IsCompact (closure (toWeakSpace ℝ H '' Metric.closedBall (0 : H) M)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl Metric.isBounded_closedBall
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK
    fun n ↦ mem_closedBall_zero_iff.mpr (hu n)

private lemma tendsto_setIntegral_mul_of_weak {S : Set E2} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ PDE.upperHalfPlane) {w : E2 → ℝ}
    (hw : MemLp (S.indicator w) 2 (volume.restrict PDE.upperHalfPlane))
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim))) :
    Tendsto (fun n ↦ ∫ x in S, w x * (u n : E2 → ℝ) x) atTop
      (𝓝 (∫ x in S, w x * (uLim : E2 → ℝ) x)) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let wLp : Lp ℝ 2 μU := hw.toLp (S.indicator w)
  have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (innerSL ℝ wLp)
  have hrep : ∀ v : Lp ℝ 2 μU, innerSL ℝ wLp v = ∫ x in S, w x * (v : E2 → ℝ) x := fun v ↦ by
    rw [innerSL_apply_apply, MeasureTheory.L2.inner_def]
    have hae : (fun x : E2 ↦ ⟪(wLp : E2 → ℝ) x, (v : E2 → ℝ) x⟫_ℝ) =ᵐ[μU]
        S.indicator (fun x ↦ w x * (v : E2 → ℝ) x) := by
      filter_upwards [hw.coeFn_toLp] with x hx
      dsimp only [wLp]
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, hx]
      by_cases hxs : x ∈ S <;> simp [hxs, mul_comm (w x)]
    rw [integral_congr_ae hae, integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
      inter_eq_left.mpr hS_sub]
  simpa only [hrep] using heval

private lemma tendsto_setIntegral_of_weak {S : Set E2} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ PDE.upperHalfPlane) (hS_fin : volume S ≠ (∞ : ℝ≥0∞))
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim))) :
    Tendsto (fun n ↦ ∫ x in S, (u n : E2 → ℝ) x) atTop
      (𝓝 (∫ x in S, (uLim : E2 → ℝ) x)) := by
  have hS_fin_U : (volume.restrict PDE.upperHalfPlane) S ≠ (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ S).trans_lt hS_fin.lt_top).ne
  have hw : MemLp (S.indicator (fun _ : E2 ↦ (1 : ℝ))) 2 (volume.restrict PDE.upperHalfPlane) :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet 1 (Or.inr hS_fin_U)
  simpa only [one_mul] using tendsto_setIntegral_mul_of_weak hS_meas hS_sub hw hu_weak

private lemma memLp_prod_mul_self_restrict {B : Set E2} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ PDE.upperHalfPlane) (v : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) :
    MemLp (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2
      ((volume.restrict B).prod (volume.restrict B)) ∧
    (eLpNorm (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2
      ((volume.restrict B).prod (volume.restrict B))).toReal ≤ ‖v‖ ^ 2 := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let μB : Measure E2 := volume.restrict B
  have hμB_eq : μU.restrict B = μB := by
    dsimp only [μU, μB]
    rw [Measure.restrict_restrict hB_meas, inter_eq_left.mpr hB_sub]
  have hv_B : MemLp (v : E2 → ℝ) 2 μB := by
    rw [← hμB_eq]
    exact (Lp.memLp v).restrict B
  have hv_sq_int : Integrable (fun p : E2 × E2 ↦ ((v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) ^ 2)
      (μB.prod μB) := by
    have hcongr : (fun p : E2 × E2 ↦ ((v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) ^ 2) =
        fun p ↦ ((v : E2 → ℝ) p.1 ^ 2) * ((v : E2 → ℝ) p.2 ^ 2) := by
      ext p; ring
    rw [hcongr]
    exact hv_B.integrable_sq.mul_prod hv_B.integrable_sq
  have hV_asm : AEStronglyMeasurable (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2)
      (μB.prod μB) :=
    hv_B.aestronglyMeasurable.comp_fst.mul hv_B.aestronglyMeasurable.comp_snd
  have hV_mem : MemLp (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2 (μB.prod μB) :=
    (memLp_two_iff_integrable_sq hV_asm).mpr hv_sq_int
  refine ⟨hV_mem, ?_⟩
  have he_le : eLpNorm (v : E2 → ℝ) 2 μB ≤ eLpNorm (v : E2 → ℝ) 2 μU := by
    rw [← hμB_eq]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have htr_le : (eLpNorm (v : E2 → ℝ) 2 μB).toReal ≤ ‖v‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) he_le
  have hprod_eq : eLpNorm (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2 (μB.prod μB) ^
        (2 : ℝ) = (eLpNorm (v : E2 → ℝ) 2 μB ^ (2 : ℝ)) ^ 2 := by
    have h2 : ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ),
        AEStronglyMeasurable f ν →
        eLpNorm f 2 ν ^ (2 : ℝ) = ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂ν := fun ν f hf ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
        ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_rpow two_ne_zero]
    rw [h2 (μB.prod μB) _ hV_asm, h2 μB _ hv_B.aestronglyMeasurable,
      lintegral_prod _ (hV_asm.eNorm.pow_const (2 : ℝ))]
    have hinner : ∀ x : E2,
        (∫⁻ y, ‖(v : E2 → ℝ) x * (v : E2 → ℝ) y‖ₑ ^ (2 : ℝ) ∂μB) =
          (‖(v : E2 → ℝ) x‖ₑ ^ (2 : ℝ)) * ∫⁻ y, ‖(v : E2 → ℝ) y‖ₑ ^ (2 : ℝ) ∂μB := fun x ↦ by
      have hpt : ∀ y : E2, ‖(v : E2 → ℝ) x * (v : E2 → ℝ) y‖ₑ ^ (2 : ℝ) =
          (‖(v : E2 → ℝ) x‖ₑ ^ (2 : ℝ)) * (‖(v : E2 → ℝ) y‖ₑ ^ (2 : ℝ)) := fun y ↦ by
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
      simp_rw [hpt]
      exact lintegral_const_mul'' _ (hv_B.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
    simp_rw [hinner]
    rw [lintegral_mul_const'' _ (hv_B.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)), sq]
  have hsq_tr : (eLpNorm (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2
      (μB.prod μB)).toReal ^ 2 = (eLpNorm (v : E2 → ℝ) 2 μB).toReal ^ 4 := by
    have h := congrArg ENNReal.toReal hprod_eq
    simp only [← ENNReal.toReal_rpow, ENNReal.toReal_pow] at h
    calc (eLpNorm (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2
          (μB.prod μB)).toReal ^ 2
        = (eLpNorm (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2
            (μB.prod μB)).toReal ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ = ((eLpNorm (v : E2 → ℝ) 2 μB).toReal ^ (2 : ℝ)) ^ 2 := h
      _ = ((eLpNorm (v : E2 → ℝ) 2 μB).toReal ^ 2) ^ 2 := by rw [Real.rpow_two]
      _ = (eLpNorm (v : E2 → ℝ) 2 μB).toReal ^ 4 := by ring
  have hpow4 : (eLpNorm (v : E2 → ℝ) 2 μB).toReal ^ 4 ≤ (‖v‖ ^ 2) ^ 2 := by
    calc (eLpNorm (v : E2 → ℝ) 2 μB).toReal ^ 4
        ≤ ‖v‖ ^ 4 := pow_le_pow_left₀ ENNReal.toReal_nonneg htr_le 4
      _ = (‖v‖ ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq (hsq_tr ▸ hpow4) (sq_nonneg ‖v‖)

private lemma integral_prod_kernel_quad_and_abs_le {B : Set E2} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ PDE.upperHalfPlane) {D : E2 × E2 → ℝ}
    (hD : MemLp D 2 ((volume.restrict B).prod (volume.restrict B)))
    (v : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) :
    Integrable (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2)
      ((volume.restrict B).prod (volume.restrict B)) ∧
    (∫ p, (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2
      ∂((volume.restrict B).prod (volume.restrict B))) =
      (∫ x in B, ∫ y in B, (v : E2 → ℝ) x * D (x, y) * (v : E2 → ℝ) y) ∧
    |∫ p, (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2
      ∂((volume.restrict B).prod (volume.restrict B))| ≤
      (eLpNorm D 2 ((volume.restrict B).prod (volume.restrict B))).toReal * ‖v‖ ^ 2 := by
  let μB : Measure E2 := volume.restrict B
  obtain ⟨hV_mem, hV_le⟩ := memLp_prod_mul_self_restrict hB_meas hB_sub v
  have hrew : (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2) =
      fun p ↦ D p * ((v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) := by
    ext p; ring
  have hint : Integrable (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2)
      (μB.prod μB) := by
    rw [hrew]
    exact hD.integrable_mul hV_mem
  have hfub : (∫ p, (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2 ∂(μB.prod μB)) =
      ∫ x in B, ∫ y in B, (v : E2 → ℝ) x * D (x, y) * (v : E2 → ℝ) y :=
    integral_prod _ hint
  have hcs_enn : ‖∫ p, (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2 ∂(μB.prod μB)‖ₑ ≤
      eLpNorm D 2 (μB.prod μB) *
        eLpNorm (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2 (μB.prod μB) := by
    calc ‖∫ p, (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2 ∂(μB.prod μB)‖ₑ
        ≤ ∫⁻ p, ‖(v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2‖ₑ ∂(μB.prod μB) :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ p, ‖D p‖ₑ * ‖(v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2‖ₑ ∂(μB.prod μB) := by
          refine lintegral_congr fun p ↦ ?_
          rw [show (v : E2 → ℝ) p.1 * D p * (v : E2 → ℝ) p.2 =
            D p * ((v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) by ring, eNorm_mul]
      _ ≤ (∫⁻ p, ‖D p‖ₑ ^ (2 : ℝ) ∂(μB.prod μB)) ^ (1 / 2 : ℝ) *
            (∫⁻ p, ‖(v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2‖ₑ ^ (2 : ℝ) ∂(μB.prod μB)) ^
              (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (μB.prod μB) Real.HolderConjugate.two_two
            hD.aestronglyMeasurable.eNorm hV_mem.aestronglyMeasurable.eNorm
      _ = eLpNorm D 2 (μB.prod μB) *
            eLpNorm (fun p : E2 × E2 ↦ (v : E2 → ℝ) p.1 * (v : E2 → ℝ) p.2) 2 (μB.prod μB) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              hD.aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              hV_mem.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hD.eLpNorm_ne_top hV_mem.eLpNorm_ne_top) hcs_enn
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul] at htr
  exact ⟨hint, hfub, htr.trans (mul_le_mul_of_nonneg_left hV_le ENNReal.toReal_nonneg)⟩

/-- Sequential continuity of local Green quadratic forms on any bounded measurable subset
`B ⊆ PDE.upperHalfPlane` (`B ⊆ Metric.ball 0 R`) with respect to weak convergence in
`Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)`. -/
theorem tendsto_local_green_quadratic_of_weak {B : Set E2} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ PDE.upperHalfPlane) {R : ℝ} (hB_ball : B ⊆ Metric.ball 0 R)
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim))) :
    Tendsto
      (fun n ↦ ∫ x in B, ∫ y in B,
        (u n : E2 → ℝ) x * PDE.besselGreenHalfPlane x y * (u n : E2 → ℝ) y)
      atTop
      (𝓝 (∫ x in B, ∫ y in B,
        (uLim : E2 → ℝ) x * PDE.besselGreenHalfPlane x y * (uLim : E2 → ℝ) y)) := by
  let μB : Measure E2 := volume.restrict B
  have hB_lt : volume B < (∞ : ℝ≥0∞) := (measure_mono hB_ball).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μB :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hB_lt⟩
  let K : E2 × E2 → ℝ := Function.uncurry PDE.besselGreenHalfPlane
  have hK_mem : MemLp K 2 (μB.prod μB) := by
    have hsq_ball := PDE.integrableOn_besselGreenHalfPlane_sq_ball_prod R
    have hsq_B : IntegrableOn (fun p : E2 × E2 ↦ K p ^ 2) (B ×ˢ B) (volume.prod volume) :=
      hsq_ball.mono_set (Set.prod_mono hB_ball hB_ball)
    rw [IntegrableOn, ← Measure.prod_restrict] at hsq_B
    exact (memLp_two_iff_integrable_sq PDE.measurable_besselGreenHalfPlane.aestronglyMeasurable).mpr
      hsq_B
  let P : (E2 × E2 → ℝ) → Prop := fun g ↦
    MemLp g 2 (μB.prod μB) ∧
    Tendsto (fun n ↦ ∫ p, (u n : E2 → ℝ) p.1 * g p * (u n : E2 → ℝ) p.2 ∂(μB.prod μB))
      atTop (𝓝 (∫ p, (uLim : E2 → ℝ) p.1 * g p * (uLim : E2 → ℝ) p.2 ∂(μB.prod μB)))
  have hP_zero : P 0 := ⟨MemLp.zero, by simp⟩
  have hP_add : ∀ f g, P f → P g → P (f + g) := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    have hsum_v : ∀ v : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane),
        (∫ p, (v : E2 → ℝ) p.1 * (f + g) p * (v : E2 → ℝ) p.2 ∂(μB.prod μB)) =
          (∫ p, (v : E2 → ℝ) p.1 * f p * (v : E2 → ℝ) p.2 ∂(μB.prod μB)) +
            ∫ p, (v : E2 → ℝ) p.1 * g p * (v : E2 → ℝ) p.2 ∂(μB.prod μB) := fun v ↦ by
      have hi_f := (integral_prod_kernel_quad_and_abs_le hB_meas hB_sub hf.1 v).1
      have hi_g := (integral_prod_kernel_quad_and_abs_le hB_meas hB_sub hg.1 v).1
      rw [← integral_add hi_f hi_g]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [Pi.add_apply]; ring)
    simpa only [hsum_v] using hf.2.add hg.2
  have hP_rect : ∀ (c : ℝ) {a b : Set E2}, MeasurableSet a → MeasurableSet b →
      P ((a ×ˢ b).indicator fun _ ↦ c) := by
    intro c a b ha hb
    have hmem : MemLp ((a ×ˢ b).indicator fun _ ↦ c) 2 (μB.prod μB) :=
      memLp_indicator_const 2 (ha.prod hb).nullMeasurableSet c (Or.inr (measure_ne_top _ _))
    refine ⟨hmem, ?_⟩
    have hrect_v : ∀ v : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane),
        (∫ p, (v : E2 → ℝ) p.1 * ((a ×ˢ b).indicator (fun _ ↦ c) p) * (v : E2 → ℝ) p.2
          ∂(μB.prod μB)) =
          c * ((∫ x in a ∩ B, (v : E2 → ℝ) x) * (∫ y in b ∩ B, (v : E2 → ℝ) y)) := fun v ↦ by
      have hpt : (fun p : E2 × E2 ↦
            (v : E2 → ℝ) p.1 * ((a ×ˢ b).indicator (fun _ ↦ c) p) * (v : E2 → ℝ) p.2) =
          fun p ↦ (c * a.indicator (v : E2 → ℝ) p.1) * b.indicator (v : E2 → ℝ) p.2 := by
        ext ⟨x, y⟩
        by_cases hx : x ∈ a <;> by_cases hy : y ∈ b <;>
          simp only [mem_prod, hx, hy, and_self, and_false, false_and, not_false_eq_true,
            indicator_of_mem, indicator_of_notMem] <;> ring
      rw [hpt, integral_prod_mul (f := fun x ↦ c * a.indicator (v : E2 → ℝ) x)
        (g := fun y ↦ b.indicator (v : E2 → ℝ) y), integral_const_mul,
        integral_indicator ha, integral_indicator hb,
        Measure.restrict_restrict ha, Measure.restrict_restrict hb, mul_assoc]
    have ha_tend := tendsto_setIntegral_of_weak (ha.inter hB_meas)
      (inter_subset_right.trans hB_sub)
      ((measure_mono inter_subset_right).trans_lt hB_lt).ne hu_weak
    have hb_tend := tendsto_setIntegral_of_weak (hb.inter hB_meas)
      (inter_subset_right.trans hB_sub)
      ((measure_mono inter_subset_right).trans_lt hB_lt).ne hu_weak
    simpa only [hrect_v] using (ha_tend.mul hb_tend).const_mul c
  have hP_ind : ∀ (c : ℝ) ⦃s : Set (E2 × E2)⦄, MeasurableSet s → (μB.prod μB) s < (∞ : ℝ≥0∞) →
      ∀ {ε : ℝ≥0∞}, ε ≠ 0 →
        ∃ g : E2 × E2 → ℝ, eLpNorm (g - s.indicator fun _ ↦ c) 2 (μB.prod μB) ≤ ε ∧ P g := by
    intro c s hs _ ε hε
    rcases eq_or_ne c 0 with rfl | hc0
    · refine ⟨0, ?_, hP_zero⟩
      have hz : (0 : E2 × E2 → ℝ) - s.indicator (fun _ ↦ (0 : ℝ)) = 0 := by ext; simp
      rw [hz, eLpNorm_zero]; exact bot_le
    · rcases eq_or_ne ε (∞ : ℝ≥0∞) with rfl | hε_top
      · exact ⟨0, le_top, hP_zero⟩
      · have hc_pos : (0 : ℝ≥0∞) < ‖c‖ₑ := eNorm_pos.mpr hc0
        have hc_top : ‖c‖ₑ ≠ (∞ : ℝ≥0∞) := eNorm_ne_top
        set δm : ℝ≥0∞ := (ε / ‖c‖ₑ) ^ (2 : ℝ)
        have hδm_pos : 0 < δm :=
          ENNReal.rpow_pos (ENNReal.div_pos hε hc_top)
            (ENNReal.div_ne_top hε_top hc_pos.ne')
        obtain ⟨I, hIrect, hIdisj, -, hIsymm⟩ :=
          TauCeti.MeasureTheory.exists_finset_prod_measure_symmDiff_lt (μB.prod μB) hs hδm_pos
        let U : Set (E2 × E2) := ⋃₀ (I : Set (Set (E2 × E2)))
        let g : E2 × E2 → ℝ := ∑ r ∈ I, r.indicator (fun _ ↦ c)
        have hPg : P g := by
          have hind : ∀ J : Finset (Set (E2 × E2)),
              (∀ r ∈ J, ∃ a : Set E2, MeasurableSet a ∧ ∃ b : Set E2,
                MeasurableSet b ∧ r = a ×ˢ b) →
              P (∑ r ∈ J, r.indicator (fun _ ↦ c)) := by
            intro J
            induction J using Finset.induction_on with
            | empty => intro _; simpa using hP_zero
            | @insert r₀ J' hr₀ ih =>
              intro hJ
              rw [Finset.sum_insert hr₀]
              obtain ⟨a, ha, b, hb, rfl⟩ := hJ r₀ (Finset.mem_insert_self r₀ J')
              exact hP_add _ _ (hP_rect c ha hb)
                (ih fun r hr ↦ hJ r (Finset.mem_insert_of_mem hr))
          exact hind I hIrect
        have hg_eq : g = U.indicator (fun _ ↦ c) := by
          ext p
          dsimp only [g]
          rw [Finset.sum_apply]
          by_cases hp : p ∈ U
          · obtain ⟨r₀, hr₀I_set, hpr₀⟩ := Set.mem_sUnion.mp hp
            have hr₀I : r₀ ∈ I := hr₀I_set
            rw [indicator_of_mem hp, Finset.sum_eq_single r₀]
            · exact indicator_of_mem hpr₀ _
            · intro r hrI hne
              have hdisj : Disjoint r r₀ := hIdisj hrI hr₀I hne
              exact indicator_of_notMem (Set.disjoint_right.mp hdisj hpr₀) _
            · intro hnot; exact absurd hr₀I hnot
          · rw [indicator_of_notMem hp]
            refine Finset.sum_eq_zero fun r hrI ↦ indicator_of_notMem (fun hpr ↦ hp ?_) _
            exact Set.mem_sUnion.mpr ⟨r, hrI, hpr⟩
        have hUm : MeasurableSet U := by
          refine MeasurableSet.sUnion (I.countable_toSet) fun r hr ↦ ?_
          obtain ⟨a, ha, b, hb, rfl⟩ := hIrect r hr
          exact ha.prod hb
        have hdiff_eq : ∀ p : E2 × E2,
            ‖(g - s.indicator (fun _ ↦ c)) p‖ₑ = (U ∆ s).indicator (fun _ ↦ ‖c‖ₑ) p := fun p ↦ by
          rw [hg_eq, Pi.sub_apply]
          by_cases hpU : p ∈ U <;> by_cases hps : p ∈ s <;>
            simp [hpU, hps, Set.mem_symmDiff]
        have heLp : eLpNorm (g - s.indicator (fun _ ↦ c)) 2 (μB.prod μB) ≤ ε := by
          have hasm : AEStronglyMeasurable (g - s.indicator (fun _ ↦ c)) (μB.prod μB) :=
            hPg.1.aestronglyMeasurable.sub
              (measurable_const.indicator hs).aestronglyMeasurable
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hasm,
            ENNReal.toReal_ofNat]
          have hpt : ∀ p : E2 × E2, ‖(g - s.indicator (fun _ ↦ c)) p‖ₑ ^ (2 : ℝ) =
              (‖c‖ₑ ^ (2 : ℝ)) * (U ∆ s).indicator 1 p := fun p ↦ by
            rw [hdiff_eq p]
            by_cases hp : p ∈ U ∆ s <;> simp [hp]
          simp_rw [hpt]
          rw [lintegral_const_mul _ (measurable_one.indicator (hUm.symmDiff hs)),
            lintegral_indicator_one (hUm.symmDiff hs),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
          calc ‖c‖ₑ * (μB.prod μB (U ∆ s)) ^ (1 / 2 : ℝ)
              ≤ ‖c‖ₑ * δm ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (ENNReal.rpow_le_rpow hIsymm.le (by positivity)) bot_le
            _ = ‖c‖ₑ * (ε / ‖c‖ₑ) := by
                dsimp only [δm]
                rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
            _ = ε := ENNReal.mul_div_cancel hc_pos.ne' hc_top
        exact ⟨g, heLp, hPg⟩
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  set M : ℝ := max (max M₀ ‖uLim‖) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu_norm : ∀ n, ‖u n‖ ≤ M := fun n ↦
    (hM₀ (u n) (mem_range_self n)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have huLim_norm : ‖uLim‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (4 * M ^ 2)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨g, hg_dist, hgP⟩ := hK_mem.induction_dense ENNReal.ofNat_ne_top P hP_ind hP_add
    (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hKg_mem : MemLp (K - g) 2 (μB.prod μB) := hK_mem.sub hgP.1
  have hKg_tr : (eLpNorm (K - g) 2 (μB.prod μB)).toReal ≤ δ := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
    rwa [ENNReal.toReal_ofReal hδ_pos.le] at htr
  have hrem : ∀ v : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane), ‖v‖ ≤ M →
      |(∫ x in B, ∫ y in B, (v : E2 → ℝ) x * K (x, y) * (v : E2 → ℝ) y) -
        (∫ p, (v : E2 → ℝ) p.1 * g p * (v : E2 → ℝ) p.2 ∂(μB.prod μB))| ≤ ε / 4 := by
    intro v hv
    obtain ⟨hiK, hfubK, -⟩ := integral_prod_kernel_quad_and_abs_le hB_meas hB_sub hK_mem v
    obtain ⟨hig, -, -⟩ := integral_prod_kernel_quad_and_abs_le hB_meas hB_sub hgP.1 v
    obtain ⟨-, -, hcsKg⟩ := integral_prod_kernel_quad_and_abs_le hB_meas hB_sub hKg_mem v
    rw [← hfubK, ← integral_sub hiK hig]
    have hcongr : (∫ p, (v : E2 → ℝ) p.1 * K p * (v : E2 → ℝ) p.2 -
          (v : E2 → ℝ) p.1 * g p * (v : E2 → ℝ) p.2 ∂(μB.prod μB)) =
        ∫ p, (v : E2 → ℝ) p.1 * (K - g) p * (v : E2 → ℝ) p.2 ∂(μB.prod μB) :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by simp [Pi.sub_apply]; ring)
    rw [hcongr]
    calc |∫ p, (v : E2 → ℝ) p.1 * (K - g) p * (v : E2 → ℝ) p.2 ∂(μB.prod μB)|
        ≤ (eLpNorm (K - g) 2 (μB.prod μB)).toReal * ‖v‖ ^ 2 := hcsKg
      _ ≤ δ * M ^ 2 :=
          mul_le_mul hKg_tr (pow_le_pow_left₀ (norm_nonneg v) hv 2) (sq_nonneg _) hδ_pos.le
      _ = ε / 4 := by dsimp only [δ]; field_simp [hM_pos.ne']
  have hg_ev := (Metric.tendsto_nhds.mp hgP.2) (ε / 2) (half_pos hε)
  filter_upwards [hg_ev] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h1 := hrem (u n) (hu_norm n)
  have h2 := hrem uLim huLim_norm
  have htri :
      |(∫ x in B, ∫ y in B, (u n : E2 → ℝ) x * PDE.besselGreenHalfPlane x y * (u n : E2 → ℝ) y) -
        (∫ x in B, ∫ y in B,
          (uLim : E2 → ℝ) x * PDE.besselGreenHalfPlane x y * (uLim : E2 → ℝ) y)| ≤
      |(∫ x in B, ∫ y in B, (u n : E2 → ℝ) x * K (x, y) * (u n : E2 → ℝ) y) -
          (∫ p, (u n : E2 → ℝ) p.1 * g p * (u n : E2 → ℝ) p.2 ∂(μB.prod μB))| +
        |(∫ p, (u n : E2 → ℝ) p.1 * g p * (u n : E2 → ℝ) p.2 ∂(μB.prod μB)) -
          (∫ p, (uLim : E2 → ℝ) p.1 * g p * (uLim : E2 → ℝ) p.2 ∂(μB.prod μB))| +
        |(∫ x in B, ∫ y in B, (uLim : E2 → ℝ) x * K (x, y) * (uLim : E2 → ℝ) y) -
          (∫ p, (uLim : E2 → ℝ) p.1 * g p * (uLim : E2 → ℝ) p.2 ∂(μB.prod μB))| := by
    dsimp only [K, Function.uncurry]
    set a₁ := ∫ x in B, ∫ y in B,
      (u n : E2 → ℝ) x * PDE.besselGreenHalfPlane x y * (u n : E2 → ℝ) y
    set b₁ := ∫ p, (u n : E2 → ℝ) p.1 * g p * (u n : E2 → ℝ) p.2 ∂(μB.prod μB)
    set b₂ := ∫ p, (uLim : E2 → ℝ) p.1 * g p * (uLim : E2 → ℝ) p.2 ∂(μB.prod μB)
    set a₂ := ∫ x in B, ∫ y in B,
      (uLim : E2 → ℝ) x * PDE.besselGreenHalfPlane x y * (uLim : E2 → ℝ) y
    calc |a₁ - a₂| = |(a₁ - b₁) + (b₁ - b₂) - (a₂ - b₂)| := by ring_nf
      _ ≤ |(a₁ - b₁) + (b₁ - b₂)| + |a₂ - b₂| := abs_sub _ _
      _ ≤ |a₁ - b₁| + |b₁ - b₂| + |a₂ - b₂| := add_le_add_left (abs_add_le _ _) _
  linarith

/-! ### 2. Preservation of Nonnegativity and Weighted `L¹(Π)` Bounds Under Weak Limits -/

/-- Almost-everywhere nonnegativity on `PDE.upperHalfPlane` is preserved under weak convergence in
`Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)`. -/
theorem ae_nonneg_of_weak_nonneg
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_nn : ∀ n, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ (u n : E2 → ℝ) x)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim))) :
    ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ (uLim : E2 → ℝ) x := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let Neg : Set E2 := {x : E2 | (uLim : E2 → ℝ) x < 0}
  have hNeg_meas : MeasurableSet Neg :=
    measurableSet_lt (Lp.stronglyMeasurable uLim).measurable measurable_const
  let S : ℕ → Set E2 := fun N ↦ Neg ∩ (PDE.upperHalfPlane ∩ Metric.ball 0 ((N : ℝ) + 1))
  have hS_null : ∀ N : ℕ, volume (S N) = 0 := fun N ↦ by
    have hSm : MeasurableSet (S N) :=
      hNeg_meas.inter (PDE.measurableSet_upperHalfPlane.inter measurableSet_ball)
    have hS_sub : S N ⊆ PDE.upperHalfPlane :=
      inter_subset_right.trans inter_subset_left
    have hS_ball : S N ⊆ Metric.ball 0 ((N : ℝ) + 1) :=
      inter_subset_right.trans inter_subset_right
    have hS_fin : volume (S N) ≠ (∞ : ℝ≥0∞) :=
      ((measure_mono hS_ball).trans_lt measure_ball_lt_top).ne
    have htend := tendsto_setIntegral_of_weak hSm hS_sub hS_fin hu_weak
    have hn_nn : ∀ n, 0 ≤ ∫ x in S N, (u n : E2 → ℝ) x := fun n ↦ by
      have hrestr : volume.restrict (S N) ≤ μU := by
        dsimp only [μU]
        conv_lhs => rw [← inter_eq_left.mpr hS_sub, ← Measure.restrict_restrict hSm]
        exact Measure.restrict_le_self
      exact integral_nonneg_of_ae (ae_mono hrestr (hu_nn n))
    have hlim_nn : 0 ≤ ∫ x in S N, (uLim : E2 → ℝ) x := ge_of_tendsto' htend hn_nn
    have huLim_int : IntegrableOn (fun x : E2 ↦ -(uLim : E2 → ℝ) x) (S N) volume := by
      have h1 : MemLp (uLim : E2 → ℝ) 2 (volume.restrict (S N)) := by
        have hrestr : μU.restrict (S N) = volume.restrict (S N) := by
          dsimp only [μU]; rw [Measure.restrict_restrict hSm, inter_eq_left.mpr hS_sub]
        rw [← hrestr]
        exact (Lp.memLp uLim).restrict (S N)
      have : IsFiniteMeasure (volume.restrict (S N)) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hS_fin.lt_top⟩
      exact (h1.integrable one_le_two).neg
    have hneg_nn : 0 ≤ᵐ[volume.restrict (S N)] fun x : E2 ↦ -(uLim : E2 → ℝ) x := by
      filter_upwards [ae_restrict_mem hSm] with x hx
      exact neg_nonneg.mpr hx.1.le
    have hneg_le : ∫ x in S N, -(uLim : E2 → ℝ) x ≤ 0 := by
      rw [integral_neg]; linarith
    have hnot_pos : ¬ (0 < volume (Function.support (fun x : E2 ↦ -(uLim : E2 → ℝ) x) ∩ S N)) := by
      rw [← setIntegral_pos_iff_support_of_nonneg_ae hneg_nn huLim_int]
      exact not_lt.mpr hneg_le
    have hsupp_eq : Function.support (fun x : E2 ↦ -(uLim : E2 → ℝ) x) ∩ S N = S N :=
      inter_eq_right.mpr fun x hx ↦ Function.mem_support.mpr (neg_pos.mpr hx.1).ne'
    rw [hsupp_eq] at hnot_pos
    exact le_antisymm (not_lt.mp hnot_pos) bot_le
  have hunion : Neg ∩ PDE.upperHalfPlane = ⋃ N : ℕ, S N := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, S, mem_ball, dist_zero_right]
    refine ⟨fun ⟨hxN, hxU⟩ ↦ ?_, fun ⟨_, hxN, hxU, _⟩ ↦ ⟨hxN, hxU⟩⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact ⟨N, hxN, hxU, hN.trans (lt_add_one _)⟩
  have hμNeg : μU Neg = 0 := by
    dsimp only [μU]
    rw [Measure.restrict_apply hNeg_meas, hunion]
    exact measure_iUnion_null hS_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμNeg] with x hx
  exact not_lt.mp hx

/-- For a continuous weight `w : ℝ² → ℝ` that is nonnegative on `PDE.upperHalfPlane`, if `u n` is
almost-everywhere nonnegative on `PDE.upperHalfPlane`, converges weakly in `L²(Π)` to `uLim`, and
satisfies `∫_Π w(x) u_n(x) dx ≤ C` (`0 ≤ C`), then `w * uLim` is integrable on `Π` with
`∫_Π w(x) uLim(x) dx ≤ C`. -/
theorem integrableOn_weight_mul_and_le_of_weak {w : E2 → ℝ} (hw_cont : Continuous w)
    (hw_nn : ∀ x ∈ PDE.upperHalfPlane, 0 ≤ w x)
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_nn : ∀ n, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ (u n : E2 → ℝ) x)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim)))
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hu_int : ∀ n, IntegrableOn (fun x ↦ w x * (u n : E2 → ℝ) x) PDE.upperHalfPlane volume)
    (hu_le : ∀ n, (∫ x in PDE.upperHalfPlane, w x * (u n : E2 → ℝ) x) ≤ C) :
    IntegrableOn (fun x ↦ w x * (uLim : E2 → ℝ) x) PDE.upperHalfPlane volume ∧
      (∫ x in PDE.upperHalfPlane, w x * (uLim : E2 → ℝ) x) ≤ C := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have huLim_nn := ae_nonneg_of_weak_nonneg hu_nn hu_weak
  let B : ℕ → Set E2 := fun N ↦ PDE.upperHalfPlane ∩ Metric.ball 0 (N : ℝ)
  have hBm : ∀ N, MeasurableSet (B N) := fun N ↦
    PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
  have hB_sub : ∀ N, B N ⊆ PDE.upperHalfPlane := fun _ ↦ inter_subset_left
  have hB_fin : ∀ N, μU (B N) ≠ (∞ : ℝ≥0∞) := fun N ↦ by
    dsimp only [μU]
    rw [Measure.restrict_apply (hBm N), inter_eq_left.mpr (hB_sub N)]
    exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hwB_mem : ∀ N, MemLp ((B N).indicator w) 2 μU := fun N ↦ by
    obtain ⟨Mw, hMw⟩ := isCompact_closedBall (0 : E2) N |>.exists_bound_of_continuousOn
      hw_cont.continuousOn
    have hconst : MemLp ((B N).indicator fun _ : E2 ↦ Mw) 2 μU :=
      memLp_indicator_const 2 (hBm N).nullMeasurableSet Mw (Or.inr (hB_fin N))
    refine hconst.mono' (hw_cont.measurable.indicator (hBm N)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ B N
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact hMw x (ball_subset_closedBall hx.2)
    · simp [hx]
  have hBN_le : ∀ N, ∫⁻ x, (B N).indicator
      (fun x ↦ ENNReal.ofReal (w x * (uLim : E2 → ℝ) x)) x ∂μU ≤ ENNReal.ofReal C := fun N ↦ by
    have htend := tendsto_setIntegral_mul_of_weak (hBm N) (hB_sub N) (hwB_mem N) hu_weak
    have hn_le : ∀ n, (∫ x in B N, w x * (u n : E2 → ℝ) x) ≤ C := fun n ↦ by
      have hnn_n : ∀ᵐ x ∂μU, 0 ≤ w x * (u n : E2 → ℝ) x := by
        filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hu_nn n] with x hxU hux
        exact mul_nonneg (hw_nn x hxU) hux
      have hmono := setIntegral_mono_set (hu_int n) hnn_n
        (Eventually.of_forall fun x hx ↦ hB_sub N hx)
      exact hmono.trans (hu_le n)
    have hlim_le : (∫ x in B N, w x * (uLim : E2 → ℝ) x) ≤ C := le_of_tendsto' htend hn_le
    have hrestr : μU.restrict (B N) = volume.restrict (B N) := by
      dsimp only [μU]; rw [Measure.restrict_restrict (hBm N), inter_eq_left.mpr (hB_sub N)]
    have hint_BN : Integrable (fun x ↦ w x * (uLim : E2 → ℝ) x) (volume.restrict (B N)) := by
      have hmul := (hwB_mem N).integrable_mul (Lp.memLp uLim)
      have hind_eq : ((B N).indicator w * (uLim : E2 → ℝ)) =
          (B N).indicator (fun x ↦ w x * (uLim : E2 → ℝ) x) := by
        ext x; by_cases hx : x ∈ B N <;> simp [hx]
      rw [hind_eq, integrable_indicator_iff (hBm N), IntegrableOn, hrestr] at hmul
      exact hmul
    have hnn_BN : 0 ≤ᵐ[volume.restrict (B N)] fun x ↦ w x * (uLim : E2 → ℝ) x := by
      have hle_meas : volume.restrict (B N) ≤ μU := by
        rw [← hrestr]; exact Measure.restrict_le_self
      filter_upwards [ae_mono hle_meas (ae_restrict_mem PDE.measurableSet_upperHalfPlane),
        ae_mono hle_meas huLim_nn] with x hxU hux
      exact mul_nonneg (hw_nn x hxU) hux
    rw [lintegral_indicator (hBm N), hrestr,
      ← ofReal_integral_eq_lintegral_ofReal hint_BN hnn_BN]
    exact ENNReal.ofReal_le_ofReal hlim_le
  let g : E2 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x * (uLim : E2 → ℝ) x)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (hw_cont.measurable.mul (Lp.stronglyMeasurable uLim).measurable)
  have hmono_N : Monotone (fun N : ℕ ↦ (B N).indicator g) := fun N₁ N₂ h12 x ↦ by
    dsimp only
    by_cases hx1 : x ∈ B N₁
    · have hx2 : x ∈ B N₂ :=
        ⟨hx1.1, ball_subset_ball (Nat.cast_le.mpr h12) hx1.2⟩
      simp [hx1, hx2]
    · rw [indicator_of_notMem hx1]; exact bot_le
  have hsup_eq : ∀ᵐ x ∂μU, (⨆ N : ℕ, (B N).indicator g x) = g x := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
    refine le_antisymm (iSup_le fun N ↦ indicator_le_self _ _ x) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hxB : x ∈ B N := ⟨hxU, by rwa [mem_ball, dist_zero_right]⟩
    calc g x = (B N).indicator g x := (indicator_of_mem hxB g).symm
      _ ≤ ⨆ K : ℕ, (B K).indicator g x := le_iSup (fun K : ℕ ↦ (B K).indicator g x) N
  have hlint_le : ∫⁻ x, g x ∂μU ≤ ENNReal.ofReal C := by
    rw [← lintegral_congr_ae hsup_eq,
      lintegral_iSup (fun N ↦ hg_meas.indicator (hBm N)) hmono_N]
    exact iSup_le hBN_le
  have hnn_U : ∀ᵐ x ∂μU, 0 ≤ w x * (uLim : E2 → ℝ) x := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, huLim_nn] with x hxU hux
    exact mul_nonneg (hw_nn x hxU) hux
  have henorm_ae : (fun x ↦ ‖w x * (uLim : E2 → ℝ) x‖ₑ) =ᵐ[μU] g := by
    filter_upwards [hnn_U] with x hx
    exact Real.eNorm_eq_ofReal hx
  have hint_U : Integrable (fun x ↦ w x * (uLim : E2 → ℝ) x) μU := by
    refine ⟨hw_cont.aestronglyMeasurable.mul (Lp.memLp uLim).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae henorm_ae]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_U, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn_U hint_U.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal hC_nn)

end Papers.arxiv_2206_02174

end

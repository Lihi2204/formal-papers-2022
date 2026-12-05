module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Sublevel and Derivative Integral Estimates (`\ref{ineqs1}`, `\ref{ineqs2}`)

This file formalizes Lemmas `\ref{ineqs1}` and `\ref{ineqs2}` (and the Lemma `\ref{ineqs1}`
case `(c)` counterexample) from Section 3 of Godoy and Rocha (`arXiv:2204.11347`), bounding
$\int_I |f(s)|^{-1/\gamma} \, ds$ uniformly over closed subintervals
$I \subseteq [\theta_1, \theta_2]$ under lower bounds on $(f')^2$ or $|f' f''|$ weighted by
$(s - \theta_1)^\alpha$ or $(\theta_2 - s)^\alpha$ ($0 \le \alpha$).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter
open scoped Topology

/-! ### Private power-difference and power-integral helpers -/

private lemma rpow_add_sub_ge_rpow {x d p : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hp : 1 ≤ p) :
    x ^ p ≤ (x + d) ^ p - d ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hxd : 0 < x + d := add_pos hx_pos hd_pos
      have hx_le1 : x / (x + d) ≤ 1 := (div_le_one hxd).mpr (by linarith)
      have hd_le1 : d / (x + d) ≤ 1 := (div_le_one hxd).mpr (by linarith)
      have h1 : (x / (x + d)) ^ p ≤ x / (x + d) :=
        Real.rpow_le_self_of_le_one (div_nonneg hx_pos.le hxd.le) hx_le1 hp
      have h2 : (d / (x + d)) ^ p ≤ d / (x + d) :=
        Real.rpow_le_self_of_le_one (div_nonneg hd_pos.le hxd.le) hd_le1 hp
      rw [Real.div_rpow hx_pos.le hxd.le] at h1
      rw [Real.div_rpow hd_pos.le hxd.le] at h2
      have hsum : (x ^ p + d ^ p) / (x + d) ^ p ≤ 1 := by
        rw [add_div]
        linarith [(add_div x d (x + d)).symm.trans (div_self hxd.ne')]
      have hmul := (div_le_one (Real.rpow_pos_of_pos hxd p)).mp hsum
      linarith

private lemma integral_sub_left_rpow_le {a b L q : ℝ}
    (hab : a ≤ b) (hbL : b - a ≤ L) (hq1 : q < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (-q)) volume a b ∧
      ∫ s in a..b, (s - a) ^ (-q) ≤ L ^ (1 - q) / (1 - q) := by
  have hint0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-q)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (-q)) volume a b := by
    simpa using hint0.comp_sub_right a
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (-q)) a, sub_self,
    integral_rpow (Or.inl (by linarith))]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have heq : -q + 1 = 1 - q := by ring
  rw [heq, Real.zero_rpow h1q.ne', sub_zero]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hab) hbL h1q.le) h1q.le

private lemma integral_sub_right_rpow_le {a b L q : ℝ}
    (hab : a ≤ b) (hbL : b - a ≤ L) (hq1 : q < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (-q)) volume a b ∧
      ∫ s in a..b, (b - s) ^ (-q) ≤ L ^ (1 - q) / (1 - q) := by
  have hint0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-q)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint : IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (-q)) volume a b := by
    simpa using (hint0.comp_sub_left b).symm
  refine ⟨hint, ?_⟩
  have hsub : ∫ s in a..b, (b - s) ^ (-q) = ∫ x in (b - b)..(b - a), x ^ (-q) :=
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-q)) b
  rw [sub_self] at hsub
  rw [hsub, integral_rpow (Or.inl (by linarith))]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have heq : -q + 1 = 1 - q := by ring
  rw [heq, Real.zero_rpow h1q.ne', sub_zero]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hab) hbL h1q.le) h1q.le

private lemma integral_rpow_neg_inv_le_of_abs_ge_sub_left {a b L c p γ : ℝ}
    (hab : a ≤ b) (hbL : b - a ≤ L) (hc : 0 < c) (hγ : 1 < γ) (hpγ : p < γ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hbound : ∀ s ∈ Ioo a b, c * (s - a) ^ p ≤ |f s|) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤
        c ^ (-(1 / γ)) * (L ^ (1 - p / γ) / (1 - p / γ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [IntervalIntegrable.refl, intervalIntegral.integral_same, true_and]
    exact mul_nonneg (Real.rpow_nonneg hc.le _)
      (div_nonneg (Real.rpow_nonneg (by linarith) _)
        (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpγ.le)))
  · let q : ℝ := p / γ
    have hq1 : q < 1 := (div_lt_one (by linarith)).mpr hpγ
    obtain ⟨hint_pow, hbound_pow⟩ := integral_sub_left_rpow_le hab hbL hq1
    have hγ_inv_np : -(1 / γ) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hae_icc : (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) ≤ᵐ[volume.restrict (Icc a b)]
        fun s : ℝ ↦ c ^ (-(1 / γ)) * (s - a) ^ (-q) := by
      have hne_a : ∀ᵐ s ∂volume.restrict (Icc a b), s ≠ a :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hne_b : ∀ᵐ s ∂volume.restrict (Icc a b), s ≠ b :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_a, hne_b] with s hs hsa hsb
      have hs_Ioo : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 hsa.symm, lt_of_le_of_ne hs.2 hsb⟩
      have hpos_sa : 0 < s - a := sub_pos.mpr hs_Ioo.1
      have hpos_rhs : 0 < c * (s - a) ^ p := mul_pos hc (Real.rpow_pos_of_pos hpos_sa p)
      have hle := Real.rpow_le_rpow_of_nonpos hpos_rhs (hbound s hs_Ioo) hγ_inv_np
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hpos_sa.le p), ← Real.rpow_mul hpos_sa.le] at hle
      have hexp : p * -(1 / γ) = -q := by dsimp [q]; ring
      rwa [hexp] at hle
    have hae_uIoc : (fun s : ℝ ↦ ‖|f s| ^ (-(1 / γ))‖) ≤ᵐ[volume.restrict (uIoc a b)]
        fun s : ℝ ↦ c ^ (-(1 / γ)) * (s - a) ^ (-q) := by
      rw [uIoc_of_le hab]
      have hne_b : ∀ᵐ s ∂volume.restrict (Ioc a b), s ≠ b :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_b] with s hs hsb
      have hs_Ioo : s ∈ Ioo a b := ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
      have hpos_sa : 0 < s - a := sub_pos.mpr hs_Ioo.1
      have hpos_rhs : 0 < c * (s - a) ^ p := mul_pos hc (Real.rpow_pos_of_pos hpos_sa p)
      have hle := Real.rpow_le_rpow_of_nonpos hpos_rhs (hbound s hs_Ioo) hγ_inv_np
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hpos_sa.le p), ← Real.rpow_mul hpos_sa.le] at hle
      have hexp : p * -(1 / γ) = -q := by dsimp [q]; ring
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rwa [hexp] at hle
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ |f s| ^ (-(1 / γ)))
        (volume.restrict (uIoc a b)) := by
      rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ((hf_cont.mono Ioo_subset_Icc_self).norm.rpow_const
        fun s hs ↦ Or.inl ?_).aestronglyMeasurable measurableSet_Ioo
      have hpos_rhs : 0 < c * (s - a) ^ p :=
        mul_pos hc (Real.rpow_pos_of_pos (sub_pos.mpr hs.1) p)
      exact (lt_of_lt_of_le hpos_rhs (hbound s hs)).ne'
    have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ c ^ (-(1 / γ)) * (s - a) ^ (-q)) volume a b :=
      hint_pow.const_mul _
    have hint_lhs : IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b :=
      hint_rhs.mono_fun' hmeas hae_uIoc
    refine ⟨hint_lhs, ?_⟩
    calc
      ∫ s in a..b, |f s| ^ (-(1 / γ))
        ≤ ∫ s in a..b, c ^ (-(1 / γ)) * (s - a) ^ (-q) :=
          intervalIntegral.integral_mono_ae_restrict hab hint_lhs hint_rhs hae_icc
      _ = c ^ (-(1 / γ)) * ∫ s in a..b, (s - a) ^ (-q) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ c ^ (-(1 / γ)) * (L ^ (1 - p / γ) / (1 - p / γ)) :=
          mul_le_mul_of_nonneg_left hbound_pow (Real.rpow_nonneg hc.le _)

private lemma integral_rpow_neg_inv_le_of_abs_ge_sub_right {a b L c p γ : ℝ}
    (hab : a ≤ b) (hbL : b - a ≤ L) (hc : 0 < c) (hγ : 1 < γ) (hpγ : p < γ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hbound : ∀ s ∈ Ioo a b, c * (b - s) ^ p ≤ |f s|) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤
        c ^ (-(1 / γ)) * (L ^ (1 - p / γ) / (1 - p / γ)) := by
  let g : ℝ → ℝ := fun s ↦ f (a + b - s)
  have hg_cont : ContinuousOn g (Icc a b) := by
    refine hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦ ?_
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg_bound : ∀ s ∈ Ioo a b, c * (s - a) ^ p ≤ |g s| := by
    intro s hs
    have hs' : a + b - s ∈ Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have heq : b - (a + b - s) = s - a := by ring
    simpa [g, heq] using hbound (a + b - s) hs'
  obtain ⟨hint_g, hle_g⟩ := integral_rpow_neg_inv_le_of_abs_ge_sub_left hab hbL hc hγ hpγ
    hg_cont hg_bound
  have hint_f : IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b := by
    have hcomp := (hint_g.comp_sub_left (a + b)).symm
    have hsub1 : a + b - b = a := by ring
    have hsub2 : a + b - a = b := by ring
    rw [hsub1, hsub2] at hcomp
    convert hcomp using 1
    ext s
    have heq : a + b - (a + b - s) = s := by ring
    dsimp [g]
    rw [heq]
  refine ⟨hint_f, ?_⟩
  have hsub : ∫ s in (a + b - b)..(a + b - a), |f s| ^ (-(1 / γ)) =
      ∫ s in a..b, |f (a + b - s)| ^ (-(1 / γ)) :=
    (intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ |f t| ^ (-(1 / γ))) (a + b)).symm
  have hs1 : a + b - b = a := by ring
  have hs2 : a + b - a = b := by ring
  rw [hs1, hs2] at hsub
  dsimp only [g] at hle_g
  exact hsub.trans_le hle_g

/-! ### Lemma `\ref{ineqs1}` -/

private noncomputable def derivSqConst (θ₁ θ₂ A α γ : ℝ) : ℝ :=
  let p : ℝ := 1 + α / 2
  let c₀ : ℝ := Real.sqrt A / p
  let L : ℝ := max 1 (θ₂ - θ₁)
  let q : ℝ := p / γ
  2 * (c₀ ^ (-(1 / γ)) * (L ^ (1 - q) / (1 - q)))

private lemma derivSqConst_pos {θ₁ θ₂ A α γ : ℝ}
    (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ) (hαγ : α < 2 * γ - 2) :
    0 < derivSqConst θ₁ θ₂ A α γ := by
  dsimp only [derivSqConst]
  have hp : 0 < 1 + α / 2 := by linarith
  have hc₀ : 0 < Real.sqrt A / (1 + α / 2) := div_pos (Real.sqrt_pos.mpr hA) hp
  have hL : 0 < max 1 (θ₂ - θ₁) := zero_lt_one.trans_le (le_max_left 1 _)
  have hq : (1 + α / 2) / γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos hc₀ _)
    (div_pos (Real.rpow_pos_of_pos hL _) (sub_pos.mpr hq)))

private lemma derivSqConst_mono_span {θ₁ θ₂ a b A α γ : ℝ}
    (ha : θ₁ ≤ a) (hb : b ≤ θ₂) (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ) (hαγ : α < 2 * γ - 2) :
    derivSqConst a b A α γ ≤ derivSqConst θ₁ θ₂ A α γ := by
  dsimp only [derivSqConst]
  have hp : 0 < 1 + α / 2 := by linarith
  have hc₀ : 0 < Real.sqrt A / (1 + α / 2) := div_pos (Real.sqrt_pos.mpr hA) hp
  have hq : (1 + α / 2) / γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1q : 0 < 1 - (1 + α / 2) / γ := sub_pos.mpr hq
  have hL_le : max 1 (b - a) ≤ max 1 (θ₂ - θ₁) := max_le_max_left 1 (by linarith)
  gcongr

private lemma integral_rpow_neg_inv_le_of_deriv_sq_ge_left
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 2) {a b : ℝ} {f f' : ℝ → ℝ}
    (ha : θ₁ ≤ a) (hab : a ≤ b) (hb : b ≤ θ₂)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf' : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hbound : ∀ s ∈ Icc a b, A * (s - θ₁) ^ α ≤ (f' s) ^ 2) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ derivSqConst θ₁ θ₂ A α γ := by
  let p : ℝ := 1 + α / 2
  have hp1 : 1 ≤ p := by dsimp [p]; linarith
  have hpγ : p < γ := by dsimp [p]; linarith
  let c₀ : ℝ := Real.sqrt A / p
  have hc₀ : 0 < c₀ := div_pos (Real.sqrt_pos.mpr hA) (by linarith)
  let L : ℝ := max 1 (θ₂ - θ₁)
  have hL_ge : θ₂ - θ₁ ≤ L := le_max_right 1 _
  let q : ℝ := p / γ
  let C₁ : ℝ := c₀ ^ (-(1 / γ)) * (L ^ (1 - q) / (1 - q))
  have hC_eq : derivSqConst θ₁ θ₂ A α γ = 2 * C₁ := rfl
  rw [hC_eq]
  have hbL : b - a ≤ L := le_trans (by linarith) hL_ge
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [IntervalIntegrable.refl, intervalIntegral.integral_same, true_and]
    exact (derivSqConst_pos hA hα0 hγ hαγ).le
  · have hcore_nonneg : ∀ {g g' : ℝ → ℝ},
        ContinuousOn g (Icc a b) →
        (∀ s ∈ Ioo a b, HasDerivAt g (g' s) s) →
        ContinuousOn g' (Icc a b) →
        (∀ s ∈ Icc a b, A * (s - θ₁) ^ α ≤ (g' s) ^ 2) →
        (∀ s ∈ Ioo a b, 0 ≤ g' s) →
        IntervalIntegrable (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) volume a b ∧
          ∫ s in a..b, |g s| ^ (-(1 / γ)) ≤ 2 * C₁ := by
      intro g g' hg_cont hg' hg'_cont hg_bound hg'_nn
      have hg'_lower : ∀ s ∈ Ioo a b, Real.sqrt A * (s - θ₁) ^ (α / 2) ≤ g' s := by
        intro s hs
        have hs_pos : 0 < s - θ₁ := by linarith [ha, hs.1]
        have hsq : (Real.sqrt A * (s - θ₁) ^ (α / 2)) ^ 2 ≤ (g' s) ^ 2 := by
          calc
            (Real.sqrt A * (s - θ₁) ^ (α / 2)) ^ 2
              = (Real.sqrt A) ^ 2 * ((s - θ₁) ^ (α / 2)) ^ 2 := by ring
            _ = A * ((s - θ₁) ^ (α / 2)) ^ (2 : ℝ) := by
                rw [Real.sq_sqrt hA.le, Real.rpow_two]
            _ = A * (s - θ₁) ^ ((α / 2) * 2) := by rw [← Real.rpow_mul hs_pos.le]
            _ = A * (s - θ₁) ^ α := by ring_nf
            _ ≤ (g' s) ^ 2 := hg_bound s (Ioo_subset_Icc_self hs)
        have hnonneg : 0 ≤ Real.sqrt A * (s - θ₁) ^ (α / 2) :=
          mul_nonneg (Real.sqrt_nonneg A) (Real.rpow_nonneg hs_pos.le _)
        nlinarith [hg'_nn s hs]
      have hdiff_ge : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → c₀ * (v - u) ^ p ≤ g v - g u := by
        intro u v hau huv hvb
        rcases eq_or_lt_of_le huv with rfl | huv_lt
        · simp [Real.zero_rpow (by linarith : p ≠ 0)]
        · have hint_g' : IntervalIntegrable g' volume u v :=
            (hg'_cont.mono (Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv_lt.le
          have hint_pow : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt A * (t - θ₁) ^ (α / 2))
              volume u v := by
            have h0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (α / 2)) volume (u - θ₁) (v - θ₁) :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            simpa using (h0.comp_sub_right θ₁).const_mul (Real.sqrt A)
          have hae_icc :
              (fun t : ℝ ↦ Real.sqrt A * (t - θ₁) ^ (α / 2)) ≤ᵐ[volume.restrict (Icc u v)]
                g' := by
            have hne_u : ∀ᵐ t ∂volume.restrict (Icc u v), t ≠ u :=
              ae_restrict_of_ae (ae_iff.mpr (by simp))
            have hne_v : ∀ᵐ t ∂volume.restrict (Icc u v), t ≠ v :=
              ae_restrict_of_ae (ae_iff.mpr (by simp))
            filter_upwards [ae_restrict_mem measurableSet_Icc, hne_u, hne_v] with t ht htu htv
            exact hg'_lower t ⟨lt_of_le_of_lt hau (lt_of_le_of_ne ht.1 htu.symm),
              lt_of_lt_of_le (lt_of_le_of_ne ht.2 htv) hvb⟩
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv_lt.le
            (hg_cont.mono (Icc_subset_Icc hau hvb))
            (fun t ht ↦ hg' t ⟨lt_of_le_of_lt hau ht.1, lt_of_lt_of_le ht.2 hvb⟩) hint_g'
          have hmono_int := intervalIntegral.integral_mono_ae_restrict huv_lt.le
            hint_pow hint_g' hae_icc
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (α / 2)) θ₁,
            integral_rpow (Or.inl (by linarith))] at hmono_int
          have hexp : α / 2 + 1 = p := by dsimp [p]; ring
          rw [hexp] at hmono_int
          have halg := rpow_add_sub_ge_rpow
            (sub_nonneg.mpr huv_lt.le) (by linarith : 0 ≤ u - θ₁) hp1
          have heq_sum : v - u + (u - θ₁) = v - θ₁ := by ring
          rw [heq_sum] at halg
          calc
            c₀ * (v - u) ^ p
              = Real.sqrt A * ((v - u) ^ p / p) := by dsimp [c₀]; ring
            _ ≤ Real.sqrt A * (((v - θ₁) ^ p - (u - θ₁) ^ p) / p) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right halg (by linarith))
                  (Real.sqrt_nonneg A)
            _ ≤ g v - g u := by linarith
      have hC1_nn : 0 ≤ C₁ := by
        have hpos2 : 0 < 2 * C₁ := derivSqConst_pos hA hα0 hγ hαγ
        linarith
      by_cases hga : 0 ≤ g a
      · obtain ⟨hint, hle⟩ := integral_rpow_neg_inv_le_of_abs_ge_sub_left hab hbL hc₀
          hγ hpγ hg_cont fun s hs ↦ by
            have h1 := hdiff_ge le_rfl hs.1.le hs.2.le
            have hterm : 0 ≤ c₀ * (s - a) ^ p :=
              mul_nonneg hc₀.le (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
            have hpos : 0 ≤ g s := by linarith
            rw [abs_of_nonneg hpos]
            linarith
        exact ⟨hint, hle.trans (by linarith)⟩
      · push Not at hga
        by_cases hgb : g b ≤ 0
        · obtain ⟨hint, hle⟩ := integral_rpow_neg_inv_le_of_abs_ge_sub_right hab hbL hc₀
            hγ hpγ hg_cont fun s hs ↦ by
              have h1 := hdiff_ge hs.1.le hs.2.le le_rfl
              have hterm : 0 ≤ c₀ * (b - s) ^ p :=
                mul_nonneg hc₀.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
              have hneg : g s ≤ 0 := by linarith
              rw [abs_of_nonpos hneg]
              linarith
          exact ⟨hint, hle.trans (by linarith)⟩
        · push Not at hgb
          obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Ioo hlt.le hg_cont ⟨hga, hgb⟩
          have hbL1 : s₀ - a ≤ L := le_trans (by linarith [hs₀.2]) hbL
          have hbL2 : b - s₀ ≤ L := le_trans (by linarith [hs₀.1]) hbL
          obtain ⟨hint1, hle1⟩ := integral_rpow_neg_inv_le_of_abs_ge_sub_right hs₀.1.le hbL1 hc₀
            hγ hpγ (hg_cont.mono (Icc_subset_Icc le_rfl hs₀.2.le)) fun s hs ↦ by
              have h1 := hdiff_ge hs.1.le hs.2.le hs₀.2.le
              have hterm : 0 ≤ c₀ * (s₀ - s) ^ p :=
                mul_nonneg hc₀.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
              have hneg : g s ≤ 0 := by linarith
              rw [abs_of_nonpos hneg]
              linarith
          obtain ⟨hint2, hle2⟩ := integral_rpow_neg_inv_le_of_abs_ge_sub_left hs₀.2.le hbL2 hc₀
            hγ hpγ (hg_cont.mono (Icc_subset_Icc hs₀.1.le le_rfl)) fun s hs ↦ by
              have h1 := hdiff_ge hs₀.1.le hs.1.le hs.2.le
              have hterm : 0 ≤ c₀ * (s - s₀) ^ p :=
                mul_nonneg hc₀.le (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
              have hpos : 0 ≤ g s := by linarith
              rw [abs_of_nonneg hpos]
              linarith
          refine ⟨hint1.trans hint2, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          linarith
    have hf'_ne : ∀ s ∈ Ioo a b, f' s ≠ 0 := by
      intro s hs h0
      have hpos : 0 < A * (s - θ₁) ^ α :=
        mul_pos hA (Real.rpow_pos_of_pos (by linarith [ha, hs.1]) α)
      have hle := hbound s (Ioo_subset_Icc_self hs)
      rw [h0] at hle
      linarith
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    rcases lt_trichotomy (f' mid) 0 with hneg | hzero | hpos
    · have hf'_nonpos : ∀ s ∈ Ioo a b, f' s ≤ 0 := by
        intro s hs
        by_contra hgt
        push Not at hgt
        rcases lt_trichotomy s mid with hsm | rfl | hms
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hsm.le
            (hf'_cont.mono (Icc_subset_Icc hs.1.le hmid.2.le)) ⟨hneg.le, hgt.le⟩
          exact hf'_ne z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
        · linarith
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hms.le
            (hf'_cont.mono (Icc_subset_Icc hmid.1.le hs.2.le)) ⟨hneg.le, hgt.le⟩
          exact hf'_ne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hz0
      obtain ⟨hint, hle⟩ := hcore_nonneg (g := fun s ↦ -f s) (g' := fun s ↦ -f' s)
        hf_cont.neg (fun s hs ↦ (hf' s hs).neg) hf'_cont.neg
        (fun s hs ↦ by simpa only [neg_sq] using hbound s hs)
        (fun s hs ↦ neg_nonneg.mpr (hf'_nonpos s hs))
      simpa only [abs_neg] using And.intro hint hle
    · exact False.elim (hf'_ne mid hmid hzero)
    · have hf'_nonneg : ∀ s ∈ Ioo a b, 0 ≤ f' s := by
        intro s hs
        by_contra hlt_s
        push Not at hlt_s
        rcases lt_trichotomy s mid with hsm | rfl | hms
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hsm.le
            (hf'_cont.mono (Icc_subset_Icc hs.1.le hmid.2.le)) ⟨hlt_s.le, hpos.le⟩
          exact hf'_ne z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
        · linarith
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hms.le
            (hf'_cont.mono (Icc_subset_Icc hmid.1.le hs.2.le)) ⟨hlt_s.le, hpos.le⟩
          exact hf'_ne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hz0
      exact hcore_nonneg hf_cont hf' hf'_cont hbound hf'_nonneg

private lemma integral_rpow_neg_inv_le_of_deriv_sq_ge_right
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 2) {a b : ℝ} {f f' : ℝ → ℝ}
    (ha : θ₁ ≤ a) (hab : a ≤ b) (hb : b ≤ θ₂)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf' : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hbound : ∀ s ∈ Icc a b, A * (θ₂ - s) ^ α ≤ (f' s) ^ 2) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ derivSqConst θ₁ θ₂ A α γ := by
  let a' : ℝ := θ₁ + θ₂ - b
  let b' : ℝ := θ₁ + θ₂ - a
  let g : ℝ → ℝ := fun s ↦ f (θ₁ + θ₂ - s)
  let g' : ℝ → ℝ := fun s ↦ -f' (θ₁ + θ₂ - s)
  have ha' : θ₁ ≤ a' := by dsimp [a']; linarith
  have hab' : a' ≤ b' := by dsimp [a', b']; linarith
  have hb' : b' ≤ θ₂ := by dsimp [b']; linarith
  have hmap : ∀ s ∈ Icc a' b', θ₁ + θ₂ - s ∈ Icc a b := fun s hs ↦
    ⟨by dsimp [b'] at hs; linarith [hs.2], by dsimp [a'] at hs; linarith [hs.1]⟩
  have hmap_oo : ∀ s ∈ Ioo a' b', θ₁ + θ₂ - s ∈ Ioo a b := fun s hs ↦
    ⟨by dsimp [b'] at hs; linarith [hs.2], by dsimp [a'] at hs; linarith [hs.1]⟩
  have hg_cont : ContinuousOn g (Icc a' b') :=
    hf_cont.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hg'_cont : ContinuousOn g' (Icc a' b') :=
    (hf'_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).neg
  have hg' : ∀ s ∈ Ioo a' b', HasDerivAt g (g' s) s := by
    intro s hs
    have hd := (hf' (θ₁ + θ₂ - s) (hmap_oo s hs)).comp s
      ((hasDerivAt_id s).const_sub (θ₁ + θ₂))
    dsimp only [Function.comp_def] at hd
    dsimp only [g, g']
    convert hd using 1
    ring
  have hg_bound : ∀ s ∈ Icc a' b', A * (s - θ₁) ^ α ≤ (g' s) ^ 2 := by
    intro s hs
    have heq : θ₂ - (θ₁ + θ₂ - s) = s - θ₁ := by ring
    dsimp only [g']
    rw [neg_sq, ← heq]
    exact hbound _ (hmap s hs)
  obtain ⟨hint_g, hle_g⟩ := integral_rpow_neg_inv_le_of_deriv_sq_ge_left hA hα0 hγ hαγ
    ha' hab' hb' hg_cont hg' hg'_cont hg_bound
  have hint_f : IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b := by
    have hcomp := (hint_g.comp_sub_left (θ₁ + θ₂)).symm
    have hs1 : θ₁ + θ₂ - b' = a := by dsimp [b']; ring
    have hs2 : θ₁ + θ₂ - a' = b := by dsimp [a']; ring
    rw [hs1, hs2] at hcomp
    convert hcomp using 1
    ext s
    have heq : θ₁ + θ₂ - (θ₁ + θ₂ - s) = s := by ring
    dsimp [g]
    rw [heq]
  refine ⟨hint_f, ?_⟩
  have hsub : ∫ s in (θ₁ + θ₂ - b')..(θ₁ + θ₂ - a'), |f s| ^ (-(1 / γ)) =
      ∫ s in a'..b', |f (θ₁ + θ₂ - s)| ^ (-(1 / γ)) :=
    (intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ |f t| ^ (-(1 / γ))) (θ₁ + θ₂)).symm
  have hs1 : θ₁ + θ₂ - b' = a := by dsimp [b']; ring
  have hs2 : θ₁ + θ₂ - a' = b := by dsimp [a']; ring
  rw [hs1, hs2] at hsub
  dsimp only [g] at hle_g
  exact hsub.trans_le hle_g

/-- **Lemma `\ref{ineqs1}`**: If $(f'(s))^2 \ge A (s - \theta_1)^\alpha$ or
$(f'(s))^2 \ge A (\theta_2 - s)^\alpha$ on $I = [a, b] \subseteq [\theta_1, \theta_2]$ with
$A > 0$, $0 \le \alpha < 2\gamma - 2$, and $\gamma > 1$, then
$\int_a^b |f(s)|^{-1/\gamma} \, ds \le C$ with $C > 0$ depending only on $A, \alpha, \theta_1,
\theta_2, \gamma$. -/
theorem integral_rpow_neg_inv_le_of_deriv_sq_ge
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} {f f' : ℝ → ℝ},
      θ₁ ≤ a → a ≤ b → b ≤ θ₂ →
      ContinuousOn f (Icc a b) →
      (∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) →
      ContinuousOn f' (Icc a b) →
      ((∀ s ∈ Icc a b, A * (s - θ₁) ^ α ≤ (f' s) ^ 2) ∨
        (∀ s ∈ Icc a b, A * (θ₂ - s) ^ α ≤ (f' s) ^ 2)) →
      IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
        ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ C := by
  refine ⟨derivSqConst θ₁ θ₂ A α γ, derivSqConst_pos hA hα0 hγ hαγ,
    fun {a b f f'} ha hab hb hf_cont hf' hf'_cont hor ↦ ?_⟩
  rcases hor with hl | hr
  · exact integral_rpow_neg_inv_le_of_deriv_sq_ge_left
      hA hα0 hγ hαγ ha hab hb hf_cont hf' hf'_cont hl
  · exact integral_rpow_neg_inv_le_of_deriv_sq_ge_right
      hA hα0 hγ hαγ ha hab hb hf_cont hf' hf'_cont hr

/-! ### Lemma `\ref{ineqs2}` -/

private lemma integral_rpow_neg_inv_le_of_deriv_mul_second_ge_left
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 3) {a b : ℝ} {f f' f'' : ℝ → ℝ}
    (ha : θ₁ ≤ a) (hab : a ≤ b) (hb : b ≤ θ₂)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf' : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf'' : ∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s)
    (hf''_cont : ContinuousOn f'' (Icc a b))
    (hbd : ∀ s ∈ Icc a b, A * (s - θ₁) ^ α ≤ |f' s * f'' s|) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ derivSqConst θ₁ θ₂ (2 * A / (1 + α)) (1 + α) γ := by
  let A₁ : ℝ := 2 * A / (1 + α)
  have hA₁ : 0 < A₁ := div_pos (by linarith) (by linarith)
  have hα₁0 : 0 ≤ 1 + α := by linarith
  have hα₁γ : 1 + α < 2 * γ - 2 := by linarith
  have hC_sub : derivSqConst a b A₁ (1 + α) γ ≤ derivSqConst θ₁ θ₂ A₁ (1 + α) γ :=
    derivSqConst_mono_span ha hb hA₁ hα₁0 hγ hα₁γ
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [IntervalIntegrable.refl, intervalIntegral.integral_same, true_and]
    exact (derivSqConst_pos hA₁ hα₁0 hγ hα₁γ).le
  · have hprod_ne : ∀ s ∈ Ioo a b, f' s * f'' s ≠ 0 := by
      intro s hs h0
      have hpos : 0 < A * (s - θ₁) ^ α :=
        mul_pos hA (Real.rpow_pos_of_pos (by linarith [ha, hs.1]) α)
      have hle := hbd s (Ioo_subset_Icc_self hs)
      rw [h0, abs_zero] at hle
      linarith
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hcont_prod : ContinuousOn (fun s ↦ f' s * f'' s) (Icc a b) := hf'_cont.mul hf''_cont
    have hsq_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ (f' t) ^ 2) (2 * (f' s * f'' s)) s := by
      intro s hs
      convert (hf'' s hs).pow 2 using 1
      ring
    have hint_sq_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
        A₁ * (v - u) ^ (1 + α) ≤ ∫ t in u..v, 2 * |f' t * f'' t| := by
      intro u v hau huv hvb
      rcases eq_or_lt_of_le huv with rfl | huv_lt
      · simp [Real.zero_rpow (by linarith : 1 + α ≠ 0)]
      · have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ 2 * A * (t - θ₁) ^ α) volume u v := by
          have h0 : IntervalIntegrable (fun x : ℝ ↦ x ^ α) volume (u - θ₁) (v - θ₁) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          simpa [mul_assoc] using (h0.comp_sub_right θ₁).const_mul (2 * A)
        have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ 2 * |f' t * f'' t|) volume u v :=
          ((hcont_prod.norm.mono (Icc_subset_Icc hau hvb)).const_mul 2).intervalIntegrable_of_Icc
            huv_lt.le
        have hmono := intervalIntegral.integral_mono_on huv_lt.le hint_lhs hint_rhs fun t ht ↦ by
          have h1 := hbd t (Icc_subset_Icc hau hvb ht)
          linarith
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ α) θ₁,
          integral_rpow (Or.inl (by linarith))] at hmono
        have halg := rpow_add_sub_ge_rpow (sub_nonneg.mpr huv_lt.le) (by linarith : 0 ≤ u - θ₁)
          (by linarith : 1 ≤ α + 1)
        have heq_sum : v - u + (u - θ₁) = v - θ₁ := by ring
        rw [heq_sum] at halg
        have hexp : α + 1 = 1 + α := by ring
        rw [hexp] at hmono halg
        calc
          A₁ * (v - u) ^ (1 + α) = 2 * A * ((v - u) ^ (1 + α) / (1 + α)) := by dsimp [A₁]; ring
          _ ≤ 2 * A * (((v - θ₁) ^ (1 + α) - (u - θ₁) ^ (1 + α)) / (1 + α)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right halg (by linarith))
                (by linarith)
          _ ≤ ∫ t in u..v, 2 * |f' t * f'' t| := hmono
    rcases lt_trichotomy (f' mid * f'' mid) 0 with hneg | hzero | hpos
    · have hprod_nonpos : ∀ s ∈ Icc a b, f' s * f'' s ≤ 0 := by
        have hIoo : ∀ s ∈ Ioo a b, f' s * f'' s ≤ 0 := by
          intro s hs
          by_contra hgt
          push Not at hgt
          rcases lt_trichotomy s mid with hsm | rfl | hms
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hsm.le
              (hcont_prod.mono (Icc_subset_Icc hs.1.le hmid.2.le)) ⟨hneg.le, hgt.le⟩
            exact hprod_ne z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
          · linarith
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hms.le
              (hcont_prod.mono (Icc_subset_Icc hmid.1.le hs.2.le)) ⟨hneg.le, hgt.le⟩
            exact hprod_ne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hz0
        intro s hs
        have hnhds : Filter.NeBot (𝓝[Ioo a b] s) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hlt.ne])
        refine le_of_tendsto ((hcont_prod s hs).mono Ioo_subset_Icc_self).tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hIoo y hy
      obtain ⟨hint, hle⟩ := integral_rpow_neg_inv_le_of_deriv_sq_ge_right (θ₁ := a) (θ₂ := b)
        hA₁ hα₁0 hγ hα₁γ le_rfl hab le_rfl hf_cont hf' hf'_cont fun s hs ↦ by
          have hint_d : IntervalIntegrable (fun t : ℝ ↦ 2 * (f' t * f'' t)) volume s b :=
            ((hcont_prod.mono (Icc_subset_Icc hs.1 le_rfl)).const_mul 2).intervalIntegrable_of_Icc
              hs.2
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
            ((hf'_cont.pow 2).mono (Icc_subset_Icc hs.1 le_rfl))
            (fun t ht ↦ hsq_deriv t ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩) hint_d
          simp only [Pi.pow_apply] at hftc
          have hcongr : ∫ t in s..b, 2 * |f' t * f'' t| = -(∫ t in s..b, 2 * (f' t * f'' t)) := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [uIcc_of_le hs.2] at ht
            have hnp := hprod_nonpos t ⟨le_trans hs.1 ht.1, ht.2⟩
            simp [abs_of_nonpos hnp]
          have h1 := hint_sq_int hs.1 hs.2 le_rfl
          rw [hcongr, hftc] at h1
          linarith [sq_nonneg (f' b)]
      exact ⟨hint, hle.trans hC_sub⟩
    · exact False.elim (hprod_ne mid hmid hzero)
    · have hprod_nonneg : ∀ s ∈ Icc a b, 0 ≤ f' s * f'' s := by
        have hIoo : ∀ s ∈ Ioo a b, 0 ≤ f' s * f'' s := by
          intro s hs
          by_contra hlt_s
          push Not at hlt_s
          rcases lt_trichotomy s mid with hsm | rfl | hms
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hsm.le
              (hcont_prod.mono (Icc_subset_Icc hs.1.le hmid.2.le)) ⟨hlt_s.le, hpos.le⟩
            exact hprod_ne z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
          · linarith
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hms.le
              (hcont_prod.mono (Icc_subset_Icc hmid.1.le hs.2.le)) ⟨hlt_s.le, hpos.le⟩
            exact hprod_ne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hz0
        intro s hs
        have hnhds : Filter.NeBot (𝓝[Ioo a b] s) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hlt.ne])
        refine ge_of_tendsto ((hcont_prod s hs).mono Ioo_subset_Icc_self).tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hIoo y hy
      obtain ⟨hint, hle⟩ := integral_rpow_neg_inv_le_of_deriv_sq_ge_left (θ₁ := a) (θ₂ := b)
        hA₁ hα₁0 hγ hα₁γ le_rfl hab le_rfl hf_cont hf' hf'_cont fun s hs ↦ by
          have hint_d : IntervalIntegrable (fun t : ℝ ↦ 2 * (f' t * f'' t)) volume a s :=
            ((hcont_prod.mono (Icc_subset_Icc le_rfl hs.2)).const_mul 2).intervalIntegrable_of_Icc
              hs.1
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
            ((hf'_cont.pow 2).mono (Icc_subset_Icc le_rfl hs.2))
            (fun t ht ↦ hsq_deriv t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩) hint_d
          simp only [Pi.pow_apply] at hftc
          have hcongr : ∫ t in a..s, 2 * |f' t * f'' t| = ∫ t in a..s, 2 * (f' t * f'' t) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [uIcc_of_le hs.1] at ht
            have hnn := hprod_nonneg t ⟨ht.1, le_trans ht.2 hs.2⟩
            simp [abs_of_nonneg hnn]
          have h1 := hint_sq_int le_rfl hs.1 hs.2
          rw [hcongr, hftc] at h1
          linarith [sq_nonneg (f' a)]
      exact ⟨hint, hle.trans hC_sub⟩

/-- **Lemma `\ref{ineqs2}`**: If $|f'(s) f''(s)| \ge A (s - \theta_1)^\alpha$ or
$|f'(s) f''(s)| \ge A (\theta_2 - s)^\alpha$ on $I = [a, b] \subseteq [\theta_1, \theta_2]$ with
$A > 0$, $0 \le \alpha < 2\gamma - 3$, and $\gamma > 1$, then
$\int_a^b |f(s)|^{-1/\gamma} \, ds \le C$ with $C > 0$ depending only on $A, \alpha, \theta_1,
\theta_2, \gamma$. -/
theorem integral_rpow_neg_inv_le_of_deriv_mul_second_ge
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} {f f' f'' : ℝ → ℝ},
      θ₁ ≤ a → a ≤ b → b ≤ θ₂ →
      ContinuousOn f (Icc a b) →
      (∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) →
      ContinuousOn f' (Icc a b) →
      (∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s) →
      ContinuousOn f'' (Icc a b) →
      ((∀ s ∈ Icc a b, A * (s - θ₁) ^ α ≤ |f' s * f'' s|) ∨
        (∀ s ∈ Icc a b, A * (θ₂ - s) ^ α ≤ |f' s * f'' s|)) →
      IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
        ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ C := by
  let A₁ : ℝ := 2 * A / (1 + α)
  have hA₁ : 0 < A₁ := div_pos (by linarith) (by linarith)
  refine ⟨derivSqConst θ₁ θ₂ A₁ (1 + α) γ,
    derivSqConst_pos hA₁ (by linarith) hγ (by linarith),
    fun {a b f f' f''} ha hab hb hf_cont hf' hf'_cont hf'' hf''_cont hor ↦ ?_⟩
  rcases hor with hl | hr
  · exact integral_rpow_neg_inv_le_of_deriv_mul_second_ge_left hA hα0 hγ hαγ
      ha hab hb hf_cont hf' hf'_cont hf'' hf''_cont hl
  · let a' : ℝ := θ₁ + θ₂ - b
    let b' : ℝ := θ₁ + θ₂ - a
    let g : ℝ → ℝ := fun s ↦ f (θ₁ + θ₂ - s)
    let g' : ℝ → ℝ := fun s ↦ -f' (θ₁ + θ₂ - s)
    let g'' : ℝ → ℝ := fun s ↦ f'' (θ₁ + θ₂ - s)
    have ha' : θ₁ ≤ a' := by dsimp [a']; linarith
    have hab' : a' ≤ b' := by dsimp [a', b']; linarith
    have hb' : b' ≤ θ₂ := by dsimp [b']; linarith
    have hmap : ∀ s ∈ Icc a' b', θ₁ + θ₂ - s ∈ Icc a b := fun s hs ↦
      ⟨by dsimp [b'] at hs; linarith [hs.2], by dsimp [a'] at hs; linarith [hs.1]⟩
    have hmap_oo : ∀ s ∈ Ioo a' b', θ₁ + θ₂ - s ∈ Ioo a b := fun s hs ↦
      ⟨by dsimp [b'] at hs; linarith [hs.2], by dsimp [a'] at hs; linarith [hs.1]⟩
    have hg_cont : ContinuousOn g (Icc a' b') :=
      hf_cont.comp (continuous_const.sub continuous_id).continuousOn hmap
    have hg'_cont : ContinuousOn g' (Icc a' b') :=
      (hf'_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).neg
    have hg''_cont : ContinuousOn g'' (Icc a' b') :=
      hf''_cont.comp (continuous_const.sub continuous_id).continuousOn hmap
    have hg' : ∀ s ∈ Ioo a' b', HasDerivAt g (g' s) s := by
      intro s hs
      have hd := (hf' (θ₁ + θ₂ - s) (hmap_oo s hs)).comp s
        ((hasDerivAt_id s).const_sub (θ₁ + θ₂))
      dsimp only [Function.comp_def] at hd
      dsimp only [g, g']
      convert hd using 1
      ring
    have hg'' : ∀ s ∈ Ioo a' b', HasDerivAt g' (g'' s) s := by
      intro s hs
      have hd := ((hf'' (θ₁ + θ₂ - s) (hmap_oo s hs)).comp s
        ((hasDerivAt_id s).const_sub (θ₁ + θ₂))).neg
      dsimp only [Function.comp_def] at hd
      dsimp only [g', g'']
      convert hd using 1
      ring
    have hg_bd : ∀ s ∈ Icc a' b', A * (s - θ₁) ^ α ≤ |g' s * g'' s| := by
      intro s hs
      have heq : θ₂ - (θ₁ + θ₂ - s) = s - θ₁ := by ring
      dsimp only [g', g'']
      rw [neg_mul, abs_neg, ← heq]
      exact hr _ (hmap s hs)
    obtain ⟨hint_g, hle_g⟩ := integral_rpow_neg_inv_le_of_deriv_mul_second_ge_left hA hα0 hγ hαγ
      ha' hab' hb' hg_cont hg' hg'_cont hg'' hg''_cont hg_bd
    have hint_f : IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b := by
      have hcomp := (hint_g.comp_sub_left (θ₁ + θ₂)).symm
      have hs1 : θ₁ + θ₂ - b' = a := by dsimp [b']; ring
      have hs2 : θ₁ + θ₂ - a' = b := by dsimp [a']; ring
      rw [hs1, hs2] at hcomp
      convert hcomp using 1
      ext s
      have heq : θ₁ + θ₂ - (θ₁ + θ₂ - s) = s := by ring
      dsimp [g]; rw [heq]
    refine ⟨hint_f, ?_⟩
    have hsub : ∫ s in (θ₁ + θ₂ - b')..(θ₁ + θ₂ - a'), |f s| ^ (-(1 / γ)) =
        ∫ s in a'..b', |f (θ₁ + θ₂ - s)| ^ (-(1 / γ)) :=
      (intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ |f t| ^ (-(1 / γ))) (θ₁ + θ₂)).symm
    have hs1 : θ₁ + θ₂ - b' = a := by dsimp [b']; ring
    have hs2 : θ₁ + θ₂ - a' = b := by dsimp [a']; ring
    rw [hs1, hs2] at hsub
    dsimp only [g] at hle_g
    exact hsub.trans_le hle_g

/-- Counterexample refuting the misprinted constant $A$ (instead of $A^{1/2}$) in case (c) of the
proof of Lemma `\ref{ineqs1}` (`main.tex` line 561): on $[\theta_1, \theta_2] = I = [0, 1]$ with
$A = 25$, $\alpha = 2$, $\gamma = 3$, and $f(s) = 5s - 4$, all hypotheses of Lemma `\ref{ineqs1}`
and case (c) ($f \in C^1([0, 1])$ with $f' > 0$ on $[0, 1]$ and unique root $s_0 = 4/5 \in (0, 1)$)
hold, yet at $s = 0 \in [0, s_0]$,
$|f(0)| = 4 < 8 = \frac{A}{1 + \alpha / 2}((s_0 - \theta_1)^{1 + \alpha / 2} -
(s - \theta_1)^{1 + \alpha / 2}) = \frac{A}{1 + \alpha / 2}(s_0 - s)^{1 + \alpha / 2}$.
With the corrected factor $A^{1/2} = 5$, the bound evaluates to $8/5 \le 4$. -/
theorem integral_rpow_neg_inv_case_c_counterexample :
    let θ₁ : ℝ := 0
    let θ₂ : ℝ := 1
    let a : ℝ := 0
    let b : ℝ := 1
    let A : ℝ := 25
    let α : ℝ := 2
    let γ : ℝ := 3
    let f : ℝ → ℝ := fun s ↦ 5 * s - 4
    let f' : ℝ → ℝ := fun _ ↦ 5
    let s₀ : ℝ := 4 / 5
    let s : ℝ := 0
    0 < A ∧ 0 < α ∧ 1 < γ ∧ α < 2 * γ - 2 ∧
      θ₁ ≤ a ∧ a < b ∧ b ≤ θ₂ ∧
      ContinuousOn f (Icc θ₁ θ₂) ∧ ContinuousOn f' (Icc θ₁ θ₂) ∧
      (∀ t ∈ Icc θ₁ θ₂, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Icc a b, 0 < f' t ∧ A * (t - θ₁) ^ α ≤ (f' t) ^ 2) ∧
      s₀ ∈ Ioo a b ∧ f s₀ = 0 ∧ (∀ t ∈ Ioo a b, f t = 0 → t = s₀) ∧
      s ∈ Icc a s₀ ∧
      |f s| < (A / (1 + α / 2)) * ((s₀ - θ₁) ^ (1 + α / 2) - (s - θ₁) ^ (1 + α / 2)) ∧
      |f s| < (A / (1 + α / 2)) * (s₀ - s) ^ (1 + α / 2) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    le_rfl, zero_lt_one, le_rfl, ?_, continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
  · intro t _
    simpa using (((hasDerivAt_id t).const_mul 5).sub_const 4)
  · intro t ht
    refine ⟨by norm_num, ?_⟩
    rw [sub_zero, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [ht.1, ht.2]
  · norm_num
  · norm_num
  · intro t _ ht0
    linarith
  · norm_num
  · have hexp : (1 + (2 : ℝ) / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  · have hexp : (1 + (2 : ℝ) / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num

end Papers.arxiv_2204_11347

end

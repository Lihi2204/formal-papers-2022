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
# Convex-Weighted Sublevel Integral Estimate (Lemma `\ref{ineqs3}`)

This file formalizes Lemma `\ref{ineqs3}` from Section 3 of Godoy and Rocha (`arXiv:2204.11347`):
if $f(s) f''(s) \ge A (s - \theta_1)^\alpha$ or $f(s) f''(s) \ge A (\theta_2 - s)^\alpha$ on
$I = [a, b] \subseteq [\theta_1, \theta_2]$ with $A > 0$, $0 \le \alpha < 2\gamma - 2$, and
$\gamma > 1$, then $\int_a^b |f(s)|^{-1/\gamma} \, ds \le C$ with $C > 0$ depending only on
$A, \alpha, \theta_1, \theta_2, \gamma$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def mulSecondGeConst (θ₁ θ₂ A α γ : ℝ) : ℝ :=
  let A₂ : ℝ := 2 * A / ((1 + α) * (2 + α))
  let p : ℝ := 1 + α / 2
  let c₀ : ℝ := Real.sqrt A₂ / p
  let L : ℝ := max 1 (θ₂ - θ₁)
  let q : ℝ := p / γ
  2 * (c₀ ^ (-(1 / γ)) * (L ^ (1 - q) / (1 - q)))

private lemma mulSecondGeConst_pos {θ₁ θ₂ A α γ : ℝ}
    (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ) (hαγ : α < 2 * γ - 2) :
    0 < mulSecondGeConst θ₁ θ₂ A α γ := by
  dsimp only [mulSecondGeConst]
  have hA₂ : 0 < 2 * A / ((1 + α) * (2 + α)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hc₀ : 0 < Real.sqrt (2 * A / ((1 + α) * (2 + α))) / (1 + α / 2) :=
    div_pos (Real.sqrt_pos.mpr hA₂) (by linarith)
  have hL : 0 < max 1 (θ₂ - θ₁) := zero_lt_one.trans_le (le_max_left 1 _)
  have hq : (1 + α / 2) / γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos hc₀ _)
    (div_pos (Real.rpow_pos_of_pos hL _) (sub_pos.mpr hq)))

private lemma rpow_add_sub_ge_rpow' {x d p : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hp : 1 ≤ p) :
    x ^ p ≤ (x + d) ^ p - d ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hxd : 0 < x + d := add_pos hx_pos hd_pos
      have h1 : (x / (x + d)) ^ p ≤ x / (x + d) :=
        Real.rpow_le_self_of_le_one (div_nonneg hx_pos.le hxd.le)
          ((div_le_one hxd).mpr (by linarith)) hp
      have h2 : (d / (x + d)) ^ p ≤ d / (x + d) :=
        Real.rpow_le_self_of_le_one (div_nonneg hd_pos.le hxd.le)
          ((div_le_one hxd).mpr (by linarith)) hp
      rw [Real.div_rpow hx_pos.le hxd.le] at h1
      rw [Real.div_rpow hd_pos.le hxd.le] at h2
      have hsum : (x ^ p + d ^ p) / (x + d) ^ p ≤ 1 := by
        rw [add_div]
        linarith [(add_div x d (x + d)).symm.trans (div_self hxd.ne')]
      have hmul := (div_le_one (Real.rpow_pos_of_pos hxd p)).mp hsum
      linarith

private lemma integral_rpow_neg_inv_of_abs_ge_left {a b L c p γ : ℝ}
    (hab : a < b) (hbL : b - a ≤ L) (hc : 0 < c) (hγ : 1 < γ) (hpγ : p < γ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hbound : ∀ s ∈ Ioo a b, c * (s - a) ^ p ≤ |f s|) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤
        c ^ (-(1 / γ)) * (L ^ (1 - p / γ) / (1 - p / γ)) := by
  let q : ℝ := p / γ
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr hpγ
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hint_pow : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (-q)) volume a b := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
      (by linarith)).comp_sub_right a
  have hval : ∫ s in a..b, (s - a) ^ (-q) ≤ L ^ (1 - q) / (1 - q) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (-q)) a, sub_self,
      integral_rpow (Or.inl (by linarith))]
    have heq : -q + 1 = 1 - q := by ring
    rw [heq, Real.zero_rpow h1q.ne', sub_zero]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hab.le) hbL h1q.le) h1q.le
  have hγ_inv_np : -(1 / γ) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hγ_inv_ne : -(1 / γ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hae_icc : (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) ≤ᵐ[volume.restrict (Icc a b)]
      fun s : ℝ ↦ c ^ (-(1 / γ)) * (s - a) ^ (-q) := by
    have hne_a : ∀ᵐ s ∂volume.restrict (Icc a b), s ≠ a :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hne_b : ∀ᵐ s ∂volume.restrict (Icc a b), s ≠ b :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_a, hne_b] with s hs hsa hsb
    have hs_oo : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 hsa.symm, lt_of_le_of_ne hs.2 hsb⟩
    have hpos_sa : 0 < s - a := sub_pos.mpr hs_oo.1
    have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.rpow_pos_of_pos hpos_sa p))
      (hbound s hs_oo) hγ_inv_np
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hpos_sa.le p), ← Real.rpow_mul hpos_sa.le] at hle
    have hexp : p * -(1 / γ) = -q := by dsimp [q]; ring
    rwa [hexp] at hle
  have hae_uIoc : (fun s : ℝ ↦ ‖|f s| ^ (-(1 / γ))‖) ≤ᵐ[volume.restrict (uIoc a b)]
      fun s : ℝ ↦ c ^ (-(1 / γ)) * (s - a) ^ (-q) := by
    rw [uIoc_of_le hab.le]
    have hne_b : ∀ᵐ s ∂volume.restrict (Ioc a b), s ≠ b :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_b] with s hs hsb
    have hs_oo : s ∈ Ioo a b := ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
    have hpos_sa : 0 < s - a := sub_pos.mpr hs_oo.1
    have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.rpow_pos_of_pos hpos_sa p))
      (hbound s hs_oo) hγ_inv_np
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hpos_sa.le p), ← Real.rpow_mul hpos_sa.le] at hle
    have hexp : p * -(1 / γ) = -q := by dsimp [q]; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rwa [hexp] at hle
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ |f s| ^ (-(1 / γ)))
      (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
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
        intervalIntegral.integral_mono_ae_restrict hab.le hint_lhs hint_rhs hae_icc
    _ = c ^ (-(1 / γ)) * ∫ s in a..b, (s - a) ^ (-q) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ c ^ (-(1 / γ)) * (L ^ (1 - p / γ) / (1 - p / γ)) :=
        mul_le_mul_of_nonneg_left hval (Real.rpow_nonneg hc.le _)

private lemma integral_rpow_neg_inv_of_abs_ge_right {a b L c p γ : ℝ}
    (hab : a < b) (hbL : b - a ≤ L) (hc : 0 < c) (hγ : 1 < γ) (hpγ : p < γ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hbound : ∀ s ∈ Ioo a b, c * (b - s) ^ p ≤ |f s|) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤
        c ^ (-(1 / γ)) * (L ^ (1 - p / γ) / (1 - p / γ)) := by
  let g : ℝ → ℝ := fun s ↦ f (a + b - s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨hint_g, hle_g⟩ := integral_rpow_neg_inv_of_abs_ge_left hab hbL hc hγ hpγ
    hg_cont fun s hs ↦ by
      have heq : b - (a + b - s) = s - a := by ring
      simpa [g, heq] using hbound (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨?_, ?_⟩
  · have hcomp := (hint_g.comp_sub_left (a + b)).symm
    have hsub1 : a + b - b = a := by ring
    have hsub2 : a + b - a = b := by ring
    rw [hsub1, hsub2] at hcomp
    convert hcomp using 1
    ext s
    have heq : a + b - (a + b - s) = s := by ring
    dsimp [g]; rw [heq]
  · have hsub : ∫ s in (a + b - b)..(a + b - a), |f s| ^ (-(1 / γ)) =
        ∫ s in a..b, |f (a + b - s)| ^ (-(1 / γ)) :=
      (intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ |f t| ^ (-(1 / γ))) (a + b)).symm
    have hs1 : a + b - b = a := by ring
    have hs2 : a + b - a = b := by ring
    rw [hs1, hs2] at hsub
    dsimp only [g] at hle_g
    exact hsub.trans_le hle_g

private lemma integral_rpow_neg_inv_le_of_mul_second_ge_left
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 2) {a b : ℝ} {f f' f'' : ℝ → ℝ}
    (ha : θ₁ ≤ a) (hab : a ≤ b) (hb : b ≤ θ₂)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf' : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf'' : ∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s)
    (hf''_cont : ContinuousOn f'' (Icc a b))
    (hbd : ∀ s ∈ Icc a b, A * (s - θ₁) ^ α ≤ f s * f'' s) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ mulSecondGeConst θ₁ θ₂ A α γ := by
  have hC_pos := mulSecondGeConst_pos (θ₁ := θ₁) (θ₂ := θ₂) hA hα0 hγ hαγ
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [IntervalIntegrable.refl, intervalIntegral.integral_same, true_and]
    exact hC_pos.le
  · let A₂ : ℝ := 2 * A / ((1 + α) * (2 + α))
    have hA₂ : 0 < A₂ := div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    let p : ℝ := 1 + α / 2
    have hpγ : p < γ := by dsimp [p]; linarith
    let c₀ : ℝ := Real.sqrt A₂ / p
    have hc₀ : 0 < c₀ := div_pos (Real.sqrt_pos.mpr hA₂) (by dsimp [p]; linarith)
    let L : ℝ := max 1 (θ₂ - θ₁)
    have hbL : b - a ≤ L := le_trans (by linarith) (le_max_right 1 _)
    let q : ℝ := p / γ
    let C₁ : ℝ := c₀ ^ (-(1 / γ)) * (L ^ (1 - q) / (1 - q))
    have hC_eq : mulSecondGeConst θ₁ θ₂ A α γ = 2 * C₁ := rfl
    rw [hC_eq]
    have hcore_pos : ∀ {g g' g'' : ℝ → ℝ},
        ContinuousOn g (Icc a b) →
        (∀ s ∈ Ioo a b, HasDerivAt g (g' s) s) →
        ContinuousOn g' (Icc a b) →
        (∀ s ∈ Ioo a b, HasDerivAt g' (g'' s) s) →
        ContinuousOn g'' (Icc a b) →
        (∀ s ∈ Icc a b, A * (s - θ₁) ^ α ≤ g s * g'' s) →
        (∀ s ∈ Icc a b, 0 ≤ g s) →
        (∀ s ∈ Icc a b, 0 ≤ g'' s) →
        IntervalIntegrable (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) volume a b ∧
          ∫ s in a..b, |g s| ^ (-(1 / γ)) ≤ 2 * C₁ := by
      intro g g' g'' hg_cont hg' hg'_cont hg'' hg''_cont hg_bd hg_nn hg''_nn
      let c₁ : ℝ := 2 * A / (1 + α)
      have hc₁ : 0 < c₁ := div_pos (by linarith) (by linarith)
      have hsq1 : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ (g t) ^ 2) (2 * g s * g' s) s := by
        intro s hs; convert (hg' s hs).pow 2 using 1; ring
      have hsq2 : ∀ s ∈ Ioo a b,
          HasDerivAt (fun t ↦ 2 * g t * g' t) (2 * ((g' s) ^ 2 + g s * g'' s)) s := by
        intro s hs
        convert ((hg' s hs).const_mul 2).mul (hg'' s hs) using 1
        ring
      have hcont_h1 : ContinuousOn (fun t ↦ 2 * g t * g' t) (Icc a b) :=
        (continuousOn_const.mul hg_cont).mul hg'_cont
      have hcont_h2 : ContinuousOn (fun t ↦ 2 * ((g' t) ^ 2 + g t * g'' t)) (Icc a b) :=
        continuousOn_const.mul ((hg'_cont.pow 2).add (hg_cont.mul hg''_cont))
      have hint_h2 : ∀ {u t : ℝ}, a ≤ u → u ≤ t → t ≤ b →
          c₁ * (t - u) ^ (1 + α) ≤ ∫ r in u..t, 2 * ((g' r) ^ 2 + g r * g'' r) := by
        intro u t hau hut htb
        rcases eq_or_lt_of_le hut with rfl | hut_lt
        · simp [Real.zero_rpow (by linarith : 1 + α ≠ 0)]
        · have hint_l : IntervalIntegrable (fun r : ℝ ↦ 2 * A * (r - θ₁) ^ α) volume u t := by
            have h0 : IntervalIntegrable (fun x : ℝ ↦ x ^ α) volume (u - θ₁) (t - θ₁) :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            simpa [mul_assoc] using (h0.comp_sub_right θ₁).const_mul (2 * A)
          have hint_r :
              IntervalIntegrable (fun r : ℝ ↦ 2 * ((g' r) ^ 2 + g r * g'' r)) volume u t :=
            (hcont_h2.mono (Icc_subset_Icc hau htb)).intervalIntegrable_of_Icc hut_lt.le
          have hmono := intervalIntegral.integral_mono_on hut_lt.le hint_l hint_r fun r hr ↦ by
            have h1 := hg_bd r (Icc_subset_Icc hau htb hr)
            nlinarith [sq_nonneg (g' r)]
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ α) θ₁,
            integral_rpow (Or.inl (by linarith))] at hmono
          have halg := rpow_add_sub_ge_rpow' (sub_nonneg.mpr hut_lt.le) (by linarith : 0 ≤ u - θ₁)
            (by linarith : 1 ≤ α + 1)
          have heq_sum : t - u + (u - θ₁) = t - θ₁ := by ring
          rw [heq_sum] at halg
          have hexp : α + 1 = 1 + α := by ring
          rw [hexp] at hmono halg
          calc
            c₁ * (t - u) ^ (1 + α) = 2 * A * ((t - u) ^ (1 + α) / (1 + α)) := by dsimp [c₁]; ring
            _ ≤ 2 * A * (((t - θ₁) ^ (1 + α) - (u - θ₁) ^ (1 + α)) / (1 + α)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right halg (by linarith)) (by linarith)
            _ ≤ ∫ r in u..t, 2 * ((g' r) ^ 2 + g r * g'' r) := hmono
      have hleft_sub : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b → 0 ≤ g u * g' u →
          IntervalIntegrable (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) volume u v ∧
            ∫ s in u..v, |g s| ^ (-(1 / γ)) ≤ C₁ := by
        intro u v hau huv hvb hu_nn
        refine integral_rpow_neg_inv_of_abs_ge_left huv (le_trans (by linarith) hbL) hc₀
          hγ hpγ (hg_cont.mono (Icc_subset_Icc hau hvb)) fun s hs ↦ ?_
        have hint_h1 : IntervalIntegrable (fun t : ℝ ↦ 2 * g t * g' t) volume u s :=
          (hcont_h1.mono (Icc_subset_Icc hau (le_trans hs.2.le hvb))).intervalIntegrable_of_Icc
            hs.1.le
        have hint_p : IntervalIntegrable (fun t : ℝ ↦ c₁ * (t - u) ^ (1 + α)) volume u s := by
          have h0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 + α)) volume 0 (s - u) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          simpa using (h0.comp_sub_right u).const_mul c₁
        have hmono_s := intervalIntegral.integral_mono_on hs.1.le hint_p hint_h1 fun t ht ↦ by
          have hint_d2 : IntervalIntegrable (fun r : ℝ ↦ 2 * ((g' r) ^ 2 + g r * g'' r))
              volume u t :=
            (hcont_h2.mono
              (Icc_subset_Icc hau (le_trans ht.2 (le_trans hs.2.le hvb)))).intervalIntegrable_of_Icc
              ht.1
          have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
            (hcont_h1.mono (Icc_subset_Icc hau (le_trans ht.2 (le_trans hs.2.le hvb))))
            (fun r hr ↦ hsq2 r ⟨lt_of_le_of_lt hau hr.1,
              lt_of_lt_of_le hr.2 (le_trans ht.2 (le_trans hs.2.le hvb))⟩) hint_d2
          have h1 := hint_h2 hau ht.1 (le_trans ht.2 (le_trans hs.2.le hvb))
          linarith
        have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
          ((hg_cont.pow 2).mono (Icc_subset_Icc hau (le_trans hs.2.le hvb)))
          (fun t ht ↦ hsq1 t ⟨lt_of_le_of_lt hau ht.1,
            lt_of_lt_of_le ht.2 (le_trans hs.2.le hvb)⟩) hint_h1
        simp only [Pi.pow_apply] at hftc1
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (1 + α)) u, sub_self,
          integral_rpow (Or.inl (by linarith))] at hmono_s
        have hexp : 1 + α + 1 = 2 + α := by ring
        have h2α : 0 < 2 + α := by linarith
        rw [hexp, Real.zero_rpow h2α.ne', sub_zero] at hmono_s
        have hsq_ge : A₂ * (s - u) ^ (2 + α) ≤ (g s) ^ 2 := by
          have hgu2 : 0 ≤ (g u) ^ 2 := sq_nonneg (g u)
          have hA2_eq : A₂ = c₁ / (2 + α) := by
            dsimp [A₂, c₁]
            field_simp [(by linarith : 1 + α ≠ 0), (by linarith : 2 + α ≠ 0)]
          have hdiv : c₁ / (2 + α) * (s - u) ^ (2 + α) =
              c₁ * ((s - u) ^ (2 + α) / (2 + α)) := by ring
          rw [hA2_eq, hdiv]
          linarith
        have hs_pos : 0 < s - u := sub_pos.mpr hs.1
        have hsq_lhs : (c₀ * (s - u) ^ p) ^ 2 ≤ (g s) ^ 2 := by
          calc
            (c₀ * (s - u) ^ p) ^ 2
              = (Real.sqrt A₂ / p) ^ 2 * ((s - u) ^ p) ^ 2 := by dsimp [c₀]; ring
            _ = (A₂ / p ^ 2) * ((s - u) ^ p) ^ (2 : ℝ) := by
                rw [div_pow, Real.sq_sqrt hA₂.le, Real.rpow_two]
            _ = (A₂ / p ^ 2) * (s - u) ^ (p * 2) := by rw [← Real.rpow_mul hs_pos.le]
            _ ≤ A₂ * (s - u) ^ (2 + α) := by
                have hp2 : 1 ≤ p ^ 2 := by dsimp [p]; nlinarith
                have hexp2 : p * 2 = 2 + α := by dsimp [p]; ring
                rw [hexp2]
                exact mul_le_mul_of_nonneg_right (div_le_self hA₂.le hp2)
                  (Real.rpow_nonneg hs_pos.le _)
            _ ≤ (g s) ^ 2 := hsq_ge
        have hnonneg_lhs : 0 ≤ c₀ * (s - u) ^ p :=
          mul_nonneg hc₀.le (Real.rpow_nonneg hs_pos.le _)
        have hgs_nn : 0 ≤ g s := hg_nn s ⟨le_trans hau hs.1.le, le_trans hs.2.le hvb⟩
        rw [abs_of_nonneg hgs_nn]
        nlinarith
      have hright_sub : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b → g v * g' v ≤ 0 →
          IntervalIntegrable (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) volume u v ∧
            ∫ s in u..v, |g s| ^ (-(1 / γ)) ≤ C₁ := by
        intro u v hau huv hvb hv_np
        refine integral_rpow_neg_inv_of_abs_ge_right huv (le_trans (by linarith) hbL) hc₀
          hγ hpγ (hg_cont.mono (Icc_subset_Icc hau hvb)) fun s hs ↦ ?_
        have hint_h1_pos : IntervalIntegrable (fun t : ℝ ↦ 2 * g t * g' t) volume s v :=
          (hcont_h1.mono (Icc_subset_Icc (le_trans hau hs.1.le) hvb)).intervalIntegrable_of_Icc
            hs.2.le
        have hint_h1 : IntervalIntegrable (fun t : ℝ ↦ -(2 * g t * g' t)) volume s v :=
          hint_h1_pos.neg
        have hint_p : IntervalIntegrable (fun t : ℝ ↦ c₁ * (v - t) ^ (1 + α)) volume s v := by
          have h0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 + α)) volume 0 (v - s) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          simpa using (h0.comp_sub_left v).symm.const_mul c₁
        have hmono_s := intervalIntegral.integral_mono_on hs.2.le hint_p hint_h1 fun t ht ↦ by
          have hint_d2 : IntervalIntegrable (fun r : ℝ ↦ 2 * ((g' r) ^ 2 + g r * g'' r))
              volume t v :=
            (hcont_h2.mono
              (Icc_subset_Icc (le_trans hau (le_trans hs.1.le ht.1)) hvb)).intervalIntegrable_of_Icc
              ht.2
          have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
            (hcont_h1.mono (Icc_subset_Icc (le_trans hau (le_trans hs.1.le ht.1)) hvb))
            (fun r hr ↦ hsq2 r ⟨lt_of_le_of_lt (le_trans hau (le_trans hs.1.le ht.1)) hr.1,
              lt_of_lt_of_le hr.2 hvb⟩) hint_d2
          have h1 := hint_h2 (le_trans hau (le_trans hs.1.le ht.1)) ht.2 hvb
          linarith
        have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le
          ((hg_cont.pow 2).mono (Icc_subset_Icc (le_trans hau hs.1.le) hvb))
          (fun t ht ↦ hsq1 t ⟨lt_of_le_of_lt (le_trans hau hs.1.le) ht.1,
            lt_of_lt_of_le ht.2 hvb⟩) hint_h1_pos
        simp only [Pi.pow_apply] at hftc1
        rw [intervalIntegral.integral_neg] at hmono_s
        have hsub_int : ∫ t in s..v, (v - t) ^ (1 + α) = ∫ x in (v - v)..(v - s), x ^ (1 + α) :=
          intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (1 + α)) v
        rw [sub_self] at hsub_int
        rw [intervalIntegral.integral_const_mul, hsub_int,
          integral_rpow (Or.inl (by linarith))] at hmono_s
        have hexp : 1 + α + 1 = 2 + α := by ring
        have h2α : 0 < 2 + α := by linarith
        rw [hexp, Real.zero_rpow h2α.ne', sub_zero] at hmono_s
        have hsq_ge : A₂ * (v - s) ^ (2 + α) ≤ (g s) ^ 2 := by
          have hgv2 : 0 ≤ (g v) ^ 2 := sq_nonneg (g v)
          have hA2_eq : A₂ = c₁ / (2 + α) := by
            dsimp [A₂, c₁]
            field_simp [(by linarith : 1 + α ≠ 0), (by linarith : 2 + α ≠ 0)]
          have hdiv : c₁ / (2 + α) * (v - s) ^ (2 + α) =
              c₁ * ((v - s) ^ (2 + α) / (2 + α)) := by ring
          rw [hA2_eq, hdiv]
          linarith
        have hs_pos : 0 < v - s := sub_pos.mpr hs.2
        have hsq_lhs : (c₀ * (v - s) ^ p) ^ 2 ≤ (g s) ^ 2 := by
          calc
            (c₀ * (v - s) ^ p) ^ 2
              = (Real.sqrt A₂ / p) ^ 2 * ((v - s) ^ p) ^ 2 := by dsimp [c₀]; ring
            _ = (A₂ / p ^ 2) * ((v - s) ^ p) ^ (2 : ℝ) := by
                rw [div_pow, Real.sq_sqrt hA₂.le, Real.rpow_two]
            _ = (A₂ / p ^ 2) * (v - s) ^ (p * 2) := by rw [← Real.rpow_mul hs_pos.le]
            _ ≤ A₂ * (v - s) ^ (2 + α) := by
                have hp2 : 1 ≤ p ^ 2 := by dsimp [p]; nlinarith
                have hexp2 : p * 2 = 2 + α := by dsimp [p]; ring
                rw [hexp2]
                exact mul_le_mul_of_nonneg_right (div_le_self hA₂.le hp2)
                  (Real.rpow_nonneg hs_pos.le _)
            _ ≤ (g s) ^ 2 := hsq_ge
        have hnonneg_lhs : 0 ≤ c₀ * (v - s) ^ p :=
          mul_nonneg hc₀.le (Real.rpow_nonneg hs_pos.le _)
        have hgs_nn : 0 ≤ g s := hg_nn s ⟨le_trans hau hs.1.le, le_trans hs.2.le hvb⟩
        rw [abs_of_nonneg hgs_nn]
        nlinarith
      obtain ⟨s₁, hs₁_mem, hs₁_min⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlt.le) hg_cont
      rcases eq_or_lt_of_le hs₁_mem.1 with hs₁_eq_a | hs₁_gt
      · have hg'a_nn : 0 ≤ g' a := by
          have hnhds : Filter.NeBot (𝓝[Ioo a b] a) :=
            mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ioo hlt.ne]; exact left_mem_Icc.mpr hlt.le)
          have htend : Tendsto g' (𝓝[Ioo a b] a) (𝓝 (g' a)) :=
            ((hg'_cont a (left_mem_Icc.mpr hlt.le)).mono Ioo_subset_Icc_self).tendsto
          refine ge_of_tendsto htend ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hdiff_nn : 0 ≤ g t - g a := by
            rw [hs₁_eq_a]
            exact sub_nonneg.mpr (hs₁_min (Ioo_subset_Icc_self ht))
          rcases exists_hasDerivAt_eq_slope g g' ht.1
            (hg_cont.mono (Icc_subset_Icc le_rfl ht.2.le))
            (fun x hx ↦ hg' x ⟨hx.1, lt_trans hx.2 ht.2⟩) with ⟨c, hc, hslope⟩
          have hg'c : 0 ≤ g' c := by
            rw [hslope]
            exact div_nonneg hdiff_nn (sub_nonneg.mpr ht.1.le)
          have hg't_ge : g' c ≤ g' t := by
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2.le
              (hg'_cont.mono (Icc_subset_Icc hc.1.le ht.2.le))
              (fun x hx ↦ hg'' x ⟨lt_trans hc.1 hx.1, lt_trans hx.2 ht.2⟩)
              ((hg''_cont.mono (Icc_subset_Icc hc.1.le ht.2.le)).intervalIntegrable_of_Icc hc.2.le)
            have hint_nn : 0 ≤ ∫ x in c..t, g'' x :=
              intervalIntegral.integral_nonneg hc.2.le fun x hx ↦
                hg''_nn x ⟨le_trans hc.1.le hx.1, le_trans hx.2 ht.2.le⟩
            linarith
          linarith
        obtain ⟨hint, hle⟩ := hleft_sub le_rfl hlt le_rfl
          (mul_nonneg (hg_nn a (left_mem_Icc.mpr hlt.le)) hg'a_nn)
        have hC1_nn : 0 ≤ C₁ := by linarith
        exact ⟨hint, hle.trans (by linarith)⟩
      · rcases eq_or_lt_of_le hs₁_mem.2 with hs₁_eq_b | hs₁_lt
        · have hg'b_np : g' b ≤ 0 := by
            have hnhds : Filter.NeBot (𝓝[Ioo a b] b) :=
              mem_closure_iff_nhdsWithin_neBot.mp
                (by rw [closure_Ioo hlt.ne]; exact right_mem_Icc.mpr hlt.le)
            have htend : Tendsto g' (𝓝[Ioo a b] b) (𝓝 (g' b)) :=
              ((hg'_cont b (right_mem_Icc.mpr hlt.le)).mono Ioo_subset_Icc_self).tendsto
            refine le_of_tendsto htend ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hdiff_np : g b - g t ≤ 0 := by
              rw [← hs₁_eq_b]
              exact sub_nonpos.mpr (hs₁_min (Ioo_subset_Icc_self ht))
            rcases exists_hasDerivAt_eq_slope g g' ht.2
              (hg_cont.mono (Icc_subset_Icc ht.1.le le_rfl))
              (fun x hx ↦ hg' x ⟨lt_trans ht.1 hx.1, hx.2⟩) with ⟨c, hc, hslope⟩
            have hg'c : g' c ≤ 0 := by
              rw [hslope]
              exact div_nonpos_of_nonpos_of_nonneg hdiff_np (sub_nonneg.mpr ht.2.le)
            have hg't_le : g' t ≤ g' c := by
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.1.le
                (hg'_cont.mono (Icc_subset_Icc ht.1.le hc.2.le))
                (fun x hx ↦ hg'' x ⟨lt_trans ht.1 hx.1, lt_trans hx.2 hc.2⟩)
                ((hg''_cont.mono
                  (Icc_subset_Icc ht.1.le hc.2.le)).intervalIntegrable_of_Icc hc.1.le)
              have hint_nn : 0 ≤ ∫ x in t..c, g'' x :=
                intervalIntegral.integral_nonneg hc.1.le fun x hx ↦
                  hg''_nn x ⟨le_trans ht.1.le hx.1, le_trans hx.2 hc.2.le⟩
              linarith
            linarith
          obtain ⟨hint, hle⟩ := hright_sub le_rfl hlt le_rfl
            (mul_nonpos_of_nonneg_of_nonpos (hg_nn b (right_mem_Icc.mpr hlt.le)) hg'b_np)
          have hC1_nn : 0 ≤ C₁ := by linarith
          exact ⟨hint, hle.trans (by linarith)⟩
        · have hs₁_Ioo : s₁ ∈ Ioo a b := ⟨hs₁_gt, hs₁_lt⟩
          have hloc : IsLocalMin g s₁ := hs₁_min.isLocalMin (Icc_mem_nhds hs₁_gt hs₁_lt)
          have hg's₁ : g' s₁ = 0 := by
            rw [← (hg' s₁ hs₁_Ioo).deriv]
            exact hloc.deriv_eq_zero
          obtain ⟨hint1, hle1⟩ := hright_sub le_rfl hs₁_gt hs₁_lt.le (by simp [hg's₁])
          obtain ⟨hint2, hle2⟩ := hleft_sub hs₁_gt.le hs₁_lt le_rfl (by simp [hg's₁])
          refine ⟨hint1.trans hint2, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          linarith
    have hf_ne : ∀ s ∈ Ioo a b, f s ≠ 0 := by
      intro s hs h0
      have hpos : 0 < A * (s - θ₁) ^ α :=
        mul_pos hA (Real.rpow_pos_of_pos (by linarith [ha, hs.1]) α)
      have hle := hbd s (Ioo_subset_Icc_self hs)
      rw [h0, zero_mul] at hle
      linarith
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    rcases lt_trichotomy (f mid) 0 with hneg | hzero | hpos
    · have hf_neg : ∀ s ∈ Ioo a b, f s < 0 := by
        intro s hs
        by_contra hge
        push Not at hge
        rcases lt_trichotomy s mid with hsm | rfl | hms
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hsm.le
            (hf_cont.mono (Icc_subset_Icc hs.1.le hmid.2.le)) ⟨hneg.le, hge⟩
          exact hf_ne z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
        · linarith
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hms.le
            (hf_cont.mono (Icc_subset_Icc hmid.1.le hs.2.le)) ⟨hneg.le, hge⟩
          exact hf_ne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hz0
      have hf_np : ∀ s ∈ Icc a b, f s ≤ 0 := by
        intro s hs
        have hnhds : Filter.NeBot (𝓝[Ioo a b] s) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hlt.ne])
        refine le_of_tendsto ((hf_cont s hs).mono Ioo_subset_Icc_self).tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hf_neg y hy).le
      have hf''_np : ∀ s ∈ Ioo a b, f'' s ≤ 0 := by
        intro s hs
        have hpos_bd : 0 < A * (s - θ₁) ^ α :=
          mul_pos hA (Real.rpow_pos_of_pos (by linarith [ha, hs.1]) α)
        have hle := hbd s (Ioo_subset_Icc_self hs)
        by_contra hgt
        push Not at hgt
        have hmul_neg : f s * f'' s < 0 := mul_neg_of_neg_of_pos (hf_neg s hs) hgt
        linarith
      have hf''_np_Icc : ∀ s ∈ Icc a b, f'' s ≤ 0 := by
        intro s hs
        have hnhds : Filter.NeBot (𝓝[Ioo a b] s) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hlt.ne])
        refine le_of_tendsto ((hf''_cont s hs).mono Ioo_subset_Icc_self).tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hf''_np y hy
      obtain ⟨hint, hle⟩ := hcore_pos (g := fun s ↦ -f s) (g' := fun s ↦ -f' s)
        (g'' := fun s ↦ -f'' s) hf_cont.neg (fun s hs ↦ (hf' s hs).neg) hf'_cont.neg
        (fun s hs ↦ (hf'' s hs).neg) hf''_cont.neg
        (fun s hs ↦ by simpa only [neg_mul, mul_neg, neg_neg] using hbd s hs)
        (fun s hs ↦ neg_nonneg.mpr (hf_np s hs))
        (fun s hs ↦ neg_nonneg.mpr (hf''_np_Icc s hs))
      simpa only [abs_neg] using And.intro hint hle
    · exact False.elim (hf_ne mid hmid hzero)
    · have hf_pos_oo : ∀ s ∈ Ioo a b, 0 < f s := by
        intro s hs
        by_contra hle_s
        push Not at hle_s
        rcases lt_trichotomy s mid with hsm | rfl | hms
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hsm.le
            (hf_cont.mono (Icc_subset_Icc hs.1.le hmid.2.le)) ⟨hle_s, hpos.le⟩
          exact hf_ne z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
        · linarith
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hms.le
            (hf_cont.mono (Icc_subset_Icc hmid.1.le hs.2.le)) ⟨hle_s, hpos.le⟩
          exact hf_ne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hz0
      have hf_nn : ∀ s ∈ Icc a b, 0 ≤ f s := by
        intro s hs
        have hnhds : Filter.NeBot (𝓝[Ioo a b] s) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hlt.ne])
        refine ge_of_tendsto ((hf_cont s hs).mono Ioo_subset_Icc_self).tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hf_pos_oo y hy).le
      have hf''_nn_oo : ∀ s ∈ Ioo a b, 0 ≤ f'' s := by
        intro s hs
        have hpos_bd : 0 < A * (s - θ₁) ^ α :=
          mul_pos hA (Real.rpow_pos_of_pos (by linarith [ha, hs.1]) α)
        have hle := hbd s (Ioo_subset_Icc_self hs)
        by_contra hlt_s
        push Not at hlt_s
        have hmul_neg : f s * f'' s < 0 := mul_neg_of_pos_of_neg (hf_pos_oo s hs) hlt_s
        linarith
      have hf''_nn : ∀ s ∈ Icc a b, 0 ≤ f'' s := by
        intro s hs
        have hnhds : Filter.NeBot (𝓝[Ioo a b] s) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hlt.ne])
        refine ge_of_tendsto ((hf''_cont s hs).mono Ioo_subset_Icc_self).tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hf''_nn_oo y hy
      exact hcore_pos hf_cont hf' hf'_cont hf'' hf''_cont hbd hf_nn hf''_nn

/-- **Lemma `\ref{ineqs3}`**: If $f(s) f''(s) \ge A (s - \theta_1)^\alpha$ or
$f(s) f''(s) \ge A (\theta_2 - s)^\alpha$ on $I = [a, b] \subseteq [\theta_1, \theta_2]$ with
$A > 0$, $0 \le \alpha < 2\gamma - 2$, and $\gamma > 1$, then
$\int_a^b |f(s)|^{-1/\gamma} \, ds \le C$ with $C > 0$ depending only on $A, \alpha, \theta_1,
\theta_2, \gamma$. -/
theorem integral_rpow_neg_inv_le_of_mul_second_ge
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} {f f' f'' : ℝ → ℝ},
      θ₁ ≤ a → a ≤ b → b ≤ θ₂ →
      ContinuousOn f (Icc a b) →
      (∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) →
      ContinuousOn f' (Icc a b) →
      (∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s) →
      ContinuousOn f'' (Icc a b) →
      ((∀ s ∈ Icc a b, A * (s - θ₁) ^ α ≤ f s * f'' s) ∨
        (∀ s ∈ Icc a b, A * (θ₂ - s) ^ α ≤ f s * f'' s)) →
      IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
        ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ C := by
  refine ⟨mulSecondGeConst θ₁ θ₂ A α γ, mulSecondGeConst_pos hA hα0 hγ hαγ,
    fun {a b f f' f''} ha hab hb hf_cont hf' hf'_cont hf'' hf''_cont hor ↦ ?_⟩
  rcases hor with hl | hr
  · exact integral_rpow_neg_inv_le_of_mul_second_ge_left hA hα0 hγ hαγ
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
    have hg_bd : ∀ s ∈ Icc a' b', A * (s - θ₁) ^ α ≤ g s * g'' s := by
      intro s hs
      have heq : θ₂ - (θ₁ + θ₂ - s) = s - θ₁ := by ring
      dsimp only [g, g'']
      rw [← heq]
      exact hr _ (hmap s hs)
    obtain ⟨hint_g, hle_g⟩ := integral_rpow_neg_inv_le_of_mul_second_ge_left hA hα0 hγ hαγ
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

end Papers.arxiv_2204_11347

end

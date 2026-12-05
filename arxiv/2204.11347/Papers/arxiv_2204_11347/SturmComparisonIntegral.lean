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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm Comparison Sublevel Integral Estimate (Lemma `\ref{ineqs4}`)

This file formalizes Lemma `\ref{ineqs4}` from Section 3 of Godoy and Rocha
(`arXiv:2204.11347`): if $f(s) f''(s) \le -A (s - \theta_1)^\alpha$ or
$f(s) f''(s) \le -A (\theta_2 - s)^\alpha$ on $I = [a, b] \subseteq [\theta_1, \theta_2]$ with
$A > 0$, $0 \le \alpha < 2\gamma - 2$, and $\gamma > 1$, then
$\int_a^b |f(s)|^{-1/\gamma} \, ds \le C$ with $C > 0$ depending only on $A, \alpha, \theta_1,
\theta_2, \gamma$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def sturmConst (θ₁ θ₂ A α γ : ℝ) : ℝ :=
  let q : ℝ := (1 + α / 2) / γ
  let L : ℝ := max 1 (θ₂ - θ₁)
  let base : ℝ := (A⁻¹ * Real.pi ^ (2 + α) * (1 + α / 2)) ^ (1 / (2 * γ))
  base * (2 * (2 ^ (-q) * (L ^ (1 - q) / (1 - q))))

private lemma sturmConst_pos {θ₁ θ₂ A α γ : ℝ}
    (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ) (hαγ : α < 2 * γ - 2) :
    0 < sturmConst θ₁ θ₂ A α γ := by
  dsimp only [sturmConst]
  have hq : (1 + α / 2) / γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hL : 0 < max 1 (θ₂ - θ₁) := zero_lt_one.trans_le (le_max_left 1 _)
  have hbase : 0 < (A⁻¹ * Real.pi ^ (2 + α) * (1 + α / 2)) ^ (1 / (2 * γ)) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (inv_pos.mpr hA)
      (Real.rpow_pos_of_pos Real.pi_pos _)) (by linarith)) _
  exact mul_pos hbase (mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (div_pos (Real.rpow_pos_of_pos hL _) (sub_pos.mpr hq))))

private lemma sturm_comparison_sin_rpow {a b A α : ℝ} (hab : a < b) (hA : 0 < A) (hα0 : 0 ≤ α)
    {g g' g'' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg' : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hg'' : ∀ s ∈ Ioo a b, HasDerivAt g' (g'' s) s)
    (hg''_cont : ContinuousOn g'' (Icc a b))
    (hg_pos : ∀ s ∈ Ioo a b, 0 < g s)
    (hbd : ∀ s ∈ Ioo a b, g s * g'' s ≤ -A * (s - a) ^ α) :
    ∀ s ∈ Ioo a b,
      (Real.sin ((s - a) * Real.pi / (b - a))) ^ (1 + α / 2) ≤
        Real.sqrt (A⁻¹ * (b - a) ^ (-(2 + α)) * Real.pi ^ (2 + α) * (1 + α / 2)) * g s := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let k : ℝ := Real.pi / (b - a)
  have hk : 0 < k := div_pos Real.pi_pos hba
  let β : ℝ := A⁻¹ * (b - a) ^ (-(2 + α)) * Real.pi ^ (2 + α) * (1 + α / 2)
  have hβ : 0 < β := mul_pos (mul_pos (mul_pos (inv_pos.mpr hA)
    (Real.rpow_pos_of_pos hba _)) (Real.rpow_pos_of_pos Real.pi_pos _)) (by linarith)
  let u : ℝ → ℝ := fun s ↦ Real.sin ((s - a) * Real.pi / (b - a))
  let ut : ℝ → ℝ := fun s ↦ (u s) ^ (1 + α / 2)
  let ut' : ℝ → ℝ := fun s ↦
    (1 + α / 2) * (u s) ^ (α / 2) * (k * Real.cos ((s - a) * Real.pi / (b - a)))
  let ut'' : ℝ → ℝ := fun s ↦
    (1 + α / 2) * k ^ 2 * (u s) ^ (α / 2 - 1) *
      ((α / 2) * (Real.cos ((s - a) * Real.pi / (b - a))) ^ 2 - (u s) ^ 2)
  have hu_pos : ∀ s ∈ Ioo a b, 0 < u s := by
    intro s hs
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · exact div_pos (mul_pos (sub_pos.mpr hs.1) Real.pi_pos) hba
    · rw [div_lt_iff₀ hba]
      nlinarith [hs.2, Real.pi_pos]
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (k * Real.cos ((s - a) * Real.pi / (b - a))) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - a) * Real.pi / (b - a)) k s := by
      convert (((hasDerivAt_id s).sub_const a).mul_const Real.pi).div_const (b - a) using 1
      · dsimp [k]
      · ring
    have hcomp := (Real.hasDerivAt_sin ((s - a) * Real.pi / (b - a))).comp s hlin
    dsimp only [Function.comp_def] at hcomp
    dsimp only [u]
    convert hcomp using 1
    ring
  have hcos_deriv : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ k * Real.cos ((t - a) * Real.pi / (b - a))) (-k ^ 2 * u s) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - a) * Real.pi / (b - a)) k s := by
      simpa [k] using (((hasDerivAt_id s).sub_const a).mul_const Real.pi).div_const (b - a)
    convert ((Real.hasDerivAt_cos ((s - a) * Real.pi / (b - a))).comp s hlin).const_mul k using 1
    · dsimp [u]
    · ring
  have hut_deriv : ∀ s ∈ Ioo a b, HasDerivAt ut (ut' s) s := by
    intro s hs
    have h1 := ((hu_deriv s).rpow_const (Or.inl (hu_pos s hs).ne') (p := 1 + α / 2))
    have hexp : 1 + α / 2 - 1 = α / 2 := by ring
    rw [hexp] at h1
    dsimp only [ut, ut']
    convert h1 using 1
    ring
  have hut'_deriv : ∀ s ∈ Ioo a b, HasDerivAt ut' (ut'' s) s := by
    intro s hs
    have hup := hu_pos s hs
    have hd_pow := ((hu_deriv s).rpow_const (Or.inl hup.ne') (p := α / 2)).const_mul (1 + α / 2)
    have hd_prod := hd_pow.mul (hcos_deriv s)
    have hupow : (u s) ^ (α / 2) * u s = (u s) ^ (α / 2 - 1) * (u s) ^ 2 := by
      calc
        (u s) ^ (α / 2) * u s = (u s) ^ (α / 2) * (u s) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (u s) ^ (α / 2 + 1) := by rw [← Real.rpow_add hup]
        _ = (u s) ^ (α / 2 - 1 + 2) := by ring_nf
        _ = (u s) ^ (α / 2 - 1) * (u s) ^ (2 : ℝ) := Real.rpow_add hup _ _
        _ = (u s) ^ (α / 2 - 1) * (u s) ^ 2 := by rw [Real.rpow_two]
    dsimp only [ut', ut'']
    convert hd_prod using 1
    calc
      (1 + α / 2) * k ^ 2 * (u s) ^ (α / 2 - 1) *
            ((α / 2) * (Real.cos ((s - a) * Real.pi / (b - a))) ^ 2 - (u s) ^ 2)
        = (1 + α / 2) * k ^ 2 *
            (u s ^ (α / 2 - 1) * (α / 2 * Real.cos ((s - a) * Real.pi / (b - a)) ^ 2) -
              (u s) ^ (α / 2 - 1) * (u s) ^ 2) := by ring
      _ = (1 + α / 2) * k ^ 2 *
            (u s ^ (α / 2 - 1) * (α / 2 * Real.cos ((s - a) * Real.pi / (b - a)) ^ 2) -
              (u s) ^ (α / 2) * u s) := by rw [← hupow]
      _ = (1 + α / 2) * (k * Real.cos ((s - a) * Real.pi / (b - a)) * (α / 2) *
            u s ^ (α / 2 - 1)) * (k * Real.cos ((s - a) * Real.pi / (b - a))) +
          (1 + α / 2) * u s ^ (α / 2) * (-k ^ 2 * u s) := by ring
  let Φ : ℝ → ℝ := fun s ↦ A * (b - a) ^ α * Real.pi ^ (-α) * (u s) ^ α
  have hΦ_pos : ∀ s ∈ Ioo a b, 0 < Φ s := fun s hs ↦
    mul_pos (mul_pos (mul_pos hA (Real.rpow_pos_of_pos hba α))
      (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.rpow_pos_of_pos (hu_pos s hs) α)
  have hg''_bound : ∀ s ∈ Ioo a b, Φ s / g s ≤ -g'' s := by
    intro s hs
    have hθ_nn : 0 ≤ (s - a) * Real.pi / (b - a) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hs.1.le) Real.pi_pos.le) hba.le
    have hsin_le := Real.sin_le hθ_nn
    have hsa_ge : (b - a) * Real.pi⁻¹ * u s ≤ s - a := by
      have h1 : (b - a) * Real.pi⁻¹ * ((s - a) * Real.pi / (b - a)) = s - a := by
        field_simp [hba.ne', Real.pi_ne_zero]
      have hmul := mul_le_mul_of_nonneg_left hsin_le
        (mul_nonneg hba.le (inv_nonneg.mpr Real.pi_pos.le))
      dsimp [u]
      linarith
    have hrpow_le := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg hba.le (inv_nonneg.mpr Real.pi_pos.le)) (hu_pos s hs).le) hsa_ge hα0
    rw [Real.mul_rpow (mul_nonneg hba.le (inv_nonneg.mpr Real.pi_pos.le)) (hu_pos s hs).le,
      Real.mul_rpow hba.le (inv_nonneg.mpr Real.pi_pos.le),
      Real.inv_rpow Real.pi_pos.le] at hrpow_le
    have hΦ_le : Φ s ≤ A * (s - a) ^ α := by
      dsimp [Φ]
      rw [Real.rpow_neg Real.pi_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hrpow_le hA.le
      linarith [show A * (b - a) ^ α * (Real.pi ^ α)⁻¹ * u s ^ α =
        A * ((b - a) ^ α * (Real.pi ^ α)⁻¹ * u s ^ α) by ring]
    have h1 := hbd s hs
    rw [div_le_iff₀ (hg_pos s hs)]
    linarith
  have hut''_bound : ∀ s ∈ Ioo a b, -ut'' s ≤ β * Φ s / ut s := by
    intro s hs
    have hup := hu_pos s hs
    have hcoeff_nn : 0 ≤ (1 + α / 2) * k ^ 2 * (u s) ^ (α / 2 - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (Real.rpow_nonneg hup.le _)
    have hcos_nn : 0 ≤ (α / 2) * (Real.cos ((s - a) * Real.pi / (b - a))) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have husq_le1 : (u s) ^ 2 ≤ 1 := by
      have hle1 : u s ≤ 1 := Real.sin_le_one _
      nlinarith [hup.le]
    have hstep1 : -ut'' s ≤ (1 + α / 2) * k ^ 2 * (u s) ^ (α / 2 - 1) := by
      dsimp [ut'']
      nlinarith
    have hupow_eq : (u s) ^ (α / 2 - 1) * ut s = (u s) ^ α := by
      dsimp [ut]
      rw [← Real.rpow_add hup]
      ring_nf
    have hba_eq : (b - a) ^ (-(2 + α)) * (b - a) ^ α = (b - a) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hba]; ring_nf
    have hpi_eq : Real.pi ^ (2 + α) * Real.pi ^ (-α) = Real.pi ^ (2 : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos]; ring_nf
    have hident : (1 + α / 2) * k ^ 2 * (u s) ^ (α / 2 - 1) = β * Φ s / ut s := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hup _).ne']
      calc
        (1 + α / 2) * k ^ 2 * (u s) ^ (α / 2 - 1) * ut s
          = (1 + α / 2) * k ^ 2 * ((u s) ^ (α / 2 - 1) * ut s) := by ring
        _ = (1 + α / 2) * k ^ 2 * (u s) ^ α := by rw [hupow_eq]
        _ = (1 + α / 2) * ((Real.pi ^ (2 + α) * Real.pi ^ (-α)) *
              ((b - a) ^ (-(2 + α)) * (b - a) ^ α)) * (u s) ^ α := by
            dsimp [k]
            rw [hba_eq, hpi_eq, Real.rpow_two, Real.rpow_neg hba.le, div_pow,
              div_eq_mul_inv (Real.pi ^ 2), Real.rpow_two]
        _ = β * Φ s := by
            dsimp [β, Φ]
            field_simp [hA.ne']
    linarith
  let h : ℝ → ℝ := fun s ↦ Real.sqrt β * g s - ut s
  let h' : ℝ → ℝ := fun s ↦ Real.sqrt β * g' s - ut' s
  let h'' : ℝ → ℝ := fun s ↦ Real.sqrt β * g'' s - ut'' s
  have hh_cont : ContinuousOn h (Icc a b) := by
    have hut_cont : Continuous ut :=
      ((Real.continuous_sin.comp (((continuous_id.sub continuous_const).mul
        continuous_const).div_const (b - a))).rpow_const (fun _ ↦ Or.inr (by linarith)))
    exact (continuousOn_const.mul hg_cont).sub hut_cont.continuousOn
  have hga_nn : 0 ≤ g a := by
    have hnhds : Filter.NeBot (𝓝[Ioo a b] a) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le)
    refine ge_of_tendsto ((hg_cont a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hg_pos y hy).le
  have hgb_nn : 0 ≤ g b := by
    have hnhds : Filter.NeBot (𝓝[Ioo a b] b) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.mpr hab.le)
    refine ge_of_tendsto
      ((hg_cont b (right_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hg_pos y hy).le
  have hha_nn : 0 ≤ h a := by
    have hua : ut a = 0 := by
      dsimp [ut, u]
      rw [sub_self, zero_mul, zero_div, Real.sin_zero, Real.zero_rpow (by linarith)]
    dsimp [h]
    rw [hua, sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg β) hga_nn
  have hhb_nn : 0 ≤ h b := by
    have hub : ut b = 0 := by
      dsimp [ut, u]
      rw [mul_div_cancel_left₀ _ hba.ne', Real.sin_pi, Real.zero_rpow (by linarith)]
    dsimp [h]
    rw [hub, sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg β) hgb_nn
  intro s hs
  by_contra hlt
  push Not at hlt
  have hs_star : h s < 0 := sub_neg.mpr hlt
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hh_cont
  have hs₀_lt : h s₀ < 0 := lt_of_le_of_lt (hs₀_min (Ioo_subset_Icc_self hs)) hs_star
  have hs₀_ne_a : s₀ ≠ a := fun heq ↦ by rw [heq] at hs₀_lt; linarith
  have hs₀_ne_b : s₀ ≠ b := fun heq ↦ by rw [heq] at hs₀_lt; linarith
  have hs₀ : s₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hs₀_mem.1 hs₀_ne_a.symm, lt_of_le_of_ne hs₀_mem.2 hs₀_ne_b⟩
  have hh's₀ : h' s₀ = 0 := by
    have hloc : IsLocalMin h s₀ := hs₀_min.isLocalMin (Icc_mem_nhds hs₀.1 hs₀.2)
    have hd : HasDerivAt h (h' s₀) s₀ :=
      ((hg' s₀ hs₀).const_mul (Real.sqrt β)).sub (hut_deriv s₀ hs₀)
    rw [← hd.deriv]
    exact hloc.deriv_eq_zero
  have hh''s₀ : h'' s₀ < 0 := by
    have h1 := hg''_bound s₀ hs₀
    have h2 := hut''_bound s₀ hs₀
    have hgs₀_pos : 0 < Real.sqrt β * g s₀ := mul_pos (Real.sqrt_pos.mpr hβ) (hg_pos s₀ hs₀)
    have huts₀_pos : 0 < ut s₀ := Real.rpow_pos_of_pos (hu_pos s₀ hs₀) _
    have hgs₀_lt : Real.sqrt β * g s₀ < ut s₀ := sub_neg.mp hs₀_lt
    have hinv_lt : (ut s₀)⁻¹ < (Real.sqrt β * g s₀)⁻¹ :=
      (inv_lt_inv₀ huts₀_pos hgs₀_pos).mpr hgs₀_lt
    have hβ_sq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβ.le
    have hterm_g : Real.sqrt β * g'' s₀ ≤ -((Real.sqrt β) ^ 2 * Φ s₀ * (Real.sqrt β * g s₀)⁻¹) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg β)
      have heq : Real.sqrt β * (Φ s₀ / g s₀) =
          (Real.sqrt β) ^ 2 * Φ s₀ * (Real.sqrt β * g s₀)⁻¹ := by
        field_simp [(Real.sqrt_pos.mpr hβ).ne', (hg_pos s₀ hs₀).ne']
      linarith
    have hterm_u : -ut'' s₀ ≤ (Real.sqrt β) ^ 2 * Φ s₀ * (ut s₀)⁻¹ := by
      rw [← hβ_sq, div_eq_mul_inv] at h2
      exact h2
    have hprod_pos : 0 < (Real.sqrt β) ^ 2 * Φ s₀ :=
      mul_pos (sq_pos_of_pos (Real.sqrt_pos.mpr hβ)) (hΦ_pos s₀ hs₀)
    dsimp [h'']
    nlinarith
  have hh''_contAt : ContinuousAt h'' s₀ := by
    have hg''_at : ContinuousAt g'' s₀ := (hg''_cont.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2))
    have hut''_at : ContinuousAt ut'' s₀ := by
      have hu_at : ContinuousAt u s₀ :=
        (Real.continuous_sin.comp (((continuous_id.sub continuous_const).mul
          continuous_const).div_const (b - a))).continuousAt
      have hcos_at : ContinuousAt (fun t : ℝ ↦ Real.cos ((t - a) * Real.pi / (b - a))) s₀ :=
        (Real.continuous_cos.comp (((continuous_id.sub continuous_const).mul
          continuous_const).div_const (b - a))).continuousAt
      have hpow_at : ContinuousAt (fun t : ℝ ↦ (u t) ^ (α / 2 - 1)) s₀ :=
        hu_at.rpow_const (Or.inl (hu_pos s₀ hs₀).ne')
      exact (((continuousAt_const.mul hpow_at).mul
        ((continuousAt_const.mul (hcos_at.pow 2)).sub (hu_at.pow 2))))
    exact (continuousAt_const.mul hg''_at).sub hut''_at
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hh''_contAt (-h'' s₀ / 2) (by linarith)
  let r : ℝ := min (δ / 2) ((b - s₀) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hs₀.2))
  have hr_lt_b : s₀ + r < b := by linarith [min_le_right (δ / 2) ((b - s₀) / 2)]
  have hh''_neg_on : ∀ t ∈ Icc s₀ (s₀ + r), h'' t < 0 := by
    intro t ht
    have hdist : dist t s₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2, min_le_left (δ / 2) ((b - s₀) / 2)]
    have h1 := hδ_ball hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hh'_neg_on : ∀ t ∈ Ioo s₀ (s₀ + r), h' t < 0 := by
    intro t ht
    have hcont_h' : ContinuousOn h' (Icc s₀ t) := fun x hx ↦
      (((hg'' x ⟨lt_of_lt_of_le hs₀.1 hx.1, lt_of_le_of_lt hx.2 (lt_trans ht.2 hr_lt_b)⟩).const_mul
        (Real.sqrt β)).sub (hut'_deriv x ⟨lt_of_lt_of_le hs₀.1 hx.1,
          lt_of_le_of_lt hx.2 (lt_trans ht.2 hr_lt_b)⟩)).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope h' h'' ht.1 hcont_h'
      (fun x hx ↦ ((hg'' x ⟨lt_trans hs₀.1 hx.1, lt_trans hx.2 (lt_trans ht.2 hr_lt_b)⟩).const_mul
        (Real.sqrt β)).sub (hut'_deriv x ⟨lt_trans hs₀.1 hx.1,
          lt_trans hx.2 (lt_trans ht.2 hr_lt_b)⟩)) with ⟨c, hc, hslope⟩
    have hc_neg : h'' c < 0 := hh''_neg_on c ⟨hc.1.le, hc.2.le.trans ht.2.le⟩
    rw [eq_div_iff (sub_ne_zero.mpr ht.1.ne')] at hslope
    nlinarith [ht.1]
  have hcont_h : ContinuousOn h (Icc s₀ (s₀ + r)) :=
    hh_cont.mono (Icc_subset_Icc hs₀.1.le hr_lt_b.le)
  rcases exists_hasDerivAt_eq_slope h h' (by linarith : s₀ < s₀ + r) hcont_h
    (fun x hx ↦ ((hg' x ⟨lt_trans hs₀.1 hx.1, lt_trans hx.2 hr_lt_b⟩).const_mul
      (Real.sqrt β)).sub (hut_deriv x ⟨lt_trans hs₀.1 hx.1, lt_trans hx.2 hr_lt_b⟩)) with
    ⟨c, hc, hslope⟩
  have hc_neg : h' c < 0 := hh'_neg_on c hc
  rw [eq_div_iff (by linarith : s₀ + r - s₀ ≠ 0)] at hslope
  have hlt_min : h (s₀ + r) < h s₀ := by nlinarith
  have hge_min : h s₀ ≤ h (s₀ + r) := hs₀_min ⟨by linarith [hs₀.1], hr_lt_b.le⟩
  linarith

private lemma integral_rpow_neg_inv_le_of_mul_second_le_left
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 2) {a b : ℝ} {f f' f'' : ℝ → ℝ}
    (ha : θ₁ ≤ a) (hab : a ≤ b) (hb : b ≤ θ₂)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf' : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf'' : ∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s)
    (hf''_cont : ContinuousOn f'' (Icc a b))
    (hbd : ∀ s ∈ Icc a b, f s * f'' s ≤ -A * (s - θ₁) ^ α) :
    IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
      ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ sturmConst θ₁ θ₂ A α γ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [IntervalIntegrable.refl, intervalIntegral.integral_same, true_and]
    exact (sturmConst_pos hA hα0 hγ hαγ).le
  · have hba : 0 < b - a := sub_pos.mpr hlt
    let p : ℝ := 1 + α / 2
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hpγ : p < γ := by dsimp [p]; linarith
    let q : ℝ := p / γ
    have hq0 : 0 ≤ q := div_nonneg hp_pos.le (by linarith)
    have hq1 : q < 1 := (div_lt_one (by linarith)).mpr hpγ
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    let L : ℝ := max 1 (θ₂ - θ₁)
    have hbL : b - a ≤ L := le_trans (by linarith) (le_max_right 1 _)
    let β : ℝ := A⁻¹ * (b - a) ^ (-(2 + α)) * Real.pi ^ (2 + α) * p
    have hβ : 0 < β := mul_pos (mul_pos (mul_pos (inv_pos.mpr hA)
      (Real.rpow_pos_of_pos hba _)) (Real.rpow_pos_of_pos Real.pi_pos _)) hp_pos
    let c₀ : ℝ := (Real.sqrt β)⁻¹ * (2 / (b - a)) ^ p
    have hc₀ : 0 < c₀ := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hβ))
      (Real.rpow_pos_of_pos (div_pos two_pos hba) p)
    have hcore_pos : ∀ {g g' g'' : ℝ → ℝ},
        ContinuousOn g (Icc a b) →
        (∀ s ∈ Ioo a b, HasDerivAt g (g' s) s) →
        ContinuousOn g' (Icc a b) →
        (∀ s ∈ Ioo a b, HasDerivAt g' (g'' s) s) →
        ContinuousOn g'' (Icc a b) →
        (∀ s ∈ Icc a b, g s * g'' s ≤ -A * (s - θ₁) ^ α) →
        (∀ s ∈ Ioo a b, 0 < g s) →
        IntervalIntegrable (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) volume a b ∧
          ∫ s in a..b, |g s| ^ (-(1 / γ)) ≤ sturmConst θ₁ θ₂ A α γ := by
      intro g g' g'' hg_cont hg' _ hg'' hg''_cont hg_bd hg_pos
      have hsturm := sturm_comparison_sin_rpow hlt hA hα0 hg_cont hg' hg'' hg''_cont hg_pos
        fun s hs ↦ by
          have h1 := hg_bd s (Ioo_subset_Icc_self hs)
          have hpow := Real.rpow_le_rpow (sub_nonneg.mpr hs.1.le) (by linarith : s - a ≤ s - θ₁) hα0
          nlinarith
      let m : ℝ := (a + b) / 2
      have ham : a < m := by dsimp [m]; linarith
      have hmb : m < b := by dsimp [m]; linarith
      have hleft_ge : ∀ s ∈ Ioo a m, c₀ * (s - a) ^ p ≤ |g s| := by
        intro s hs
        have hθ_nn : 0 ≤ (s - a) * Real.pi / (b - a) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hs.1.le) Real.pi_pos.le) hba.le
        have hθ_le : (s - a) * Real.pi / (b - a) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hba two_pos]
          dsimp [m] at hs
          nlinarith [hs.2, Real.pi_pos]
        have hjord := Real.mul_le_sin hθ_nn hθ_le
        have hlin_eq : 2 / Real.pi * ((s - a) * Real.pi / (b - a)) = 2 / (b - a) * (s - a) := by
          field_simp [Real.pi_ne_zero, hba.ne']
        rw [hlin_eq] at hjord
        have hpow_le := Real.rpow_le_rpow
          (mul_nonneg (div_nonneg two_pos.le hba.le) (sub_nonneg.mpr hs.1.le)) hjord hp_pos.le
        rw [Real.mul_rpow (div_nonneg two_pos.le hba.le) (sub_nonneg.mpr hs.1.le)] at hpow_le
        have hst := hsturm s ⟨hs.1, lt_trans hs.2 hmb⟩
        rw [abs_of_pos (hg_pos s ⟨hs.1, lt_trans hs.2 hmb⟩)]
        dsimp [c₀]
        rw [mul_assoc, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hβ)]
        exact hpow_le.trans hst
      have hright_ge : ∀ s ∈ Ioo m b, c₀ * (b - s) ^ p ≤ |g s| := by
        intro s hs
        have hθ_nn : 0 ≤ (b - s) * Real.pi / (b - a) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) Real.pi_pos.le) hba.le
        have hθ_le : (b - s) * Real.pi / (b - a) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hba two_pos]
          dsimp [m] at hs
          nlinarith [hs.1, Real.pi_pos]
        have hjord := Real.mul_le_sin hθ_nn hθ_le
        have hlin_eq : 2 / Real.pi * ((b - s) * Real.pi / (b - a)) = 2 / (b - a) * (b - s) := by
          field_simp [Real.pi_ne_zero, hba.ne']
        have hsin_symm : Real.sin ((b - s) * Real.pi / (b - a)) =
            Real.sin ((s - a) * Real.pi / (b - a)) := by
          rw [← Real.sin_pi_sub]
          congr 1
          field_simp [hba.ne']
          ring
        rw [hlin_eq, hsin_symm] at hjord
        have hpow_le := Real.rpow_le_rpow
          (mul_nonneg (div_nonneg two_pos.le hba.le) (sub_nonneg.mpr hs.2.le)) hjord hp_pos.le
        rw [Real.mul_rpow (div_nonneg two_pos.le hba.le) (sub_nonneg.mpr hs.2.le)] at hpow_le
        have hst := hsturm s ⟨lt_trans ham hs.1, hs.2⟩
        rw [abs_of_pos (hg_pos s ⟨lt_trans ham hs.1, hs.2⟩)]
        dsimp [c₀]
        rw [mul_assoc, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hβ)]
        exact hpow_le.trans hst
      have hhalf_eq : m - a = (b - a) / 2 ∧ b - m = (b - a) / 2 := by
        dsimp [m]; constructor <;> ring
      have hint1_pow : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (-q)) volume a m := by
        simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m - a)
          (by linarith)).comp_sub_right a
      have hint2_pow : IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (-q)) volume m b := by
        simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - m)
          (by linarith)).comp_sub_left b).symm
      have hval1 : ∫ s in a..m, (s - a) ^ (-q) = ((b - a) / 2) ^ (1 - q) / (1 - q) := by
        rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (-q)) a, sub_self,
          integral_rpow (Or.inl (by linarith)), hhalf_eq.1]
        have hexp : -q + 1 = 1 - q := by ring
        rw [hexp, Real.zero_rpow h1q.ne', sub_zero]
      have hval2 : ∫ s in m..b, (b - s) ^ (-q) = ((b - a) / 2) ^ (1 - q) / (1 - q) := by
        have hsub : ∫ s in m..b, (b - s) ^ (-q) = ∫ x in (b - b)..(b - m), x ^ (-q) :=
          intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-q)) b
        rw [sub_self] at hsub
        rw [hsub, integral_rpow (Or.inl (by linarith)), hhalf_eq.2]
        have hexp : -q + 1 = 1 - q := by ring
        rw [hexp, Real.zero_rpow h1q.ne', sub_zero]
      have hγ_inv_np : -(1 / γ) ≤ 0 := neg_nonpos.mpr (by positivity)
      have hmeas1 : AEStronglyMeasurable (fun s : ℝ ↦ |g s| ^ (-(1 / γ)))
          (volume.restrict (uIoc a m)) := by
        rw [uIoc_of_le ham.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine ((hg_cont.mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc le_rfl hmb.le))).norm.rpow_const
          fun s hs ↦ Or.inl (abs_ne_zero.mpr (hg_pos s
            ⟨hs.1, lt_trans hs.2 hmb⟩).ne')).aestronglyMeasurable measurableSet_Ioo
      have hmeas2 : AEStronglyMeasurable (fun s : ℝ ↦ |g s| ^ (-(1 / γ)))
          (volume.restrict (uIoc m b)) := by
        rw [uIoc_of_le hmb.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine ((hg_cont.mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc ham.le le_rfl))).norm.rpow_const
          fun s hs ↦ Or.inl (abs_ne_zero.mpr (hg_pos s
            ⟨lt_trans ham hs.1, hs.2⟩).ne')).aestronglyMeasurable measurableSet_Ioo
      have hae1_icc : (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) ≤ᵐ[volume.restrict (Icc a m)]
          fun s : ℝ ↦ c₀ ^ (-(1 / γ)) * (s - a) ^ (-q) := by
        have hne_a : ∀ᵐ s ∂volume.restrict (Icc a m), s ≠ a :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        have hne_m : ∀ᵐ s ∂volume.restrict (Icc a m), s ≠ m :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne_a, hne_m] with s hs hsa hsm
        have hs_oo : s ∈ Ioo a m := ⟨lt_of_le_of_ne hs.1 hsa.symm, lt_of_le_of_ne hs.2 hsm⟩
        have hpos_sa : 0 < s - a := sub_pos.mpr hs_oo.1
        have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (Real.rpow_pos_of_pos hpos_sa p))
          (hleft_ge s hs_oo) hγ_inv_np
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hpos_sa.le p), ← Real.rpow_mul hpos_sa.le] at hle
        have hexp : p * -(1 / γ) = -q := by dsimp [q]; ring
        rwa [hexp] at hle
      have hae2_icc : (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) ≤ᵐ[volume.restrict (Icc m b)]
          fun s : ℝ ↦ c₀ ^ (-(1 / γ)) * (b - s) ^ (-q) := by
        have hne_m : ∀ᵐ s ∂volume.restrict (Icc m b), s ≠ m :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        have hne_b : ∀ᵐ s ∂volume.restrict (Icc m b), s ≠ b :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne_m, hne_b] with s hs hsm hsb
        have hs_oo : s ∈ Ioo m b := ⟨lt_of_le_of_ne hs.1 hsm.symm, lt_of_le_of_ne hs.2 hsb⟩
        have hpos_bs : 0 < b - s := sub_pos.mpr hs_oo.2
        have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (Real.rpow_pos_of_pos hpos_bs p))
          (hright_ge s hs_oo) hγ_inv_np
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hpos_bs.le p), ← Real.rpow_mul hpos_bs.le] at hle
        have hexp : p * -(1 / γ) = -q := by dsimp [q]; ring
        rwa [hexp] at hle
      have hae1_uIoc : (fun s : ℝ ↦ ‖|g s| ^ (-(1 / γ))‖) ≤ᵐ[volume.restrict (uIoc a m)]
          fun s : ℝ ↦ c₀ ^ (-(1 / γ)) * (s - a) ^ (-q) := by
        rw [uIoc_of_le ham.le]
        have hne_m : ∀ᵐ s ∂volume.restrict (Ioc a m), s ≠ m :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_m] with s hs hsm
        have hs_oo : s ∈ Ioo a m := ⟨hs.1, lt_of_le_of_ne hs.2 hsm⟩
        have hpos_sa : 0 < s - a := sub_pos.mpr hs_oo.1
        have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (Real.rpow_pos_of_pos hpos_sa p))
          (hleft_ge s hs_oo) hγ_inv_np
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hpos_sa.le p), ← Real.rpow_mul hpos_sa.le] at hle
        have hexp : p * -(1 / γ) = -q := by dsimp [q]; ring
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        rwa [hexp] at hle
      have hae2_uIoc : (fun s : ℝ ↦ ‖|g s| ^ (-(1 / γ))‖) ≤ᵐ[volume.restrict (uIoc m b)]
          fun s : ℝ ↦ c₀ ^ (-(1 / γ)) * (b - s) ^ (-q) := by
        rw [uIoc_of_le hmb.le]
        have hne_b : ∀ᵐ s ∂volume.restrict (Ioc m b), s ≠ b :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_b] with s hs hsb
        have hs_oo : s ∈ Ioo m b := ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
        have hpos_bs : 0 < b - s := sub_pos.mpr hs_oo.2
        have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (Real.rpow_pos_of_pos hpos_bs p))
          (hright_ge s hs_oo) hγ_inv_np
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hpos_bs.le p), ← Real.rpow_mul hpos_bs.le] at hle
        have hexp : p * -(1 / γ) = -q := by dsimp [q]; ring
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        rwa [hexp] at hle
      have hint1_rhs :
          IntervalIntegrable (fun s : ℝ ↦ c₀ ^ (-(1 / γ)) * (s - a) ^ (-q)) volume a m :=
        hint1_pow.const_mul _
      have hint2_rhs :
          IntervalIntegrable (fun s : ℝ ↦ c₀ ^ (-(1 / γ)) * (b - s) ^ (-q)) volume m b :=
        hint2_pow.const_mul _
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) volume a m :=
        hint1_rhs.mono_fun' hmeas1 hae1_uIoc
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ |g s| ^ (-(1 / γ))) volume m b :=
        hint2_rhs.mono_fun' hmeas2 hae2_uIoc
      refine ⟨hint1.trans hint2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hint1_le : ∫ s in a..m, |g s| ^ (-(1 / γ)) ≤
          c₀ ^ (-(1 / γ)) * (((b - a) / 2) ^ (1 - q) / (1 - q)) := by
        calc
          ∫ s in a..m, |g s| ^ (-(1 / γ))
            ≤ ∫ s in a..m, c₀ ^ (-(1 / γ)) * (s - a) ^ (-q) :=
              intervalIntegral.integral_mono_ae_restrict ham.le hint1 hint1_rhs hae1_icc
          _ = c₀ ^ (-(1 / γ)) * ∫ s in a..m, (s - a) ^ (-q) :=
              intervalIntegral.integral_const_mul _ _
          _ = c₀ ^ (-(1 / γ)) * (((b - a) / 2) ^ (1 - q) / (1 - q)) := by rw [hval1]
      have hint2_le : ∫ s in m..b, |g s| ^ (-(1 / γ)) ≤
          c₀ ^ (-(1 / γ)) * (((b - a) / 2) ^ (1 - q) / (1 - q)) := by
        calc
          ∫ s in m..b, |g s| ^ (-(1 / γ))
            ≤ ∫ s in m..b, c₀ ^ (-(1 / γ)) * (b - s) ^ (-q) :=
              intervalIntegral.integral_mono_ae_restrict hmb.le hint2 hint2_rhs hae2_icc
          _ = c₀ ^ (-(1 / γ)) * ∫ s in m..b, (b - s) ^ (-q) :=
              intervalIntegral.integral_const_mul _ _
          _ = c₀ ^ (-(1 / γ)) * (((b - a) / 2) ^ (1 - q) / (1 - q)) := by rw [hval2]
      let base : ℝ := (A⁻¹ * Real.pi ^ (2 + α) * p) ^ (1 / (2 * γ))
      have hc₀_rpow : c₀ ^ (-(1 / γ)) =
          base * ((b - a) ^ (-q) * (2 ^ (-q) * (b - a) ^ q)) := by
        dsimp [c₀, β, base]
        have hsqrt : Real.sqrt (A⁻¹ * (b - a) ^ (-(2 + α)) * Real.pi ^ (2 + α) * p) =
            (A⁻¹ * (b - a) ^ (-(2 + α)) * Real.pi ^ (2 + α) * p) ^ ((1 / 2 : ℝ)) :=
          Real.sqrt_eq_rpow _
        rw [hsqrt, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_mul (by positivity), Real.div_rpow two_pos.le hba.le,
          Real.div_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hba.le _),
          ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hba.le,
          div_eq_mul_inv ((2 : ℝ) ^ (p * -(1 / γ))), ← Real.rpow_neg hba.le]
        have hexp_half : (1 / 2 : ℝ) * - -(1 / γ) = 1 / (2 * γ) := by ring
        have h1 : A⁻¹ * (b - a) ^ (-(2 + α)) * Real.pi ^ (2 + α) * p =
            (A⁻¹ * Real.pi ^ (2 + α) * p) * (b - a) ^ (-(2 + α)) := by ring
        rw [hexp_half, h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hba.le _),
          ← Real.rpow_mul hba.le]
        have hexp_ba : -(2 + α) * (1 / (2 * γ)) = -q := by
          dsimp [q, p]; field_simp [hγ.ne']
        have hexp_p1 : p * -(1 / γ) = -q := by dsimp [q]; ring
        have hexp_p2 : -(p * -(1 / γ)) = q := by dsimp [q]; ring
        rw [hexp_ba, hexp_p2, hexp_p1]
        ring
      have hhalf_rpow : ((b - a) / 2) ^ (1 - q) = 2 ^ (-(1 - q)) * (b - a) ^ (1 - q) := by
        rw [Real.div_rpow hba.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
      have hba_cancel : (b - a) ^ (-q) * ((b - a) ^ q * (b - a) ^ (1 - q)) = (b - a) ^ (1 - q) := by
        rw [← Real.rpow_add hba, ← Real.rpow_add hba]
        have hexp : -q + (q + (1 - q)) = 1 - q := by ring
        rw [hexp]
      have htwo_le : (2 : ℝ) ^ (-q) * (2 : ℝ) ^ (-(1 - q)) ≤ (2 : ℝ) ^ (-q) := by
        have hle1 : (2 : ℝ) ^ (-(1 - q)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr h1q.le)
        nlinarith [Real.rpow_pos_of_pos two_pos (-q)]
      have hprod_le :
          c₀ ^ (-(1 / γ)) * (2 * (((b - a) / 2) ^ (1 - q) / (1 - q))) ≤
            sturmConst θ₁ θ₂ A α γ := by
        rw [hc₀_rpow, hhalf_rpow]
        have heq :
            base * ((b - a) ^ (-q) * (2 ^ (-q) * (b - a) ^ q)) *
                (2 * (2 ^ (-(1 - q)) * (b - a) ^ (1 - q) / (1 - q))) =
              base * (2 * ((2 ^ (-q) * 2 ^ (-(1 - q))) *
                (((b - a) ^ (-q) * ((b - a) ^ q * (b - a) ^ (1 - q))) / (1 - q)))) := by ring
        rw [heq, hba_cancel]
        dsimp [sturmConst, base, p, q, L]
        have hbase_nn : 0 ≤ (A⁻¹ * Real.pi ^ (2 + α) * (1 + α / 2)) ^ (1 / (2 * γ)) :=
          Real.rpow_nonneg (by positivity) _
        have hba_L : (b - a) ^ (1 - q) ≤ L ^ (1 - q) :=
          Real.rpow_le_rpow hba.le hbL h1q.le
        dsimp [L, q, p] at hba_L
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul htwo_le
            (div_le_div_of_nonneg_right hba_L h1q.le)
            (div_nonneg (Real.rpow_nonneg hba.le _) h1q.le)
            (Real.rpow_nonneg two_pos.le _)) two_pos.le) hbase_nn
      calc
        (∫ s in a..m, |g s| ^ (-(1 / γ))) + (∫ s in m..b, |g s| ^ (-(1 / γ)))
          ≤ c₀ ^ (-(1 / γ)) * (((b - a) / 2) ^ (1 - q) / (1 - q)) +
              c₀ ^ (-(1 / γ)) * (((b - a) / 2) ^ (1 - q) / (1 - q)) := add_le_add hint1_le hint2_le
        _ = c₀ ^ (-(1 / γ)) * (2 * (((b - a) / 2) ^ (1 - q) / (1 - q))) := by ring
        _ ≤ sturmConst θ₁ θ₂ A α γ := hprod_le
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
      obtain ⟨hint, hle⟩ := hcore_pos (g := fun s ↦ -f s) (g' := fun s ↦ -f' s)
        (g'' := fun s ↦ -f'' s) hf_cont.neg (fun s hs ↦ (hf' s hs).neg) hf'_cont.neg
        (fun s hs ↦ (hf'' s hs).neg) hf''_cont.neg
        (fun s hs ↦ by simpa only [neg_mul, mul_neg, neg_neg] using hbd s hs)
        (fun s hs ↦ neg_pos.mpr (hf_neg s hs))
      simpa only [abs_neg] using And.intro hint hle
    · exact False.elim (hf_ne mid hmid hzero)
    · have hf_pos : ∀ s ∈ Ioo a b, 0 < f s := by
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
      exact hcore_pos hf_cont hf' hf'_cont hf'' hf''_cont hbd hf_pos

/-- **Lemma `\ref{ineqs4}`**: If $f(s) f''(s) \le -A (s - \theta_1)^\alpha$ or
$f(s) f''(s) \le -A (\theta_2 - s)^\alpha$ on $I = [a, b] \subseteq [\theta_1, \theta_2]$ with
$A > 0$, $0 \le \alpha < 2\gamma - 2$, and $\gamma > 1$, then
$\int_a^b |f(s)|^{-1/\gamma} \, ds \le C$ with $C > 0$ depending only on $A, \alpha, \theta_1,
\theta_2, \gamma$. -/
theorem integral_rpow_neg_inv_le_of_mul_second_le
    {θ₁ θ₂ A α γ : ℝ} (hA : 0 < A) (hα0 : 0 ≤ α) (hγ : 1 < γ)
    (hαγ : α < 2 * γ - 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} {f f' f'' : ℝ → ℝ},
      θ₁ ≤ a → a ≤ b → b ≤ θ₂ →
      ContinuousOn f (Icc a b) →
      (∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) →
      ContinuousOn f' (Icc a b) →
      (∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s) →
      ContinuousOn f'' (Icc a b) →
      ((∀ s ∈ Icc a b, f s * f'' s ≤ -A * (s - θ₁) ^ α) ∨
        (∀ s ∈ Icc a b, f s * f'' s ≤ -A * (θ₂ - s) ^ α)) →
      IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume a b ∧
        ∫ s in a..b, |f s| ^ (-(1 / γ)) ≤ C := by
  refine ⟨sturmConst θ₁ θ₂ A α γ, sturmConst_pos hA hα0 hγ hαγ,
    fun {a b f f' f''} ha hab hb hf_cont hf' hf'_cont hf'' hf''_cont hor ↦ ?_⟩
  rcases hor with hl | hr
  · exact integral_rpow_neg_inv_le_of_mul_second_le_left hA hα0 hγ hαγ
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
    have hg_bd : ∀ s ∈ Icc a' b', g s * g'' s ≤ -A * (s - θ₁) ^ α := by
      intro s hs
      have heq : θ₂ - (θ₁ + θ₂ - s) = s - θ₁ := by ring
      dsimp only [g, g'']
      rw [← heq]
      exact hr _ (hmap s hs)
    obtain ⟨hint_g, hle_g⟩ := integral_rpow_neg_inv_le_of_mul_second_le_left hA hα0 hγ hαγ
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
    have ha_eq : θ₁ + θ₂ - b' = a := by dsimp [b']; ring
    have hb_eq : θ₁ + θ₂ - a' = b := by dsimp [a']; ring
    rw [ha_eq, hb_eq] at hsub
    dsimp only [g] at hle_g
    exact hsub.trans_le hle_g

end Papers.arxiv_2204_11347

end

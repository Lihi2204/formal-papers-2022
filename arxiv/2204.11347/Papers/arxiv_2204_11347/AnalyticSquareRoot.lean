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

public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Global Real-Analytic Square Roots on Open Intervals

This file formalizes the real-analytic square-root extraction used in Lemma `\ref{eigen functions}`
of Godoy and Rocha (`arXiv:2204.11347`): if $f : \mathbb{R} \to \mathbb{R}$ is real analytic and
nonnegative on an open interval $(a, b)$, then there exists a real-analytic function
$r : \mathbb{R} \to \mathbb{R}$ on $(a, b)$ satisfying $r(s)^2 = f(s)$ for all $s \in (a, b)$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open Set Filter
open scoped Topology

private theorem exists_local_analytic_sqrt {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (hf_nonneg : ∀ s ∈ Ioo a b, 0 ≤ f s)
    (hf_nzero : ¬ ∀ᶠ s in 𝓝 s₀, f s = 0) :
    ∃ δ > 0, Ioo (s₀ - δ) (s₀ + δ) ⊆ Ioo a b ∧
      ∃ r : ℝ → ℝ, AnalyticOnNhd ℝ r (Ioo (s₀ - δ) (s₀ + δ)) ∧
        (∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), r s ^ 2 = f s) ∧
        (∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), s ≠ s₀ → r s ≠ 0) := by
  obtain ⟨n, g, hg_an, hg₀, hfg⟩ :=
    (hf s₀ hs₀).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hf_nzero
  simp only [smul_eq_mul] at hfg
  have hmem_nhds : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo a b := isOpen_Ioo.mem_nhds hs₀
  have hg_pos : 0 < g s₀ := by
    by_contra hle
    push Not at hle
    have hg_neg : g s₀ < 0 := lt_of_le_of_ne hle hg₀
    have hev : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo a b ∧ f s = (s - s₀) ^ n * g s ∧ g s < 0 :=
      hmem_nhds.and (hfg.and (hg_an.continuousAt.eventually_lt continuousAt_const hg_neg))
    rcases ((nhds_basis_Ioo_pos s₀).eventually_iff.mp hev) with ⟨ε, hε, hball⟩
    have hpt := @hball (s₀ + ε / 2) ⟨by linarith, by linarith⟩
    have hpow : 0 < (s₀ + ε / 2 - s₀) ^ n := pow_pos (by linarith) n
    have hf_neg : f (s₀ + ε / 2) < 0 := by
      rw [hpt.2.1]
      exact mul_neg_of_pos_of_neg hpow hpt.2.2
    linarith [hf_nonneg _ hpt.1]
  have hn_even : Even n := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hev : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo a b ∧ f s = (s - s₀) ^ n * g s ∧ 0 < g s :=
      hmem_nhds.and (hfg.and (continuousAt_const.eventually_lt hg_an.continuousAt hg_pos))
    rcases ((nhds_basis_Ioo_pos s₀).eventually_iff.mp hev) with ⟨ε, hε, hball⟩
    have hpt := @hball (s₀ - ε / 2) ⟨by linarith, by linarith⟩
    have hpow : (s₀ - ε / 2 - s₀) ^ n < 0 := by
      rw [show s₀ - ε / 2 - s₀ = -(ε / 2) by ring, hodd.neg_pow]
      exact neg_lt_zero.mpr (pow_pos (by linarith) n)
    have hf_neg : f (s₀ - ε / 2) < 0 := by
      rw [hpt.2.1]
      exact mul_neg_of_neg_of_pos hpow hpt.2.2
    linarith [hf_nonneg _ hpt.1]
  rcases hn_even with ⟨q, rfl⟩
  let h : ℝ → ℝ := fun s ↦ Real.sqrt (g s)
  have hh_an : AnalyticAt ℝ h s₀ :=
    ((Real.contDiffAt_sqrt hg_pos.ne').analyticAt).comp hg_an
  let r : ℝ → ℝ := fun s ↦ (s - s₀) ^ q * h s
  have hr_an : AnalyticAt ℝ r s₀ :=
    ((analyticAt_id.sub analyticAt_const).pow q).mul hh_an
  have hev : ∀ᶠ s in 𝓝 s₀,
      s ∈ Ioo a b ∧ f s = (s - s₀) ^ (q + q) * g s ∧ 0 < g s ∧ AnalyticAt ℝ r s :=
    hmem_nhds.and (hfg.and ((continuousAt_const.eventually_lt hg_an.continuousAt hg_pos).and
      hr_an.eventually_analyticAt))
  rcases ((nhds_basis_Ioo_pos s₀).eventually_iff.mp hev) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun s hs ↦ (@hball s hs).1, r, fun s hs ↦ (@hball s hs).2.2.2, ?_, ?_⟩
  · intro s hs
    obtain ⟨_, hfeq, hgpos, _⟩ := @hball s hs
    simp only [r, h]
    calc
      ((s - s₀) ^ q * Real.sqrt (g s)) ^ 2 = ((s - s₀) ^ q) ^ 2 * Real.sqrt (g s) ^ 2 := by ring
      _ = (s - s₀) ^ (q + q) * g s := by rw [← pow_mul, mul_two, Real.sq_sqrt hgpos.le]
      _ = f s := hfeq.symm
  · intro s hs hsne
    obtain ⟨_, _, hgpos, _⟩ := @hball s hs
    simp only [r, h]
    exact mul_ne_zero (pow_ne_zero q (sub_ne_zero.mpr hsne)) (Real.sqrt_pos.mpr hgpos).ne'

private theorem exists_right_analytic_sqrt {a b c₀ δ₀ : ℝ} (hc₀ : c₀ ∈ Ioo a b) (hδ₀ : 0 < δ₀)
    (hsub₀ : Ioo (c₀ - δ₀) (c₀ + δ₀) ⊆ Ioo a b) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (hf_nonneg : ∀ s ∈ Ioo a b, 0 ≤ f s)
    (hf_nzero : ∀ s ∈ Ioo a b, ¬ ∀ᶠ u in 𝓝 s, f u = 0)
    {r₀ : ℝ → ℝ} (hr₀_an : AnalyticOnNhd ℝ r₀ (Ioo (c₀ - δ₀) (c₀ + δ₀)))
    (hr₀_sq : ∀ s ∈ Ioo (c₀ - δ₀) (c₀ + δ₀), r₀ s ^ 2 = f s) :
    ∃ r : ℝ → ℝ, AnalyticOnNhd ℝ r (Ioo (c₀ - δ₀) b) ∧
      EqOn r r₀ (Ioo (c₀ - δ₀) (c₀ + δ₀)) ∧
      ∀ s ∈ Ioo (c₀ - δ₀) b, r s ^ 2 = f s := by
  let L := c₀ - δ₀
  have hL_def : L = c₀ - δ₀ := rfl
  let U₀ := Ioo L (c₀ + δ₀)
  let E : Set ℝ := {y ∈ Icc (c₀ + δ₀) b |
    ∃ R : ℝ → ℝ, AnalyticOnNhd ℝ R (Ioo L y) ∧ EqOn R r₀ U₀ ∧
      ∀ s ∈ Ioo L y, R s ^ 2 = f s}
  have hc₀_ub : c₀ + δ₀ ≤ b := by
    by_contra hgt
    push Not at hgt
    have hx : max c₀ b ∈ Ioo (c₀ - δ₀) (c₀ + δ₀) :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left c₀ b), max_lt (by linarith) hgt⟩
    linarith [(hsub₀ hx).2, le_max_right c₀ b]
  have hmem₀ : c₀ + δ₀ ∈ E :=
    ⟨⟨le_rfl, hc₀_ub⟩, r₀, hr₀_an, eqOn_refl r₀ U₀, hr₀_sq⟩
  have hbdd : BddAbove E := ⟨b, fun _ hy ↦ hy.1.2⟩
  let ystar := sSup E
  have hystar_ge : c₀ + δ₀ ≤ ystar := le_csSup hbdd hmem₀
  have hystar_le : ystar ≤ b := csSup_le ⟨c₀ + δ₀, hmem₀⟩ fun _ hy ↦ hy.1.2
  have hunique : ∀ {y₁ y₂ : ℝ}, y₁ ∈ E → y₂ ∈ E → y₁ ≤ y₂ →
      ∀ {R₁ R₂ : ℝ → ℝ}, AnalyticOnNhd ℝ R₁ (Ioo L y₁) → AnalyticOnNhd ℝ R₂ (Ioo L y₂) →
        EqOn R₁ r₀ U₀ → EqOn R₂ r₀ U₀ → EqOn R₁ R₂ (Ioo L y₁) := by
    intro y₁ y₂ hy₁ hy₂ hy₁₂ R₁ R₂ hR₁ hR₂ h10 h20
    have hR₂' : AnalyticOnNhd ℝ R₂ (Ioo L y₁) :=
      fun s hs ↦ hR₂ s ⟨hs.1, lt_of_lt_of_le hs.2 hy₁₂⟩
    have hc₀_in : c₀ ∈ Ioo L y₁ := ⟨by linarith [hL_def], lt_of_lt_of_le (by linarith) hy₁.1.1⟩
    have hfreq : ∃ᶠ s in 𝓝[≠] c₀, R₁ s = R₂ s := by
      refine Filter.Eventually.frequently ?_
      rw [eventually_nhdsWithin_iff]
      have hc₀_U₀ : c₀ ∈ U₀ := ⟨by linarith [hL_def], by linarith⟩
      filter_upwards [isOpen_Ioo.mem_nhds hc₀_U₀] with s hs _
      rw [h10 hs, h20 hs]
    exact hR₁.eqOn_of_preconnected_of_frequently_eq hR₂' isPreconnected_Ioo hc₀_in hfreq
  have hex_wit : ∀ s ∈ Ioo L ystar, ∃ y ∈ E, s < y := by
    intro s hs
    rcases lt_or_ge s (c₀ + δ₀) with hlt | hge
    · exact ⟨c₀ + δ₀, hmem₀, hlt⟩
    · rcases exists_lt_of_lt_csSup ⟨c₀ + δ₀, hmem₀⟩ hs.2 with ⟨y, hyE, hsy⟩
      exact ⟨y, hyE, hsy⟩
  choose! y_of hy_of_mem hlt_y_of using hex_wit
  have hR_wit : ∀ y ∈ E, ∃ R : ℝ → ℝ, AnalyticOnNhd ℝ R (Ioo L y) ∧ EqOn R r₀ U₀ ∧
      ∀ s ∈ Ioo L y, R s ^ 2 = f s := fun _ hy ↦ hy.2
  choose! R_of hR_an hR_eq₀ hR_sq using hR_wit
  let Rplus : ℝ → ℝ := fun s ↦ R_of (y_of s) s
  have hRplus_agree : ∀ {y : ℝ} (hy : y ∈ E) {s : ℝ} (hs : s ∈ Ioo L y),
      Rplus s = R_of y s := by
    intro y hy s hs
    have hs_ystar : s ∈ Ioo L ystar := ⟨hs.1, lt_of_lt_of_le hs.2 (le_csSup hbdd hy)⟩
    have hy' : y_of s ∈ E := hy_of_mem s hs_ystar
    have hs' : s ∈ Ioo L (y_of s) := ⟨hs.1, hlt_y_of s hs_ystar⟩
    rcases le_total (y_of s) y with hle | hle
    · exact hunique hy' hy hle (hR_an _ hy') (hR_an _ hy) (hR_eq₀ _ hy') (hR_eq₀ _ hy) hs'
    · exact (hunique hy hy' hle (hR_an _ hy) (hR_an _ hy') (hR_eq₀ _ hy) (hR_eq₀ _ hy') hs).symm
  have hRplus_an : AnalyticOnNhd ℝ Rplus (Ioo L ystar) := by
    intro s hs
    have hy : y_of s ∈ E := hy_of_mem s hs
    have hs' : s ∈ Ioo L (y_of s) := ⟨hs.1, hlt_y_of s hs⟩
    refine (hR_an (y_of s) hy s hs').congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs'] with u hu
    exact (hRplus_agree hy hu).symm
  have hRplus_eq₀ : EqOn Rplus r₀ U₀ := fun s hs ↦ by
    rw [hRplus_agree hmem₀ hs, hR_eq₀ _ hmem₀ hs]
  have hRplus_sq : ∀ s ∈ Ioo L ystar, Rplus s ^ 2 = f s := by
    intro s hs
    have hs' : s ∈ Ioo L (y_of s) := ⟨hs.1, hlt_y_of s hs⟩
    rw [hRplus_agree (hy_of_mem s hs) hs', hR_sq (y_of s) (hy_of_mem s hs) s hs']
  have hystar_eq_b : ystar = b := by
    by_contra hne
    have hlt_b : ystar < b := lt_of_le_of_ne hystar_le hne
    have hystar_in : ystar ∈ Ioo a b := ⟨lt_of_lt_of_le (by linarith [hc₀.1]) hystar_ge, hlt_b⟩
    obtain ⟨δ₁, hδ₁, _, r₁, hr₁_an, hr₁_sq, hr₁_ne⟩ :=
      exists_local_analytic_sqrt hystar_in hf hf_nonneg (hf_nzero ystar hystar_in)
    let δ₂ := min δ₁ (min (ystar - L) (b - ystar))
    have hδ₂ : 0 < δ₂ := lt_min hδ₁ (lt_min (by linarith [hL_def]) (by linarith))
    let u₁ := ystar - δ₂ / 2
    have hu₁_def : u₁ = ystar - δ₂ / 2 := rfl
    have hu₁_left : u₁ ∈ Ioo L ystar :=
      ⟨by linarith [hu₁_def, min_le_right δ₁ (min (ystar - L) (b - ystar)),
        min_le_left (ystar - L) (b - ystar)], by linarith [hu₁_def]⟩
    have hu₁_loc : u₁ ∈ Ioo (ystar - δ₁) (ystar + δ₁) :=
      ⟨by linarith [hu₁_def, min_le_left δ₁ (min (ystar - L) (b - ystar))], by linarith [hu₁_def]⟩
    have hr₁_u₁_ne : r₁ u₁ ≠ 0 := hr₁_ne u₁ hu₁_loc (by linarith [hu₁_def])
    have hsq_u₁ : Rplus u₁ ^ 2 = r₁ u₁ ^ 2 := by
      rw [hRplus_sq u₁ hu₁_left, hr₁_sq u₁ hu₁_loc]
    let ε : ℝ := if Rplus u₁ = r₁ u₁ then 1 else -1
    let r₂ : ℝ → ℝ := fun s ↦ ε * r₁ s
    have hr₂_an : AnalyticOnNhd ℝ r₂ (Ioo (ystar - δ₁) (ystar + δ₁)) :=
      fun s hs ↦ analyticAt_const.mul (hr₁_an s hs)
    have hr₂_u₁ : r₂ u₁ = Rplus u₁ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_u₁ with hpos | hneg
      · simp [r₂, ε, hpos]
      · have hne' : Rplus u₁ ≠ r₁ u₁ := fun heq ↦ hr₁_u₁_ne (by linarith)
        dsimp only [r₂, ε]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne']
        linarith
    have hoverlap_conn : IsPreconnected (Ioo L ystar ∩ Ioo (ystar - δ₁) (ystar + δ₁)) := by
      rw [Ioo_inter_Ioo]
      exact isPreconnected_Ioo
    have hlocal_eq : ∀ᶠ s in 𝓝 u₁, Rplus s = r₂ s := by
      have hr₂_ne : r₂ u₁ ≠ 0 := by
        dsimp only [r₂, ε]
        split_ifs <;> simp [hr₁_u₁_ne]
      have hpos_or_neg : 0 < Rplus u₁ ∨ Rplus u₁ < 0 :=
        lt_or_gt_of_ne (by rw [← hr₂_u₁]; exact hr₂_ne.symm)
      rcases hpos_or_neg with hp | hn
      · have hp₂ : 0 < r₂ u₁ := by rwa [hr₂_u₁]
        filter_upwards [continuousAt_const.eventually_lt (hRplus_an u₁ hu₁_left).continuousAt hp,
          continuousAt_const.eventually_lt (hr₂_an u₁ hu₁_loc).continuousAt hp₂,
          isOpen_Ioo.mem_nhds hu₁_left, isOpen_Ioo.mem_nhds hu₁_loc] with s hsp₁ hsp₂ hsl hsr
        have hsq_s : Rplus s ^ 2 = r₂ s ^ 2 := by
          rw [hRplus_sq s hsl]
          simp only [r₂, ε]
          split_ifs <;> simp [hr₁_sq s hsr]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_s with h1 | h2
        · exact h1
        · linarith
      · have hn₂ : r₂ u₁ < 0 := by rwa [hr₂_u₁]
        filter_upwards [(hRplus_an u₁ hu₁_left).continuousAt.eventually_lt continuousAt_const hn,
          (hr₂_an u₁ hu₁_loc).continuousAt.eventually_lt continuousAt_const hn₂,
          isOpen_Ioo.mem_nhds hu₁_left, isOpen_Ioo.mem_nhds hu₁_loc] with s hsn₁ hsn₂ hsl hsr
        have hsq_s : Rplus s ^ 2 = r₂ s ^ 2 := by
          rw [hRplus_sq s hsl]
          simp only [r₂, ε]
          split_ifs <;> simp [hr₁_sq s hsr]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_s with h1 | h2
        · exact h1
        · linarith
    have hoverlap_eq : EqOn Rplus r₂ (Ioo L ystar ∩ Ioo (ystar - δ₁) (ystar + δ₁)) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
        (fun s hs ↦ hRplus_an s hs.1) (fun s hs ↦ hr₂_an s hs.2) hoverlap_conn
        ⟨hu₁_left, hu₁_loc⟩ (hlocal_eq.filter_mono nhdsWithin_le_nhds).frequently
    let Rext : ℝ → ℝ := fun s ↦ if s < ystar then Rplus s else r₂ s
    have hRext_an : AnalyticOnNhd ℝ Rext (Ioo L (ystar + δ₂)) := by
      intro s hs
      rcases lt_trichotomy s ystar with hlt | rfl | hgt
      · refine (hRplus_an s ⟨hs.1, hlt⟩).congr ?_
        filter_upwards [Iio_mem_nhds hlt] with u hu
        dsimp only [Rext]
        exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot).symm
      · have hs_loc : ystar ∈ Ioo (ystar - δ₁) (ystar + δ₁) := ⟨by linarith, by linarith⟩
        refine (hr₂_an ystar hs_loc).congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds hs, isOpen_Ioo.mem_nhds hs_loc] with u hu1 hu2
        dsimp only [Rext]
        by_cases hlt' : u < ystar
        · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt' hnot]
          exact (hoverlap_eq ⟨⟨hu1.1, hlt'⟩, hu2⟩).symm
        · exact (ite_eq_right_iff.mpr fun hlt2 ↦ absurd hlt2 hlt').symm
      · have hs_loc : s ∈ Ioo (ystar - δ₁) (ystar + δ₁) :=
          ⟨by linarith, lt_of_lt_of_le hs.2
            (by linarith [min_le_left δ₁ (min (ystar - L) (b - ystar))])⟩
        refine (hr₂_an s hs_loc).congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        dsimp only [Rext]
        exact (ite_eq_right_iff.mpr fun hlt2 ↦ absurd hlt2 (not_lt.mpr hu.le)).symm
    have hRext_eq₀ : EqOn Rext r₀ U₀ := fun s hs ↦ by
      dsimp only [Rext]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (lt_of_lt_of_le hs.2 hystar_ge) hnot]
      exact hRplus_eq₀ hs
    have hRext_sq : ∀ s ∈ Ioo L (ystar + δ₂), Rext s ^ 2 = f s := by
      intro s hs
      dsimp only [Rext]
      by_cases hlt : s < ystar
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
        exact hRplus_sq s ⟨hs.1, hlt⟩
      · rw [ite_eq_right_iff.mpr fun hlt2 ↦ absurd hlt2 hlt]
        have hs_loc : s ∈ Ioo (ystar - δ₁) (ystar + δ₁) :=
          ⟨by linarith, lt_of_lt_of_le hs.2
            (by linarith [min_le_left δ₁ (min (ystar - L) (b - ystar))])⟩
        simp only [r₂, ε]
        split_ifs <;> simp [hr₁_sq s hs_loc]
    have hmem_ext : ystar + δ₂ ∈ E := by
      refine ⟨⟨by linarith, ?_⟩, Rext, hRext_an, hRext_eq₀, hRext_sq⟩
      have hle' := min_le_right (ystar - L) (b - ystar)
      have hle'' := min_le_right δ₁ (min (ystar - L) (b - ystar))
      linarith
    linarith [le_csSup hbdd hmem_ext]
  rw [hystar_eq_b] at hRplus_an hRplus_sq
  exact ⟨Rplus, hRplus_an, hRplus_eq₀, hRplus_sq⟩

/-- Every nonnegative real-analytic function on an open interval $(a, b)$ admits a global
real-analytic square root on $(a, b)$. -/
theorem exists_analyticOnNhd_sqrt_of_nonneg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (hf_nonneg : ∀ s ∈ Ioo a b, 0 ≤ f s) :
    ∃ r : ℝ → ℝ, AnalyticOnNhd ℝ r (Ioo a b) ∧ ∀ s ∈ Ioo a b, r s ^ 2 = f s := by
  let c₀ := (a + b) / 2
  have hc₀_def : c₀ = (a + b) / 2 := rfl
  have hc₀ : c₀ ∈ Ioo a b := ⟨by linarith [hc₀_def], by linarith [hc₀_def]⟩
  by_cases hf_zero : ∀ s ∈ Ioo a b, f s = 0
  · refine ⟨fun _ ↦ 0, fun _ _ ↦ analyticAt_const, fun s hs ↦ ?_⟩
    simp [hf_zero s hs]
  · have hf_nzero : ∀ s ∈ Ioo a b, ¬ ∀ᶠ u in 𝓝 s, f u = 0 := by
      intro s hs hloc
      apply hf_zero
      intro u hu
      exact hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo hs
        (hloc.filter_mono nhdsWithin_le_nhds).frequently hu
    obtain ⟨δ₀, hδ₀, hsub₀, r₀, hr₀_an, hr₀_sq, _⟩ :=
      exists_local_analytic_sqrt hc₀ hf hf_nonneg (hf_nzero c₀ hc₀)
    obtain ⟨Rright, hRright_an, hRright_eq₀, hRright_sq⟩ :=
      exists_right_analytic_sqrt hc₀ hδ₀ hsub₀ hf hf_nonneg hf_nzero hr₀_an hr₀_sq
    let g : ℝ → ℝ := fun s ↦ f (2 * c₀ - s)
    have hmap : MapsTo (fun s ↦ 2 * c₀ - s) (Ioo a b) (Ioo a b) := by
      intro s hs
      rw [mem_Ioo] at hs ⊢
      constructor <;> linarith [hc₀_def]
    have hg_an : AnalyticOnNhd ℝ g (Ioo a b) := fun s hs ↦
      (hf (2 * c₀ - s) (hmap hs)).comp (analyticAt_const.sub analyticAt_id)
    have hg_nonneg : ∀ s ∈ Ioo a b, 0 ≤ g s := fun s hs ↦ hf_nonneg _ (hmap hs)
    have hg_nzero : ∀ s ∈ Ioo a b, ¬ ∀ᶠ u in 𝓝 s, g u = 0 := by
      intro s hs hloc
      apply hf_nzero (2 * c₀ - s) (hmap hs)
      have hcont_ref : Continuous fun u : ℝ ↦ 2 * c₀ - u := continuous_const.sub continuous_id
      have hinv : Tendsto (fun u : ℝ ↦ 2 * c₀ - u) (𝓝 (2 * c₀ - s)) (𝓝 s) := by
        simpa [sub_sub_cancel] using hcont_ref.tendsto (2 * c₀ - s)
      filter_upwards [hinv hloc] with u hu
      simpa [g, sub_sub_cancel] using hu
    let r₀' : ℝ → ℝ := fun s ↦ r₀ (2 * c₀ - s)
    have hr₀'_an : AnalyticOnNhd ℝ r₀' (Ioo (c₀ - δ₀) (c₀ + δ₀)) := fun s hs ↦
      (hr₀_an (2 * c₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp
        (analyticAt_const.sub analyticAt_id)
    have hr₀'_sq : ∀ s ∈ Ioo (c₀ - δ₀) (c₀ + δ₀), r₀' s ^ 2 = g s := fun s hs ↦
      hr₀_sq (2 * c₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨Rleft', hRleft'_an, hRleft'_eq₀, hRleft'_sq⟩ :=
      exists_right_analytic_sqrt hc₀ hδ₀ hsub₀ hg_an hg_nonneg hg_nzero hr₀'_an hr₀'_sq
    let Rleft : ℝ → ℝ := fun s ↦ Rleft' (2 * c₀ - s)
    have hRleft_an : AnalyticOnNhd ℝ Rleft (Ioo a (c₀ + δ₀)) := by
      intro s hs
      have hs' : 2 * c₀ - s ∈ Ioo (c₀ - δ₀) b := by
        rw [mem_Ioo] at hs ⊢
        constructor <;> linarith [hc₀_def]
      exact (hRleft'_an (2 * c₀ - s) hs').comp (analyticAt_const.sub analyticAt_id)
    have hRleft_eq₀ : EqOn Rleft r₀ (Ioo (c₀ - δ₀) (c₀ + δ₀)) := by
      intro s hs
      have hs' : 2 * c₀ - s ∈ Ioo (c₀ - δ₀) (c₀ + δ₀) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [Rleft]
      rw [hRleft'_eq₀ hs']
      simp [r₀']
    have hRleft_sq : ∀ s ∈ Ioo a (c₀ + δ₀), Rleft s ^ 2 = f s := by
      intro s hs
      have hs' : 2 * c₀ - s ∈ Ioo (c₀ - δ₀) b := by
        rw [mem_Ioo] at hs ⊢
        constructor <;> linarith [hc₀_def]
      simp only [Rleft]
      rw [hRleft'_sq (2 * c₀ - s) hs']
      simp [g]
    let R : ℝ → ℝ := fun s ↦ if s < c₀ + δ₀ then Rleft s else Rright s
    refine ⟨R, ?_, ?_⟩
    · intro s hs
      rcases lt_trichotomy s (c₀ + δ₀) with hlt | rfl | hgt
      · refine (hRleft_an s ⟨hs.1, hlt⟩).congr ?_
        filter_upwards [Iio_mem_nhds hlt] with u hu
        dsimp only [R]
        exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot).symm
      · have hs_r : c₀ + δ₀ ∈ Ioo (c₀ - δ₀) b := ⟨by linarith, hs.2⟩
        refine (hRright_an (c₀ + δ₀) hs_r).congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds hs_r] with u hu2
        dsimp only [R]
        by_cases hlt' : u < c₀ + δ₀
        · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt' hnot]
          have hu₀ : u ∈ Ioo (c₀ - δ₀) (c₀ + δ₀) := ⟨hu2.1, hlt'⟩
          rw [hRleft_eq₀ hu₀, hRright_eq₀ hu₀]
        · exact (ite_eq_right_iff.mpr fun hlt2 ↦ absurd hlt2 hlt').symm
      · refine (hRright_an s ⟨by linarith, hs.2⟩).congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        dsimp only [R]
        exact (ite_eq_right_iff.mpr fun hlt2 ↦ absurd hlt2 (not_lt.mpr hu.le)).symm
    · intro s hs
      dsimp only [R]
      by_cases hlt : s < c₀ + δ₀
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
        exact hRleft_sq s ⟨hs.1, hlt⟩
      · rw [ite_eq_right_iff.mpr fun hlt2 ↦ absurd hlt2 hlt]
        exact hRright_sq s ⟨by linarith, hs.2⟩

end Papers.arxiv_2204_11347

end

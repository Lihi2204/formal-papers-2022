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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ScatteringDispersionEstimates.OscillatoryPhase
import PaperLib.Analysis.ScatteringDispersionEstimates.VanDerCorput
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2204_11347.ThreeTermPhaseRoots

/-!
# Three-Term Nonisotropic Oscillatory Integral Estimate

This file formalizes Lemma `\ref{int osc}` from Section 3 of Godoy and Rocha
(`arXiv:2204.11347`): for $\alpha_1, \alpha_2 > 0$ with $\alpha_1 \neq \alpha_2$ and
$m \ge 3(\alpha_1 + \alpha_2)$,
$$
  \left| \int_0^1 e^{-i(A_1 t^{\alpha_1} + A_2 t^{\alpha_2} + A_3 t^m)} \,
    t^{\alpha_1 + \alpha_2 - 1} \, dt \right| \le C |A_3|^{-(\alpha_1 + \alpha_2)/m}
$$
with a positive constant $C$ independent of $A_1, A_2, A_3 \in \mathbb{R}$ ($A_3 \neq 0$).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter
open scoped Topology

private lemma const_sign_of_continuousOn_ne_zero {g : ℝ → ℝ} {u v mid : ℝ}
    (huv : u < v) (hcont : ContinuousOn g (Icc u v)) (hmid : mid ∈ Ioo u v)
    (hne : ∀ x ∈ Ioo u v, g x ≠ 0) :
    (∀ x ∈ Icc u v, 0 ≤ g x) ∨ (∀ x ∈ Icc u v, g x ≤ 0) := by
  have hnhds : ∀ x ∈ Icc u v, Filter.NeBot (𝓝[Ioo u v] x) := fun _ _ ↦
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo huv.ne])
  rcases lt_or_gt_of_ne (hne mid hmid) with hneg | hpos
  · right
    have hIoo : ∀ x ∈ Ioo u v, g x ≤ 0 := by
      intro x hx
      by_contra hgt
      push Not at hgt
      rcases lt_trichotomy x mid with hxm | rfl | hmx
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxm.le
          (hcont.mono (Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hneg.le, hgt.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
      · linarith
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hmx.le
          (hcont.mono (Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hneg.le, hgt.le⟩
        exact hne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    intro x hx
    have := hnhds x hx
    exact le_of_tendsto ((hcont x hx).mono Ioo_subset_Icc_self).tendsto
      (eventually_nhdsWithin_of_forall fun y hy ↦ hIoo y hy)
  · left
    have hIoo : ∀ x ∈ Ioo u v, 0 ≤ g x := by
      intro x hx
      by_contra hlt
      push Not at hlt
      rcases lt_trichotomy x mid with hxm | rfl | hmx
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxm.le
          (hcont.mono (Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hlt.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
      · linarith
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hmx.le
          (hcont.mono (Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hlt.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    intro x hx
    have := hnhds x hx
    exact ge_of_tendsto ((hcont x hx).mono Ioo_subset_Icc_self).tendsto
      (eventually_nhdsWithin_of_forall fun y hy ↦ hIoo y hy)

private lemma norm_integral_cexp_three_rpow_Icc_one_le
    {γ₁ γ₂ γ₃ : ℝ} (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ < 1)
    (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ < 1) (hγ₁₂ : γ₁ ≠ γ₂) (hγ₃ : 3 ≤ γ₃)
    {c : Fin 3 → ℝ}
    (hc1 : c 0 * fall 1 γ₁ + c 1 * fall 2 γ₁ + c 2 * fall 3 γ₁ = 0)
    (hc2 : c 0 * fall 1 γ₂ + c 1 * fall 2 γ₂ + c 2 * fall 3 γ₂ = 0)
    (hc3 : c 0 * fall 1 γ₃ + c 1 * fall 2 γ₃ + c 2 * fall 3 γ₃ = 1)
    (a b ε B : ℝ) (hε : |ε| = 1) (hB : 1 < B) :
    ‖∫ τ in (1 : ℝ)..B,
      Complex.exp (-((a * τ ^ γ₁ + b * τ ^ γ₂ + ε * τ ^ γ₃ : ℝ) : ℂ) * Complex.I)‖ ≤
      22 * max
        (if c 0 = 0 then 0 else 2 * (1 / (3 * |c 0|)) ^ (-(1 / (1 : ℝ))))
        (max
          (if c 1 = 0 then 0 else 8 * (1 / (3 * |c 1|)) ^ (-(1 / (2 : ℝ))))
          (if c 2 = 0 then 0 else 16 * (1 / (3 * |c 2|)) ^ (-(1 / (3 : ℝ))))) := by
  classical
  let Φ : ℝ → ℝ := fun τ ↦ a * τ ^ γ₁ + b * τ ^ γ₂ + ε * τ ^ γ₃
  have hγ₁₃ : γ₁ ≠ γ₃ := by linarith
  have hγ₂₃ : γ₂ ≠ γ₃ := by linarith
  have hΦ_cd : ∀ {τ : ℝ}, 0 < τ → ContDiffAt ℝ 3 Φ τ := fun hτ ↦
    (iteratedDeriv_three_rpow_Ioi a b ε γ₁ γ₂ γ₃ hτ).1
  have hΦ_dj : ∀ (j : ℕ), 1 ≤ j → j ≤ 3 → ∀ {τ : ℝ}, 0 < τ →
      iteratedDeriv j Φ τ =
        (a * fall j γ₁) * τ ^ (γ₁ - j) + (b * fall j γ₂) * τ ^ (γ₂ - j) +
          (ε * fall j γ₃) * τ ^ (γ₃ - j) := fun j hj1 hj3 {τ} hτ ↦
    (iteratedDeriv_three_rpow_Ioi a b ε γ₁ γ₂ γ₃ (x := τ) hτ).2 j hj1 hj3
  have hlower_sum : ∀ {τ : ℝ}, 1 ≤ τ →
      1 ≤ |c 0| * |iteratedDeriv 1 Φ τ| + |c 1| * |iteratedDeriv 2 Φ τ| +
        |c 2| * |iteratedDeriv 3 Φ τ| := by
    intro τ hτ1
    have hτ : 0 < τ := zero_lt_one.trans_le hτ1
    have hpow_eq : ∀ (r : ℝ) (j : ℕ), τ ^ (j : ℝ) * τ ^ (r - j) = τ ^ r := by
      intro r j
      rw [← Real.rpow_add hτ]
      ring_nf
    have hlin : c 0 * (τ ^ (1 : ℝ) * iteratedDeriv 1 Φ τ) +
        c 1 * (τ ^ (2 : ℝ) * iteratedDeriv 2 Φ τ) +
        c 2 * (τ ^ (3 : ℝ) * iteratedDeriv 3 Φ τ) = ε * τ ^ γ₃ := by
      rw [hΦ_dj 1 le_rfl (by decide) hτ, hΦ_dj 2 (by decide) (by decide) hτ,
        hΦ_dj 3 (by decide) le_rfl hτ]
      have h1_1 := hpow_eq γ₁ 1; have h2_1 := hpow_eq γ₂ 1; have h3_1 := hpow_eq γ₃ 1
      have h1_2 := hpow_eq γ₁ 2; have h2_2 := hpow_eq γ₂ 2; have h3_2 := hpow_eq γ₃ 2
      have h1_3 := hpow_eq γ₁ 3; have h2_3 := hpow_eq γ₂ 3; have h3_3 := hpow_eq γ₃ 3
      simp only [Nat.cast_one, Nat.cast_ofNat, Real.rpow_one] at h1_1 h2_1 h3_1 h1_2 h2_2 h3_2
      simp only [Nat.cast_one, Nat.cast_ofNat, Real.rpow_one] at h1_3 h2_3 h3_3 ⊢
      linear_combination
        c 0 * a * fall 1 γ₁ * h1_1 + c 0 * b * fall 1 γ₂ * h2_1 +
        c 0 * ε * fall 1 γ₃ * h3_1 + c 1 * a * fall 2 γ₁ * h1_2 +
        c 1 * b * fall 2 γ₂ * h2_2 + c 1 * ε * fall 2 γ₃ * h3_2 +
        c 2 * a * fall 3 γ₁ * h1_3 + c 2 * b * fall 3 γ₂ * h2_3 +
        c 2 * ε * fall 3 γ₃ * h3_3 +
        a * τ ^ γ₁ * hc1 + b * τ ^ γ₂ * hc2 + ε * τ ^ γ₃ * hc3
    have hj_le : ∀ j : ℕ, j ≤ 3 → τ ^ (j : ℝ) ≤ τ ^ γ₃ := fun j hj ↦
      Real.rpow_le_rpow_of_exponent_le hτ1 ((Nat.cast_le.mpr hj).trans hγ₃)
    have htri : τ ^ γ₃ ≤
        |c 0| * τ ^ (1 : ℝ) * |iteratedDeriv 1 Φ τ| +
        |c 1| * τ ^ (2 : ℝ) * |iteratedDeriv 2 Φ τ| +
        |c 2| * τ ^ (3 : ℝ) * |iteratedDeriv 3 Φ τ| := by
      calc
        τ ^ γ₃ = |ε * τ ^ γ₃| := by
          rw [abs_mul, hε, one_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
        _ = |c 0 * (τ ^ (1 : ℝ) * iteratedDeriv 1 Φ τ) +
              c 1 * (τ ^ (2 : ℝ) * iteratedDeriv 2 Φ τ) +
              c 2 * (τ ^ (3 : ℝ) * iteratedDeriv 3 Φ τ)| := by rw [hlin]
        _ ≤ |c 0 * (τ ^ (1 : ℝ) * iteratedDeriv 1 Φ τ) +
              c 1 * (τ ^ (2 : ℝ) * iteratedDeriv 2 Φ τ)| +
              |c 2 * (τ ^ (3 : ℝ) * iteratedDeriv 3 Φ τ)| := abs_add_le _ _
        _ ≤ |c 0 * (τ ^ (1 : ℝ) * iteratedDeriv 1 Φ τ)| +
              |c 1 * (τ ^ (2 : ℝ) * iteratedDeriv 2 Φ τ)| +
              |c 2 * (τ ^ (3 : ℝ) * iteratedDeriv 3 Φ τ)| := by gcongr; exact abs_add_le _ _
        _ = |c 0| * τ ^ (1 : ℝ) * |iteratedDeriv 1 Φ τ| +
              |c 1| * τ ^ (2 : ℝ) * |iteratedDeriv 2 Φ τ| +
              |c 2| * τ ^ (3 : ℝ) * |iteratedDeriv 3 Φ τ| := by
            simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _), mul_assoc]
    have h1_le := hj_le 1 (by decide)
    have h2_le := hj_le 2 (by decide)
    have h3_le := hj_le 3 (by decide)
    simp only [Nat.cast_one, Nat.cast_ofNat, Real.rpow_one] at h1_le h2_le h3_le
    have hp0 : |c 0| * τ * |iteratedDeriv 1 Φ τ| ≤ |c 0| * τ ^ γ₃ * |iteratedDeriv 1 Φ τ| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le (abs_nonneg _)) (abs_nonneg _)
    have hp1 : |c 1| * τ ^ (2 : ℝ) * |iteratedDeriv 2 Φ τ| ≤
        |c 1| * τ ^ γ₃ * |iteratedDeriv 2 Φ τ| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_le (abs_nonneg _)) (abs_nonneg _)
    have hp2 : |c 2| * τ ^ (3 : ℝ) * |iteratedDeriv 3 Φ τ| ≤
        |c 2| * τ ^ γ₃ * |iteratedDeriv 3 Φ τ| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3_le (abs_nonneg _)) (abs_nonneg _)
    rw [Real.rpow_one] at htri
    have hdist :
        |c 0| * τ ^ γ₃ * |iteratedDeriv 1 Φ τ| + |c 1| * τ ^ γ₃ * |iteratedDeriv 2 Φ τ| +
          |c 2| * τ ^ γ₃ * |iteratedDeriv 3 Φ τ| =
        τ ^ γ₃ * (|c 0| * |iteratedDeriv 1 Φ τ| + |c 1| * |iteratedDeriv 2 Φ τ| +
          |c 2| * |iteratedDeriv 3 Φ τ|) := by ring
    have hsum_τγ₃ : τ ^ γ₃ ≤
        τ ^ γ₃ * (|c 0| * |iteratedDeriv 1 Φ τ| + |c 1| * |iteratedDeriv 2 Φ τ| +
          |c 2| * |iteratedDeriv 3 Φ τ|) := by
      linarith [htri, hp0, hp1, hp2, hdist]
    by_contra hlt1
    push Not at hlt1
    have hstrict := mul_lt_mul_of_pos_left hlt1 (Real.rpow_pos_of_pos hτ γ₃)
    rw [mul_one] at hstrict
    exact not_lt_of_ge hsum_τγ₃ hstrict
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hε; norm_num at hε
  have hroots12 : ∀ (j : ℕ), 1 ≤ j → j ≤ 2 → ∀ y : ℝ, ∃ S : Finset ℝ,
      S.card ≤ 3 ∧ (∀ x ∈ S, x ∈ Ioo (1 : ℝ) B) ∧
      ∀ x ∈ Ioo (1 : ℝ) B, iteratedDeriv j Φ x - y = 0 → x ∈ S := by
    intro j hj1 hj2 y
    have hfall3_ne : fall j γ₃ ≠ 0 := by
      interval_cases j <;> simp only [fall_one, fall_two]
      · linarith
      · exact mul_ne_zero (by linarith) (by linarith)
    have hCj : ε * fall j γ₃ ≠ 0 := mul_ne_zero hε_ne hfall3_ne
    have hj_ge1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj_le2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj2
    have hncj : ¬ ∀ x : ℝ, 0 < x →
        (a * fall j γ₁) * x ^ (γ₁ - j) + (b * fall j γ₂) * x ^ (γ₂ - j) +
          (ε * fall j γ₃) * x ^ (γ₃ - j) = ε * fall j γ₃ :=
      not_forall_three_rpow_eq_const
        (by linarith [hj_ge1]) (by linarith [hj_ge1]) (by linarith [hj_le2]) hCj
    obtain ⟨S, hSc, hSsub, hSm⟩ := exists_finset_roots_le_three_of_no_four
      (f := fun x ↦ (a * fall j γ₁) * x ^ (γ₁ - j) + (b * fall j γ₂) * x ^ (γ₂ - j) +
        (ε * fall j γ₃) * x ^ (γ₃ - j) - y) (a := 1) (b := B)
      (roots_three_rpow_eq_const_le_three
        (A := a * fall j γ₁) (B := b * fall j γ₂) hγ₁0 hγ₁1 hγ₂0 hγ₂1 hγ₁₂ hγ₃ hCj
        hj1 (hj2.trans (by decide)) hncj y)
    refine ⟨S, hSc, hSsub, fun x hx hfx ↦ hSm x hx (zero_lt_one.trans hx.1) ?_⟩
    rw [← hΦ_dj j hj1 (hj2.trans (by decide)) (zero_lt_one.trans hx.1)]
    exact hfx
  have hroots3 : ∀ y : ℝ, ∃ S : Finset ℝ,
      S.card ≤ 3 ∧ (∀ x ∈ S, x ∈ Ioo (1 : ℝ) B) ∧
      ∀ x ∈ Ioo (1 : ℝ) B, (¬ ∀ z : ℝ, 0 < z → iteratedDeriv 3 Φ z = ε * fall 3 γ₃) →
        iteratedDeriv 3 Φ x - y = 0 → x ∈ S := by
    intro y
    have hC3 : ε * fall 3 γ₃ ≠ 0 := by
      simp only [fall_three]
      exact mul_ne_zero hε_ne
        (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
    by_cases hconst3 : ∀ z : ℝ, 0 < z → iteratedDeriv 3 Φ z = ε * fall 3 γ₃
    · exact ⟨∅, by simp, by simp, fun _ _ hnc _ ↦ False.elim (hnc hconst3)⟩
    · have hnc3 : ¬ ∀ x : ℝ, 0 < x →
          (a * fall 3 γ₁) * x ^ (γ₁ - (3 : ℕ)) + (b * fall 3 γ₂) * x ^ (γ₂ - (3 : ℕ)) +
            (ε * fall 3 γ₃) * x ^ (γ₃ - (3 : ℕ)) = ε * fall 3 γ₃ := fun hall ↦
        hconst3 fun z hz ↦ (hΦ_dj 3 (by decide) le_rfl hz).trans (hall z hz)
      obtain ⟨S, hSc, hSsub, hSm⟩ := exists_finset_roots_le_three_of_no_four
        (f := fun x ↦ (a * fall 3 γ₁) * x ^ (γ₁ - (3 : ℕ)) + (b * fall 3 γ₂) * x ^ (γ₂ - (3 : ℕ)) +
          (ε * fall 3 γ₃) * x ^ (γ₃ - (3 : ℕ)) - y) (a := 1) (b := B)
        (roots_three_rpow_eq_const_le_three
          (A := a * fall 3 γ₁) (B := b * fall 3 γ₂) hγ₁0 hγ₁1 hγ₂0 hγ₂1 hγ₁₂ hγ₃ hC3
          (by decide : 1 ≤ 3) le_rfl hnc3 y)
      refine ⟨S, hSc, hSsub, fun x hx _ hfx ↦ hSm x hx (zero_lt_one.trans hx.1) ?_⟩
      rw [← hΦ_dj 3 (by decide) le_rfl (zero_lt_one.trans hx.1)]
      exact hfx
  let lam0 : ℝ := 1 / (3 * |c 0|)
  let lam1 : ℝ := 1 / (3 * |c 1|)
  let lam2 : ℝ := 1 / (3 * |c 2|)
  obtain ⟨S1p, hS1p_c, hS1p_s, hS1p_m⟩ := hroots12 1 le_rfl (by decide) lam0
  obtain ⟨S1n, hS1n_c, hS1n_s, hS1n_m⟩ := hroots12 1 le_rfl (by decide) (-lam0)
  obtain ⟨S1z, hS1z_c, hS1z_s, hS1z_m⟩ := hroots12 2 (by decide) le_rfl 0
  obtain ⟨S2p, hS2p_c, hS2p_s, hS2p_m⟩ := hroots12 2 (by decide) le_rfl lam1
  obtain ⟨S2n, hS2n_c, hS2n_s, hS2n_m⟩ := hroots12 2 (by decide) le_rfl (-lam1)
  obtain ⟨S3p, hS3p_c, hS3p_s, hS3p_m⟩ := hroots3 lam2
  obtain ⟨S3n, hS3n_c, hS3n_s, hS3n_m⟩ := hroots3 (-lam2)
  let R_all : Finset ℝ := S1p ∪ S1n ∪ S1z ∪ S2p ∪ S2n ∪ S3p ∪ S3n
  let P : Finset ℝ := insert 1 (insert B R_all)
  have hR_card : R_all.card ≤ 21 := by
    have h1 := Finset.card_union_le (S1p ∪ S1n ∪ S1z ∪ S2p ∪ S2n ∪ S3p) S3n
    have h2 := Finset.card_union_le (S1p ∪ S1n ∪ S1z ∪ S2p ∪ S2n) S3p
    have h3 := Finset.card_union_le (S1p ∪ S1n ∪ S1z ∪ S2p) S2n
    have h4 := Finset.card_union_le (S1p ∪ S1n ∪ S1z) S2p
    have h5 := Finset.card_union_le (S1p ∪ S1n) S1z
    have h6 := Finset.card_union_le S1p S1n
    dsimp only [R_all]
    linarith
  have hP_card : P.card ≤ 23 := by
    have h1 := Finset.card_insert_le 1 (insert B R_all)
    have h2 := Finset.card_insert_le B R_all
    dsimp only [P]
    linarith
  have hP_mem : ∀ x ∈ P, x ∈ Icc (1 : ℝ) B := by
    intro x hx
    simp only [P, R_all, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | rfl | ((((((h | h) | h) | h) | h) | h) | h)
    · exact ⟨le_rfl, hB.le⟩
    · exact ⟨hB.le, le_rfl⟩
    · exact Ioo_subset_Icc_self (hS1p_s x h)
    · exact Ioo_subset_Icc_self (hS1n_s x h)
    · exact Ioo_subset_Icc_self (hS1z_s x h)
    · exact Ioo_subset_Icc_self (hS2p_s x h)
    · exact Ioo_subset_Icc_self (hS2n_s x h)
    · exact Ioo_subset_Icc_self (hS3p_s x h)
    · exact Ioo_subset_Icc_self (hS3n_s x h)
  have h1_mem : (1 : ℝ) ∈ P := Finset.mem_insert_self 1 _
  have hB_mem : B ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self B _)
  have hP_ge2 : 2 ≤ P.card := by
    have hsub : ({1, B} : Finset ℝ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1_mem
      · exact hB_mem
    have hcard2 : ({1, B} : Finset ℝ).card = 2 := Finset.card_pair hB.ne
    linarith [Finset.card_le_card hsub]
  have : NeZero P.card := ⟨by omega⟩
  let emb := P.orderEmbOfFin rfl
  let pt : ℕ → ℝ := fun i ↦ if hi : i < P.card then emb ⟨i, hi⟩ else B
  let N : ℕ := P.card - 1
  have hN_add : N + 1 = P.card := Nat.sub_add_cancel (by omega)
  have hpt_zero : pt 0 = 1 := by
    have h0 : 0 < P.card := by omega
    simp only [pt, h0, ↓reduceDIte]
    refine le_antisymm ?_ (hP_mem _ (Finset.orderEmbOfFin_mem P rfl _)).1
    obtain ⟨idx, hidx⟩ := (by simpa [emb, Finset.range_orderEmbOfFin] using h1_mem :
      (1 : ℝ) ∈ Set.range emb)
    simpa [hidx] using emb.monotone (Fin.zero_le idx)
  have hpt_N : pt N = B := by
    have hN : N < P.card := by omega
    simp only [pt, hN, ↓reduceDIte]
    refine le_antisymm (hP_mem _ (Finset.orderEmbOfFin_mem P rfl _)).2 ?_
    obtain ⟨idx, hidx⟩ := (by simpa [emb, Finset.range_orderEmbOfFin] using hB_mem :
      B ∈ Set.range emb)
    have hle : emb idx ≤ emb ⟨N, hN⟩ := emb.monotone (by change idx.1 ≤ N; have := idx.2; omega)
    simpa [hidx] using hle
  have hpt_lt : ∀ i < N, pt i < pt (i + 1) := by
    intro i hi
    have hi1 : i < P.card := by omega
    have hi2 : i + 1 < P.card := by omega
    simp only [pt, hi1, hi2, ↓reduceDIte]
    exact emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  have hpt_not_mem : ∀ i < N, ∀ x ∈ Ioo (pt i) (pt (i + 1)), x ∉ P := by
    intro i hi x hx hxP
    have hi1 : i < P.card := by omega
    have hi2 : i + 1 < P.card := by omega
    obtain ⟨idx, hx_eq⟩ := (by simpa [emb, Finset.range_orderEmbOfFin] using hxP :
      x ∈ Set.range emb)
    have hpt1 : pt i = emb ⟨i, hi1⟩ := by simp only [pt, hi1, ↓reduceDIte]
    have hpt2 : pt (i + 1) = emb ⟨i + 1, hi2⟩ := by simp only [pt, hi2, ↓reduceDIte]
    have hlt1 : i < idx.1 :=
      Fin.mk_lt_mk.mp (emb.strictMono.lt_iff_lt.mp (by rw [← hpt1, hx_eq]; exact hx.1))
    have hlt2 : idx.1 < i + 1 :=
      Fin.mk_lt_mk.mp (emb.strictMono.lt_iff_lt.mp (by rw [← hpt2, hx_eq]; exact hx.2))
    omega
  let E : ℝ → ℂ := fun τ ↦
    Complex.exp (-((a * τ ^ γ₁ + b * τ ^ γ₂ + ε * τ ^ γ₃ : ℝ) : ℂ) * Complex.I)
  have hΦ_contOn : ContDiffOn ℝ 3 Φ (Icc 1 B) :=
    fun x hx ↦ (hΦ_cd (zero_lt_one.trans_le hx.1)).contDiffWithinAt
  have hE_contOn : ContinuousOn E (Icc 1 B) := by
    have hfn : E = fun τ : ℝ ↦ Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I) := rfl
    rw [hfn]
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hΦ_contOn.continuousOn).neg.mul
        continuousOn_const)
  have hpt_mem_Icc : ∀ i ≤ N, pt i ∈ Icc (1 : ℝ) B := by
    intro i hi
    have hi1 : i < P.card := by omega
    simp only [pt, hi1, ↓reduceDIte]
    exact hP_mem _ (Finset.orderEmbOfFin_mem P rfl _)
  have hint_pt : ∀ i < N, IntervalIntegrable E volume (pt i) (pt (i + 1)) := fun i hi ↦
    (hE_contOn.mono (Icc_subset_Icc (hpt_mem_Icc i (Nat.le_of_succ_le hi)).1
      (hpt_mem_Icc (i + 1) hi).2)).intervalIntegrable_of_Icc (hpt_lt i hi).le
  have hsum_eq : ∫ τ in (1 : ℝ)..B, E τ = ∑ i ∈ Finset.range N, ∫ τ in pt i..pt (i + 1), E τ := by
    rw [← hpt_zero, ← hpt_N]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_pt).symm
  let M_bound : ℝ := max
    (if c 0 = 0 then 0 else 2 * (1 / (3 * |c 0|)) ^ (-(1 / (1 : ℝ))))
    (max
      (if c 1 = 0 then 0 else 8 * (1 / (3 * |c 1|)) ^ (-(1 / (2 : ℝ))))
      (if c 2 = 0 then 0 else 16 * (1 / (3 * |c 2|)) ^ (-(1 / (3 : ℝ)))))
  have hM_nonneg : 0 ≤ M_bound := by
    dsimp only [M_bound]
    refine le_trans ?_ (le_max_left _ _)
    split_ifs with hc0
    · exact le_rfl
    · positivity
  have hcont_dj : ∀ (j : ℕ), 1 ≤ j → j ≤ 3 → ContinuousOn (iteratedDeriv j Φ) (Icc 1 B) := by
    intro j hj1 hj3
    refine ContinuousOn.congr ?_ (fun x hx ↦ hΦ_dj j hj1 hj3 (zero_lt_one.trans_le hx.1))
    intro x hx
    have hx_ne : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
    exact (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx_ne))).add
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx_ne)))).add
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx_ne)))).continuousWithinAt
  have hpiece : ∀ i ∈ Finset.range N, ‖∫ τ in pt i..pt (i + 1), E τ‖ ≤ M_bound := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    let u : ℝ := pt i
    let v : ℝ := pt (i + 1)
    have huv : u < v := hpt_lt i hiN
    have hu1 : 1 ≤ u := (hpt_mem_Icc i (Nat.le_of_succ_le hiN)).1
    have hvB : v ≤ B := (hpt_mem_Icc (i + 1) hiN).2
    have hsub_Icc : Icc u v ⊆ Icc 1 B := Icc_subset_Icc hu1 hvB
    have hsub_Ioo : Ioo u v ⊆ Ioo 1 B :=
      fun x hx ↦ ⟨lt_of_le_of_lt hu1 hx.1, lt_of_lt_of_le hx.2 hvB⟩
    have hnoP : ∀ x ∈ Ioo u v, x ∉ P := hpt_not_mem i hiN
    let mid : ℝ := (u + v) / 2
    have hmid_Ioo : mid ∈ Ioo u v := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hsum_mid := hlower_sum (hsub_Ioo hmid_Ioo).1.le
    have hE_rewrite : (fun τ : ℝ ↦ E τ) = fun τ : ℝ ↦
        Complex.exp ((((-1 : ℝ) * Φ τ : ℝ) : ℂ) * Complex.I) • (1 : ℂ) := by
      ext τ; dsimp only [E, Φ]; simp only [smul_eq_mul, mul_one]; push_cast; ring_nf
    rw [hE_rewrite]
    change ‖oscillatoryIntervalIntegral Φ (fun _ ↦ (1 : ℂ)) (-1) u v‖ ≤ M_bound
    have hcd_Φ_uv : ContDiffOn ℝ 3 Φ (Icc u v) := hΦ_contOn.mono hsub_Icc
    by_cases hcase0 : 1 / 3 ≤ |c 0| * |iteratedDeriv 1 Φ mid|
    · have hc0_ne : c 0 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hcase0; linarith
      have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; positivity
      have hmid0 : lam0 ≤ |iteratedDeriv 1 Φ mid| := by
        dsimp only [lam0]; rw [div_le_iff₀ (by positivity)]; linarith
      have hge0 := abs_ge_of_continuousOn_Icc_of_no_eq huv
        ((hcont_dj 1 le_rfl (by decide)).mono hsub_Icc) hmid_Ioo hlam0_pos hmid0 fun z hz ↦
          ⟨fun hp ↦ hnoP z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (hS1p_m z (hsub_Ioo hz) (sub_eq_zero.mpr hp)))))))))),
           fun hn ↦ hnoP z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (hS1n_m z (hsub_Ioo hz) (sub_eq_zero.mpr hn))))))))))⟩
      have hΦ_d1 : ∀ x ∈ Icc u v, HasDerivAt Φ (iteratedDeriv 1 Φ x) x := by
        intro x hx
        have hcd1 : ContDiffAt ℝ 1 Φ x :=
          (hΦ_cd (zero_lt_one.trans_le (hsub_Icc hx).1)).of_le (by norm_num)
        rw [iteratedDeriv_one]
        exact (hcd1.differentiableAt one_ne_zero).hasDerivAt
      have hΦ_d2 : ∀ x ∈ Icc u v, HasDerivAt (iteratedDeriv 1 Φ) (iteratedDeriv 2 Φ x) x := by
        intro x hx
        have hcd_x : ContDiffAt ℝ (1 + 1) Φ x :=
          (hΦ_cd (zero_lt_one.trans_le (hsub_Icc hx).1)).of_le (by norm_num)
        have hd_at : HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
            ((hcd_x.fderiv_right_succ).differentiableAt one_ne_zero)).hasDerivAt
        rw [show iteratedDeriv 1 Φ = deriv Φ from iteratedDeriv_one,
          iteratedDeriv_succ, iteratedDeriv_one]
        exact hd_at
      have hcont_dd : ContinuousOn (iteratedDeriv 2 Φ) (Icc u v) :=
        (hcont_dj 2 (by decide) (by decide)).mono hsub_Icc
      have hmono0 : (∀ x ∈ Icc u v, 0 ≤ iteratedDeriv 2 Φ x) ∨
          (∀ x ∈ Icc u v, iteratedDeriv 2 Φ x ≤ 0) :=
        const_sign_of_continuousOn_ne_zero huv hcont_dd hmid_Ioo fun x hx h0 ↦
          hnoP x hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _
                (hS1z_m x (hsub_Ioo hx) (sub_eq_zero.mpr h0)))))))))
      have hvdc := norm_oscillatoryIntervalIntegral_one_le_of_deriv_ge huv.le
        (by norm_num : (-1 : ℝ) ≠ 0) hlam0_pos hΦ_d1 hΦ_d2
        (hcont_dd.intervalIntegrable_of_Icc huv.le) hge0 hmono0
      refine hvdc.trans (le_trans ?_ (le_max_left _ _))
      split_ifs with h0
      · exact absurd h0 hc0_ne
      · dsimp only [lam0]
        rw [abs_neg, abs_one, one_mul, div_eq_mul_inv, show (-(1 / (1 : ℝ))) = -1 by norm_num,
          Real.rpow_neg_one]
    · by_cases hcase1 : 1 / 3 ≤ |c 1| * |iteratedDeriv 2 Φ mid|
      · have hc1_ne : c 1 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hcase1; linarith
        have hlam1_pos : 0 < lam1 := by dsimp only [lam1]; positivity
        have hmid1 : lam1 ≤ |iteratedDeriv 2 Φ mid| := by
          dsimp only [lam1]; rw [div_le_iff₀ (by positivity)]; linarith
        have hge1 := abs_ge_of_continuousOn_Icc_of_no_eq huv
          ((hcont_dj 2 (by decide) (by decide)).mono hsub_Icc) hmid_Ioo hlam1_pos hmid1 fun z hz ↦
            ⟨fun hp ↦ hnoP z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (hS2p_m z (hsub_Ioo hz) (sub_eq_zero.mpr hp)))))))),
             fun hn ↦ hnoP z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (hS2n_m z (hsub_Ioo hz) (sub_eq_zero.mpr hn)))))))⟩
        have hs_uv : UniqueDiffOn ℝ (Icc u v) := uniqueDiffOn_Icc huv
        have hcurv1 : ∀ x ∈ Icc u v, lam1 ≤ |iteratedDerivWithin 2 Φ (Icc u v) x| := by
          intro x hx
          rw [iteratedDerivWithin_eq_iteratedDeriv hs_uv
            ((hΦ_cd (zero_lt_one.trans_le (hsub_Icc hx).1)).of_le (by norm_num)) hx]
          exact hge1 x hx
        have hvdc := norm_oscillatoryIntervalIntegral_one_le_of_iteratedDerivWithin_ge
          huv (by decide) (by norm_num : (-1 : ℝ) ≠ 0) hlam1_pos
          (hcd_Φ_uv.of_le (by norm_num)) hcurv1
        refine hvdc.trans (le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _)))
        split_ifs with h1
        · exact absurd h1 hc1_ne
        · dsimp only [lam1]; norm_num
      · have hcase2 : 1 / 3 ≤ |c 2| * |iteratedDeriv 3 Φ mid| := by linarith
        have hc2_ne : c 2 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hcase2; linarith
        have hlam2_pos : 0 < lam2 := by dsimp only [lam2]; positivity
        have hmid2 : lam2 ≤ |iteratedDeriv 3 Φ mid| := by
          dsimp only [lam2]; rw [div_le_iff₀ (by positivity)]; linarith
        have hge2 : ∀ x ∈ Icc u v, lam2 ≤ |iteratedDeriv 3 Φ x| := by
          by_cases hconst3 : ∀ z : ℝ, 0 < z → iteratedDeriv 3 Φ z = ε * fall 3 γ₃
          · intro x hx
            rw [hconst3 x (zero_lt_one.trans_le (hsub_Icc hx).1)]
            rw [hconst3 mid (zero_lt_one.trans (hsub_Ioo hmid_Ioo).1)] at hmid2
            exact hmid2
          · exact abs_ge_of_continuousOn_Icc_of_no_eq huv
              ((hcont_dj 3 (by decide) le_rfl).mono hsub_Icc) hmid_Ioo hlam2_pos hmid2 fun z hz ↦
                ⟨fun hp ↦ hnoP z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_union_right _
                    (hS3p_m z (hsub_Ioo hz) hconst3 (sub_eq_zero.mpr hp)))))),
                 fun hn ↦ hnoP z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_union_right _
                    (hS3n_m z (hsub_Ioo hz) hconst3 (sub_eq_zero.mpr hn)))))⟩
        have hs_uv : UniqueDiffOn ℝ (Icc u v) := uniqueDiffOn_Icc huv
        have hcurv2 : ∀ x ∈ Icc u v, lam2 ≤ |iteratedDerivWithin 3 Φ (Icc u v) x| := by
          intro x hx
          rw [iteratedDerivWithin_eq_iteratedDeriv hs_uv
            (hΦ_cd (zero_lt_one.trans_le (hsub_Icc hx).1)) hx]
          exact hge2 x hx
        have hvdc := norm_oscillatoryIntervalIntegral_one_le_of_iteratedDerivWithin_ge
          huv (by decide) (by norm_num : (-1 : ℝ) ≠ 0) hlam2_pos hcd_Φ_uv hcurv2
        refine hvdc.trans (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _)))
        split_ifs with h2
        · exact absurd h2 hc2_ne
        · dsimp only [lam2]; norm_num
  have hN_le : (N : ℝ) ≤ 22 := by
    have : N ≤ 22 := by omega
    exact_mod_cast this
  calc
    ‖∫ τ in (1 : ℝ)..B, E τ‖
      = ‖∑ i ∈ Finset.range N, ∫ τ in pt i..pt (i + 1), E τ‖ := by rw [hsum_eq]
    _ ≤ ∑ i ∈ Finset.range N, ‖∫ τ in pt i..pt (i + 1), E τ‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, M_bound := Finset.sum_le_sum hpiece
    _ = (N : ℝ) * M_bound := by simp
    _ ≤ 22 * M_bound := mul_le_mul_of_nonneg_right hN_le hM_nonneg

/-! ### Main oscillatory integral estimate (Lemma `\ref{int osc}`) -/

/-- **Lemma 1 (`\ref{int osc}`)**: For $\alpha_1, \alpha_2 > 0$ with $\alpha_1 \neq \alpha_2$ and
$m \ge 3(\alpha_1 + \alpha_2)$, there exists a constant $C > 0$ (depending only on $\alpha_1$,
$\alpha_2$, and $m$) such that for all $A_1, A_2, A_3 \in \mathbb{R}$ with $A_3 \neq 0$,
$\left\| \int_0^1 e^{-i(A_1 t^{\alpha_1} + A_2 t^{\alpha_2} + A_3 t^m)} \,
t^{\alpha_1 + \alpha_2 - 1} \, dt \right\| \le C |A_3|^{-(\alpha_1 + \alpha_2)/m}$. -/
theorem norm_integral_oscillatory_three_term_le
    {α₁ α₂ m : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hne : α₁ ≠ α₂)
    (hm : 3 * (α₁ + α₂) ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₁ A₂ A₃ : ℝ, A₃ ≠ 0 →
      ‖∫ t in (0 : ℝ)..1,
        Complex.exp (-((A₁ * t ^ α₁ + A₂ * t ^ α₂ + A₃ * t ^ m : ℝ) : ℂ) * Complex.I) *
          ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ)‖ ≤ C * |A₃| ^ (-(α₁ + α₂) / m) := by
  let s₀ : ℝ := α₁ + α₂
  have hs₀ : 0 < s₀ := add_pos hα₁ hα₂
  have hm_pos : 0 < m := by linarith
  let γ₁ : ℝ := α₁ / s₀
  let γ₂ : ℝ := α₂ / s₀
  let γ₃ : ℝ := m / s₀
  have hγ₁0 : 0 < γ₁ := div_pos hα₁ hs₀
  have hγ₁1 : γ₁ < 1 := (div_lt_one hs₀).mpr (by dsimp [s₀]; linarith)
  have hγ₂0 : 0 < γ₂ := div_pos hα₂ hs₀
  have hγ₂1 : γ₂ < 1 := (div_lt_one hs₀).mpr (by dsimp [s₀]; linarith)
  have hγ₁₂ : γ₁ ≠ γ₂ := fun h ↦ hne ((div_left_inj₀ hs₀.ne').mp h)
  have hγ₃ : 3 ≤ γ₃ := (le_div_iff₀ hs₀).mpr (by dsimp [s₀]; linarith)
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_three_by_three_coeff
    hγ₁0.ne' hγ₂0.ne' (by linarith) hγ₁₂ (by linarith) (by linarith)
  let M_vdc : ℝ := max
    (if c 0 = 0 then 0 else 2 * (1 / (3 * |c 0|)) ^ (-(1 / (1 : ℝ))))
    (max
      (if c 1 = 0 then 0 else 8 * (1 / (3 * |c 1|)) ^ (-(1 / (2 : ℝ))))
      (if c 2 = 0 then 0 else 16 * (1 / (3 * |c 2|)) ^ (-(1 / (3 : ℝ)))))
  have hM_nonneg : 0 ≤ M_vdc := by
    dsimp only [M_vdc]
    refine le_trans ?_ (le_max_left _ _)
    split_ifs with hc0
    · exact le_rfl
    · positivity
  refine ⟨s₀⁻¹ * (1 + 22 * M_vdc), by positivity, fun A₁ A₂ A₃ hA₃ ↦ ?_⟩
  have habsA₃ : 0 < |A₃| := abs_pos.mpr hA₃
  let B : ℝ := |A₃| ^ (s₀ / m)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos habsA₃ _
  let a : ℝ := A₁ * |A₃| ^ (-α₁ / m)
  let b : ℝ := A₂ * |A₃| ^ (-α₂ / m)
  let ε : ℝ := if 0 < A₃ then 1 else -1
  have hε_abs : |ε| = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have hε_mul : ε * |A₃| = A₃ := by
    dsimp only [ε]
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · push Not at hp; rw [abs_of_nonpos hp]; ring
  let Φ : ℝ → ℝ := fun τ ↦ a * τ ^ γ₁ + b * τ ^ γ₂ + ε * τ ^ γ₃
  let u : ℝ → ℝ := fun t ↦ B * t ^ s₀
  let u' : ℝ → ℝ := fun t ↦ B * s₀ * t ^ (s₀ - 1)
  let g : ℝ → ℂ := fun τ ↦ ((B * s₀)⁻¹ : ℂ) * Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)
  have hcongr : EqOn
      (fun t : ℝ ↦
        Complex.exp (-((A₁ * t ^ α₁ + A₂ * t ^ α₂ + A₃ * t ^ m : ℝ) : ℂ) * Complex.I) *
          ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ))
      (fun t : ℝ ↦ u' t • g (u t)) (uIoc 0 1) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht_pos : 0 < t := ht.1
    have hphase : A₁ * t ^ α₁ + A₂ * t ^ α₂ + A₃ * t ^ m = Φ (u t) := by
      have hrpow_u : ∀ r : ℝ, (u t) ^ (r / s₀) = |A₃| ^ (r / m) * t ^ r := by
        intro r
        dsimp only [u, B]
        rw [Real.mul_rpow (Real.rpow_nonneg habsA₃.le _) (Real.rpow_nonneg ht_pos.le _),
          ← Real.rpow_mul habsA₃.le, ← Real.rpow_mul ht_pos.le]
        congr 1
        · congr 1; field_simp [hs₀.ne', hm_pos.ne']
        · congr 1; field_simp [hs₀.ne']
      have hu1 := hrpow_u α₁
      have hu2 := hrpow_u α₂
      have hu3 := hrpow_u m
      have hterm1 : a * (u t) ^ γ₁ = A₁ * t ^ α₁ := by
        dsimp only [a, γ₁]; rw [hu1]
        calc
          A₁ * |A₃| ^ (-α₁ / m) * (|A₃| ^ (α₁ / m) * t ^ α₁)
            = A₁ * (|A₃| ^ (-α₁ / m) * |A₃| ^ (α₁ / m)) * t ^ α₁ := by ring
          _ = A₁ * |A₃| ^ (-α₁ / m + α₁ / m) * t ^ α₁ := by rw [← Real.rpow_add habsA₃]
          _ = A₁ * t ^ α₁ := by
            have h0 : -α₁ / m + α₁ / m = 0 := by ring
            rw [h0, Real.rpow_zero, mul_one]
      have hterm2 : b * (u t) ^ γ₂ = A₂ * t ^ α₂ := by
        dsimp only [b, γ₂]; rw [hu2]
        calc
          A₂ * |A₃| ^ (-α₂ / m) * (|A₃| ^ (α₂ / m) * t ^ α₂)
            = A₂ * (|A₃| ^ (-α₂ / m) * |A₃| ^ (α₂ / m)) * t ^ α₂ := by ring
          _ = A₂ * |A₃| ^ (-α₂ / m + α₂ / m) * t ^ α₂ := by rw [← Real.rpow_add habsA₃]
          _ = A₂ * t ^ α₂ := by
            have h0 : -α₂ / m + α₂ / m = 0 := by ring
            rw [h0, Real.rpow_zero, mul_one]
      have hterm3 : ε * (u t) ^ γ₃ = A₃ * t ^ m := by
        dsimp only [γ₃]; rw [hu3, div_self hm_pos.ne', Real.rpow_one]
        calc
          ε * (|A₃| * t ^ m) = (ε * |A₃|) * t ^ m := by ring
          _ = A₃ * t ^ m := by rw [hε_mul]
      dsimp only [Φ]; rw [hterm1, hterm2, hterm3]
    dsimp only; rw [hphase]; dsimp only [g, u', s₀]; rw [Complex.real_smul]; push_cast
    have hBs : ((B : ℂ) * ((α₁ : ℂ) + (α₂ : ℂ))) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hB_pos.ne') (by exact_mod_cast hs₀.ne')
    calc
      Complex.exp (-((Φ (u t) : ℝ) : ℂ) * Complex.I) * ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ)
        = (((B : ℂ) * ((α₁ : ℂ) + (α₂ : ℂ))) * ((B : ℂ) * ((α₁ : ℂ) + (α₂ : ℂ)))⁻¹) *
            (Complex.exp (-((Φ (u t) : ℝ) : ℂ) * Complex.I) * ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ)) := by
          rw [mul_inv_cancel₀ hBs, one_mul]
      _ = ((B : ℂ) * ((α₁ : ℂ) + (α₂ : ℂ)) * ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ)) *
            (((B : ℂ) * ((α₁ : ℂ) + (α₂ : ℂ)))⁻¹ *
              Complex.exp (-((Φ (u t) : ℝ) : ℂ) * Complex.I)) := by ring
  have hsubst : ∫ t in (0 : ℝ)..1,
      Complex.exp (-((A₁ * t ^ α₁ + A₂ * t ^ α₂ + A₃ * t ^ m : ℝ) : ℂ) * Complex.I) *
        ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ) =
      ((B * s₀)⁻¹ : ℂ) * ∫ τ in (0 : ℝ)..B, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ hcongr ht)]
    have hu0 : u 0 = 0 := by dsimp [u]; rw [Real.zero_rpow hs₀.ne', mul_zero]
    have hu1 : u 1 = B := by dsimp [u]; rw [Real.one_rpow, mul_one]
    have hu_cont : ContinuousOn u (uIcc 0 1) :=
      (continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr hs₀.le))).continuousOn
    have hu_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t ht ↦ by
      convert ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne') (p := s₀)).const_mul B) using 1
      dsimp only [u']; ring
    have hu'_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ u' t := fun t ht ↦
      mul_nonneg (mul_nonneg hB_pos.le hs₀.le) (Real.rpow_nonneg ht.1.le _)
    have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := 0) (b := 1) (by simpa [uIcc_of_le zero_le_one] using hu_cont)
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hu_deriv)
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hu'_nonneg) (g := g)
    rw [hu0, hu1] at hcov
    exact hcov.trans (by dsimp only [g]; exact intervalIntegral.integral_const_mul _ _)
  have hBinv : (B * s₀)⁻¹ = s₀⁻¹ * |A₃| ^ (-(α₁ + α₂) / m) := by
    dsimp only [B, s₀]
    rw [mul_inv, mul_comm, ← Real.rpow_neg habsA₃.le, neg_div]
  have hinner :
      ‖∫ τ in (0 : ℝ)..B, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)‖ ≤ 1 + 22 * M_vdc := by
    have hE_norm : ∀ τ : ℝ, ‖Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)‖ = 1 := fun τ ↦ by
      have heq : -((Φ τ : ℝ) : ℂ) * Complex.I = ((-Φ τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    by_cases hB1 : B ≤ 1
    · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := B) (C := 1)
        fun τ _ ↦ (hE_norm τ).le
      rw [one_mul, sub_zero, abs_of_pos hB_pos] at h1
      linarith
    · push Not at hB1
      have hE_cont : Continuous fun τ : ℝ ↦ Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (((continuous_const.mul
            (continuous_id.rpow_const (fun _ ↦ Or.inr hγ₁0.le))).add
            (continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr hγ₂0.le)))).add
            (continuous_const.mul
              (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith)))))).neg.mul continuous_const)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hE_cont.intervalIntegrable (μ := volume) 0 1)
        (hE_cont.intervalIntegrable (μ := volume) 1 B)
      have hb01 : ‖∫ τ in (0 : ℝ)..1, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
          fun τ _ ↦ (hE_norm τ).le
      have hb1B := norm_integral_cexp_three_rpow_Icc_one_le
        hγ₁0 hγ₁1 hγ₂0 hγ₂1 hγ₁₂ hγ₃ hc1 hc2 hc3 a b ε B hε_abs hB1
      calc
        ‖∫ τ in (0 : ℝ)..B, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)‖
          = ‖(∫ τ in (0 : ℝ)..1, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)) +
              ∫ τ in (1 : ℝ)..B, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)‖ := by rw [← hsplit]
        _ ≤ ‖∫ τ in (0 : ℝ)..1, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)‖ +
              ‖∫ τ in (1 : ℝ)..B, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ ≤ 1 + 22 * M_vdc := add_le_add hb01 hb1B
  rw [hsubst, norm_mul]
  have hnorm_B : ‖((B * s₀)⁻¹ : ℂ)‖ = s₀⁻¹ * |A₃| ^ (-(α₁ + α₂) / m) := by
    have hcast : ((B * s₀)⁻¹ : ℂ) = (((B * s₀)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (mul_pos hB_pos hs₀)), hBinv]
  rw [hnorm_B, mul_assoc, mul_comm (s₀⁻¹), mul_assoc, mul_comm (s₀⁻¹ * (1 + 22 * M_vdc))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg habsA₃.le _)
  calc
    ‖∫ τ in (0 : ℝ)..B, Complex.exp (-((Φ τ : ℝ) : ℂ) * Complex.I)‖ * s₀⁻¹
      ≤ (1 + 22 * M_vdc) * s₀⁻¹ := mul_le_mul_of_nonneg_right hinner (inv_nonneg.mpr hs₀.le)
    _ = s₀⁻¹ * (1 + 22 * M_vdc) := mul_comm _ _

end Papers.arxiv_2204_11347

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.Hypotheses

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Growth and Ambrosetti--Rabinowitz Estimates

This module establishes the pointwise near-zero, subcritical, exponential-flatness, and
Ambrosetti--Rabinowitz primitive lower bounds derived from `(f_1)`, `(\widehat{f_1})`, `(f_2)`,
and `(f_3)` in `arXiv:2212.13300v2`.

## Main declarations

* `Papers.arxiv_2212_13300.SatisfiesF1Hat.satisfiesF1`,
  `Papers.arxiv_2212_13300.SatisfiesF1Hat.map_zero`.
* `Papers.arxiv_2212_13300.exists_abs_f_le_eps_add_rpow`,
  `Papers.arxiv_2212_13300.exists_abs_primitive_le_eps_add_rpow`.
* `Papers.arxiv_2212_13300.exists_primitive_ge_abs_rpow_sub`,
  `Papers.arxiv_2212_13300.exists_primitive_ge_rpow_sub`.
* `Papers.arxiv_2212_13300.exists_ar_lower_bound`.
* `Papers.arxiv_2212_13300.exists_abs_f_le_rpow_of_le`,
  `Papers.arxiv_2212_13300.exists_abs_f_le_exp_mul_of_le`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`):
  line 455, `(2.12)`, `(2.15)`, and `(4.4)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped Interval

namespace Papers.arxiv_2212_13300

private theorem abs_mem_uIoc_le {a b t : ℝ} (ht : t ∈ Ι a b) : |t| ≤ max |a| |b| := by
  rcases Ioc_subset_Icc_self ht with ⟨hlo, hhi⟩
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at hlo
    rw [max_eq_right hab] at hhi
    exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left |a| |b|)) ((neg_abs_le a).trans hlo),
      hhi.trans (le_max_of_le_right (le_abs_self b))⟩
  · rw [min_eq_right hab] at hlo
    rw [max_eq_left hab] at hhi
    exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_right |a| |b|)) ((neg_abs_le b).trans hlo),
      hhi.trans (le_max_of_le_left (le_abs_self a))⟩

private theorem intervalIntegral_zero_neg (g : ℝ → ℝ) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, g t = -∫ t in (0 : ℝ)..(-s), g (-t) := by
  have hc := intervalIntegral.integral_comp_neg (a := 0) (b := -s) g
  rw [neg_zero, neg_neg] at hc
  have hsym := intervalIntegral.integral_symm (μ := volume) 0 s (f := g)
  linarith

private theorem exp_neg_le_rpow_factor {q b : ℝ} (e : ℝ) (hq : 0 < q) (hb : 0 < b) :
    ∃ K > 0, ∀ s : ℝ, s ≠ 0 → |s| ≤ 1 → Real.exp (-(b / |s| ^ q)) ≤ K * |s| ^ e := by
  let m : ℕ := Nat.ceil (e / q) + 1
  have hm_ge : e ≤ (m : ℝ) * q := by
    have h1 : e / q ≤ (Nat.ceil (e / q) : ℝ) := Nat.le_ceil _
    have h2 : e / q ≤ (m : ℝ) := h1.trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hq).mp h2
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hbm_pos : 0 < b ^ m := pow_pos hb m
  refine ⟨(m.factorial : ℝ) / b ^ m, div_pos hfac_pos hbm_pos, fun s hs0 hs1 ↦ ?_⟩
  have hs_pos : 0 < |s| := abs_pos.mpr hs0
  have hsq_pos : 0 < |s| ^ q := Real.rpow_pos_of_pos hs_pos q
  have hexp_ge : (b / |s| ^ q) ^ m / (m.factorial : ℝ) ≤ Real.exp (b / |s| ^ q) :=
    Real.pow_div_factorial_le_exp (x := b / |s| ^ q) (div_nonneg hb.le hsq_pos.le) m
  have hpow_eq : (b / |s| ^ q) ^ m = b ^ m / |s| ^ ((m : ℝ) * q) := by
    rw [div_pow, ← Real.rpow_natCast (|s| ^ q) m, ← Real.rpow_mul hs_pos.le, mul_comm q (m : ℝ)]
  have hlow_pos : 0 < b ^ m / (|s| ^ ((m : ℝ) * q) * (m.factorial : ℝ)) := by positivity
  have hexp_inv :
      Real.exp (-(b / |s| ^ q)) ≤ ((m.factorial : ℝ) / b ^ m) * |s| ^ ((m : ℝ) * q) := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ hlow_pos (by simpa only [hpow_eq, div_div] using hexp_ge)
    have hrhs : (b ^ m / (|s| ^ ((m : ℝ) * q) * (m.factorial : ℝ)))⁻¹ =
        ((m.factorial : ℝ) / b ^ m) * |s| ^ ((m : ℝ) * q) := by
      rw [inv_div]; ring
    rwa [hrhs] at hinv
  have hrpow_cmp : |s| ^ ((m : ℝ) * q) ≤ |s| ^ e :=
    Real.rpow_le_rpow_of_exponent_ge hs_pos hs1 hm_ge
  exact hexp_inv.trans (mul_le_mul_of_nonneg_left hrpow_cmp (div_pos hfac_pos hbm_pos).le)

/-- `(\widehat{f_1})` implies `(f_1)` for every exponent `q' > 2`. -/
theorem SatisfiesF1Hat.satisfiesF1 {N : ℕ} {f : RN N → ℝ → ℝ} {q a : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) {q' : ℝ} (hq' : 2 < q') : SatisfiesF1 N f q' := by
  rcases hf1h with ⟨hcont, hq, ha, C, hC, δ, hδ, hbd⟩
  obtain ⟨K, hK, hexpK⟩ := exp_neg_le_rpow_factor (q' - 1) hq ha
  refine ⟨hcont, hq', C * K, mul_pos hC hK, min δ 1, lt_min hδ zero_lt_one, fun x s hs ↦ ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; simp [Real.zero_rpow (by linarith : q' ≠ 0)]
  · have hs_pos : 0 < |s| := abs_pos.mpr hs0
    have h2 : |f x s| ≤ C * Real.exp (-(a / |s| ^ q)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (hbd x s hs0 (hs.trans (min_le_left δ 1)))
    have h4 : |f x s| ≤ C * K * |s| ^ (q' - 1) := by
      have h5 := mul_le_mul_of_nonneg_left (hexpK s hs0 (hs.trans (min_le_right δ 1))) hC.le
      linarith [h2, h5]
    calc
      |s * f x s| = |s| * |f x s| := abs_mul s (f x s)
      _ ≤ |s| * (C * K * |s| ^ (q' - 1)) := mul_le_mul_of_nonneg_left h4 hs_pos.le
      _ = C * K * (|s| ^ (q' - 1) * |s|) := by ring
      _ = C * K * |s| ^ q' := by
        congr 1; rw [← Real.rpow_add_one hs_pos.ne', sub_add_cancel]

/-- `(\widehat{f_1})` forces `f x 0 = 0` for every `x`. -/
theorem SatisfiesF1Hat.map_zero {N : ℕ} {f : RN N → ℝ → ℝ} {q a : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (x : RN N) : f x 0 = 0 :=
  (hf1h.satisfiesF1 (q' := 3) (by norm_num)).map_zero x

/-- From `(f_1)` and `(f_2)`, for every `ε > 0`, there is `C > 0` such that
`|f(x, s)| ≤ ε |s| + C |s|^{2^* - 1}` for all `(x, s)`. -/
theorem exists_abs_f_le_eps_add_rpow {N : ℕ} {f : RN N → ℝ → ℝ} {q a₁ a₂ p : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x s, |f x s| ≤ ε * |s| + C * |s| ^ (TauCeti.sobolevConjugate N 2 - 1) := by
  obtain ⟨C₁, hC₁, δ₀, hδ₀, hbd1⟩ := hf1.abs_le_near_zero
  rcases hf2 with ⟨ha₁, ha₂, hp2, hpN, hbd2⟩
  have hq : 2 < q := hf1.2.1
  let δ : ℝ := min δ₀ ((ε / C₁) ^ (1 / (q - 2)))
  have hδ_pos : 0 < δ := lt_min hδ₀ (Real.rpow_pos_of_pos (div_pos hε hC₁) _)
  let C : ℝ := a₁ * δ ^ (p - TauCeti.sobolevConjugate N 2) +
    a₂ * δ ^ (1 - TauCeti.sobolevConjugate N 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x s ↦ ?_⟩
  by_cases hs : |s| ≤ δ
  · have hle1 : |f x s| ≤ C₁ * |s| ^ (q - 1) := hbd1 x s (hs.trans (min_le_left _ _))
    have hle2 : C₁ * |s| ^ (q - 1) ≤ ε * |s| := by
      by_cases hs0 : s = 0
      · subst hs0; simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
      · have hs_pos : 0 < |s| := abs_pos.mpr hs0
        have hq2 : 0 < q - 2 := sub_pos.mpr hq
        have hpow_le : |s| ^ (q - 2) ≤ ε / C₁ := by
          have h1 : |s| ≤ (ε / C₁) ^ (1 / (q - 2)) := hs.trans (min_le_right _ _)
          have h2 := Real.rpow_le_rpow (abs_nonneg s) h1 hq2.le
          rwa [← Real.rpow_mul (div_pos hε hC₁).le, one_div_mul_cancel hq2.ne',
            Real.rpow_one] at h2
        calc
          C₁ * |s| ^ (q - 1) = C₁ * |s| ^ (q - 2) * |s| := by
            rw [mul_assoc]; congr 1
            rw [← Real.rpow_add_one hs_pos.ne', show q - 2 + 1 = q - 1 by ring]
          _ ≤ C₁ * (ε / C₁) * |s| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC₁.le) hs_pos.le
          _ = ε * |s| := by field_simp [hC₁.ne']
    exact (hle1.trans hle2).trans
      (le_add_of_nonneg_right (mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg s) _)))
  · have hs_gt : δ < |s| := lt_of_not_ge hs
    have h2star : 2 < TauCeti.sobolevConjugate N 2 := hp2.trans hpN
    have hrpow_nn : 0 ≤ |s| ^ (TauCeti.sobolevConjugate N 2 - 1) :=
      Real.rpow_nonneg (abs_nonneg s) _
    have hpow1 : a₁ * |s| ^ (p - 1) ≤
        a₁ * δ ^ (p - TauCeti.sobolevConjugate N 2) * |s| ^ (TauCeti.sobolevConjugate N 2 - 1) := by
      have hsub := Real.rpow_le_rpow_of_nonpos hδ_pos hs_gt.le
        (by linarith : p - TauCeti.sobolevConjugate N 2 ≤ 0)
      calc
        a₁ * |s| ^ (p - 1) = a₁ * |s| ^ (p - TauCeti.sobolevConjugate N 2) *
              |s| ^ (TauCeti.sobolevConjugate N 2 - 1) := by
          rw [mul_assoc, ← Real.rpow_add (hδ_pos.trans hs_gt),
            show p - TauCeti.sobolevConjugate N 2 + (TauCeti.sobolevConjugate N 2 - 1) = p - 1 by
              ring]
        _ ≤ a₁ * δ ^ (p - TauCeti.sobolevConjugate N 2) *
              |s| ^ (TauCeti.sobolevConjugate N 2 - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub ha₁.le) hrpow_nn
    have hpow2 : a₂ ≤
        a₂ * δ ^ (1 - TauCeti.sobolevConjugate N 2) * |s| ^ (TauCeti.sobolevConjugate N 2 - 1) := by
      have hsub := Real.rpow_le_rpow_of_nonpos hδ_pos hs_gt.le
        (by linarith : 1 - TauCeti.sobolevConjugate N 2 ≤ 0)
      calc
        a₂ = a₂ * |s| ^ (1 - TauCeti.sobolevConjugate N 2) *
              |s| ^ (TauCeti.sobolevConjugate N 2 - 1) := by
          rw [mul_assoc, ← Real.rpow_add (hδ_pos.trans hs_gt),
            show 1 - TauCeti.sobolevConjugate N 2 + (TauCeti.sobolevConjugate N 2 - 1) = 0 by ring,
            Real.rpow_zero, mul_one]
        _ ≤ a₂ * δ ^ (1 - TauCeti.sobolevConjugate N 2) *
              |s| ^ (TauCeti.sobolevConjugate N 2 - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub ha₂.le) hrpow_nn
    calc
      |f x s| ≤ a₁ * |s| ^ (p - 1) + a₂ := hbd2 x s
      _ ≤ C * |s| ^ (TauCeti.sobolevConjugate N 2 - 1) := by dsimp [C]; linarith [hpow1, hpow2]
      _ ≤ ε * |s| + C * |s| ^ (TauCeti.sobolevConjugate N 2 - 1) :=
        le_add_of_nonneg_left (mul_nonneg hε.le (abs_nonneg s))

/-- From `(f_1)` and `(f_2)`, for every `ε > 0`, there is `C > 0` such that
`|F(x, s)| ≤ ε |s|^2 + C |s|^{2^*}` for all `(x, s)`. -/
theorem exists_abs_primitive_le_eps_add_rpow {N : ℕ} {f : RN N → ℝ → ℝ} {q a₁ a₂ p : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x s,
      |primitive f x s| ≤ ε * |s| ^ 2 + C * |s| ^ TauCeti.sobolevConjugate N 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_f_le_eps_add_rpow hf1 hf2 hε
  have h2star : 2 < TauCeti.sobolevConjugate N 2 := hf2.2.2.1.trans hf2.2.2.2.1
  have h2star_pos : 0 < TauCeti.sobolevConjugate N 2 := by linarith
  refine ⟨C₀ / TauCeti.sobolevConjugate N 2, div_pos hC₀ h2star_pos, fun x s ↦ ?_⟩
  have int_bound : ∀ g : ℝ → ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ →
      (∀ t ∈ Ioc 0 t₀, |g t| ≤ ε * t + C₀ * t ^ (TauCeti.sobolevConjugate N 2 - 1)) →
      |∫ t in (0 : ℝ)..t₀, g t| ≤
        ε * t₀ ^ 2 + (C₀ / TauCeti.sobolevConjugate N 2) * t₀ ^ TauCeti.sobolevConjugate N 2 := by
    intro g t₀ ht₀ hgt
    have hg1 : Continuous (fun t : ℝ ↦ ε * t) := continuous_const.mul continuous_id
    have hg2 : Continuous (fun t : ℝ ↦ C₀ * t ^ (TauCeti.sobolevConjugate N 2 - 1)) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
    have hnorm_raw := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := t₀)
      (f := g) (g := fun t ↦ ε * t + C₀ * t ^ (TauCeti.sobolevConjugate N 2 - 1)) ht₀
      (ae_of_all _ fun t ht ↦ by simpa only [Real.norm_eq_abs] using hgt t ht)
      ((hg1.add hg2).intervalIntegrable 0 t₀)
    have hnorm : |∫ t in (0 : ℝ)..t₀, g t| ≤
        ∫ t in (0 : ℝ)..t₀, (ε * t + C₀ * t ^ (TauCeti.sobolevConjugate N 2 - 1)) := by
      simpa only [Real.norm_eq_abs] using hnorm_raw
    have hint1 : ∫ t in (0 : ℝ)..t₀, ε * t = ε * (t₀ ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hint2 : ∫ t in (0 : ℝ)..t₀, C₀ * t ^ (TauCeti.sobolevConjugate N 2 - 1) =
        (C₀ / TauCeti.sobolevConjugate N 2) * t₀ ^ TauCeti.sobolevConjugate N 2 := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < TauCeti.sobolevConjugate N 2 - 1)),
        sub_add_cancel, Real.zero_rpow h2star_pos.ne', sub_zero]
      ring
    rw [intervalIntegral.integral_add (hg1.intervalIntegrable 0 t₀) (hg2.intervalIntegrable 0 t₀),
      hint1, hint2] at hnorm
    have hhalf : ε * (t₀ ^ 2 / 2) ≤ ε * t₀ ^ 2 := by nlinarith [sq_nonneg t₀]
    linarith
  by_cases hs : 0 ≤ s
  · rw [primitive_def, abs_of_nonneg hs]
    exact int_bound (f x) s hs fun t ht ↦ by simpa only [abs_of_pos ht.1] using hbd x t
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    rw [primitive_def, abs_of_neg (lt_of_not_ge hs), intervalIntegral_zero_neg (f x) s, abs_neg]
    exact int_bound (fun t ↦ f x (-t)) (-s) hs' fun t ht ↦ by
      simpa only [abs_neg, abs_of_pos ht.1] using hbd x (-t)

private theorem abs_primitive_le_of_f2 {N : ℕ} {f : RN N → ℝ → ℝ} {a₁ a₂ p : ℝ}
    (hf2 : SatisfiesF2 N f a₁ a₂ p) {S : ℝ} (hS : 0 ≤ S) (x : RN N) {s : ℝ} (hs : |s| ≤ S) :
    |primitive f x s| ≤ (a₁ * S ^ (p - 1) + a₂) * S := by
  rcases hf2 with ⟨ha₁, ha₂, hp2, _, hbd2⟩
  rw [primitive_def]
  have hnorm_raw := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := f x) (C := a₁ * S ^ (p - 1) + a₂) fun t ht ↦ by
      have ht_abs : |t| ≤ S := by
        simpa only [abs_zero, max_eq_right (abs_nonneg s)] using
          (abs_mem_uIoc_le ht).trans (by simp [hs])
      simpa only [Real.norm_eq_abs] using (hbd2 x t).trans (add_le_add
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg t) ht_abs (by linarith : 0 ≤ p - 1)) ha₁.le) le_rfl)
  have hnorm : |∫ t in (0 : ℝ)..s, f x t| ≤ (a₁ * S ^ (p - 1) + a₂) * |s| := by
    simpa only [Real.norm_eq_abs, sub_zero] using hnorm_raw
  exact hnorm.trans (mul_le_mul_of_nonneg_left hs
    (add_nonneg (mul_nonneg ha₁.le (Real.rpow_nonneg hS _)) ha₂.le))

private theorem primitive_ge_rpow_of_nonneg_step {N : ℕ} {f : RN N → ℝ → ℝ} {θ S₀ : ℝ}
    (hf3 : SatisfiesF3 N f θ S₀) (hfcont : Continuous (Function.uncurry f))
    (x : RN N) {S₁ s : ℝ} (hS₁ : max S₀ 1 ≤ S₁) (hs : S₁ ≤ s) :
    primitive f x S₁ * S₁ ^ (-θ) * s ^ θ ≤ primitive f x s := by
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le zero_lt_one ((le_max_right S₀ 1).trans hS₁)
  have hs_pos : 0 < s := hS₁_pos.trans_le hs
  have hfx : Continuous (f x) := hfcont.comp (continuous_const.prodMk continuous_id)
  let Φ : ℝ → ℝ := fun t ↦ primitive f x t * t ^ (-θ)
  have hmono : MonotoneOn Φ (Ici S₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici S₁)
      (f' := fun t ↦ f x t * t ^ (-θ) + primitive f x t * ((-θ) * t ^ (-θ - 1))) ?_ ?_ ?_
    · refine ((continuous_primitive hfcont).comp
        (continuous_const.prodMk continuous_id)).continuousOn.mul ?_
      intro t ht
      exact (ContinuousAt.rpow_const continuousAt_id
        (Or.inl (hS₁_pos.trans_le ht).ne')).continuousWithinAt
    · intro t ht
      have ht_gt : S₁ < t := by simpa only [interior_Ici, mem_Ioi] using ht
      have ht_pos : 0 < t := lt_trans hS₁_pos ht_gt
      have hd1 : HasDerivAt (primitive f x) (f x t) t := hasDerivAt_primitive hfx t
      have hd2 : HasDerivAt (fun r : ℝ ↦ r ^ (-θ)) ((-θ) * t ^ (-θ - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
      exact (hd1.mul hd2).hasDerivWithinAt
    · intro t ht
      have ht_gt : S₁ < t := by simpa only [interior_Ici, mem_Ioi] using ht
      have ht_pos : 0 < t := lt_trans hS₁_pos ht_gt
      have ht_ge : S₀ ≤ |t| := by
        rw [abs_of_pos ht_pos]
        exact ((le_max_left S₀ 1).trans hS₁).trans ht_gt.le
      have har := (hf3.2.2 x t ht_ge ht_pos.ne').2
      have hpow_eq : t ^ (-θ) = t * t ^ (-θ - 1) := by
        rw [← Real.rpow_one_add' ht_pos.le (by linarith [hf3.1] : 1 + (-θ - 1) ≠ 0)]
        congr 1; ring
      rw [hpow_eq]
      have hfac : f x t * (t * t ^ (-θ - 1)) + primitive f x t * ((-θ) * t ^ (-θ - 1)) =
          t ^ (-θ - 1) * (t * f x t - θ * primitive f x t) := by ring
      rw [hfac]
      exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) (sub_nonneg.mpr har)
  have hle : Φ S₁ ≤ Φ s := hmono self_mem_Ici hs hs
  dsimp [Φ] at hle
  calc
    primitive f x S₁ * S₁ ^ (-θ) * s ^ θ ≤ (primitive f x s * s ^ (-θ)) * s ^ θ :=
      mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs_pos.le _)
    _ = primitive f x s * (s ^ (-θ) * s ^ θ) := by ring
    _ = primitive f x s := by
      rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, mul_one]

/-- From `(f_2)`, `(f_3)`, and joint continuity of `f`, on any ball `B_{r₀}(x₀)` (`r₀ > 0`) there
exist `C₁, C₂ > 0` such that `F(x, s) ≥ C₁ |s|^θ - C₂` for all `x ∈ B_{r₀}(x₀)` and `s ∈ ℝ`. -/
theorem exists_primitive_ge_abs_rpow_sub {N : ℕ} {f : RN N → ℝ → ℝ} {a₁ a₂ p θ S₀ : ℝ}
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀)
    (hfcont : Continuous (Function.uncurry f)) (x₀ : RN N) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ x ∈ Metric.ball x₀ r₀, ∀ s : ℝ,
      C₁ * |s| ^ θ - C₂ ≤ primitive f x s := by
  have ha₁ := hf2.1
  have ha₂ := hf2.2.1
  obtain ⟨hθ, hS₀, hbd3⟩ := hf3
  have hf3' : SatisfiesF3 N f θ S₀ := ⟨hθ, hS₀, hbd3⟩
  let S₁ : ℝ := max S₀ 1
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le zero_lt_one (le_max_right S₀ 1)
  have hcpt : IsCompact (Metric.closedBall x₀ r₀) := isCompact_closedBall x₀ r₀
  have hne : (Metric.closedBall x₀ r₀).Nonempty := ⟨x₀, Metric.mem_closedBall_self hr₀.le⟩
  have hFcont : Continuous (Function.uncurry (primitive f)) := continuous_primitive hfcont
  obtain ⟨x_pos, _, hmin_pos⟩ :=
    hcpt.exists_isMinOn hne (hFcont.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨x_neg, _, hmin_neg⟩ :=
    hcpt.exists_isMinOn hne (hFcont.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hm₁_pos : 0 < primitive f x_pos S₁ :=
    (hbd3 x_pos S₁ (by rw [abs_of_pos hS₁_pos]; exact le_max_left S₀ 1) hS₁_pos.ne').1
  have hm₂_pos : 0 < primitive f x_neg (-S₁) :=
    (hbd3 x_neg (-S₁) (by rw [abs_neg, abs_of_pos hS₁_pos]; exact le_max_left S₀ 1)
      (neg_ne_zero.mpr hS₁_pos.ne')).1
  let C₁ : ℝ := min (primitive f x_pos S₁ * S₁ ^ (-θ)) (primitive f x_neg (-S₁) * S₁ ^ (-θ))
  have hC₁_pos : 0 < C₁ := lt_min
    (mul_pos hm₁_pos (Real.rpow_pos_of_pos hS₁_pos _))
    (mul_pos hm₂_pos (Real.rpow_pos_of_pos hS₁_pos _))
  let B : ℝ := (a₁ * S₁ ^ (p - 1) + a₂) * S₁
  let C₂ : ℝ := C₁ * S₁ ^ θ + B + 1
  have hC₂_pos : 0 < C₂ := by
    have hB_nn : 0 ≤ B := mul_nonneg
      (add_nonneg (mul_nonneg ha₁.le (Real.rpow_nonneg hS₁_pos.le _)) ha₂.le) hS₁_pos.le
    dsimp [C₂]; positivity
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun x hx s ↦ ?_⟩
  have hxcb : x ∈ Metric.closedBall x₀ r₀ := Metric.ball_subset_closedBall hx
  by_cases hs_ge : S₁ ≤ |s|
  · by_cases hs0 : 0 ≤ s
    · have hs_ge' : S₁ ≤ s := by rwa [abs_of_nonneg hs0] at hs_ge
      have hstep := primitive_ge_rpow_of_nonneg_step hf3' hfcont x (le_refl S₁) hs_ge'
      have hmin1 : C₁ ≤ primitive f x S₁ * S₁ ^ (-θ) :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (hmin_pos hxcb)
          (Real.rpow_nonneg hS₁_pos.le _))
      have hle1 := mul_le_mul_of_nonneg_right hmin1 (Real.rpow_nonneg hs0 θ)
      rw [abs_of_nonneg hs0]
      linarith
    · have hs_neg : s < 0 := lt_of_not_ge hs0
      have hs_ge' : S₁ ≤ -s := by rwa [abs_of_neg hs_neg] at hs_ge
      let f_neg : RN N → ℝ → ℝ := fun y t ↦ -f y (-t)
      have hf_neg_prim : ∀ y t, primitive f_neg y t = primitive f y (-t) := fun y t ↦ by
        rw [primitive_def, primitive_def, intervalIntegral_zero_neg (fun r ↦ -f y (-r)) t]
        simp [intervalIntegral.integral_neg]
      have hf3_neg : SatisfiesF3 N f_neg θ S₀ := by
        refine ⟨hθ, hS₀, fun y t ht ht0 ↦ ?_⟩
        have h3 := hbd3 y (-t) (by simpa only [abs_neg] using ht) (neg_ne_zero.mpr ht0)
        rw [hf_neg_prim]
        exact ⟨h3.1, by convert h3.2 using 1; dsimp [f_neg]; ring⟩
      have hf_neg_cont : Continuous (Function.uncurry f_neg) :=
        continuous_neg.comp
          (hfcont.comp (continuous_fst.prodMk (continuous_neg.comp continuous_snd)))
      have hstep := primitive_ge_rpow_of_nonneg_step hf3_neg hf_neg_cont x (le_refl S₁) hs_ge'
      rw [hf_neg_prim, hf_neg_prim, neg_neg] at hstep
      have hmin2 : C₁ ≤ primitive f x (-S₁) * S₁ ^ (-θ) :=
        (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (hmin_neg hxcb)
          (Real.rpow_nonneg hS₁_pos.le _))
      have hle2 := mul_le_mul_of_nonneg_right hmin2
        (Real.rpow_nonneg (neg_nonneg.mpr hs_neg.le) θ)
      rw [abs_of_neg hs_neg]
      linarith
  · have hs_lt : |s| ≤ S₁ := (lt_of_not_ge hs_ge).le
    have hF_bd : |primitive f x s| ≤ B := abs_primitive_le_of_f2 hf2 hS₁_pos.le x hs_lt
    have hpow_le : C₁ * |s| ^ θ ≤ C₁ * S₁ ^ θ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg s) hs_lt (by linarith : 0 ≤ θ))
        hC₁_pos.le
    have hF_lb : -B ≤ primitive f x s := neg_le_of_abs_le hF_bd
    dsimp [C₂]
    linarith

/-- Nonnegative specialization of `exists_primitive_ge_abs_rpow_sub` (`s ≥ 0`). -/
theorem exists_primitive_ge_rpow_sub {N : ℕ} {f : RN N → ℝ → ℝ} {a₁ a₂ p θ S₀ : ℝ}
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀)
    (hfcont : Continuous (Function.uncurry f)) (x₀ : RN N) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ x ∈ Metric.ball x₀ r₀, ∀ s ≥ 0,
      C₁ * s ^ θ - C₂ ≤ primitive f x s := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ := exists_primitive_ge_abs_rpow_sub hf2 hf3 hfcont x₀ hr₀
  exact ⟨C₁, hC₁, C₂, hC₂, fun x hx s hs ↦ by simpa only [abs_of_nonneg hs] using hbd x hx s⟩

/-- Global Ambrosetti--Rabinowitz lower bound: `(1 / θ) f(x, s) s - F(x, s) ≥ -C`, with `C = 0`
whenever `S₀ = 0`. -/
theorem exists_ar_lower_bound {N : ℕ} {f : RN N → ℝ → ℝ} {a₁ a₂ p θ S₀ : ℝ}
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ C ≥ 0, (S₀ = 0 → C = 0) ∧ ∀ x s, -C ≤ (1 / θ) * f x s * s - primitive f x s := by
  rcases hf2 with ⟨ha₁, ha₂, hp2, hpN, hbd2⟩
  obtain ⟨hθ, hS₀, hbd3⟩ := hf3
  have hf2' : SatisfiesF2 N f a₁ a₂ p := ⟨ha₁, ha₂, hp2, hpN, hbd2⟩
  have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ
  let C : ℝ := (1 / θ + 1) * (a₁ * S₀ ^ (p - 1) + a₂) * S₀
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun hS₀_eq ↦ by simp [C, hS₀_eq], fun x s ↦ ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; simp [hC_nn]
  · by_cases hs_ge : S₀ ≤ |s|
    · have har := (hbd3 x s hs_ge hs0).2
      have hdiv : primitive f x s ≤ (s * f x s) / θ := (le_div_iff₀ hθ_pos).mpr (by linarith)
      have hmul : primitive f x s ≤ (1 / θ) * f x s * s := by
        calc
          primitive f x s ≤ (s * f x s) / θ := hdiv
          _ = (1 / θ) * f x s * s := by ring
      linarith
    · have hs_le : |s| ≤ S₀ := (lt_of_not_ge hs_ge).le
      have hf_bd : |f x s * s| ≤ (a₁ * S₀ ^ (p - 1) + a₂) * S₀ := by
        rw [abs_mul]
        exact mul_le_mul ((hbd2 x s).trans (add_le_add (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg s) hs_le (by linarith : 0 ≤ p - 1)) ha₁.le) le_rfl))
          hs_le (abs_nonneg s) (by positivity)
      have hF_bd : |primitive f x s| ≤ (a₁ * S₀ ^ (p - 1) + a₂) * S₀ :=
        abs_primitive_le_of_f2 hf2' hS₀ x hs_le
      have hcomb : |(1 / θ) * f x s * s - primitive f x s| ≤ C := by
        calc
          |(1 / θ) * f x s * s - primitive f x s|
              ≤ |(1 / θ) * (f x s * s)| + |primitive f x s| := by
            simpa only [mul_assoc] using abs_sub ((1 / θ) * (f x s * s)) (primitive f x s)
          _ = (1 / θ) * |f x s * s| + |primitive f x s| := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hθ_pos)]
          _ ≤ (1 / θ) * ((a₁ * S₀ ^ (p - 1) + a₂) * S₀) + (a₁ * S₀ ^ (p - 1) + a₂) * S₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hf_bd (by positivity)) hF_bd
          _ = C := by dsimp [C]; ring
      exact neg_le_of_abs_le hcomb

/-- From `(f_1)` and `(f_2)`, on any bounded range `|s| ≤ M`, `|f(x, s)| ≤ C |s|^{q-1}`. -/
theorem exists_abs_f_le_rpow_of_le {N : ℕ} {f : RN N → ℝ → ℝ} {q a₁ a₂ p : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (M : ℝ) :
    ∃ C > 0, ∀ x s, |s| ≤ M → |f x s| ≤ C * |s| ^ (q - 1) := by
  obtain ⟨C₁, hC₁, δ, hδ, hbd1⟩ := hf1.abs_le_near_zero
  rcases hf2 with ⟨ha₁, ha₂, hp2, _, hbd2⟩
  have hq : 2 < q := hf1.2.1
  let M' : ℝ := max M 1
  have hM' : 0 ≤ M' := le_trans zero_le_one (le_max_right M 1)
  let C₂ : ℝ := (a₁ * M' ^ (p - 1) + a₂) / δ ^ (q - 1)
  have hC₂ : 0 < C₂ := div_pos (by positivity) (Real.rpow_pos_of_pos hδ _)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun x s hs ↦ ?_⟩
  by_cases hsδ : |s| ≤ δ
  · exact (hbd1 x s hsδ).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (Real.rpow_nonneg (abs_nonneg s) _))
  · have hδs : δ ≤ |s| := (lt_of_not_ge hsδ).le
    have hsM' : |s| ≤ M' := hs.trans (le_max_left M 1)
    have hpow : δ ^ (q - 1) ≤ |s| ^ (q - 1) :=
      Real.rpow_le_rpow hδ.le hδs (by linarith : 0 ≤ q - 1)
    have hbd_M : |f x s| ≤ a₁ * M' ^ (p - 1) + a₂ :=
      (hbd2 x s).trans (add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg s) hsM' (by linarith : 0 ≤ p - 1)) ha₁.le) le_rfl)
    calc
      |f x s| ≤ a₁ * M' ^ (p - 1) + a₂ := hbd_M
      _ = C₂ * δ ^ (q - 1) := by dsimp [C₂]; field_simp [(Real.rpow_pos_of_pos hδ (q - 1)).ne']
      _ ≤ C₂ * |s| ^ (q - 1) := mul_le_mul_of_nonneg_left hpow hC₂.le
      _ ≤ max C₁ C₂ * |s| ^ (q - 1) :=
        mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg (abs_nonneg s) _)

/-- From `(\widehat{f_1})` and `(f_2)`, for any `M` and `0 < â < a`, there is `C > 0` such that
`|f(x, s)| ≤ C exp(-â / |s|^q) |s|` for all `s ≠ 0` with `|s| ≤ M`. -/
theorem exists_abs_f_le_exp_mul_of_le {N : ℕ} {f : RN N → ℝ → ℝ} {q a a₁ a₂ p : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (M : ℝ) {â : ℝ} (hâ₀ : 0 < â) (hâ : â < a) :
    ∃ C > 0, ∀ x s, |s| ≤ M → s ≠ 0 → |f x s| ≤ C * Real.exp (-â / |s| ^ q) * |s| := by
  rcases hf1h with ⟨_, hq, _, C₁, hC₁, δ, hδ, hbd1⟩
  rcases hf2 with ⟨ha₁, ha₂, hp2, _, hbd2⟩
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  obtain ⟨K, hK, hexpK⟩ := exp_neg_le_rpow_factor 1 hq (sub_pos.mpr hâ)
  let M' : ℝ := max M 1
  let C₂ : ℝ := (a₁ * M' ^ (p - 1) + a₂) * Real.exp (â / δ' ^ q) / δ'
  have hC₂ : 0 < C₂ := div_pos (mul_pos (by positivity) (Real.exp_pos _)) hδ'
  let C : ℝ := max (C₁ * K) C₂
  refine ⟨C, lt_of_lt_of_le (mul_pos hC₁ hK) (le_max_left _ _), fun x s hs hs0 ↦ ?_⟩
  have hs_pos : 0 < |s| := abs_pos.mpr hs0
  by_cases hsδ : |s| ≤ δ'
  · have h2 : |f x s| ≤ C₁ * Real.exp (-a / |s| ^ q) := by
      have hexp_eq : -a / |s| ^ q = -(a / |s| ^ q) := by ring
      rw [hexp_eq, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (hbd1 x s hs0 (hsδ.trans (min_le_left δ 1)))
    have hsplit : Real.exp (-a / |s| ^ q) =
        Real.exp (-((a - â) / |s| ^ q)) * Real.exp (-â / |s| ^ q) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub_exp : Real.exp (-((a - â) / |s| ^ q)) ≤ K * |s| := by
      simpa only [Real.rpow_one] using hexpK s hs0 (hsδ.trans (min_le_right δ 1))
    calc
      |f x s| ≤ C₁ * (Real.exp (-((a - â) / |s| ^ q)) * Real.exp (-â / |s| ^ q)) := hsplit ▸ h2
      _ ≤ C₁ * ((K * |s|) * Real.exp (-â / |s| ^ q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsub_exp (Real.exp_pos _).le) hC₁.le
      _ = (C₁ * K) * Real.exp (-â / |s| ^ q) * |s| := by ring
      _ ≤ C * Real.exp (-â / |s| ^ q) * |s| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hs_pos.le
  · have hδs : δ' ≤ |s| := (lt_of_not_ge hsδ).le
    have hsM' : |s| ≤ M' := hs.trans (le_max_left M 1)
    have hbd_M : |f x s| ≤ a₁ * M' ^ (p - 1) + a₂ :=
      (hbd2 x s).trans (add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg s) hsM' (by linarith : 0 ≤ p - 1)) ha₁.le) le_rfl)
    have hexp_le : Real.exp (-â / δ' ^ q) ≤ Real.exp (-â / |s| ^ q) := by
      rw [Real.exp_le_exp, neg_div, neg_div]
      have hpow : δ' ^ q ≤ |s| ^ q := Real.rpow_le_rpow hδ'.le hδs hq.le
      have hdiv : â / |s| ^ q ≤ â / δ' ^ q :=
        div_le_div_of_nonneg_left hâ₀.le (Real.rpow_pos_of_pos hδ' q) hpow
      linarith
    have hprod : 1 ≤ Real.exp (â / δ' ^ q) / δ' * Real.exp (-â / |s| ^ q) * |s| := by
      have h_exp_prod : 1 ≤ Real.exp (â / δ' ^ q) * Real.exp (-â / |s| ^ q) := by
        have h1 : Real.exp (â / δ' ^ q) * Real.exp (-â / δ' ^ q) = 1 := by
          rw [neg_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      have h_s : 1 ≤ (1 / δ') * |s| := by
        rw [one_div_mul_eq_div, one_le_div hδ']; exact hδs
      calc
        1 = 1 * 1 := (one_mul 1).symm
        _ ≤ (Real.exp (â / δ' ^ q) * Real.exp (-â / |s| ^ q)) * ((1 / δ') * |s|) :=
          mul_le_mul h_exp_prod h_s zero_le_one (by positivity)
        _ = Real.exp (â / δ' ^ q) / δ' * Real.exp (-â / |s| ^ q) * |s| := by ring
    calc
      |f x s| ≤ a₁ * M' ^ (p - 1) + a₂ := hbd_M
      _ = (a₁ * M' ^ (p - 1) + a₂) * 1 := (mul_one _).symm
      _ ≤ (a₁ * M' ^ (p - 1) + a₂) *
            (Real.exp (â / δ' ^ q) / δ' * Real.exp (-â / |s| ^ q) * |s|) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = C₂ * Real.exp (-â / |s| ^ q) * |s| := by dsimp [C₂]; ring
      _ ≤ C * Real.exp (-â / |s| ^ q) * |s| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) hs_pos.le

end Papers.arxiv_2212_13300

end

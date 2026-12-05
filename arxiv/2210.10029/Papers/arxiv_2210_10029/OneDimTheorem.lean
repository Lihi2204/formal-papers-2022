module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Husain, Friedrich Littmann,
   "Concentration inequalities for Paley-Wiener spaces", arXiv:2210.10029,
   https://arxiv.org/abs/2210.10029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CosineSeries
public import Papers.arxiv_2210_10029.OneDimKernel
public import Papers.arxiv_2210_10029.OneDimKernelProps
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# One-Dimensional Concentration Inequality (Theorem 1) and Nyquist Recovery

Formalization of Theorem 1 and its discrete convolution inversion proof from Sections 1–3 of
Husain and Littmann, *Concentration inequalities for Paley–Wiener spaces* (`arXiv:2210.10029`):

* Sign alternation of cosine Fourier coefficients of even convex functions on `[-1, 1]`
  (`even_convex_cosine_coeff_sign`), `C^2` Fourier inversion (`even_c2_fourierSeries_eq`), and
  exact `ℓ¹` Fourier norm `∑' n : ℤ, ‖(c n : ℂ)‖ = Φ 1` (`tsum_norm_even_convex_c2_coeff`).
* Rescaled kernel `gTauDelta τ δ x = g_{τδ/2}(2x/δ)` and discrete inverse measure coefficients
  `oneDimInvCoeff τ δ n` (`oneDim_convolution_inversion`).
* **Theorem 1** (`theorem_1`, `theorem_1_Icc`, `theorem_1_large_product`,
  `theorem_1_prefactor_limit`) and Nyquist density `L¹` signal recovery (`oneDim_nyquist_recovery`).

## Main declarations

* `Papers.«arxiv-2210.10029».even_convex_cosine_coeff_sign`,
  `Papers.«arxiv-2210.10029».even_c2_fourierSeries_eq`,
  `Papers.«arxiv-2210.10029».tsum_norm_even_convex_c2_coeff`
* `Papers.«arxiv-2210.10029».gTauDelta`, `Papers.«arxiv-2210.10029».fourier_gTauDelta`
* `Papers.«arxiv-2210.10029».oneDimInvCoeff`,
  `Papers.«arxiv-2210.10029».tsum_norm_oneDimInvCoeff`,
  `Papers.«arxiv-2210.10029».oneDim_convolution_inversion`
* `Papers.«arxiv-2210.10029».theorem_1`, `Papers.«arxiv-2210.10029».theorem_1_Icc`,
  `Papers.«arxiv-2210.10029».theorem_1_large_product`,
  `Papers.«arxiv-2210.10029».theorem_1_prefactor_limit`,
  `Papers.«arxiv-2210.10029».oneDim_nyquist_recovery`

## Source correspondence (`Reconstruction_theorems_v4.tex`)

* Section 1 (`\label{logan-phenom}`, lines 75–78): `oneDim_nyquist_recovery`.
* Theorem 1 (`\label{thm1}`, lines 98–103, proof lines 311–343): `gTauDelta`,
  `oneDimInvCoeff`, `oneDim_convolution_inversion`, `theorem_1`, `theorem_1_Icc`,
  `theorem_1_large_product`, `theorem_1_prefactor_limit`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral ContinuousLinearMap Bornology
open scoped Real FourierTransform Interval Convolution Pointwise RealInnerProductSpace

namespace Papers.arxiv_2210_10029

/-! ### 1. Even Convex Fourier Coefficients and `C^2` Inversion on `[-1, 1]` -/

private lemma ge_zero_of_even_convex {Φ : ℝ → ℝ}
    (heven : ∀ u ∈ Icc (-1 : ℝ) 1, Φ (-u) = Φ u)
    (hconv : ConvexOn ℝ (Icc (-1 : ℝ) 1) Φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Φ 0 ≤ Φ u := by
  have hc := hconv.2
    (show -u ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (show u ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hu.1], hu.2⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (-u) + (1 / 2 : ℝ) • u = 0 by simp only [smul_eq_mul]; ring,
    smul_eq_mul, smul_eq_mul, heven u ⟨by linarith [hu.1], hu.2⟩] at hc
  linarith

private lemma monotoneOn_of_even_convex {Φ : ℝ → ℝ}
    (heven : ∀ u ∈ Icc (-1 : ℝ) 1, Φ (-u) = Φ u)
    (hconv : ConvexOn ℝ (Icc (-1 : ℝ) 1) Φ) :
    MonotoneOn Φ (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.1 with hy0 | hypos
  · obtain rfl : x = 0 := by linarith [hx.1]
    rw [← hy0]
  · let a : ℝ := 1 - x / y
    let b : ℝ := x / y
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hypos).mpr hxy)
    have hb : 0 ≤ b := div_nonneg hx.1 hypos.le
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hc := hconv.2
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hy.1], hy.2⟩) ha hb hab
    rw [show a • (0 : ℝ) + b • y = x by
      simp only [smul_eq_mul]; dsimp [a, b]; field_simp [hypos.ne']; ring,
      smul_eq_mul, smul_eq_mul] at hc
    have h0y : Φ 0 ≤ Φ y := ge_zero_of_even_convex heven hconv hy
    nlinarith

private lemma convex_diff_le_of_eq_step {Φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Icc (-1 : ℝ) 1) Φ)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ∈ Icc (-1 : ℝ) 1) (hy₂ : y₂ ∈ Icc (-1 : ℝ) 1)
    (hx12 : x₁ ≤ x₂) (hxy1 : x₁ ≤ y₁) (hstep : x₂ - x₁ = y₂ - y₁) :
    Φ x₂ - Φ x₁ ≤ Φ y₂ - Φ y₁ := by
  rcases eq_or_lt_of_le hxy1 with rfl | hx1_lt_y1
  · obtain rfl : y₂ = x₂ := by linarith
    exact le_rfl
  · rcases eq_or_lt_of_le hx12 with hxeq | hx1_lt_x2
    · obtain rfl : x₂ = x₁ := hxeq.symm
      obtain rfl : y₂ = y₁ := by linarith
      simp
    · set d : ℝ := x₂ - x₁
      set w : ℝ := y₁ - x₁
      set s : ℝ := w + d
      have hd : 0 < d := sub_pos.mpr hx1_lt_x2
      have hw : 0 < w := sub_pos.mpr hx1_lt_y1
      have hs : 0 < s := by dsimp [s]; linarith
      let a : ℝ := w / s
      let b : ℝ := d / s
      have ha : 0 ≤ a := div_nonneg hw.le hs.le
      have hb : 0 ≤ b := div_nonneg hd.le hs.le
      have hab : a + b = 1 := by dsimp [a, b, s]; field_simp [hs.ne']
      have hc1 := hconv.2 hx₁ hy₂ ha hb hab
      have hc2 := hconv.2 hx₁ hy₂ hb ha (by linarith)
      have hpt1 : a • x₁ + b • y₂ = x₂ := by
        simp only [smul_eq_mul]; dsimp [a, b, s, w, d]; field_simp [hs.ne']
        rw [show y₂ = y₁ + (x₂ - x₁) by linarith]; ring
      have hpt2 : b • x₁ + a • y₂ = y₁ := by
        simp only [smul_eq_mul]; dsimp [a, b, s, w, d]; field_simp [hs.ne']
        rw [show y₂ = y₁ + (x₂ - x₁) by linarith]; ring
      rw [hpt1, smul_eq_mul, smul_eq_mul] at hc1
      rw [hpt2, smul_eq_mul, smul_eq_mul] at hc2
      have hmul1 : s * Φ x₂ ≤ w * Φ x₁ + d * Φ y₂ := by
        have h1 := mul_le_mul_of_nonneg_left hc1 hs.le
        dsimp [a, b, s, w, d] at h1
        field_simp [hs.ne'] at h1
        linarith
      have hmul2 : s * Φ y₁ ≤ d * Φ x₁ + w * Φ y₂ := by
        have h2 := mul_le_mul_of_nonneg_left hc2 hs.le
        dsimp [a, b, s, w, d] at h2
        field_simp [hs.ne'] at h2
        linarith
      nlinarith

private lemma alternating_antitone_sum_nonneg : ∀ (k : ℕ) (I : ℕ → ℝ),
    (∀ j < k, 0 ≤ I j) → (∀ j, j + 1 < k → I (j + 1) ≤ I j) →
    0 ≤ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * I j
  | 0, _, _, _ => by simp
  | 1, I, hnn, _ => by simpa using hnn 0 zero_lt_one
  | m + 2, I, hnn, hanti => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest := alternating_antitone_sum_nonneg m (fun j ↦ I (j + 2))
      (fun j hj ↦ hnn (j + 2) (by omega)) (fun j hj ↦ hanti (j + 2) (by omega))
    have hcongr : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 2) * I (j + 2) =
        ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * I (j + 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]; norm_num
    have h01 : I 1 ≤ I 0 := hanti 0 (by omega)
    rw [hcongr]
    simp only [pow_zero, one_mul]
    have hpow1 : (-1 : ℝ) ^ 1 = -1 := by norm_num
    rw [hpow1, neg_one_mul]
    linarith

private lemma cos_nat_mul_pi_sub (k : ℕ) (s : ℝ) :
    Real.cos ((k : ℝ) * π - s) = (-1 : ℝ) ^ k * Real.cos s := by
  rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

private lemma cos_nat_mul_pi_add (k : ℕ) (s : ℝ) :
    Real.cos ((k : ℝ) * π + s) = (-1 : ℝ) ^ k * Real.cos s := by
  rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

/-- For an even convex function `Φ` on `[-1, 1]` with `Φ(0) ≥ 0`, its cosine Fourier coefficients
alternate in sign: `(-1)^n ∫_0^1 Φ(u) cos(π n u) du ≥ 0` for all `n : ℤ`. -/
theorem even_convex_cosine_coeff_sign {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Icc (-1 : ℝ) 1))
    (heven : ∀ u ∈ Icc (-1 : ℝ) 1, Φ (-u) = Φ u)
    (hconv : ConvexOn ℝ (Icc (-1 : ℝ) 1) Φ)
    (h0 : 0 ≤ Φ 0) (n : ℤ) :
    0 ≤ (-1 : ℝ) ^ n * ∫ u in (0 : ℝ)..1, Φ u * Real.cos (π * n * u) := by
  have hge0 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Φ 0 ≤ Φ u :=
    ge_zero_of_even_convex heven hconv hu
  have hmono := monotoneOn_of_even_convex heven hconv
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [zpow_zero, one_mul, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    exact intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ h0.trans (hge0 hu)
  · set k : ℕ := n.natAbs
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn0)
    have hred : (-1 : ℝ) ^ n * ∫ u in (0 : ℝ)..1, Φ u * Real.cos (π * n * u) =
        (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..1, Φ u * Real.cos (π * k * u) := by
      rcases Int.natAbs_eq n with hpos | hneg
      · rw [hpos, zpow_natCast, Int.cast_natCast]
      · have hinv : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := by
          induction k with
          | zero => norm_num
          | succ m ih => simp [pow_succ, ih]
        conv_lhs => rw [hneg]
        simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, mul_neg, neg_mul,
          Real.cos_neg, k]
        rw [hinv]
    rw [hred]
    set ω : ℝ := π * (k : ℝ)
    have hω_pos : 0 < ω := mul_pos Real.pi_pos (Nat.cast_pos.mpr hk_pos)
    have hcont_sub : ContinuousOn (fun s : ℝ ↦ Φ (1 - s / ω)) (Icc 0 ω) := by
      refine hcont.comp (by fun_prop) fun s hs ↦ ?_
      have hdiv0 : 0 ≤ s / ω := div_nonneg hs.1 hω_pos.le
      have hdiv1 : s / ω ≤ 1 := (div_le_one hω_pos).mpr hs.2
      exact ⟨by linarith, by linarith⟩
    have hint_sub : ∀ a b : ℝ, a ∈ Icc 0 ω → b ∈ Icc 0 ω →
        IntervalIntegrable (fun s : ℝ ↦ Φ (1 - s / ω) * Real.cos s) volume a b := by
      intro a b ha hb
      exact ((hcont_sub.mul Real.continuous_cos.continuousOn).mono
        (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hcov : (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..1, Φ u * Real.cos (π * k * u) =
        ω⁻¹ * ∫ s in (0 : ℝ)..ω, Φ (1 - s / ω) * Real.cos s := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ Φ u * Real.cos (ω * u)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [sub_zero, sub_self] at h1
      have h2 := intervalIntegral.integral_comp_mul_left
        (fun s : ℝ ↦ Φ (1 - s / ω) * Real.cos (ω * (1 - s / ω))) hω_pos.ne' (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at h2
      have hcongr1 : ∫ u in (0 : ℝ)..1, Φ (1 - (ω * u) / ω) * Real.cos (ω * (1 - (ω * u) / ω)) =
          ∫ u in (0 : ℝ)..1, Φ (1 - u) * Real.cos (ω * (1 - u)) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [mul_div_cancel_left₀ u hω_pos.ne']
      have hcongr2 : (-1 : ℝ) ^ k * ∫ s in (0 : ℝ)..ω,
            Φ (1 - s / ω) * Real.cos (ω * (1 - s / ω)) =
          ∫ s in (0 : ℝ)..ω, Φ (1 - s / ω) * Real.cos s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have harg : ω * (1 - s / ω) = (k : ℝ) * π - s := by
          dsimp [ω]; field_simp [hω_pos.ne']
        rw [harg, cos_nat_mul_pi_sub]
        have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℝ) ^ k * (Φ (1 - s / ω) * ((-1 : ℝ) ^ k * Real.cos s))
            = (((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k)) * (Φ (1 - s / ω) * Real.cos s) := by ring
          _ = Φ (1 - s / ω) * Real.cos s := by rw [hsq, one_mul]
      have hω_eq : π * (k : ℝ) = ω := rfl
      rw [hω_eq, ← h1, ← hcongr1, h2]
      calc (-1 : ℝ) ^ k * (ω⁻¹ * ∫ s in (0 : ℝ)..ω,
              Φ (1 - s / ω) * Real.cos (ω * (1 - s / ω)))
          = ω⁻¹ * ((-1 : ℝ) ^ k * ∫ s in (0 : ℝ)..ω,
              Φ (1 - s / ω) * Real.cos (ω * (1 - s / ω))) := by ring
        _ = ω⁻¹ * ∫ s in (0 : ℝ)..ω, Φ (1 - s / ω) * Real.cos s := by rw [hcongr2]
    let I : ℕ → ℝ := fun j ↦ ∫ t in (0 : ℝ)..π, Φ (1 - ((j : ℝ) * π + t) / ω) * Real.cos t
    have hsplit : ∀ m : ℕ, m ≤ k →
        ∫ s in (0 : ℝ)..((m : ℝ) * π), Φ (1 - s / ω) * Real.cos s =
          ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * I j := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
        have hm0 : (m : ℝ) * π ∈ Icc 0 ω := ⟨by positivity [Real.pi_pos], by
          dsimp [ω]
          nlinarith [Real.pi_pos, (Nat.cast_le.mpr (Nat.le_of_succ_le hm) : (m : ℝ) ≤ k)]⟩
        have hm1 : ((m + 1 : ℕ) : ℝ) * π ∈ Icc 0 ω := ⟨by positivity [Real.pi_pos], by
          dsimp [ω]; nlinarith [Real.pi_pos, (Nat.cast_le.mpr hm : ((m + 1 : ℕ) : ℝ) ≤ k)]⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_sub 0 ((m : ℝ) * π) ⟨le_rfl, hω_pos.le⟩ hm0)
          (hint_sub ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π) hm0 hm1)]
        congr 1
        have hsh := intervalIntegral.integral_comp_add_left
          (fun s : ℝ ↦ Φ (1 - s / ω) * Real.cos s) ((m : ℝ) * π) (a := (0 : ℝ)) (b := π)
        simp only [add_zero, show (m : ℝ) * π + π = ((m + 1 : ℕ) : ℝ) * π by push_cast; ring] at hsh
        rw [← hsh]
        dsimp [I]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [cos_nat_mul_pi_add]; ring
    have hfold : ∀ j : ℕ, j < k →
        I j = ∫ t in (0 : ℝ)..(π / 2),
          (Φ (1 - ((j : ℝ) * π + t) / ω) - Φ (1 - ((j : ℝ) * π + (π - t)) / ω)) * Real.cos t := by
      intro j hj
      dsimp [I]
      have hshift_int : IntervalIntegrable
          (fun t : ℝ ↦ Φ (1 - ((j : ℝ) * π + t) / ω) * Real.cos t) volume 0 π := by
        refine ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le ?_
        refine (hcont_sub.comp (by fun_prop) fun t ht ↦ ?_).mul Real.continuous_cos.continuousOn
        have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
        exact ⟨by positivity [Real.pi_pos, ht.1], by dsimp [ω]; nlinarith [Real.pi_pos, ht.2, hjk]⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hshift_int.mono_set (uIcc_subset_uIcc_left (by
          rw [uIcc_of_le Real.pi_pos.le]; exact ⟨by positivity, half_le_self Real.pi_pos.le⟩)))
        (hshift_int.mono_set (uIcc_subset_uIcc_right (by
          rw [uIcc_of_le Real.pi_pos.le]; exact ⟨by positivity, half_le_self Real.pi_pos.le⟩)))]
      have hright : ∫ t in (π / 2)..π, Φ (1 - ((j : ℝ) * π + t) / ω) * Real.cos t =
          -(∫ t in (0 : ℝ)..(π / 2),
            Φ (1 - ((j : ℝ) * π + (π - t)) / ω) * Real.cos t) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun t : ℝ ↦ Φ (1 - ((j : ℝ) * π + t) / ω) * Real.cos t) π (a := (0 : ℝ)) (b := π / 2)
        rw [sub_zero, show π - π / 2 = π / 2 by ring] at hsub
        rw [← hsub, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Real.cos_pi_sub]; ring
      have hsub_right : IntervalIntegrable
          (fun t : ℝ ↦ Φ (1 - ((j : ℝ) * π + (π - t)) / ω) * Real.cos t) volume 0 (π / 2) := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]) ?_
        refine (hcont_sub.comp (by fun_prop) fun t ht ↦ ?_).mul Real.continuous_cos.continuousOn
        have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
        have hpt : 0 ≤ π - t := by linarith [Real.pi_pos, ht.2]
        exact ⟨by positivity [Real.pi_pos, hpt], by dsimp [ω]; nlinarith [Real.pi_pos, ht.1, hjk]⟩
      rw [hright, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
        (hshift_int.mono_set (uIcc_subset_uIcc_left (by
          rw [uIcc_of_le Real.pi_pos.le]; exact ⟨by positivity, half_le_self Real.pi_pos.le⟩)))
        hsub_right]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hI_nn : ∀ j < k, 0 ≤ I j := by
      intro j hj
      rw [hfold j hj]
      refine intervalIntegral.integral_nonneg (by positivity [Real.pi_pos]) fun t ht ↦ ?_
      have hcos_nn : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
      have hpt : 0 ≤ π - t := by linarith [Real.pi_pos, ht.2]
      have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
      have hx1_mem : 1 - ((j : ℝ) * π + (π - t)) / ω ∈ Icc 0 1 := by
        have hnum_nn : 0 ≤ (j : ℝ) * π + (π - t) := by positivity [Real.pi_pos, hpt]
        have hnum_le : (j : ℝ) * π + (π - t) ≤ ω := by
          dsimp [ω]; nlinarith [Real.pi_pos, ht.1, hjk]
        exact ⟨sub_nonneg.mpr ((div_le_one hω_pos).mpr hnum_le),
          sub_le_self 1 (div_nonneg hnum_nn hω_pos.le)⟩
      have hx2_mem : 1 - ((j : ℝ) * π + t) / ω ∈ Icc 0 1 := by
        have hnum_nn : 0 ≤ (j : ℝ) * π + t := by positivity [Real.pi_pos, ht.1]
        have hnum_le : (j : ℝ) * π + t ≤ ω := by
          dsimp [ω]; nlinarith [Real.pi_pos, ht.2, hjk]
        exact ⟨sub_nonneg.mpr ((div_le_one hω_pos).mpr hnum_le),
          sub_le_self 1 (div_nonneg hnum_nn hω_pos.le)⟩
      have hle_arg : 1 - ((j : ℝ) * π + (π - t)) / ω ≤ 1 - ((j : ℝ) * π + t) / ω := by
        have hnum : (j : ℝ) * π + t ≤ (j : ℝ) * π + (π - t) := by linarith [ht.2]
        linarith [div_le_div_of_nonneg_right hnum hω_pos.le]
      exact mul_nonneg (sub_nonneg.mpr (hmono hx1_mem hx2_mem hle_arg)) hcos_nn
    have hI_anti : ∀ j, j + 1 < k → I (j + 1) ≤ I j := by
      intro j hj
      rw [hfold (j + 1) hj, hfold j (Nat.lt_of_succ_lt hj)]
      have hjk1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.lt_of_succ_lt hj
      have hjk2 : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hj
      have hint_j : IntervalIntegrable
          (fun t : ℝ ↦ (Φ (1 - ((j : ℝ) * π + t) / ω) -
            Φ (1 - ((j : ℝ) * π + (π - t)) / ω)) * Real.cos t) volume 0 (π / 2) := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]) ?_
        refine (((hcont_sub.comp (by fun_prop) fun t ht ↦ ?_).sub
          (hcont_sub.comp (by fun_prop) fun t ht ↦ ?_)).mul
          Real.continuous_cos.continuousOn).congr (fun _ _ ↦ rfl)
        · exact ⟨by positivity [Real.pi_pos, ht.1], by
            dsimp [ω]; nlinarith [Real.pi_pos, ht.2, hjk1]⟩
        · have hpt : 0 ≤ π - t := by linarith [Real.pi_pos, ht.2]
          exact ⟨by positivity [Real.pi_pos, hpt], by
            dsimp [ω]; nlinarith [Real.pi_pos, ht.1, hjk1]⟩
      have hint_j1 : IntervalIntegrable
          (fun t : ℝ ↦ (Φ (1 - (((j + 1 : ℕ) : ℝ) * π + t) / ω) -
            Φ (1 - (((j + 1 : ℕ) : ℝ) * π + (π - t)) / ω)) * Real.cos t) volume 0 (π / 2) := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]) ?_
        refine (((hcont_sub.comp (by fun_prop) fun t ht ↦ ?_).sub
          (hcont_sub.comp (by fun_prop) fun t ht ↦ ?_)).mul
          Real.continuous_cos.continuousOn).congr (fun _ _ ↦ rfl)
        · exact ⟨by positivity [Real.pi_pos, ht.1], by
            dsimp [ω]; push_cast; nlinarith [Real.pi_pos, ht.2, hjk2]⟩
        · have hpt : 0 ≤ π - t := by linarith [Real.pi_pos, ht.2]
          exact ⟨by positivity [Real.pi_pos, hpt], by
            dsimp [ω]; push_cast; nlinarith [Real.pi_pos, ht.1, hjk2]⟩
      refine intervalIntegral.integral_mono_on (by positivity [Real.pi_pos]) hint_j1 hint_j
        fun t ht ↦ ?_
      have hcos_nn : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
      have hpt : 0 ≤ π - t := by linarith [Real.pi_pos, ht.2]
      set x₁ : ℝ := 1 - (((j + 1 : ℕ) : ℝ) * π + (π - t)) / ω
      set x₂ : ℝ := 1 - (((j + 1 : ℕ) : ℝ) * π + t) / ω
      set y₁ : ℝ := 1 - ((j : ℝ) * π + (π - t)) / ω
      set y₂ : ℝ := 1 - ((j : ℝ) * π + t) / ω
      have hx1_mem : x₁ ∈ Icc (-1 : ℝ) 1 := by
        have hnum_nn : 0 ≤ ((j + 1 : ℕ) : ℝ) * π + (π - t) := by positivity [Real.pi_pos, hpt]
        have hnum_le : ((j + 1 : ℕ) : ℝ) * π + (π - t) ≤ ω := by
          dsimp [ω]; push_cast; nlinarith [Real.pi_pos, ht.1, hjk2]
        exact ⟨by linarith [(div_le_one hω_pos).mpr hnum_le],
          sub_le_self 1 (div_nonneg hnum_nn hω_pos.le)⟩
      have hy2_mem : y₂ ∈ Icc (-1 : ℝ) 1 := by
        have hnum_nn : 0 ≤ (j : ℝ) * π + t := by positivity [Real.pi_pos, ht.1]
        have hnum_le : (j : ℝ) * π + t ≤ ω := by
          dsimp [ω]; nlinarith [Real.pi_pos, ht.2, hjk1]
        exact ⟨by linarith [(div_le_one hω_pos).mpr hnum_le],
          sub_le_self 1 (div_nonneg hnum_nn hω_pos.le)⟩
      have hx12 : x₁ ≤ x₂ := by
        dsimp [x₁, x₂]
        have hnum : ((j + 1 : ℕ) : ℝ) * π + t ≤ ((j + 1 : ℕ) : ℝ) * π + (π - t) := by
          linarith [ht.2]
        linarith [div_le_div_of_nonneg_right hnum hω_pos.le]
      have hxy1 : x₁ ≤ y₁ := by
        dsimp [x₁, y₁]
        have hnum : (j : ℝ) * π + (π - t) ≤ ((j + 1 : ℕ) : ℝ) * π + (π - t) := by
          push_cast; nlinarith [Real.pi_pos]
        linarith [div_le_div_of_nonneg_right hnum hω_pos.le]
      have hstep : x₂ - x₁ = y₂ - y₁ := by
        dsimp [x₁, x₂, y₁, y₂]; push_cast; ring
      exact mul_le_mul_of_nonneg_right (convex_diff_le_of_eq_step hconv hx1_mem hy2_mem
        hx12 hxy1 hstep) hcos_nn
    have hsp := hsplit k le_rfl
    have hω_comm : ω = (k : ℝ) * π := by dsimp [ω]; ring
    rw [← hω_comm] at hsp
    rw [hcov, hsp]
    exact mul_nonneg (inv_nonneg.mpr hω_pos.le)
      (alternating_antitone_sum_nonneg k I hI_nn hI_anti)

private lemma eq_zero_of_continuousOn_of_ae_eq_zero {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc (0 : ℝ) 1))
    (hae : g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    g x = 0 := by
  by_contra hgx
  have hnhds : {y : ℝ | g y ≠ 0} ∈ nhdsWithin x (Icc (0 : ℝ) 1) :=
    (hcont x hx).tendsto (isOpen_ne.mem_nhds hgx)
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hnhds
  have hopen : IsOpen (Metric.ball x r ∩ Ioo (0 : ℝ) 1) := Metric.isOpen_ball.inter isOpen_Ioo
  have hne : (Metric.ball x r ∩ Ioo (0 : ℝ) 1).Nonempty := by
    let δ : ℝ := min (r / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
    by_cases hx_half : x ≤ 1 / 2
    · refine ⟨x + δ, ?_, ⟨by linarith [hx.1], by linarith⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt_r
    · refine ⟨x - δ, ?_, ⟨by linarith, by linarith [hx.2]⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_r
  have hpos : 0 < volume (Metric.ball x r ∩ Ioo (0 : ℝ) 1) := hopen.measure_pos volume hne
  have hsub_ioc : Metric.ball x r ∩ Ioo (0 : ℝ) 1 ⊆ Ioc (0 : ℝ) 1 :=
    fun y hy ↦ ⟨hy.2.1, hy.2.2.le⟩
  have hae' : ∀ᵐ y ∂volume, y ∈ Ioc (0 : ℝ) 1 → g y = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mp hae
  rw [ae_iff] at hae'
  have hmeas0 : volume (Metric.ball x r ∩ Ioo (0 : ℝ) 1) = 0 := by
    refine measure_mono_null ?_ hae'
    intro y hy h_imp
    exact hr_sub ⟨hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩ (h_imp (hsub_ioc hy))
  exact hpos.ne' hmeas0

/-- Fourier series inversion on `[-1, 1]` for an even `C^2` function `Φ`. -/
theorem even_c2_fourierSeries_eq {Φ Φ' Φ'' : ℝ → ℝ}
    (hΦ' : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivAt Φ (Φ' u) u)
    (hΦ'' : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivAt Φ' (Φ'' u) u)
    (hΦ''_cont : ContinuousOn Φ'' (Icc (-1 : ℝ) 1))
    (heven : ∀ u ∈ Icc (-1 : ℝ) 1, Φ (-u) = Φ u) :
    let c : ℤ → ℝ := fun n ↦ (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Φ u * Real.cos (π * n * u)
    Summable (fun n : ℤ ↦ ‖(c n : ℂ)‖) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1,
        (Φ u : ℂ) = ∑' n : ℤ, (c n : ℂ) * Real.fourierChar (-(n : ℝ) * u / 2) := by
  intro c
  have hΦ_cont : ContinuousOn Φ (Icc (-1 : ℝ) 1) :=
    fun u hu ↦ (hΦ' u hu).continuousAt.continuousWithinAt
  have hΦ'_cont : ContinuousOn Φ' (Icc (-1 : ℝ) 1) :=
    fun u hu ↦ (hΦ'' u hu).continuousAt.continuousWithinAt
  have hodd_end : Φ' (-1) = -Φ' 1 := by
    have hodd_ioo : ∀ u ∈ Ioo (-1 : ℝ) 1, Φ' (-u) = -Φ' u := by
      intro u hu
      have h1 : HasDerivAt (fun s : ℝ ↦ Φ (-s)) (-Φ' (-u)) u :=
        ((hΦ' (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).comp u
          (hasDerivAt_neg u)).congr_deriv (by ring)
      have heq : (fun s : ℝ ↦ Φ (-s)) =ᶠ[𝓝 u] Φ := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
        exact heven s ⟨hs.1.le, hs.2.le⟩
      have h2 : HasDerivAt (fun s : ℝ ↦ Φ (-s)) (Φ' u) u :=
        (hΦ' u ⟨hu.1.le, hu.2.le⟩).congr_of_eventuallyEq heq
      linarith [h1.unique h2]
    have hlim1 : Tendsto (fun u : ℝ ↦ Φ' (-u)) (𝓝[<] 1) (𝓝 (Φ' (-1))) := by
      have hc1 : ContinuousWithinAt Φ' (Icc (-1 : ℝ) 1) (-1) :=
        hΦ'_cont (-1) ⟨le_rfl, by norm_num⟩
      refine hc1.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · simpa using (continuous_neg.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with u hu
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hlim2 : Tendsto (fun u : ℝ ↦ -Φ' u) (𝓝[<] 1) (𝓝 (-Φ' 1)) := by
      have hc2 : ContinuousWithinAt Φ' (Icc (-1 : ℝ) 1) 1 :=
        hΦ'_cont 1 ⟨by norm_num, le_rfl⟩
      refine (hc2.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)).neg
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with u hu
      exact ⟨hu.1.le, hu.2.le⟩
    have hev : (fun u : ℝ ↦ Φ' (-u)) =ᶠ[𝓝[<] 1] fun u : ℝ ↦ -Φ' u := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with u hu
      exact hodd_ioo u hu
    exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hΦ''_cont
  set K : ℝ := (|Φ' 1| + |M|) / π ^ 2
  have hc_bound : ∀ n : ℤ, n ≠ 0 → |c n| ≤ K / (n : ℝ) ^ 2 := by
    intro n hn
    set ω : ℝ := π * (n : ℝ)
    have hω : ω ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := Φ) (v := fun x : ℝ ↦ Real.sin (ω * x) / ω)
      (u' := Φ') (v' := fun x : ℝ ↦ Real.cos (ω * x))
      (fun x hx ↦ by rw [uIcc_of_le (by norm_num)] at hx; exact hΦ' x hx)
      (fun x _ ↦ (((Real.hasDerivAt_sin (ω * x)).comp x
        ((hasDerivAt_id x).const_mul ω)).div_const ω).congr_deriv (by field_simp [hω]))
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1) (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1) (by fun_prop))
    have hsin1 : Real.sin (ω * 1) = 0 := by
      rw [mul_one, show ω = (n : ℝ) * π by dsimp [ω]; ring, Real.sin_int_mul_pi]
    have hsinm1 : Real.sin (ω * (-1)) = 0 := by
      rw [show ω * (-1) = ((-n : ℤ) : ℝ) * π by dsimp [ω]; push_cast; ring, Real.sin_int_mul_pi]
    rw [hsin1, hsinm1] at hibp1
    simp only [zero_div, mul_zero, sub_self] at hibp1
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := Φ') (v := fun x : ℝ ↦ -Real.cos (ω * x) / ω)
      (u' := Φ'') (v' := fun x : ℝ ↦ Real.sin (ω * x))
      (fun x hx ↦ by rw [uIcc_of_le (by norm_num)] at hx; exact hΦ'' x hx)
      (fun x _ ↦ (((Real.hasDerivAt_cos (ω * x)).comp x
        ((hasDerivAt_id x).const_mul ω)).neg.div_const ω).congr_deriv
        (by field_simp [hω]))
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1) (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1) (by fun_prop))
    have hcos_neg : Real.cos (ω * (-1)) = Real.cos (ω * 1) := by
      rw [show ω * (-1) = -(ω * 1) by ring, Real.cos_neg]
    have hp1 : ∫ u in (-1 : ℝ)..1, Φ' u * (Real.sin (ω * u) / ω) =
        ω⁻¹ * ∫ u in (-1 : ℝ)..1, Φ' u * Real.sin (ω * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    have hdiv_pull : ∫ u in (-1 : ℝ)..1, Φ'' u * (-Real.cos (ω * u) / ω) =
        (-1 / ω) * ∫ u in (-1 : ℝ)..1, Φ'' u * Real.cos (ω * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    have hcn_eq : c n = (Φ' 1 * Real.cos (ω * 1) -
        (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Φ'' u * Real.cos (ω * u)) / ω ^ 2 := by
      dsimp [c]
      have hω_eq : π * (n : ℝ) = ω := rfl
      rw [hω_eq, hibp1, hp1, hibp2, hodd_end, hcos_neg, hdiv_pull]
      field_simp [hω]; ring
    have hint_bdd : |∫ u in (-1 : ℝ)..1, Φ'' u * Real.cos (ω * u)| ≤ 2 * |M| := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
      have hle : ∫ u in (-1 : ℝ)..1, ‖Φ'' u * Real.cos (ω * u)‖ ≤
          ∫ _u in (-1 : ℝ)..1, |M| := by
        refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
          (ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
            ((ContinuousOn.mul (f := fun x : ℝ ↦ Φ'' x) hΦ''_cont
              (show ContinuousOn (fun x : ℝ ↦ Real.cos (ω * x)) (Icc (-1 : ℝ) 1) from
                (Real.continuous_cos.comp
                  (continuous_const.mul continuous_id)).continuousOn)).norm))
          intervalIntegrable_const fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hb := hM u hu
        rw [Real.norm_eq_abs] at hb
        calc |Φ'' u| * |Real.cos (ω * u)|
            ≤ |M| * 1 := mul_le_mul (hb.trans (le_abs_self M)) (Real.abs_cos_le_one _)
              (abs_nonneg _) (abs_nonneg M)
          _ = |M| := mul_one _
      have hconst : ∫ _u in (-1 : ℝ)..1, |M| = 2 * |M| := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
    rw [hcn_eq, abs_div, abs_sq]
    have hnum_bdd : |Φ' 1 * Real.cos (ω * 1) -
        (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Φ'' u * Real.cos (ω * u)| ≤ |Φ' 1| + |M| := by
      have hsub := abs_sub (Φ' 1 * Real.cos (ω * 1))
        ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Φ'' u * Real.cos (ω * u))
      have h1 : |Φ' 1 * Real.cos (ω * 1)| ≤ |Φ' 1| := by
        rw [abs_mul]; nlinarith [Real.abs_cos_le_one (ω * 1), abs_nonneg (Φ' 1)]
      have h2 : |(1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Φ'' u * Real.cos (ω * u)| ≤ |M| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      linarith
    calc |Φ' 1 * Real.cos (ω * 1) -
            (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Φ'' u * Real.cos (ω * u)| / ω ^ 2
        ≤ (|Φ' 1| + |M|) / ω ^ 2 := div_le_div_of_nonneg_right hnum_bdd (sq_nonneg ω)
      _ = K / (n : ℝ) ^ 2 := by dsimp [K, ω]; field_simp [Real.pi_ne_zero, Int.cast_ne_zero.mpr hn]
  have hsum_norm : Summable (fun n : ℤ ↦ ‖(c n : ℂ)‖) := by
    have hnat : Summable (fun k : ℕ ↦ K / (k : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left K
    have hfin0 : {k : ℕ | ¬ (k ≠ 0)}.Finite := by
      simp
    have hint : Summable (fun n : ℤ ↦ if n = 0 then |c 0| else K / (n : ℝ) ^ 2) := by
      refine Summable.of_nat_of_neg ?_ ?_
      · refine hnat.congr_cofinite ?_
        filter_upwards [Filter.eventually_cofinite.mpr hfin0] with k hk
        simp [hk]
      · refine hnat.congr_cofinite ?_
        filter_upwards [Filter.eventually_cofinite.mpr hfin0] with k hk
        have hk' : (-(k : ℤ)) ≠ 0 := by omega
        simp [hk', Int.cast_neg]
    refine hint.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]; exact hc_bound n hn
  refine ⟨hsum_norm, fun u hu ↦ ?_⟩
  have hsum_real : Summable (fun n : ℤ ↦ |c n|) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hsum_norm
  let S : ℝ → ℝ := fun t ↦ ∑' n : ℤ, c n * Real.cos (π * n * t)
  have hS_cont : Continuous S := by
    refine continuous_tsum (fun n ↦ (Real.continuous_cos.comp (by fun_prop)).const_mul (c n))
      hsum_real fun n t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hc_neg : ∀ n : ℤ, c (-n) = c n := fun n ↦ by
    dsimp [c]; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Int.cast_neg, mul_neg, neg_mul, Real.cos_neg]
  have hc_half : ∀ n : ℤ, c n = ∫ t in (0 : ℝ)..1, Φ t * Real.cos (π * n * t) := by
    intro n
    have hint_full : IntervalIntegrable
        (fun t : ℝ ↦ Φ t * Real.cos (π * n * t)) volume (-1) 1 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        (ContinuousOn.mul (f := fun t : ℝ ↦ Φ t) hΦ_cont
          (show ContinuousOn (fun t : ℝ ↦ Real.cos (π * n * t)) (Icc (-1 : ℝ) 1) from
            (Real.continuous_cos.comp
              (continuous_const.mul continuous_id)).continuousOn))
    rw [show c n = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, Φ t * Real.cos (π * n * t) from rfl,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_full.mono_set (uIcc_subset_uIcc_left (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))
        (hint_full.mono_set (uIcc_subset_uIcc_right (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))]
    have hleft : ∫ t in (-1 : ℝ)..0, Φ t * Real.cos (π * n * t) =
        ∫ t in (0 : ℝ)..1, Φ t * Real.cos (π * n * t) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun t : ℝ ↦ Φ t * Real.cos (π * n * t))
      simp only [neg_zero] at h; rw [← h]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [heven t ⟨by linarith [ht.1], ht.2⟩,
        show π * (n : ℝ) * -t = -(π * (n : ℝ) * t) by ring, Real.cos_neg]
    rw [hleft]; ring
  have hortho : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, (S t - Φ t) * Real.cos (π * k * t) = 0 := by
    intro k
    have hS_int : IntervalIntegrable (fun t : ℝ ↦ S t * Real.cos (π * k * t)) volume 0 1 :=
      (hS_cont.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable 0 1
    have hΦ_int : IntervalIntegrable (fun t : ℝ ↦ Φ t * Real.cos (π * k * t)) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
        (ContinuousOn.mul (f := fun t : ℝ ↦ Φ t)
          (hΦ_cont.mono (Icc_subset_Icc (by norm_num) le_rfl))
          (show ContinuousOn (fun t : ℝ ↦ Real.cos (π * k * t)) (Icc (0 : ℝ) 1) from
            (Real.continuous_cos.comp
              (continuous_const.mul continuous_id)).continuousOn))
    simp_rw [sub_mul]
    have hck : c (k : ℤ) = ∫ t in (0 : ℝ)..1, Φ t * Real.cos (π * (k : ℝ) * t) := by
      simpa using hc_half (k : ℤ)
    rw [intervalIntegral.integral_sub hS_int hΦ_int, sub_eq_zero, ← hck]
    have hterm_int : ∀ n : ℤ,
        Integrable (fun t : ℝ ↦ (c n * Real.cos (π * n * t)) * Real.cos (π * k * t))
          (volume.restrict (Ioc 0 1)) := fun n ↦
      ((Real.continuous_cos.comp (by fun_prop)).const_mul (c n) |>.mul
        (Real.continuous_cos.comp (by fun_prop))).integrableOn_Ioc
    have hterm_sum : Summable (fun n : ℤ ↦
        ∫ t : ℝ, ‖(c n * Real.cos (π * n * t)) * Real.cos (π * k * t)‖
          ∂(volume.restrict (Ioc 0 1))) := by
      refine hsum_real.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      calc ∫ t : ℝ, ‖(c n * Real.cos (π * n * t)) * Real.cos (π * k * t)‖
              ∂(volume.restrict (Ioc 0 1))
          ≤ ∫ _t : ℝ, |c n| ∂(volume.restrict (Ioc 0 1)) := by
            refine integral_mono (hterm_int n).norm (integrable_const _) fun t ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 : |c n| * |Real.cos (π * n * t)| ≤ |c n| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            have h2 : |c n| * |Real.cos (π * n * t)| * |Real.cos (π * k * t)| ≤ |c n| * 1 * 1 :=
              mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            linarith
        _ = |c n| := by simp
    have hswap := integral_tsum_of_summable_integral_norm hterm_int hterm_sum
    have hrew : (∫ t in (0 : ℝ)..1, S t * Real.cos (π * k * t)) =
        ∑' n : ℤ, ∫ t in (0 : ℝ)..1, (c n * Real.cos (π * n * t)) * Real.cos (π * k * t) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      have hmul_in : (∫ t in Ioc (0 : ℝ) 1, S t * Real.cos (π * k * t)) =
          ∫ t in Ioc (0 : ℝ) 1, ∑' n : ℤ, (c n * Real.cos (π * n * t)) * Real.cos (π * k * t) := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp [S]
        rw [← tsum_mul_right]
      rw [hmul_in, ← hswap]
    rw [hrew]
    have hmode : ∀ n : ℤ,
        (∫ t in (0 : ℝ)..1, (c n * Real.cos (π * n * t)) * Real.cos (π * k * t)) =
          if n = (k : ℤ) ∨ n = -(k : ℤ) then
            (if k = 0 then c 0 else c n / 2)
          else 0 := by
      intro n
      have hpull : (∫ t in (0 : ℝ)..1, (c n * Real.cos (π * n * t)) * Real.cos (π * k * t)) =
          c n * ∫ t in (0 : ℝ)..1,
            Real.cos ((n.natAbs : ℝ) * π * (t - 0) / (1 - 0)) *
              Real.cos ((k : ℝ) * π * (t - 0) / (1 - 0)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [sub_zero, div_one]
        have hcos_abs : Real.cos (π * (n : ℝ) * t) = Real.cos ((n.natAbs : ℝ) * π * t) := by
          rcases Int.natAbs_eq n with hpos | hneg
          · conv_lhs => rw [hpos]
            simp [mul_comm]
          · conv_lhs => rw [hneg]
            simp [Int.cast_neg, mul_neg, Real.cos_neg, mul_comm]
        rw [hcos_abs, show π * (k : ℝ) * t = (k : ℝ) * π * t by ring]; ring
      rw [hpull]
      by_cases hmk : n.natAbs = k
      · have hor : n = (k : ℤ) ∨ n = -(k : ℤ) := by
          rcases Int.natAbs_eq n with hpos | hneg
          · left; omega
          · right; omega
        rw [hmk]
        simp_rw [← sq]
        rw [TauCeti.integral_cos_sq k]
        simp only [hor, ↓reduceIte, sub_zero]
        split_ifs with hk0
        · have hn0 : n = 0 := by omega
          subst hn0; simp
        · ring
      · have hnor : ¬ (n = (k : ℤ) ∨ n = -(k : ℤ)) := by omega
        rw [TauCeti.integral_cos_mul_cos_eq_zero hmk]
        simp [hnor]
    simp_rw [hmode]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro n hn
        have hne0 : n ≠ 0 := hn
        simp [hne0]
    · have hpair : ({(k : ℤ), -(k : ℤ)} : Finset ℤ).sum
          (fun n : ℤ ↦ if n = (k : ℤ) ∨ n = -(k : ℤ) then
            (if k = 0 then c 0 else c n / 2) else 0) = c k := by
        rw [Finset.sum_pair (by omega : (k : ℤ) ≠ -(k : ℤ))]
        simp [hk_pos.ne', hc_neg k]
      rw [← hpair, tsum_eq_sum]
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2]
  have hdiff_cont01 : ContinuousOn (fun t : ℝ ↦ S t - Φ t) (Icc (0 : ℝ) 1) :=
    (hS_cont.continuousOn.sub hΦ_cont).mono (Icc_subset_Icc (by norm_num) le_rfl)
  have hae0 : (fun t : ℝ ↦ S t - Φ t) =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
    refine TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero ?_ fun k ↦ ?_
    · exact hdiff_cont01.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioc Ioc_subset_Icc_self 2
    · convert hortho k using 2
      ext t; ring_nf
  have hS_eq_Φ : ∀ t ∈ Icc (-1 : ℝ) 1, S t = Φ t := by
    intro t ht
    by_cases ht0 : 0 ≤ t
    · exact sub_eq_zero.mp (eq_zero_of_continuousOn_of_ae_eq_zero
        hdiff_cont01 hae0 ⟨ht0, ht.2⟩)
    · push Not at ht0
      have hSev : S (-t) = S t := by
        dsimp [S]; refine tsum_congr fun n ↦ ?_
        rw [show π * (n : ℝ) * -t = -(π * (n : ℝ) * t) by ring, Real.cos_neg]
      rw [← hSev, ← heven t ht]
      exact sub_eq_zero.mp (eq_zero_of_continuousOn_of_ae_eq_zero
        hdiff_cont01 hae0 ⟨by linarith, by linarith [ht.1]⟩)
  rw [← hS_eq_Φ u hu]
  have hsum_c : Summable (fun n : ℤ ↦ (c n : ℂ) * Real.fourierChar (-(n : ℝ) * u / 2)) := by
    refine hsum_norm.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hcos_sum : (S u : ℂ) = ∑' n : ℤ, (c n : ℂ) * Real.cos (π * n * u) := by
    have hsum_term : Summable (fun n : ℤ ↦ c n * Real.cos (π * n * u)) :=
      Summable.of_norm_bounded hsum_real fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    dsimp [S]
    exact (Complex.ofRealCLM.map_tsum hsum_term).trans
      (tsum_congr fun n ↦ by simp [Complex.ofRealCLM_apply])
  have hsin_sum : (∑' n : ℤ, (c n : ℂ) * Real.sin (π * n * u)) = 0 := by
    have hsw := (Equiv.neg ℤ).tsum_eq
      (fun n : ℤ ↦ (c n : ℂ) * Real.sin (π * n * u))
    simp only [Equiv.neg_apply] at hsw
    have hneg_term : (fun n : ℤ ↦ (c (-n) : ℂ) * Real.sin (π * ((-n : ℤ) : ℝ) * u)) =
        fun n : ℤ ↦ -((c n : ℂ) * Real.sin (π * n * u)) := by
      ext n; rw [hc_neg n]
      simp only [Int.cast_neg, mul_neg, neg_mul, Real.sin_neg, Complex.ofReal_neg, mul_neg]
    rw [hneg_term, tsum_neg] at hsw
    have h2 : (2 : ℂ) * ∑' n : ℤ, (c n : ℂ) * Real.sin (π * n * u) = 0 := by
      linear_combination -hsw
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hdecomp : (∑' n : ℤ, (c n : ℂ) * Real.fourierChar (-(n : ℝ) * u / 2)) =
      (∑' n : ℤ, (c n : ℂ) * Real.cos (π * n * u)) -
        Complex.I * (∑' n : ℤ, (c n : ℂ) * Real.sin (π * n * u)) := by
    have hs1 : Summable (fun n : ℤ ↦ (c n : ℂ) * Real.cos (π * n * u)) :=
      hsum_norm.of_norm_bounded fun n ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hs2 : Summable (fun n : ℤ ↦ Complex.I * ((c n : ℂ) * Real.sin (π * n * u))) := by
      refine hsum_norm.of_norm_bounded fun n ↦ ?_
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [← tsum_mul_left (a := Complex.I), ← hs1.tsum_sub hs2]
    refine tsum_congr fun n ↦ ?_
    rw [Real.fourierChar_apply, Complex.exp_ofReal_mul_I]
    push_cast
    have harg : (2 : ℂ) * π * (-(n : ℂ) * u / 2) = -((π : ℂ) * n * u) := by ring
    rw [harg, Complex.cos_neg, Complex.sin_neg]; ring
  rw [hdecomp, hsin_sum, mul_zero, sub_zero, ← hcos_sum]

/-- For an even `C^2` convex function `Φ` on `[-1, 1]` with `Φ(0) ≥ 0`, the `ℓ¹` sum of its
Fourier coefficients equals `Φ(1)`. -/
theorem tsum_norm_even_convex_c2_coeff {Φ Φ' Φ'' : ℝ → ℝ}
    (hΦ' : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivAt Φ (Φ' u) u)
    (hΦ'' : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivAt Φ' (Φ'' u) u)
    (hΦ''_cont : ContinuousOn Φ'' (Icc (-1 : ℝ) 1))
    (heven : ∀ u ∈ Icc (-1 : ℝ) 1, Φ (-u) = Φ u)
    (hconv : ConvexOn ℝ (Icc (-1 : ℝ) 1) Φ)
    (h0 : 0 ≤ Φ 0) :
    let c : ℤ → ℝ := fun n ↦ (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Φ u * Real.cos (π * n * u)
    ∑' n : ℤ, ‖(c n : ℂ)‖ = Φ 1 := by
  intro c
  obtain ⟨hsum, hseries⟩ := even_c2_fourierSeries_eq hΦ' hΦ'' hΦ''_cont heven
  have hΦ_cont : ContinuousOn Φ (Icc (-1 : ℝ) 1) :=
    fun u hu ↦ (hΦ' u hu).continuousAt.continuousWithinAt
  have hsign : ∀ n : ℤ, ‖(c n : ℂ)‖ = (-1 : ℝ) ^ n * c n := by
    intro n
    have hc_half : c n = ∫ u in (0 : ℝ)..1, Φ u * Real.cos (π * n * u) := by
      have hint_full : IntervalIntegrable
          (fun t : ℝ ↦ Φ t * Real.cos (π * n * t)) volume (-1) 1 :=
        ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          (ContinuousOn.mul (f := fun t : ℝ ↦ Φ t) hΦ_cont
            (show ContinuousOn (fun t : ℝ ↦ Real.cos (π * n * t)) (Icc (-1 : ℝ) 1) from
              (Real.continuous_cos.comp
                (continuous_const.mul continuous_id)).continuousOn))
      rw [show c n = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, Φ t * Real.cos (π * n * t) from rfl,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_full.mono_set (uIcc_subset_uIcc_left (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))
          (hint_full.mono_set (uIcc_subset_uIcc_right (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))]
      have hleft : ∫ t in (-1 : ℝ)..0, Φ t * Real.cos (π * n * t) =
          ∫ t in (0 : ℝ)..1, Φ t * Real.cos (π * n * t) := by
        have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
          (fun t : ℝ ↦ Φ t * Real.cos (π * n * t))
        simp only [neg_zero] at h; rw [← h]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [heven t ⟨by linarith [ht.1], ht.2⟩,
          show π * (n : ℝ) * -t = -(π * (n : ℝ) * t) by ring, Real.cos_neg]
      rw [hleft]; ring
    have hnn : 0 ≤ (-1 : ℝ) ^ n * c n := by
      rw [hc_half]; exact even_convex_cosine_coeff_sign hΦ_cont heven hconv h0 n
    have habs : |(-1 : ℝ) ^ n * c n| = |c n| := by
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [Complex.norm_real, Real.norm_eq_abs, ← habs, abs_of_nonneg hnn]
  have h1 := hseries 1 ⟨by norm_num, le_rfl⟩
  have hchar1 : ∀ n : ℤ, Real.fourierChar (-(n : ℝ) * (1 : ℝ) / 2) = ((-1 : ℝ) ^ n : ℂ) := by
    intro n
    rw [Real.fourierChar_apply, Complex.exp_ofReal_mul_I]
    have harg : (2 : ℝ) * π * (-(n : ℝ) * 1 / 2) = -((n : ℝ) * π) := by ring
    rw [harg, Real.cos_neg, Real.sin_neg, Real.cos_int_mul_pi, Real.sin_int_mul_pi]
    push_cast; ring
  have hsum_real : Summable (fun n : ℤ ↦ (-1 : ℝ) ^ n * c n) := by
    have h1' : (fun n : ℤ ↦ (-1 : ℝ) ^ n * c n) = (fun n : ℤ ↦ ‖(c n : ℂ)‖) := by
      ext n; exact (hsign n).symm
    rw [h1']; exact hsum
  have hcast : ((∑' n : ℤ, ‖(c n : ℂ)‖ : ℝ) : ℂ) = (Φ 1 : ℂ) := by
    simp_rw [hsign]
    refine (Complex.ofRealCLM.map_tsum hsum_real).trans ((tsum_congr fun n ↦ ?_).trans h1.symm)
    have hcn : (c n : ℂ) =
        (((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, Φ u * Real.cos (π * n * u) : ℝ) : ℂ) := rfl
    rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
      Complex.ofReal_one, hchar1 n, hcn]
    push_cast
    ring
  exact Complex.ofReal_injective hcast

/-! ### 2. Rescaled Auxiliary Kernel `g_{τ,δ}` and Discrete Convolution Inverse -/

/-- The rescaled one-dimensional kernel `g_{τ,δ}(x) = g_{τδ/2}(2x/δ)` supported on
`[-δ/2, δ/2]`. -/
@[expose] def gTauDelta (τ δ x : ℝ) : ℝ :=
  gTau (τ * δ / 2) (2 * x / δ)

theorem gTauDelta_def (τ δ x : ℝ) :
    gTauDelta τ δ x = gTau (τ * δ / 2) (2 * x / δ) := rfl

@[simp]
theorem gTauDelta_neg (τ δ x : ℝ) : gTauDelta τ δ (-x) = gTauDelta τ δ x := by
  simp [gTauDelta_def, mul_neg, neg_div]

theorem continuous_gTauDelta (τ δ : ℝ) : Continuous (gTauDelta τ δ) :=
  (continuous_gTau _).comp (by fun_prop)

theorem support_gTauDelta_subset {τ δ : ℝ} (hδ : 0 < δ) :
    Function.support (gTauDelta τ δ) ⊆ Icc (-δ / 2) (δ / 2) := by
  intro x hx
  have hmem := support_gTau_subset (τ * δ / 2) hx
  rw [mem_Icc] at hmem ⊢
  rw [le_div_iff₀ hδ, div_le_iff₀ hδ] at hmem
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Uniform bound `|g_{τ,δ}(x)| ≤ τ δ + 1` for `τ, δ ≥ 0`. -/
theorem abs_gTauDelta_le {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (x : ℝ) :
    |gTauDelta τ δ x| ≤ τ * δ + 1 := by
  have ha : -1 / 2 ≤ τ * δ / 2 := by nlinarith
  have h := abs_gTau_le ha (2 * x / δ)
  dsimp [gTauDelta]
  linarith

theorem integrable_gTauDelta {τ δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ)) volume := by
  have hsupp : HasCompactSupport (gTauDelta τ δ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_gTauDelta_subset hδ)
  exact (Complex.continuous_ofReal.comp (continuous_gTauDelta τ δ)).integrable_of_hasCompactSupport
    (hsupp.comp_left Complex.ofReal_zero)

/-- Fourier transform of the rescaled kernel:
`𝓕 g_{τ,δ}(t) = (δ / 2) ĝ_{τδ/2}(δ t / 2)`. -/
theorem fourier_gTauDelta {τ δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    𝓕 (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ)) t =
      ((δ / 2) * gTauHat (τ * δ / 2) (δ * t / 2) : ℂ) := by
  rw [Real.fourier_eq]
  have hcov := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ 𝐞 (-⟪(δ / 2) * y, t⟫) • (gTau (τ * δ / 2) y : ℂ)) (2 / δ : ℝ)
  have hfun : (fun x : ℝ ↦ 𝐞 (-⟪x, t⟫) • (gTauDelta τ δ x : ℂ)) =
      fun x : ℝ ↦ 𝐞 (-⟪(δ / 2) * ((2 / δ) * x), t⟫) • (gTau (τ * δ / 2) ((2 / δ) * x) : ℂ) := by
    ext x
    have hx : (δ / 2) * ((2 / δ) * x) = x := by field_simp [hδ.ne']
    have hy : (2 / δ) * x = 2 * x / δ := by ring
    rw [hx, hy, gTauDelta_def]
  rw [hfun, hcov, abs_inv, abs_of_pos (by positivity), inv_div, ← fourier_gTau, Real.fourier_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.real_smul,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hinner : ⟪(δ / 2) * y, t⟫ = ⟪y, δ * t / 2⟫ := by
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hinner]

/-- Fourier coefficients `a_n(τ, δ)` of the periodic extension of `1 / ĝ_{τ,δ}` on `[-τ, τ]`. -/
def oneDimInvCoeff (τ δ : ℝ) (n : ℤ) : ℂ :=
  ((1 / δ : ℝ) *
    ∫ u in (-1 : ℝ)..1, (gTauHat (τ * δ / 2) ((τ * δ / 2) * u))⁻¹ * Real.cos (π * n * u) : ℂ)

private lemma hasDerivAt_invProfile {a : ℝ} (ha : 0 ≤ a) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ (gTauHat a (a * s))⁻¹)
      (-(a * deriv (gTauHat a) (a * u)) / (gTauHat a (a * u)) ^ 2) u := by
  have hau : a * u ∈ Icc (-a) a := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hpos : 0 < gTauHat a (a * u) := by linarith [gTauHat_pos_on_Icc ha hau]
  have hd1 : Differentiable ℝ (gTauHat a) :=
    fun s ↦ ((contDiff_gTauHat.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num) s)
  have hd : HasDerivAt (fun s : ℝ ↦ gTauHat a (a * s)) (a * deriv (gTauHat a) (a * u)) u :=
    ((hd1 (a * u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul a)).congr_deriv (by ring)
  exact (hd.inv hpos.ne').congr_deriv (by ring)

private lemma hasDerivAt_invProfileDeriv {a : ℝ} (ha : 0 ≤ a) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ -(a * deriv (gTauHat a) (a * s)) / (gTauHat a (a * s)) ^ 2)
      ((-a ^ 2 * deriv (deriv (gTauHat a)) (a * u) * gTauHat a (a * u) +
          2 * a ^ 2 * (deriv (gTauHat a) (a * u)) ^ 2) / (gTauHat a (a * u)) ^ 3) u := by
  have hau : a * u ∈ Icc (-a) a := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hpos : 0 < gTauHat a (a * u) := by linarith [gTauHat_pos_on_Icc ha hau]
  have hc2 : ContDiff ℝ 2 (gTauHat a) :=
    contDiff_gTauHat.comp (contDiff_const.prodMk contDiff_id)
  have hd1 : Differentiable ℝ (gTauHat a) := hc2.differentiable (by norm_num)
  have hc2' : ContDiff ℝ ((1 : ℕ) + 1) (gTauHat a) := hc2
  have hd2 : Differentiable ℝ (deriv (gTauHat a)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2').2.2.differentiable one_ne_zero
  have hnum : HasDerivAt (fun s : ℝ ↦ -(a * deriv (gTauHat a) (a * s)))
      (-(a * (deriv (deriv (gTauHat a)) (a * u) * a))) u :=
    (((hd2 (a * u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul a)).const_mul a).neg.congr_deriv
      (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ (gTauHat a (a * s)) ^ 2)
      (2 * gTauHat a (a * u) ^ 1 * (deriv (gTauHat a) (a * u) * a)) u :=
    (((hd1 (a * u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul a)).pow 2).congr_deriv
      (by dsimp [Function.comp]; ring)
  refine (hnum.div hden (pow_ne_zero 2 hpos.ne')).congr_deriv ?_
  field_simp [hpos.ne']; ring

private lemma continuousOn_invProfileDeriv2 {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun u : ℝ ↦
      (-a ^ 2 * deriv (deriv (gTauHat a)) (a * u) * gTauHat a (a * u) +
        2 * a ^ 2 * (deriv (gTauHat a) (a * u)) ^ 2) / (gTauHat a (a * u)) ^ 3)
      (Icc (-1 : ℝ) 1) := by
  have hc2 : ContDiff ℝ 2 (gTauHat a) :=
    contDiff_gTauHat.comp (contDiff_const.prodMk contDiff_id)
  have hc2' : ContDiff ℝ ((1 : ℕ) + 1) (gTauHat a) := hc2
  have hc1 : ContDiff ℝ 1 (deriv (gTauHat a)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2').2.2
  have hc0 : Continuous (deriv (deriv (gTauHat a))) := hc1.continuous_deriv le_rfl
  refine ContinuousOn.div ?_ ?_ fun u hu ↦ ?_
  · exact (((continuous_const.mul (hc0.comp (continuous_const.mul continuous_id))).mul
      (hc2.continuous.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul ((hc1.continuous.comp (continuous_const.mul continuous_id)).pow 2))
      ).continuousOn
  · exact (hc2.continuous.comp (continuous_const.mul continuous_id)).continuousOn.pow 3
  · have hau : a * u ∈ Icc (-a) a := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hpos : 0 < gTauHat a (a * u) := by linarith [gTauHat_pos_on_Icc ha hau]
    exact pow_ne_zero 3 hpos.ne'

/-- Summability of `‖oneDimInvCoeff τ δ n‖` over `n : ℤ`. -/
theorem summable_norm_oneDimInvCoeff {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    Summable (fun n : ℤ ↦ ‖oneDimInvCoeff τ δ n‖) := by
  set a : ℝ := τ * δ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨hsum, _⟩ := even_c2_fourierSeries_eq
    (fun u hu ↦ hasDerivAt_invProfile ha hu)
    (fun u hu ↦ hasDerivAt_invProfileDeriv ha hu)
    (continuousOn_invProfileDeriv2 ha)
    (fun u _ ↦ by simp [mul_neg, gTauHat_neg])
  have heq : (fun n : ℤ ↦ ‖oneDimInvCoeff τ δ n‖) =
      fun n : ℤ ↦ (2 / δ) *
        ‖(((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, (gTauHat a (a * u))⁻¹ * Real.cos (π * n * u) : ℝ) :
          ℂ)‖ := by
    ext n
    have hcoeff : oneDimInvCoeff τ δ n =
        ((2 / δ : ℝ) : ℂ) *
          (((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, (gTauHat a (a * u))⁻¹ * Real.cos (π * n * u) : ℝ) :
            ℂ) := by
      dsimp [oneDimInvCoeff, a]; push_cast; ring
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [heq]
  exact hsum.mul_left (2 / δ)

/-- Exact `ℓ¹` sum `∑' n : ℤ, ‖oneDimInvCoeff τ δ n‖ = 2 / (δ * ĝ_{τδ/2}(τδ/2))`. -/
theorem tsum_norm_oneDimInvCoeff {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∑' n : ℤ, ‖oneDimInvCoeff τ δ n‖ = 2 / (δ * gTauHat (τ * δ / 2) (τ * δ / 2)) := by
  set a : ℝ := τ * δ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hconv : ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun u : ℝ ↦ (gTauHat a (a * u))⁻¹) := by
    refine ⟨convex_Icc (-1) 1, fun x hx y hy c1 c2 hc1 hc2 hc12 ↦ ?_⟩
    have hx' : a * x ∈ Icc (-a) a := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have hy' : a * y ∈ Icc (-a) a := ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    have hcomb : a * (c1 • x + c2 • y) = c1 • (a * x) + c2 • (a * y) := by
      simp only [smul_eq_mul]; ring
    simpa only [hcomb] using (convexOn_inv_gTauHat ha).2 hx' hy' hc1 hc2 hc12
  have h0 : 0 ≤ (gTauHat a (a * 0))⁻¹ := by
    have hpos : 0 < gTauHat a (a * 0) := by
      linarith [gTauHat_pos_on_Icc ha (⟨by linarith, by linarith⟩ : a * 0 ∈ Icc (-a) a)]
    exact inv_nonneg.mpr hpos.le
  have htsum := tsum_norm_even_convex_c2_coeff
    (fun u hu ↦ hasDerivAt_invProfile ha hu)
    (fun u hu ↦ hasDerivAt_invProfileDeriv ha hu)
    (continuousOn_invProfileDeriv2 ha)
    (fun u _ ↦ by simp [mul_neg, gTauHat_neg]) hconv h0
  have heq : (fun n : ℤ ↦ ‖oneDimInvCoeff τ δ n‖) =
      fun n : ℤ ↦ (2 / δ) *
        ‖(((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, (gTauHat a (a * u))⁻¹ * Real.cos (π * n * u) : ℝ) :
          ℂ)‖ := by
    ext n
    have hcoeff : oneDimInvCoeff τ δ n =
        ((2 / δ : ℝ) : ℂ) *
          (((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, (gTauHat a (a * u))⁻¹ * Real.cos (π * n * u) : ℝ) :
            ℂ) := by
      dsimp [oneDimInvCoeff, a]; push_cast; ring
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [heq, tsum_mul_left, htsum, mul_one]
  dsimp [a]; field_simp [hδ.ne']

/-- On `[-τ, τ]`, the trigonometric polynomial `∑_n a_n e^{-2π i (n / 2τ) ξ}` inverts
`𝓕 g_{τ,δ}`. -/
theorem oneDimInvCoeff_fourier_mul_eq_one {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    {ξ : ℝ} (hξ : ξ ∈ freqInterval τ) :
    (∑' n : ℤ, oneDimInvCoeff τ δ n * (𝐞 (-⟪(n : ℝ) / (2 * τ), ξ⟫) : ℂ)) *
      𝓕 (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ)) ξ = 1 := by
  set a : ℝ := τ * δ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨_, hseries⟩ := even_c2_fourierSeries_eq
    (fun u hu ↦ hasDerivAt_invProfile ha hu)
    (fun u hu ↦ hasDerivAt_invProfileDeriv ha hu)
    (continuousOn_invProfileDeriv2 ha)
    (fun u _ ↦ by simp [mul_neg, gTauHat_neg])
  have hu : ξ / τ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_freqInterval_iff] at hξ
    rw [mem_Icc, le_div_iff₀ hτ, div_le_iff₀ hτ]
    exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hser := hseries (ξ / τ) hu
  have hsum_eq : (∑' n : ℤ, oneDimInvCoeff τ δ n * (𝐞 (-⟪(n : ℝ) / (2 * τ), ξ⟫) : ℂ)) =
      ((2 / δ : ℝ) : ℂ) * ((gTauHat a (a * (ξ / τ)))⁻¹ : ℂ) := by
    have hterm : ∀ n : ℤ, oneDimInvCoeff τ δ n * (𝐞 (-⟪(n : ℝ) / (2 * τ), ξ⟫) : ℂ) =
        ((2 / δ : ℝ) : ℂ) *
          ((((1 / 2 : ℝ) *
            ∫ u in (-1 : ℝ)..1, (gTauHat a (a * u))⁻¹ * Real.cos (π * n * u) : ℝ) : ℂ) *
            (Real.fourierChar (-(n : ℝ) * (ξ / τ) / 2) : ℂ)) := by
      intro n
      have hcoeff : oneDimInvCoeff τ δ n =
          ((2 / δ : ℝ) : ℂ) *
            (((1 / 2 : ℝ) *
              ∫ u in (-1 : ℝ)..1, (gTauHat a (a * u))⁻¹ * Real.cos (π * n * u) : ℝ) : ℂ) := by
        dsimp [oneDimInvCoeff, a]; push_cast; ring
      have harg : -⟪(n : ℝ) / (2 * τ), ξ⟫ = -(n : ℝ) * (ξ / τ) / 2 := by
        simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [hcoeff, harg]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, ← hser]
    push_cast; rfl
  have hau : a * (ξ / τ) = δ * ξ / 2 := by dsimp [a]; field_simp [hτ.ne']
  have hmem_a : δ * ξ / 2 ∈ Icc (-a) a := by
    rw [← hau]; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hg_pos : 0 < gTauHat (τ * δ / 2) (δ * ξ / 2) := by
    linarith [gTauHat_pos_on_Icc ha hmem_a]
  rw [hsum_eq, fourier_gTauDelta hδ ξ, hau]
  dsimp [a]
  push_cast
  field_simp [hδ.ne', hg_pos.ne']

/-- Convolution with the discrete atomic measure `ν_{τ,δ}` inverts convolution with `g_{τ,δ}` on
`PW¹([-τ, τ])`. -/
theorem oneDim_convolution_inversion {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    {G : ℝ → ℂ} (hG : IsPaleyWienerOne (freqInterval τ) G) :
    discreteConv (oneDimInvCoeff τ δ) (fun n : ℤ ↦ (n : ℝ) / (2 * τ))
      (G ⋆[mul ℂ ℂ] (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ))) =ᵐ[volume] G :=
  discreteConv_convolution_ae_eq_self (summable_norm_oneDimInvCoeff hτ hδ) (convex_freqInterval τ)
    (integrable_gTauDelta hδ)
    (fun _ hξ ↦ oneDimInvCoeff_fourier_mul_eq_one hτ hδ (interior_subset hξ)) hG

/-! ### 3. Theorem 1 and Nyquist Density Recovery -/

/-- **Theorem 1** (`\label{thm1}`): for all `τ > 0`, `δ > 0`, measurable `N ⊆ ℝ`, and
`G ∈ PW¹([-τ, τ])`,
`∫_N ‖G‖ ≤ (2 (τ + δ⁻¹) / ĝ_{τδ/2}(τδ/2)) (sup_x |N ∩ (x + [-δ/2, δ/2])|) ‖G‖₁`,
and `2 (τ + δ⁻¹) / ĝ_{τδ/2}(τδ/2) ≤ (80 / 13) (τ + δ⁻¹)`. -/
theorem theorem_1 {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) {N : Set ℝ} (hN : MeasurableSet N)
    {G : ℝ → ℂ} (hG : IsPaleyWienerOne (freqInterval τ) G) :
    (∫ x in N, ‖G x‖ ≤
      (2 * (τ + δ⁻¹) / gTauHat (τ * δ / 2) (τ * δ / 2)) *
        (⨆ x : ℝ, volume.real (N ∩ (x +ᵥ Icc (-δ / 2) (δ / 2)))) * ∫ x, ‖G x‖) ∧
    2 * (τ + δ⁻¹) / gTauHat (τ * δ / 2) (τ * δ / 2) ≤ (80 / 13 : ℝ) * (τ + δ⁻¹) := by
  set a : ℝ := τ * δ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hg_gt : (13 / 20 : ℝ) < gTauHat a a := by
    have h065 : (0.65 : ℝ) < gTauHat a a :=
      gTauHat_pos_on_Icc ha (⟨by linarith, by linarith⟩ : a ∈ Icc (-a) a)
    linarith
  have hg_pos : 0 < gTauHat a a := by linarith
  set p : ℤ → ℝ := fun n ↦ (n : ℝ) / (2 * τ)
  set f : ℝ → ℂ := discreteConv (oneDimInvCoeff τ δ) p G
  have hf_pw : IsPaleyWienerOne (freqInterval τ) f :=
    isPaleyWienerOne_discreteConv (summable_norm_oneDimInvCoeff hτ hδ) hG
  have hconv : G =ᵐ[volume] f ⋆[mul ℂ ℂ] (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ)) := by
    have hfg_int : Integrable (f ⋆[mul ℂ ℂ] (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ))) volume :=
      hf_pw.integrable.integrable_convolution (mul ℂ ℂ) (integrable_gTauDelta hδ)
    have hdiff_int :
        Integrable (f ⋆[mul ℂ ℂ] (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ)) - G) volume :=
      hfg_int.sub hG.integrable
    have hF_zero :
        ∀ ξ : ℝ, 𝓕 (f ⋆[mul ℂ ℂ] (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ)) - G) ξ = 0 := fun ξ ↦ by
      rw [hfg_int.fourier_sub hG.integrable, Pi.sub_apply,
        Real.fourier_mul_convolution_eq hf_pw.integrable (integrable_gTauDelta hδ),
        fourier_discreteConv (summable_norm_oneDimInvCoeff hτ hδ) hG.integrable ξ]
      by_cases hξ : ξ ∈ interior (freqInterval τ)
      · have h1 : (∑' n : ℤ, oneDimInvCoeff τ δ n * (𝐞 (-⟪p n, ξ⟫) : ℂ)) *
            𝓕 G ξ * 𝓕 (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ)) ξ =
          ((∑' n : ℤ, oneDimInvCoeff τ δ n * (𝐞 (-⟪p n, ξ⟫) : ℂ)) *
            𝓕 (fun x : ℝ ↦ (gTauDelta τ δ x : ℂ)) ξ) * 𝓕 G ξ := by ring
        rw [h1, oneDimInvCoeff_fourier_mul_eq_one hτ hδ (interior_subset hξ), one_mul, sub_self]
      · have hf0 : 𝓕 G ξ = 0 :=
          ((isPaleyWienerOne_iff_forall_notMem_interior_of_convex (convex_freqInterval τ)).mp
            hG).2 ξ hξ
        rw [hf0]; ring
    exact (hdiff_int.ae_eq_zero_of_fourier_ae_eq_zero (Eventually.of_forall hF_zero)).mono
      fun x hx ↦ (sub_eq_zero.mp hx).symm
  have hf_bound : ∫ x, ‖f x‖ ≤ (2 / (δ * gTauHat a a)) * ∫ x, ‖G x‖ := by
    rw [← tsum_norm_oneDimInvCoeff hτ hδ]
    exact integral_norm_discreteConv_le (summable_norm_oneDimInvCoeff hτ hδ) hG.integrable
  have hconc := concentration_of_convolution_inverse measurableSet_Icc
    (Metric.isBounded_Icc (a := -δ / 2) (b := δ / 2)) hN
    (continuous_gTauDelta τ δ).measurable (support_gTauDelta_subset hδ)
    (by positivity : (0 : ℝ) ≤ τ * δ + 1) (abs_gTauDelta_le hτ.le hδ.le)
    hf_pw.integrable hG.integrable hconv hf_bound
  have hconst_eq : (τ * δ + 1) * (2 / (δ * gTauHat a a)) =
      2 * (τ + δ⁻¹) / gTauHat (τ * δ / 2) (τ * δ / 2) := by
    dsimp [a]; field_simp [hδ.ne', hg_pos.ne']
  rw [hconst_eq] at hconc
  refine ⟨hconc, ?_⟩
  have hdiv_le : 2 / gTauHat (τ * δ / 2) (τ * δ / 2) ≤ 40 / 13 := by
    rw [div_le_div_iff₀ hg_pos (by norm_num)]
    dsimp [a] at hg_gt; linarith
  have hsum_nn : 0 ≤ τ + δ⁻¹ := by positivity
  calc 2 * (τ + δ⁻¹) / gTauHat (τ * δ / 2) (τ * δ / 2)
      = (2 / gTauHat (τ * δ / 2) (τ * δ / 2)) * (τ + δ⁻¹) := by ring
    _ ≤ (40 / 13 : ℝ) * (τ + δ⁻¹) := mul_le_mul_of_nonneg_right hdiv_le hsum_nn
    _ ≤ (80 / 13 : ℝ) * (τ + δ⁻¹) := by nlinarith

/-- Window-shifted form of Theorem 1 using `[x, x + δ]`. -/
theorem theorem_1_Icc {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) {N : Set ℝ} (hN : MeasurableSet N)
    {G : ℝ → ℂ} (hG : IsPaleyWienerOne (freqInterval τ) G) :
    ∫ x in N, ‖G x‖ ≤
      (2 * (τ + δ⁻¹) / gTauHat (τ * δ / 2) (τ * δ / 2)) *
        (⨆ x : ℝ, volume.real (N ∩ Icc x (x + δ))) * ∫ x, ‖G x‖ := by
  have hsup_eq : (⨆ x : ℝ, volume.real (N ∩ (x +ᵥ Icc (-δ / 2) (δ / 2)))) =
      ⨆ x : ℝ, volume.real (N ∩ Icc x (x + δ)) := by
    have hshift : ∀ y : ℝ, (y + δ / 2) +ᵥ Icc (-δ / 2) (δ / 2) = Icc y (y + δ) := by
      intro y; ext z; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hbdd_half :
        BddAbove (Set.range fun y : ℝ ↦ volume.real (N ∩ (y +ᵥ Icc (-δ / 2) (δ / 2)))) :=
      bddAbove_volume_real_inter_vadd N
        (Metric.isBounded_Icc (a := -δ / 2) (b := δ / 2)).measure_lt_top.ne
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun x ↦ ?_
      have hx : x +ᵥ Icc (-δ / 2) (δ / 2) = Icc (x - δ / 2) ((x - δ / 2) + δ) := by
        simpa [sub_add_cancel] using hshift (x - δ / 2)
      rw [hx]
      refine le_ciSup (f := fun y : ℝ ↦ volume.real (N ∩ Icc y (y + δ))) ?_ (x - δ / 2)
      refine ⟨volume.real (Icc (0 : ℝ) δ), ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      calc volume.real (N ∩ Icc y (y + δ))
          ≤ volume.real (Icc y (y + δ)) :=
            measureReal_mono inter_subset_right
              (Metric.isBounded_Icc (a := y) (b := y + δ)).measure_lt_top.ne
        _ = volume.real (Icc (0 : ℝ) δ) := by
            simp [Real.volume_real_Icc, hδ.le]
    · refine ciSup_le fun y ↦ ?_
      rw [← hshift y]
      exact le_ciSup hbdd_half (y + δ / 2)
  rw [← hsup_eq]
  exact (theorem_1 hτ hδ hN hG).1

/-- Improved constant `(5 / 2)(τ + δ⁻¹)` in Theorem 1 when `τ δ ≥ 2`. -/
theorem theorem_1_large_product {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hprod : 2 ≤ τ * δ)
    {N : Set ℝ} (hN : MeasurableSet N) {G : ℝ → ℂ} (hG : IsPaleyWienerOne (freqInterval τ) G) :
    (∫ x in N, ‖G x‖ ≤
      (5 / 2 : ℝ) * (τ + δ⁻¹) *
        (⨆ x : ℝ, volume.real (N ∩ Icc x (x + δ))) * ∫ x, ‖G x‖) := by
  have ha1 : 1 ≤ τ * δ / 2 := by linarith
  have hg_gt : (4 / 5 : ℝ) < gTauHat (τ * δ / 2) (τ * δ / 2) := by
    have h1 : (4 / 5 : ℝ) < gTauHat 1 1 := by linarith [gTauHat_one_one_gt]
    exact h1.trans_le (strictMono_gTauHat_diag.monotone ha1)
  have hg_pos : 0 < gTauHat (τ * δ / 2) (τ * δ / 2) := by linarith
  have hdiv_le : 2 / gTauHat (τ * δ / 2) (τ * δ / 2) ≤ 5 / 2 := by
    rw [div_le_div_iff₀ hg_pos (by norm_num)]; linarith
  have hconst_le : 2 * (τ + δ⁻¹) / gTauHat (τ * δ / 2) (τ * δ / 2) ≤ (5 / 2 : ℝ) * (τ + δ⁻¹) := by
    calc 2 * (τ + δ⁻¹) / gTauHat (τ * δ / 2) (τ * δ / 2)
        = (2 / gTauHat (τ * δ / 2) (τ * δ / 2)) * (τ + δ⁻¹) := by ring
      _ ≤ (5 / 2 : ℝ) * (τ + δ⁻¹) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  have hsup_nn : 0 ≤ ⨆ x : ℝ, volume.real (N ∩ Icc x (x + δ)) :=
    Real.iSup_nonneg fun (_ : ℝ) ↦ measureReal_nonneg
  have hG_nn : 0 ≤ ∫ x, ‖G x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  exact (theorem_1_Icc hτ hδ hN hG).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hsup_nn) hG_nn)

/-- Exact asymptotic limit of the normalized Theorem 1 prefactor:
`lim_{u → ∞} 2 / ĝ_{u/2}(u/2) = 4 / (1 + ĝ_0(0))`. -/
theorem theorem_1_prefactor_limit :
    Tendsto (fun u : ℝ ↦ 2 / gTauHat (u / 2) (u / 2)) atTop (𝓝 (4 / (1 + gTauHat 0 0))) := by
  have hlim : Tendsto (fun u : ℝ ↦ gTauHat (u / 2) (u / 2)) atTop (𝓝 ((1 + gTauHat 0 0) / 2)) :=
    tendsto_gTauHat_diag_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)
  have hne : (1 + gTauHat 0 0) / 2 ≠ 0 := by linarith [gTauHat_zero_zero_gt]
  have hdiv := tendsto_const_nhds (x := (2 : ℝ)).div hlim hne
  have hval : 2 / ((1 + gTauHat 0 0) / 2) = 4 / (1 + gTauHat 0 0) := by
    field_simp [hne]; ring
  rwa [hval] at hdiv

/-- **Nyquist density `L¹` signal recovery**: if `ρ(N, [0, δ]) < ĝ_{τδ/2}(τδ/2) / (4 (τ δ + 1))`
(for example `ρ(N, [0, δ]) < 13 / 160` for any `τ, δ > 0`, or `< 1 / 5` when `τ δ ≥ 2`), then
every `F ∈ PW¹([-τ, τ])` is the unique best `L¹`-approximation in `PW¹([-τ, τ])` to `F + n`
for every `n ∈ L¹(ℝ)` vanishing a.e. outside `N`. -/
theorem oneDim_nyquist_recovery {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) {N : Set ℝ}
    (hN : MeasurableSet N)
    (hdens : nyquistDensity N (Icc 0 δ) < gTauHat (τ * δ / 2) (τ * δ / 2) / (4 * (τ * δ + 1)))
    {F n Ftilde : ℝ → ℂ} (hF : IsPaleyWienerOne (freqInterval τ) F)
    (hn : Integrable n volume) (hnsupp : ∀ᵐ x ∂volume, x ∉ N → n x = 0)
    (hFtilde : IsPaleyWienerOne (freqInterval τ) Ftilde) (hne : ¬ (Ftilde =ᵐ[volume] F)) :
    ∫ x, ‖(F + n - F) x‖ < ∫ x, ‖(F + n - Ftilde) x‖ := by
  set a : ℝ := τ * δ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hg_pos : 0 < gTauHat a a := by
    linarith [gTauHat_pos_on_Icc ha (⟨by linarith, by linarith⟩ : a ∈ Icc (-a) a)]
  set C : ℝ := 2 * (τ + δ⁻¹) / gTauHat (τ * δ / 2) (τ * δ / 2)
  set D : ℝ := nyquistDensity N (Icc 0 δ) * δ
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hCD : C * D < 1 / 2 := by
    have hmul : C * D = nyquistDensity N (Icc 0 δ) * (2 * (τ * δ + 1) / gTauHat a a) := by
      dsimp [C, D, a]; field_simp [hδ.ne', hg_pos.ne']
    rw [hmul]
    have hpos_fac : 0 < 2 * (τ * δ + 1) / gTauHat a a := by positivity
    have hlt := mul_lt_mul_of_pos_right hdens hpos_fac
    have hcancel : (gTauHat a a / (4 * (τ * δ + 1))) * (2 * (τ * δ + 1) / gTauHat a a) = 1 / 2 := by
      field_simp [hg_pos.ne', (show τ * δ + 1 ≠ 0 by positivity)]; ring
    dsimp [a] at hlt; linarith
  have hvolK : volume.real (Icc (0 : ℝ) δ) = δ := by
    simp [Real.volume_real_Icc, hδ.le]
  refine logan_recovery_uniqueness hN (recovery_of_concentration_bound hCD fun G hG ↦ ?_)
    hF hn hnsupp hFtilde hne
  have hsup_le : (⨆ x : ℝ, volume.real (N ∩ Icc x (x + δ))) ≤ D := by
    refine ciSup_le fun x ↦ ?_
    have hvadd : x +ᵥ Icc (0 : ℝ) δ = Icc x (x + δ) := by
      ext z; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have h1 := volume_real_inter_vadd_le_nyquistDensity_mul N (by rw [hvolK]; exact hδ)
      (Metric.isBounded_Icc (a := (0 : ℝ)) (b := δ)).measure_lt_top.ne x
    rwa [hvadd, hvolK] at h1
  have hG_nn : 0 ≤ ∫ x, ‖G x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  exact (theorem_1_Icc hτ hδ hN hG).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_le hC_nn) hG_nn)

end Papers.arxiv_2210_10029


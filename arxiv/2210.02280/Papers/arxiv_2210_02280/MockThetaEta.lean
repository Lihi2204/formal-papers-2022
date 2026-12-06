module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.MockThetaPhi

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Specialization of $\Phi_1^{(-)[1/2,1/2]}$ to $-i \eta(\tau)^3 / \vartheta_{11}(\tau, z_1)$

This module formalizes Lemma 2.1 of `\cite{W2022e}` (invoked in Section 3, equation (3.5) of
Minoru Wakimoto, *Mock theta functions and indefinite modular forms II*, `arXiv:2210.02280v1`) via
the period-lattice removable-singularity / Liouville argument.

## Main declarations

- `phi1_neg_one_half_half_neg`:
  $\Phi_1^{(-)[1/2, 1/2]}(\tau, z_1, -z_1, 0) = -i \eta(\tau)^3 / \vartheta_{11}(\tau, z_1)$.
- `phi1_neg_one_half_half_add_two_mul_tau`:
  $\Phi_1^{(-)[1/2, 1/2]}(\tau, z_1, -z_1 + 2k\tau, 0)
  = -i e^{-2\pi i k z_1} \eta(\tau)^3 / \vartheta_{11}(\tau, z_1)$ for $k \in \mathbb{Z}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`):
- Section 3, equation (3.5), citing Lemma 2.1 of `\cite{W2022e}`.

## Formalization Notes

None in this module.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_one_sub_cexp_ge_of_pos_im {τ w : ℂ} (n : ℤ)
    (hw : τ.im / 2 ≤ |n * τ.im + w.im|) :
    min (1 - Real.exp (-π * τ.im)) (Real.exp (π * τ.im) - 1) ≤
      ‖1 - cexp (2 * π * I * (n * τ + w))‖ := by
  have him : (2 * π * I * ((n : ℂ) * τ + w)).re = -2 * π * (n * τ.im + w.im) := by
    rw [show 2 * π * I * ((n : ℂ) * τ + w) =
        (((2 * π : ℝ) : ℂ) * ((n : ℂ) * τ + w)) * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    ring
  have hnorm : ‖cexp (2 * π * I * ((n : ℂ) * τ + w))‖ =
      Real.exp (-2 * π * (n * τ.im + w.im)) := by
    rw [Complex.norm_exp, him]
  rcases le_abs.mp hw with hpos | hneg
  · have hexp : Real.exp (-2 * π * (n * τ.im + w.im)) ≤ Real.exp (-π * τ.im) := by
      rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
    have htri := norm_sub_norm_le (1 : ℂ) (cexp (2 * π * I * ((n : ℂ) * τ + w)))
    rw [norm_one, hnorm] at htri
    exact (min_le_left _ _).trans (by linarith)
  · have hexp : Real.exp (π * τ.im) ≤ Real.exp (-2 * π * (n * τ.im + w.im)) := by
      rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
    have htri := norm_sub_norm_le (cexp (2 * π * I * ((n : ℂ) * τ + w))) (1 : ℂ)
    rw [norm_sub_rev, norm_one, hnorm] at htri
    exact (min_le_right _ _).trans (by linarith)

private lemma phi1_neg_one_half_half_neg_add_one (τ z1 : ℂ) :
    phi1 (-1) (1 / 2) (1 / 2) τ (z1 + 1) (-(z1 + 1)) 0 =
      -phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1) 0 := by
  rw [phi1_def, phi1_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [phi1Term_def, phi1Term_def]
  have hden : cexp (2 * π * I * (n * τ + (z1 + 1))) = cexp (2 * π * I * (n * τ + z1)) :=
    cexp_eq_cexp_of_add_int 1 (by ring)
  have hnum : cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * n ^ 2 + (1 / 2 : ℝ) * n) +
      (1 / 2 : ℝ) * n * ((z1 + 1) + -(z1 + 1)) + (1 / 2 : ℝ) * (z1 + 1))) =
      -cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * n ^ 2 + (1 / 2 : ℝ) * n) +
        (1 / 2 : ℝ) * n * (z1 + -z1) + (1 / 2 : ℝ) * z1)) := by
    rw [show 2 * π * I * (τ * ((1 / 2 : ℝ) * (n : ℂ) ^ 2 + (1 / 2 : ℝ) * n) +
        (1 / 2 : ℝ) * n * ((z1 + 1) + -(z1 + 1)) + (1 / 2 : ℝ) * (z1 + 1)) =
        2 * π * I * (τ * ((1 / 2 : ℝ) * n ^ 2 + (1 / 2 : ℝ) * n) +
          (1 / 2 : ℝ) * n * (z1 + -z1) + (1 / 2 : ℝ) * z1) + π * I by
        push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hden]
  push_cast at hnum ⊢
  rw [hnum]
  ring

private lemma phi1_neg_one_half_half_neg_add_tau {τ : ℂ} (hτ : 0 < τ.im) (z1 : ℂ)
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phi1 (-1) (1 / 2) (1 / 2) τ (z1 + τ) (-(z1 + τ)) 0 =
      -cexp (π * I * (τ + 2 * z1)) * phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1) 0 := by
  have hs1 : Summable fun n : ℤ ↦
      phi1Term (-1) (1 / 2) (1 / 2) τ (z1 + τ) (-(z1 + τ)) 0 n :=
    summable_phi1Term (by norm_num) (by norm_num) (1 / 2) hτ (z1 + τ) (-(z1 + τ)) 0
  have hs2 : Summable fun n : ℤ ↦
      cexp (π * I * (τ + 2 * z1)) * phi1Term (-1) (1 / 2) (1 / 2) τ z1 (-z1) 0 n :=
    (summable_phi1Term (by norm_num) (by norm_num) (1 / 2) hτ z1 (-z1) 0).mul_left _
  have hs1_shift : Summable fun m : ℤ ↦
      phi1Term (-1) (1 / 2) (1 / 2) τ (z1 + τ) (-(z1 + τ)) 0 (m - 1) :=
    hs1.comp_injective (Equiv.subRight (1 : ℤ)).injective
  have hsum : phi1 (-1) (1 / 2) (1 / 2) τ (z1 + τ) (-(z1 + τ)) 0 +
      cexp (π * I * (τ + 2 * z1)) * phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1) 0 = 0 := by
    rw [phi1_def, phi1_def, ← (Equiv.subRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
    simp only [Equiv.subRight_apply]
    rw [← hs1_shift.tsum_add hs2]
    have hcomb : (fun m : ℤ ↦
        phi1Term (-1) (1 / 2) (1 / 2) τ (z1 + τ) (-(z1 + τ)) 0 (m - 1) +
        cexp (π * I * (τ + 2 * z1)) * phi1Term (-1) (1 / 2) (1 / 2) τ z1 (-z1) 0 m) =
        fun m : ℤ ↦ -cexp (π * I * z1 + π * I * τ) *
          ((-1 : ℂ) ^ m * cexp (π * I * τ * (m * (m - 1)))) := by
      ext m
      have hden_ne : 1 - cexp (2 * π * I * (m * τ + z1)) ≠ 0 :=
        one_sub_cexp_ne_zero_of_notMem_lattice hτ hz1 m
      have hm1 : ((-1 : ℂ) ^ (m - 1)) = -((-1 : ℂ) ^ m) := by
        rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, div_neg, div_one]
      have hden_eq : (1 - cexp (2 * π * I * ((m - 1 : ℤ) * τ + (z1 + τ)))) =
          1 - cexp (2 * π * I * (m * τ + z1)) := by
        congr 2; push_cast; ring
      have hexp1 : cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * (m - 1 : ℤ) ^ 2 +
            (1 / 2 : ℝ) * (m - 1 : ℤ)) + (1 / 2 : ℝ) * (m - 1 : ℤ) *
            ((z1 + τ) + -(z1 + τ)) + (1 / 2 : ℝ) * (z1 + τ))) =
          cexp (π * I * z1 + π * I * τ) * cexp (π * I * τ * (m * (m - 1))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : cexp (π * I * (τ + 2 * z1)) *
          cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * m ^ 2 + (1 / 2 : ℝ) * m) +
            (1 / 2 : ℝ) * m * (z1 + -z1) + (1 / 2 : ℝ) * z1)) =
          cexp (π * I * z1 + π * I * τ) * cexp (π * I * τ * (m * (m - 1))) *
            cexp (2 * π * I * (m * τ + z1)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [phi1Term_def, mul_zero, Complex.exp_zero, one_mul]
      rw [hden_eq, hm1]
      push_cast at hexp1 hexp2 ⊢
      rw [hexp1, mul_div_assoc', ← add_div]
      calc
        (-(-1 : ℂ) ^ m * (cexp (π * I * z1 + π * I * τ) * cexp (π * I * τ * (m * (m - 1)))) +
            cexp (π * I * (τ + 2 * z1)) * ((-1 : ℂ) ^ m *
              cexp (2 * π * I * (τ * (1 / 2 * m ^ 2 + 1 / 2 * m) +
                1 / 2 * m * (z1 + -z1) + 1 / 2 * z1)))) /
            (1 - cexp (2 * π * I * (m * τ + z1)))
          = -cexp (π * I * z1 + π * I * τ) *
              ((-1 : ℂ) ^ m * cexp (π * I * τ * (m * (m - 1)))) *
              (1 - cexp (2 * π * I * (m * τ + z1))) /
              (1 - cexp (2 * π * I * (m * τ + z1))) := by
              congr 1
              rw [show cexp (π * I * (τ + 2 * z1)) *
                  ((-1 : ℂ) ^ m * cexp (2 * π * I * (τ * (1 / 2 * m ^ 2 + 1 / 2 * m) +
                    1 / 2 * m * (z1 + -z1) + 1 / 2 * z1))) =
                  (-1 : ℂ) ^ m * (cexp (π * I * (τ + 2 * z1)) *
                    cexp (2 * π * I * (τ * (1 / 2 * m ^ 2 + 1 / 2 * m) +
                      1 / 2 * m * (z1 + -z1) + 1 / 2 * z1))) by ring, hexp2]
              ring
        _ = -cexp (π * I * z1 + π * I * τ) *
              ((-1 : ℂ) ^ m * cexp (π * I * τ * (m * (m - 1)))) :=
              mul_div_cancel_right₀ _ hden_ne
    rw [hcomb, tsum_mul_left]
    have hzero : (∑' m : ℤ, (-1 : ℂ) ^ m * cexp (π * I * τ * (m * (m - 1)))) = 0 := by
      let e : ℤ ≃ ℤ := ⟨fun m ↦ 1 - m, fun m ↦ 1 - m, fun m ↦ by ring, fun m ↦ by ring⟩
      have hsymm : (∑' m : ℤ, (-1 : ℂ) ^ m * cexp (π * I * τ * (m * (m - 1)))) =
          -(∑' m : ℤ, (-1 : ℂ) ^ m * cexp (π * I * τ * (m * (m - 1)))) := by
        conv_lhs => rw [← e.tsum_eq]
        rw [← tsum_neg]
        refine tsum_congr fun m ↦ ?_
        have hm1 : (-1 : ℂ) ^ (1 - m) = -((-1 : ℂ) ^ m) := by
          rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, div_eq_mul_inv, ← inv_zpow,
            inv_neg, inv_one]
          ring
        change (-1 : ℂ) ^ (1 - m) * cexp (π * I * τ * (((1 - m : ℤ) : ℂ) * ((1 - m : ℤ) - 1))) =
          -((-1 : ℂ) ^ m * cexp (π * I * τ * (m * (m - 1))))
        rw [hm1, show ((1 - m : ℤ) : ℂ) * (((1 - m : ℤ) : ℂ) - 1) = (m : ℂ) * ((m : ℂ) - 1) by
          push_cast; ring]
        ring
      have h2 : (2 : ℂ) * (∑' m : ℤ, (-1 : ℂ) ^ m * cexp (π * I * τ * (m * (m - 1)))) = 0 := by
        linear_combination hsymm
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hzero, mul_zero]
  rw [eq_neg_of_add_eq_zero_left hsum]
  ring

private lemma differentiableAt_phi1_diag_tail0 {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ
      (fun w ↦ ∑' n : ℤ, if n = 0 then 0 else phi1Term (-1) (1 / 2) (1 / 2) τ w (-w) 0 n) 0 := by
  let B : ℝ := 2 * Real.exp (π * (τ.im / 2 + 1))
  let C : ℝ := π * τ.im
  let a₀ : ℝ := π * τ.im
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hbound : Summable fun n : ℤ ↦ B * Real.exp (-a₀ * (n : ℝ) ^ 2 + C * |(n : ℝ)|) :=
    (summable_exp_neg_quad_abs ha₀ C).mul_left B
  let r : ℝ := min (1 : ℝ) (τ.im / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hτ)
  let c0 : ℝ := min (1 - Real.exp (-π * τ.im)) (Real.exp (π * τ.im) - 1)
  have hc0 : 0 < c0 := lt_min
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  have htail_on : DifferentiableOn ℂ
      (fun w ↦ ∑' n : ℤ, if n = 0 then 0 else phi1Term (-1) (1 / 2) (1 / 2) τ w (-w) 0 n)
      (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hbound.mul_left (1 / (2 * c0)))
      (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        intro w hw
        have hwim : |w.im| < τ.im / 2 := by
          have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
          have h2 : ‖w‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
          exact h1.trans_lt (h2.trans_le (min_le_right _ _))
        have hge : τ.im / 2 ≤ |(n : ℝ) * τ.im + w.im| := by
          have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
          have htri := abs_sub_abs_le_abs_add ((n : ℝ) * τ.im) w.im
          rw [abs_mul, abs_of_pos hτ] at htri
          nlinarith
        have hden := norm_one_sub_cexp_ge_of_pos_im n hge
        have hne : 1 - cexp (2 * π * I * (n * τ + w)) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hden; linarith
        refine DifferentiableAt.differentiableWithinAt ?_
        simp only [phi1Term_def]
        fun_prop (disch := exact hne)
    · by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, norm_zero]; positivity
      · simp only [hn, ↓reduceIte]
        have hwim : |w.im| < τ.im / 2 := by
          have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
          have h2 : ‖w‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
          exact h1.trans_lt (h2.trans_le (min_le_right _ _))
        have hge : τ.im / 2 ≤ |(n : ℝ) * τ.im + w.im| := by
          have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
          have htri := abs_sub_abs_le_abs_add ((n : ℝ) * τ.im) w.im
          rw [abs_mul, abs_of_pos hτ] at htri
          nlinarith
        have hden := norm_one_sub_cexp_ge_of_pos_im n hge
        rw [phi1Term_def, norm_div]
        have hnum := phi1Term_num_norm (eps := -1) (by norm_num) (1 / 2) (1 / 2) τ w (-w) 0 n
        have hle_num : ‖cexp (2 * π * I * (1 / 2 : ℝ) * 0) * (-1 : ℂ) ^ n *
            cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * n ^ 2 + (1 / 2 : ℝ) * n) +
              (1 / 2 : ℝ) * n * (w + -w) + (1 / 2 : ℝ) * w))‖ ≤
            (B / 2) * Real.exp (-a₀ * (n : ℝ) ^ 2 + C * |(n : ℝ)|) := by
          rw [hnum]
          simp only [Complex.zero_im, Complex.neg_im, add_neg_cancel, mul_zero, zero_sub, add_zero]
          rw [show B / 2 = Real.exp (π * (τ.im / 2 + 1)) by dsimp [B]; ring,
            ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have hsw : -(2 * π * (1 / 2 : ℝ) * w.im) ≤ π * (τ.im / 2 + 1) := by
            have := (neg_le_abs w.im).trans hwim.le
            nlinarith [Real.pi_pos]
          have hlin : -2 * π * ((1 / 2 : ℝ) * τ.im) * (n : ℝ) ≤ C * |(n : ℝ)| := by
            calc
              -2 * π * ((1 / 2 : ℝ) * τ.im) * (n : ℝ)
                ≤ |-2 * π * ((1 / 2 : ℝ) * τ.im) * (n : ℝ)| := le_abs_self _
              _ = (π * τ.im) * |(n : ℝ)| := by
                  rw [show -2 * π * ((1 / 2 : ℝ) * τ.im) * (n : ℝ) = -(π * τ.im * (n : ℝ)) by ring,
                    abs_neg, abs_mul, abs_of_pos (by positivity : 0 < π * τ.im)]
              _ = C * |(n : ℝ)| := rfl
          have hsq : -2 * π * (1 / 2 : ℝ) * τ.im * (n : ℝ) ^ 2 = -a₀ * (n : ℝ) ^ 2 := by
            dsimp [a₀]; ring
          linarith
        calc
          ‖cexp (2 * π * I * (1 / 2 : ℝ) * 0) * (-1 : ℂ) ^ n *
              cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * n ^ 2 + (1 / 2 : ℝ) * n) +
                (1 / 2 : ℝ) * n * (w + -w) + (1 / 2 : ℝ) * w))‖ /
              ‖1 - cexp (2 * π * I * (n * τ + w))‖
            ≤ ((B / 2) * Real.exp (-a₀ * (n : ℝ) ^ 2 + C * |(n : ℝ)|)) / c0 :=
              div_le_div₀ (by positivity) hle_num hc0 hden
          _ = 1 / (2 * c0) * (B * Real.exp (-a₀ * (n : ℝ) ^ 2 + C * |(n : ℝ)|)) := by
              field_simp [hc0.ne']
  exact htail_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

private lemma tendsto_vartheta11_mul_phi1_diag_zero {τ : ℂ} (hτ : 0 < τ.im) :
    Filter.Tendsto (fun w ↦ vartheta11 τ w * phi1 (-1) (1 / 2) (1 / 2) τ w (-w) 0)
      (𝓝[≠] 0) (𝓝 (-I * ModularForm.eta τ ^ 3)) := by
  let L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  let tail0 : ℂ → ℂ := fun w ↦
    ∑' n : ℤ, if n = 0 then 0 else phi1Term (-1) (1 / 2) (1 / 2) τ w (-w) 0 n
  have htail0_diff : DifferentiableAt ℂ tail0 0 := differentiableAt_phi1_diag_tail0 hτ
  have hsplit_F : ∀ w : ℂ,
      vartheta11 τ w * phi1 (-1) (1 / 2) (1 / 2) τ w (-w) 0 =
        vartheta11 τ w * (cexp (π * I * w) / (1 - cexp (2 * π * I * w)) + tail0 w) := by
    intro w
    congr 1
    have hs := summable_phi1Term (eps := -1) (by norm_num) (m := 1 / 2) (by norm_num) (1 / 2)
      hτ w (-w) 0
    have h0val : phi1Term (-1) (1 / 2) (1 / 2) τ w (-w) 0 0 =
        cexp (π * I * w) / (1 - cexp (2 * π * I * w)) := by
      simp only [phi1Term_def, mul_zero, Complex.exp_zero, one_mul, zpow_zero, Int.cast_zero,
        zero_pow two_ne_zero, add_zero, zero_mul, zero_add]
      rw [show 2 * π * I * (((1 / 2 : ℝ) : ℂ) * w) = π * I * w by push_cast; ring]
    rw [phi1_def, hs.tsum_eq_add_tsum_ite 0, h0val]
  have hth_slope : Filter.Tendsto (fun w : ℂ ↦ vartheta11 τ w / w)
      (𝓝[≠] 0) (𝓝 (-2 * π * ModularForm.eta τ ^ 3)) := by
    have hd := hasDerivAt_vartheta11_zero hτ
    rw [← deriv_vartheta11_zero_eq_mul_jacobiTheta₂' hτ, deriv_vartheta11_zero hτ] at hd
    refine hd.tendsto_slope_zero.congr fun w ↦ ?_
    simp only [vartheta11_zero, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul]
  have hden_slope : Filter.Tendsto (fun w : ℂ ↦ (1 - cexp (2 * π * I * w)) / w)
      (𝓝[≠] 0) (𝓝 (-(2 * π * I))) := by
    have hexp : HasDerivAt (fun w : ℂ ↦ cexp (2 * π * I * w)) (cexp 0 * (2 * π * I)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I)).cexp
    have hd0 : HasDerivAt (fun w : ℂ ↦ 1 - cexp (2 * π * I * w)) (-(2 * π * I)) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub hexp
    refine hd0.tendsto_slope_zero.congr fun w ↦ ?_
    simp only [mul_zero, Complex.exp_zero, sub_self, sub_zero, zero_add, smul_eq_mul,
      div_eq_inv_mul]
  have hterm0 : Filter.Tendsto
      (fun w : ℂ ↦ (vartheta11 τ w / w) * (cexp (π * I * w) / ((1 - cexp (2 * π * I * w)) / w)))
      (𝓝[≠] 0) (𝓝 ((-2 * π * ModularForm.eta τ ^ 3) * (1 / -(2 * π * I)))) := by
    refine hth_slope.mul ?_
    have hexp0 : Filter.Tendsto (fun w : ℂ ↦ cexp (π * I * w)) (𝓝[≠] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun w : ℂ ↦ cexp (π * I * w)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hexp0.div hden_slope (by simp [Real.pi_ne_zero, I_ne_zero])
  have htail0 : Filter.Tendsto (fun w : ℂ ↦ vartheta11 τ w * tail0 w) (𝓝[≠] 0) (𝓝 0) := by
    have hth0 : Filter.Tendsto (vartheta11 τ) (𝓝[≠] 0) (𝓝 0) := by
      simpa [vartheta11_zero] using
        (differentiable_vartheta11_snd hτ 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht0 : Filter.Tendsto tail0 (𝓝[≠] 0) (𝓝 (tail0 0)) :=
      htail0_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hth0.mul ht0
  have hlim_eq : (-2 * π * ModularForm.eta τ ^ 3) * (1 / -(2 * π * I)) + 0 =
      -I * ModularForm.eta τ ^ 3 := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, I_ne_zero]
    rw [mul_zero, add_zero, show -(ModularForm.eta τ ^ 3 * I ^ 2) = -(ModularForm.eta τ ^ 3) * I ^ 2
      by ring, I_sq]
    ring
  refine (hterm0.add htail0).congr' ?_ |>.trans (by rw [hlim_eq])
  filter_upwards [self_mem_nhdsWithin] with w hw0
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hw0
  rw [hsplit_F w, mul_add]
  congr 1
  field_simp [hw0]

/-- **Wakimoto IV (`\cite{W2022e}`, Lemma 2.1)**: for $\mathrm{Im}\,\tau > 0$ and
$z_1 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$$\Phi_1^{(-)[1/2, 1/2]}(\tau, z_1, -z_1, 0)
= -i \frac{\eta(\tau)^3}{\vartheta_{11}(\tau, z_1)}.$$ -/
theorem phi1_neg_one_half_half_neg {τ : ℂ} (hτ : 0 < τ.im) {z1 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1) 0 = -I * ModularForm.eta τ ^ 3 / vartheta11 τ z1 := by
  classical
  let L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  let F : ℂ → ℂ := fun w ↦ vartheta11 τ w * phi1 (-1) (1 / 2) (1 / 2) τ w (-w) 0
  let H : ℂ → ℂ := fun w ↦ if w ∈ L.lattice then -I * ModularForm.eta τ ^ 3 else F w
  have hL1 : (1 : ℂ) ∈ L.lattice := by
    rw [← UpperHalfPlane.periodPair_ω₂ ⟨τ, hτ⟩]; exact L.ω₂_mem_lattice
  have hLτ : τ ∈ L.lattice := by
    rw [← show L.ω₁ = τ from UpperHalfPlane.periodPair_ω₁ ⟨τ, hτ⟩]; exact L.ω₁_mem_lattice
  have hF_add_one : ∀ w, F (w + 1) = F w := fun w ↦ by
    dsimp only [F]
    rw [vartheta11_add_one, phi1_neg_one_half_half_neg_add_one]
    ring
  have hF_add_tau : ∀ {w}, w ∉ L.lattice → F (w + τ) = F w := fun {w} hw ↦ by
    dsimp only [F]
    rw [vartheta11_add_tau, phi1_neg_one_half_half_neg_add_tau hτ w hw]
    calc
      (-cexp (-π * I * (τ + 2 * w)) * vartheta11 τ w) *
          (-cexp (π * I * (τ + 2 * w)) * phi1 (-1) (1 / 2) (1 / 2) τ w (-w) 0)
        = (cexp (-π * I * (τ + 2 * w)) * cexp (π * I * (τ + 2 * w))) *
            (vartheta11 τ w * phi1 (-1) (1 / 2) (1 / 2) τ w (-w) 0) := by ring
      _ = _ := by rw [← Complex.exp_add, show -π * I * (τ + 2 * w) + π * I * (τ + 2 * w) = 0 by
            ring, Complex.exp_zero, one_mul]
  have hper1 : Function.Periodic H 1 := fun w ↦ by
    dsimp only [H]
    rw [L.lattice.add_mem_iff_left hL1]
    split_ifs with hw
    · rfl
    · exact hF_add_one w
  have hperτ : Function.Periodic H τ := fun w ↦ by
    dsimp only [H]
    rw [L.lattice.add_mem_iff_left hLτ]
    split_ifs with hw
    · rfl
    · exact hF_add_tau hw
  have hperL : ∀ w ∈ L.lattice, Function.Periodic H w := fun w hw ↦ by
    obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
    simpa only [mul_one] using hperτ.int_mul_add_int_mul hper1 a b
  have hF_diff : ∀ {w}, w ∉ L.lattice → DifferentiableAt ℂ F w := fun {w} hw ↦ by
    have hth : DifferentiableAt ℂ (vartheta11 τ) w := differentiable_vartheta11_snd hτ w
    have hphi : DifferentiableAt ℂ (fun z ↦ phi1 (-1) (1 / 2) (1 / 2) τ z (-z) 0) w :=
      differentiableAt_phi1_comp (eps := -1) (by norm_num) (m := 1 / 2) (by norm_num) (1 / 2) hτ
        isOpen_univ (Set.mem_univ w) differentiable_id.differentiableOn
        differentiable_neg.differentiableOn hw 0
    exact hth.mul hphi
  have hH_off : ∀ w ∉ L.lattice, DifferentiableAt ℂ H w := fun w hw ↦
    (hF_diff hw).congr_of_eventuallyEq <| by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with y hy
      simp [H, show y ∉ L.lattice from hy]
  have hH0 : DifferentiableAt ℂ H 0 := by
    have hH_lim : Filter.Tendsto H (𝓝[≠] 0) (𝓝 (-I * ModularForm.eta τ ^ 3)) := by
      refine (tendsto_vartheta11_mul_phi1_diag_zero hτ).congr' ?_
      filter_upwards [L.eventually_notMem_lattice 0] with w hw
      simp [H, hw, F]
    have hH_cont : ContinuousAt H 0 := by
      refine continuousWithinAt_compl_self.mp ?_
      change Filter.Tendsto H (𝓝[≠] 0) (𝓝 (H 0))
      simpa only [H, L.lattice.zero_mem, ↓reduceIte] using hH_lim
    have hH_punct : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H w :=
      (L.eventually_notMem_lattice 0).mono fun w hw ↦ hH_off w hw
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hH_punct hH_cont).differentiableAt
  have hH_diff : Differentiable ℂ H := L.differentiable_of_periodic hperL hH0 hH_off
  have hconst : H z1 = H 0 :=
    hH_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice H hH_diff.continuous
        fun z w hw ↦ hperL w hw z).isBounded z1 0
  have hz1_val : H z1 = F z1 := by simp only [H, L, hz1, ↓reduceIte]
  have h0_val : H 0 = -I * ModularForm.eta τ ^ 3 := by simp only [H, L.lattice.zero_mem, ↓reduceIte]
  have hFz1 : F z1 = -I * ModularForm.eta τ ^ 3 := hz1_val.symm.trans (hconst.trans h0_val)
  have hvne : vartheta11 τ z1 ≠ 0 := by
    rw [ne_eq, vartheta11_eq_zero_iff hτ z1]; exact hz1
  exact (eq_div_iff_mul_eq hvne).mpr (by rw [mul_comm, ← hFz1])

/-- **Wakimoto IV (`\cite{W2022e}`, Lemma 2.1, shifted by $2k\tau$)**: for $\mathrm{Im}\,\tau > 0$,
$z_1 \notin \mathbb{Z}\tau + \mathbb{Z}$, and $k \in \mathbb{Z}$,
$$\Phi_1^{(-)[1/2, 1/2]}(\tau, z_1, -z_1 + 2k\tau, 0)
= -i \, e^{-2\pi i k z_1} \frac{\eta(\tau)^3}{\vartheta_{11}(\tau, z_1)}.$$ -/
theorem phi1_neg_one_half_half_add_two_mul_tau {τ : ℂ} (hτ : 0 < τ.im) {z1 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (k : ℤ) :
    phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * k * τ) 0 =
      -I * cexp (-2 * π * I * k * z1) * ModularForm.eta τ ^ 3 / vartheta11 τ z1 := by
  have hdiff : ∀ (r : ℤ),
      phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * (r + 1) * τ) 0 -
        cexp (-2 * π * I * z1) *
          phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * r * τ) 0 = 0 := by
    intro r
    have hs1 := summable_phi1Term (eps := -1) (by norm_num) (m := 1 / 2) (by norm_num) (1 / 2)
      hτ z1 (-z1 + 2 * (r + 1) * τ) 0
    have hs2 := (summable_phi1Term (eps := -1) (by norm_num) (m := 1 / 2) (by norm_num) (1 / 2)
      hτ z1 (-z1 + 2 * r * τ) 0).mul_left (cexp (-2 * π * I * z1))
    rw [phi1_def, phi1_def, ← tsum_mul_left, ← hs1.tsum_sub hs2]
    have hterm : (fun n : ℤ ↦
        phi1Term (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * (r + 1) * τ) 0 n -
        cexp (-2 * π * I * z1) *
          phi1Term (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * r * τ) 0 n) =
        fun n : ℤ ↦ -cexp (-π * I * z1) *
          ((-1 : ℂ) ^ n * cexp (2 * π * I * τ * ((1 / 2 : ℂ) * n ^ 2 + (r + 1 / 2) * n))) := by
      ext n
      have hden : 1 - cexp (2 * π * I * (n * τ + z1)) ≠ 0 :=
        one_sub_cexp_ne_zero_of_notMem_lattice hτ hz1 n
      simp only [phi1Term_def, mul_zero, Complex.exp_zero, one_mul]
      have h1 : cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * n ^ 2 + (1 / 2 : ℝ) * n) +
          (1 / 2 : ℝ) * n * (z1 + (-z1 + 2 * ((r : ℂ) + 1) * τ)) + (1 / 2 : ℝ) * z1)) =
          cexp (-π * I * z1) *
            cexp (2 * π * I * τ * ((1 / 2 : ℂ) * n ^ 2 + (r + 1 / 2) * n)) *
            cexp (2 * π * I * (n * τ + z1)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : cexp (-2 * π * I * z1) *
          cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * n ^ 2 + (1 / 2 : ℝ) * n) +
            (1 / 2 : ℝ) * n * (z1 + (-z1 + 2 * (r : ℂ) * τ)) + (1 / 2 : ℝ) * z1)) =
          cexp (-π * I * z1) *
            cexp (2 * π * I * τ * ((1 / 2 : ℂ) * n ^ 2 + (r + 1 / 2) * n)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      push_cast at h1 h2 ⊢
      rw [h1, mul_div_assoc', ← sub_div]
      calc
        ((-1 : ℂ) ^ n * (cexp (-π * I * z1) *
              cexp (2 * π * I * τ * (1 / 2 * n ^ 2 + (r + 1 / 2) * n)) *
              cexp (2 * π * I * (n * τ + z1))) -
            cexp (-2 * π * I * z1) * ((-1 : ℂ) ^ n *
              cexp (2 * π * I * (τ * (1 / 2 * n ^ 2 + 1 / 2 * n) +
                1 / 2 * n * (z1 + (-z1 + 2 * r * τ)) + 1 / 2 * z1)))) /
            (1 - cexp (2 * π * I * (n * τ + z1)))
          = -cexp (-π * I * z1) *
              ((-1 : ℂ) ^ n * cexp (2 * π * I * τ * (1 / 2 * n ^ 2 + (r + 1 / 2) * n))) *
              (1 - cexp (2 * π * I * (n * τ + z1))) /
              (1 - cexp (2 * π * I * (n * τ + z1))) := by
              congr 1
              rw [show cexp (-2 * π * I * z1) * ((-1 : ℂ) ^ n *
                  cexp (2 * π * I * (τ * (1 / 2 * n ^ 2 + 1 / 2 * n) +
                    1 / 2 * n * (z1 + (-z1 + 2 * r * τ)) + 1 / 2 * z1))) =
                  (-1 : ℂ) ^ n * (cexp (-2 * π * I * z1) *
                    cexp (2 * π * I * (τ * (1 / 2 * n ^ 2 + 1 / 2 * n) +
                      1 / 2 * n * (z1 + (-z1 + 2 * r * τ)) + 1 / 2 * z1))) by ring, h2]
              ring
        _ = -cexp (-π * I * z1) *
              ((-1 : ℂ) ^ n * cexp (2 * π * I * τ * (1 / 2 * n ^ 2 + (r + 1 / 2) * n))) :=
              mul_div_cancel_right₀ _ hden
    rw [hterm, tsum_mul_left]
    have hzero : (∑' n : ℤ, (-1 : ℂ) ^ n *
        cexp (2 * π * I * τ * ((1 / 2 : ℂ) * n ^ 2 + (r + 1 / 2) * n))) = 0 := by
      let e : ℤ ≃ ℤ := ⟨fun n ↦ -1 - 2 * r - n, fun n ↦ -1 - 2 * r - n,
        fun n ↦ by ring, fun n ↦ by ring⟩
      have hsymm : (∑' n : ℤ, (-1 : ℂ) ^ n *
          cexp (2 * π * I * τ * ((1 / 2 : ℂ) * n ^ 2 + (r + 1 / 2) * n))) =
          -(∑' n : ℤ, (-1 : ℂ) ^ n *
            cexp (2 * π * I * τ * ((1 / 2 : ℂ) * n ^ 2 + (r + 1 / 2) * n))) := by
        conv_lhs => rw [← e.tsum_eq]
        rw [← tsum_neg]
        refine tsum_congr fun n ↦ ?_
        have hpow : (-1 : ℂ) ^ (-1 - 2 * r - n) = -((-1 : ℂ) ^ n) := by
          have heven : (-1 : ℂ) ^ (2 * r : ℤ) = 1 := by rw [zpow_mul]; norm_num
          rw [show (-1 - 2 * r - n : ℤ) = -1 + (-(2 * r) + -n) by ring,
            zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
            zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg_one, inv_neg, inv_one,
            zpow_neg, heven, inv_one, zpow_neg, ← inv_zpow, inv_neg, inv_one]
          ring
        change (-1 : ℂ) ^ (-1 - 2 * r - n) *
            cexp (2 * π * I * τ * (1 / 2 * ((-1 - 2 * r - n : ℤ) : ℂ) ^ 2 +
              (r + 1 / 2) * (-1 - 2 * r - n : ℤ))) =
          -((-1 : ℂ) ^ n * cexp (2 * π * I * τ * (1 / 2 * n ^ 2 + (r + 1 / 2) * n)))
        rw [hpow, neg_mul]
        congr 3
        push_cast
        ring
      have h2 : (2 : ℂ) * (∑' n : ℤ, (-1 : ℂ) ^ n *
          cexp (2 * π * I * τ * ((1 / 2 : ℂ) * n ^ 2 + (r + 1 / 2) * n))) = 0 := by
        linear_combination hsymm
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hzero, mul_zero]
  have hstep : ∀ (r : ℤ),
      phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * r * τ) 0 =
        cexp (-2 * π * I * r * z1) * phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1) 0 := by
    intro r
    induction r using Int.induction_on with
    | zero => simp
    | succ r ih =>
      have h0 := sub_eq_zero.mp (hdiff r)
      push_cast at ih h0 ⊢
      rw [h0, ih, ← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    | pred r ih =>
      have h0 := sub_eq_zero.mp (hdiff (-r - 1))
      push_cast at ih h0 ⊢
      rw [show -((r : ℂ)) - 1 + 1 = -(r : ℂ) by ring] at h0
      rw [ih] at h0
      have hneg := congrArg (cexp (2 * π * I * z1) * ·) h0.symm
      rw [← mul_assoc, ← Complex.exp_add, show 2 * π * I * z1 + -2 * π * I * z1 = 0 by ring,
        Complex.exp_zero, one_mul, ← mul_assoc, ← Complex.exp_add] at hneg
      rw [hneg]
      congr 2
      ring
  rw [hstep k, phi1_neg_one_half_half_neg hτ hz1]
  ring

end Papers.arxiv_2210_02280

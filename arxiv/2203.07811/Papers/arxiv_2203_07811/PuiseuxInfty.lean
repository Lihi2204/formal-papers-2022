module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Ran, Michal Wojtylak, "Global
   properties of eigenvalues of parametric rank one perturbations for unstructured and
   structured matrices II", arXiv:2203.07811, https://arxiv.org/abs/2203.07811. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07811.PuiseuxInftyBranch
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Tendsto

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Puiseux Expansion and Monodromy at Infinity

This module establishes the asymptotic Puiseux expansion and polar-coordinate monodromy for the
$\kappa + 1$ eigenvalues of $B(\tau) = A + \tau u v^*$ diverging to $\infty$ as $|\tau| \to \infty$
when $\kappa < \deg(m_A)$ satisfies $v^* u = \dots = v^* A^{\kappa - 1} u = 0$ and
$v^* A^\kappa u \neq 0$.

## Main declarations

- `Papers.arxiv_2203_07811.exists_eigenvalues_puiseux_at_infty`:
  the $\kappa + 1$ distinct eigenvalues $\lambda_j(\tau)$ diverging to $\infty$ with their
  three-term Puiseux expansions and $O(\|\tau\|^{-2/(\kappa+1)})$ remainder.
- `Papers.arxiv_2203_07811.exists_eigenvalues_puiseux_at_infty_roots`:
  equivalent formulation indexed directly by the $\kappa + 1$ distinct $(\kappa + 1)$-st roots
  $c_{-1}^{(j)}$ of $v^* A^\kappa u$ and corresponding subleading coefficients $c_1^{(j)}$.
- `Papers.arxiv_2203_07811.polar_asymptotic_and_monodromy_at_infty`:
  polar-coordinate asymptotic expansion along $\tau = t e^{i\theta}$ and cyclic monodromy
  $\lambda_j(t e^{i\theta}) \to \lambda_{j+1}(t)$ as $\theta \to 2\pi$.

## Source correspondence

Corresponds to Section 2 (Theorem 1(iii) and Remark 2) of
`Erratum_2021_12_13_arXiv_version.tex` (arXiv:2203.07811).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric Topology
open scoped Matrix NNReal Real

namespace Papers.arxiv_2203_07811

section MainTheoremAndMonodromy

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma cpow_nat_pow (z w : ℂ) (m : ℕ) : (z ^ w) ^ m = z ^ (w * (m : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases m with _ | m
    · simp
    · by_cases hw : w = 0
      · simp [hw]
      · have hmul : w * ((m + 1 : ℕ) : ℂ) ≠ 0 :=
          mul_ne_zero hw (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        rw [Complex.zero_cpow hw, zero_pow (Nat.succ_ne_zero m), Complex.zero_cpow hmul]
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    congr 1
    ring

private lemma norm_cpow_ofReal {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    ‖z ^ (x : ℂ)‖ = ‖z‖ ^ x := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma exp_two_pi_mul_I_div_inj {k : ℕ} (hk : 0 < k) {j₁ j₂ : Fin k}
    (h : Complex.exp (2 * π * I * (j₁ : ℂ) / (k : ℂ)) =
      Complex.exp (2 * π * I * (j₂ : ℂ) / (k : ℂ))) : j₁ = j₂ := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h2pi_ne : (2 : ℂ) * π * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hmul : (2 * π * I) * (((j₁ : ℂ) - (j₂ : ℂ)) / (k : ℂ) - (m : ℂ)) = 0 := by
    calc (2 * π * I) * (((j₁ : ℂ) - (j₂ : ℂ)) / (k : ℂ) - (m : ℂ))
        = 2 * π * I * (j₁ : ℂ) / (k : ℂ) -
            (2 * π * I * (j₂ : ℂ) / (k : ℂ) + (m : ℂ) * (2 * π * I)) := by ring
      _ = 0 := sub_eq_zero.mpr hm
  have hdiv : ((j₁ : ℂ) - (j₂ : ℂ)) / (k : ℂ) = (m : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2pi_ne)
  have hj_c : (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℂ) = ((m * (k : ℤ) : ℤ) : ℂ) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
    exact (div_eq_iff hk_ne).mp hdiv
  have hj_z : (j₁ : ℤ) - (j₂ : ℤ) = m * (k : ℤ) := Int.cast_inj.mp hj_c
  have hj1_lt : (j₁ : ℤ) < k := Int.ofNat_lt.mpr j₁.isLt
  have hj2_lt : (j₂ : ℤ) < k := Int.ofNat_lt.mpr j₂.isLt
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hle : m * (k : ℤ) ≤ -1 * (k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg k)
      omega
    · have hge : 1 * (k : ℤ) ≤ m * (k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg k)
      omega
  rw [hm0, zero_mul, sub_eq_zero] at hj_z
  exact Fin.ext (Int.ofNat.inj hj_z)

private lemma tau_mul_root_pow_eq_one_neg {τ : ℂ} (hτ : τ ≠ 0) {k : ℕ} (hk : 0 < k) (j : Fin k) :
    τ * (τ ^ (-(1 : ℂ) / (k : ℂ)) *
      Complex.exp (-2 * π * I * (j : ℂ) / (k : ℂ))) ^ k = 1 := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h1 : (τ ^ (-(1 : ℂ) / (k : ℂ))) ^ k = τ⁻¹ := by
    rw [cpow_nat_pow, div_mul_cancel₀ _ hk_ne, Complex.cpow_neg_one]
  have h2 : (Complex.exp (-2 * π * I * (j : ℂ) / (k : ℂ))) ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (k : ℂ) * (-2 * π * I * (j : ℂ) / (k : ℂ)) =
        ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
      rw [Int.cast_neg, Int.cast_natCast]
      field_simp
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [mul_pow, h1, h2, mul_one, mul_inv_cancel₀ hτ]

/-- For sufficiently large `‖τ‖`, `perturbMatrix A u v τ` has `κ + 1` pairwise distinct
eigenvalues `lam j τ` (`j : Fin (κ + 1)`) outside `spectrum ℂ A` diverging to `∞` with
three-term Puiseux expansion
`lam j τ = c_{-1} w⁻¹ + c_0 + c_1 w + O(‖τ‖ ^ (-2 / (κ + 1)))`,
where `w = τ ^ (-1 / (κ + 1)) * exp (-2 * π * I * j / (κ + 1))` satisfies `τ * w ^ (κ + 1) = 1`. -/
theorem exists_eigenvalues_puiseux_at_infty (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0) :
    ∃ R > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ lam : Fin (κ + 1) → ℂ → ℂ,
      (∀ j : Fin (κ + 1),
        Filter.Tendsto (fun τ ↦ ‖lam j τ‖) (Bornology.cobounded ℂ) atTop) ∧
      (∀ τ : ℂ, R < ‖τ‖ →
        (∀ j, lam j τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A) ∧
        Pairwise (fun j₁ j₂ ↦ lam j₁ τ ≠ lam j₂ τ) ∧
        ‖lam ⟨0, Nat.succ_pos κ⟩ τ -
          (puiseuxInftyCoeffNegOne A u v κ * τ ^ ((1 : ℂ) / (κ + 1 : ℂ)) +
            puiseuxInftyCoeffZero A u v κ +
            puiseuxInftyCoeffOne A u v κ * τ ^ (-(1 : ℂ) / (κ + 1 : ℂ)))‖ ≤
          C₁ * ‖τ‖ ^ (-(2 : ℝ) / (κ + 1 : ℝ)) ∧
        (∀ j : Fin (κ + 1),
          (let w := τ ^ (-(1 : ℂ) / (κ + 1 : ℂ)) *
              Complex.exp (-2 * π * I * (j : ℂ) / (κ + 1 : ℂ))
          τ * w ^ (κ + 1) = 1 ∧
          ‖lam j τ -
            (puiseuxInftyCoeffNegOne A u v κ * w⁻¹ +
              puiseuxInftyCoeffZero A u v κ +
              puiseuxInftyCoeffOne A u v κ * w)‖ ≤
            C₁ * ‖τ‖ ^ (-(2 : ℝ) / (κ + 1 : ℝ))))) := by
  set k : ℕ := κ + 1
  have hk_pos : 0 < k := Nat.succ_pos κ
  have hk_c_eq : (k : ℂ) = (κ : ℂ) + 1 := Nat.cast_succ κ
  have hk_r_eq : (k : ℝ) = (κ : ℝ) + 1 := Nat.cast_succ κ
  obtain ⟨r, hr_pos, C₁, hC₁_nonneg, g, _, _, hg_inj, _, hg_ball⟩ :=
    exists_puiseux_branch_at_infty A u v κ hzero hne
  set R : ℝ := max 1 (r ^ (-(k : ℝ)))
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  let wfn : Fin k → ℂ → ℂ := fun j τ ↦
    τ ^ (-(1 : ℂ) / (k : ℂ)) * Complex.exp (-2 * π * I * (j : ℂ) / (k : ℂ))
  let lam : Fin k → ℂ → ℂ := fun j τ ↦ (g (wfn j τ))⁻¹
  have hw_norm_eq : ∀ {τ : ℂ}, τ ≠ 0 → ∀ j : Fin k,
      ‖wfn j τ‖ = ‖τ‖ ^ (-(1 : ℝ) / (k : ℝ)) := by
    intro τ hτ j
    simp only [wfn, norm_mul]
    have harg : -2 * π * I * (j : ℂ) / (k : ℂ) =
        (((-2 * π * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) * I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_c : -(1 : ℂ) / (k : ℂ) = (((-(1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp_c, norm_cpow_ofReal hτ]
  have hmain : ∀ τ : ℂ, R < ‖τ‖ →
      (∀ j, lam j τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A) ∧
      Pairwise (fun j₁ j₂ ↦ lam j₁ τ ≠ lam j₂ τ) ∧
      ‖lam ⟨0, hk_pos⟩ τ -
        (puiseuxInftyCoeffNegOne A u v κ * τ ^ ((1 : ℂ) / (k : ℂ)) +
          puiseuxInftyCoeffZero A u v κ +
          puiseuxInftyCoeffOne A u v κ * τ ^ (-(1 : ℂ) / (k : ℂ)))‖ ≤
        C₁ * ‖τ‖ ^ (-(2 : ℝ) / (k : ℝ)) ∧
      (∀ j : Fin k,
        τ * (wfn j τ) ^ k = 1 ∧
        ‖lam j τ -
          (puiseuxInftyCoeffNegOne A u v κ * (wfn j τ)⁻¹ +
            puiseuxInftyCoeffZero A u v κ +
            puiseuxInftyCoeffOne A u v κ * (wfn j τ))‖ ≤
          C₁ * ‖τ‖ ^ (-(2 : ℝ) / (k : ℝ))) := by
    intro τ hτ_gt
    have hτ_norm : 0 < ‖τ‖ := lt_trans hR_pos hτ_gt
    have hτ_ne : τ ≠ 0 := norm_pos_iff.mp hτ_norm
    have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hexp_neg : -(1 : ℝ) / (k : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hk_r_pos
    have hw_ball : ∀ j : Fin k, wfn j τ ∈ Metric.ball (0 : ℂ) r := by
      intro j
      rw [Metric.mem_ball, dist_zero_right, hw_norm_eq hτ_ne j]
      have hτ_r : r ^ (-(k : ℝ)) < ‖τ‖ := lt_of_le_of_lt (le_max_right _ _) hτ_gt
      calc ‖τ‖ ^ (-(1 : ℝ) / (k : ℝ))
          < (r ^ (-(k : ℝ))) ^ (-(1 : ℝ) / (k : ℝ)) :=
            Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hr_pos _) hτ_r hexp_neg
        _ = r ^ ((-(k : ℝ)) * (-(1 : ℝ) / (k : ℝ))) :=
            (Real.rpow_mul hr_pos.le _ _).symm
        _ = r ^ (1 : ℝ) := by
            congr 1
            field_simp
        _ = r := Real.rpow_one r
    have hw_ne : ∀ j : Fin k, wfn j τ ≠ 0 := fun j ↦ by
      rw [← norm_pos_iff, hw_norm_eq hτ_ne j]
      exact Real.rpow_pos_of_pos hτ_norm _
    have hw_pow2 : (‖τ‖ ^ (-(1 : ℝ) / (k : ℝ))) ^ 2 = ‖τ‖ ^ (-(2 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_norm.le]
      congr 1
      norm_num
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨_, hnotA, _, hspec, _⟩ := hg_ball (wfn j τ) (hw_ball j) (hw_ne j)
      exact ⟨hspec τ (tau_mul_root_pow_eq_one_neg hτ_ne hk_pos j), hnotA⟩
    · intro j₁ j₂ hij hEq
      have hg_eq : g (wfn j₁ τ) = g (wfn j₂ τ) := inv_inj.mp hEq
      have hw_eq : wfn j₁ τ = wfn j₂ τ := hg_inj (hw_ball j₁) (hw_ball j₂) hg_eq
      have hcpow_ne : τ ^ (-(1 : ℂ) / (k : ℂ)) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hτ_ne]
        exact Complex.exp_ne_zero _
      have hexp_eq := mul_left_cancel₀ hcpow_ne hw_eq
      have hpos_exp : Complex.exp (2 * π * I * (j₁ : ℂ) / (k : ℂ)) =
          Complex.exp (2 * π * I * (j₂ : ℂ) / (k : ℂ)) := by
        have h1 : Complex.exp (2 * π * I * (j₁ : ℂ) / (k : ℂ)) =
            (Complex.exp (-2 * π * I * (j₁ : ℂ) / (k : ℂ)))⁻¹ := by
          rw [← Complex.exp_neg]
          congr 1
          ring
        have h2 : Complex.exp (2 * π * I * (j₂ : ℂ) / (k : ℂ)) =
            (Complex.exp (-2 * π * I * (j₂ : ℂ) / (k : ℂ)))⁻¹ := by
          rw [← Complex.exp_neg]
          congr 1
          ring
        rw [h1, h2, hexp_eq]
      exact hij (exp_two_pi_mul_I_div_inj hk_pos hpos_exp)
    · obtain ⟨_, _, _, _, hbd⟩ :=
        hg_ball (wfn ⟨0, hk_pos⟩ τ) (hw_ball ⟨0, hk_pos⟩) (hw_ne ⟨0, hk_pos⟩)
      have hw0 : wfn ⟨0, hk_pos⟩ τ = τ ^ (-(1 : ℂ) / (k : ℂ)) := by simp [wfn]
      have hw0_inv : (wfn ⟨0, hk_pos⟩ τ)⁻¹ = τ ^ ((1 : ℂ) / (k : ℂ)) := by
        rw [hw0, ← Complex.cpow_neg τ]
        congr 1
        ring
      rw [hw_norm_eq hτ_ne ⟨0, hk_pos⟩, hw_pow2] at hbd
      change ‖(g (wfn ⟨0, hk_pos⟩ τ))⁻¹ - _‖ ≤ _
      nth_rw 1 [← hw0_inv]
      rw [← hw0]
      exact hbd
    · intro j
      refine ⟨tau_mul_root_pow_eq_one_neg hτ_ne hk_pos j, ?_⟩
      obtain ⟨_, _, _, _, hbd⟩ := hg_ball (wfn j τ) (hw_ball j) (hw_ne j)
      rw [hw_norm_eq hτ_ne j, hw_pow2] at hbd
      exact hbd
  refine ⟨R, hR_pos, C₁, hC₁_nonneg, lam, ?_, fun τ hτ ↦ ?_⟩
  · intro j
    set cNegOne := puiseuxInftyCoeffNegOne A u v κ
    set c₀ := puiseuxInftyCoeffZero A u v κ
    set c₁ := puiseuxInftyCoeffOne A u v κ
    have hcNegOne_ne : cNegOne ≠ 0 := puiseuxInftyCoeffNegOne_ne_zero A u v κ hne
    have hcNegOne_pos : 0 < ‖cNegOne‖ := norm_pos_iff.mpr hcNegOne_ne
    have hexp_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have htend : Filter.Tendsto
        (fun τ : ℂ ↦ ‖cNegOne‖ * ‖τ‖ ^ ((1 : ℝ) / (k : ℝ)) - (‖c₀‖ + ‖c₁‖ + C₁))
        (Bornology.cobounded ℂ) atTop := by
      have hmul := ((tendsto_rpow_atTop hexp_pos).comp
        (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul_atTop hcNegOne_pos
      simpa [sub_eq_add_neg] using hmul.atTop_add (tendsto_const_nhds (x := -(‖c₀‖ + ‖c₁‖ + C₁)))
    refine tendsto_atTop_mono' _ ?_ htend
    filter_upwards [eventually_cobounded_le_norm (R + 1)] with τ hτ_ge
    have hτ_gt : R < ‖τ‖ := by linarith
    have hτ_one : 1 ≤ ‖τ‖ := le_trans (le_max_left _ _) hτ_gt.le
    have hτ_ne : τ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hτ_one)
    obtain ⟨_, _, _, hbdj⟩ := hmain τ hτ_gt
    obtain ⟨_, hbd⟩ := hbdj j
    set w := wfn j τ
    have hw_le_one : ‖w‖ ≤ 1 := by
      rw [hw_norm_eq hτ_ne j]
      exact Real.rpow_le_one_of_one_le_of_nonpos hτ_one
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hpow2_le_one : ‖τ‖ ^ (-(2 : ℝ) / (k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hτ_one
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hwinv_norm : ‖w⁻¹‖ = ‖τ‖ ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [norm_inv, hw_norm_eq hτ_ne j, ← Real.rpow_neg (norm_nonneg τ)]
      congr 1
      ring
    have hbd' : ‖lam j τ - (cNegOne * w⁻¹ + c₀ + c₁ * w)‖ ≤ C₁ :=
      hbd.trans (mul_le_of_le_one_right hC₁_nonneg hpow2_le_one)
    have htri1 : ‖cNegOne * w⁻¹ + c₀ + c₁ * w‖ - ‖lam j τ‖ ≤ C₁ := by
      calc ‖cNegOne * w⁻¹ + c₀ + c₁ * w‖ - ‖lam j τ‖
          ≤ ‖(cNegOne * w⁻¹ + c₀ + c₁ * w) - lam j τ‖ := norm_sub_norm_le _ _
        _ = ‖lam j τ - (cNegOne * w⁻¹ + c₀ + c₁ * w)‖ := norm_sub_rev _ _
        _ ≤ C₁ := hbd'
    have htri2 : ‖cNegOne * w⁻¹‖ - (‖c₀‖ + ‖c₁‖) ≤ ‖cNegOne * w⁻¹ + c₀ + c₁ * w‖ := by
      have hsub : ‖cNegOne * w⁻¹‖ - ‖-(c₀ + c₁ * w)‖ ≤ ‖cNegOne * w⁻¹ - (-(c₀ + c₁ * w))‖ :=
        norm_sub_norm_le _ _
      rw [norm_neg, sub_neg_eq_add] at hsub
      have hrem : ‖c₀ + c₁ * w‖ ≤ ‖c₀‖ + ‖c₁‖ := by
        calc ‖c₀ + c₁ * w‖ ≤ ‖c₀‖ + ‖c₁ * w‖ := norm_add_le _ _
          _ = ‖c₀‖ + ‖c₁‖ * ‖w‖ := by rw [norm_mul]
          _ ≤ ‖c₀‖ + ‖c₁‖ * 1 := by gcongr
          _ = ‖c₀‖ + ‖c₁‖ := by ring
      rw [add_assoc]
      linarith
    rw [norm_mul, hwinv_norm] at htri2
    linarith
  · obtain ⟨hspec, hpair, h0, hj⟩ := hmain τ hτ
    refine ⟨hspec, hpair, ?_, fun j ↦ ?_⟩
    · simpa [hk_c_eq, hk_r_eq] using h0
    · simpa [wfn, hk_c_eq, hk_r_eq] using hj j

/-- Branch-root indexed formulation of `exists_eigenvalues_puiseux_at_infty`, exhibiting the
`κ + 1` distinct `(κ + 1)`-st roots `cNegOne j` of `v* A^κ u` and subleading coefficients
`c₁ j = puiseuxInftyCoeffOneWith A u v κ (cNegOne j)`. -/
theorem exists_eigenvalues_puiseux_at_infty_roots (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0) :
    ∃ R > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ),
      ∃ cNegOne : Fin (κ + 1) → ℂ, ∃ lam : Fin (κ + 1) → ℂ → ℂ,
        cNegOne ⟨0, Nat.succ_pos κ⟩ = puiseuxInftyCoeffNegOne A u v κ ∧
        (∀ j, cNegOne j ^ (κ + 1) = dotProduct (star v) ((A ^ κ) *ᵥ u)) ∧
        Pairwise (fun j₁ j₂ ↦ cNegOne j₁ ≠ cNegOne j₂) ∧
        (∀ j : Fin (κ + 1),
          Filter.Tendsto (fun τ ↦ ‖lam j τ‖) (Bornology.cobounded ℂ) atTop) ∧
        (∀ τ : ℂ, R < ‖τ‖ →
          (∀ j, lam j τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A) ∧
          Pairwise (fun j₁ j₂ ↦ lam j₁ τ ≠ lam j₂ τ) ∧
          (∀ j : Fin (κ + 1),
            ‖lam j τ -
              (cNegOne j * τ ^ ((1 : ℂ) / (κ + 1 : ℂ)) +
                puiseuxInftyCoeffZero A u v κ +
                puiseuxInftyCoeffOneWith A u v κ (cNegOne j) *
                  τ ^ (-(1 : ℂ) / (κ + 1 : ℂ)))‖ ≤
              C₁ * ‖τ‖ ^ (-(2 : ℝ) / (κ + 1 : ℝ)))) := by
  set k : ℕ := κ + 1
  have hk_pos : 0 < k := Nat.succ_pos κ
  have hk_c_eq : (k : ℂ) = (κ : ℂ) + 1 := Nat.cast_succ κ
  have hk_r_eq : (k : ℝ) = (κ : ℝ) + 1 := Nat.cast_succ κ
  obtain ⟨R, hR_pos, C₁, hC₁_nonneg, lam, hdiv, hmain⟩ :=
    exists_eigenvalues_puiseux_at_infty A u v κ hzero hne
  let ω : Fin k → ℂ := fun j ↦ Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ))
  let cNegOne : Fin k → ℂ := fun j ↦ puiseuxInftyCoeffNegOne A u v κ * ω j
  refine ⟨R, hR_pos, C₁, hC₁_nonneg, cNegOne, lam, ?_, ?_, ?_, hdiv, fun τ hτ ↦ ?_⟩
  · simp [cNegOne, ω]
  · intro j
    rw [mul_pow, puiseuxInftyCoeffNegOne_pow, ← Complex.exp_nat_mul]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hexp : (k : ℂ) * (2 * π * I * (j : ℂ) / (k : ℂ)) = (j : ℕ) * (2 * π * I) := by
      field_simp
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · intro j₁ j₂ hij hEq
    have hc_ne : puiseuxInftyCoeffNegOne A u v κ ≠ 0 :=
      puiseuxInftyCoeffNegOne_ne_zero A u v κ hne
    exact hij (exp_two_pi_mul_I_div_inj hk_pos (mul_left_cancel₀ hc_ne hEq))
  · obtain ⟨hspec, hpair, _, hbd⟩ := hmain τ hτ
    refine ⟨hspec, hpair, fun j ↦ ?_⟩
    obtain ⟨_, hbdj⟩ := hbd j
    set w := τ ^ (-(1 : ℂ) / (k : ℂ)) * Complex.exp (-2 * π * I * (j : ℂ) / (k : ℂ))
    have hwinv : puiseuxInftyCoeffNegOne A u v κ * w⁻¹ =
        cNegOne j * τ ^ ((1 : ℂ) / (k : ℂ)) := by
      have hexp_inv : (Complex.exp (-2 * π * I * (j : ℂ) / (k : ℂ)))⁻¹ = ω j := by
        rw [← Complex.exp_neg]
        congr 1
        ring
      have hcpow_inv : (τ ^ (-(1 : ℂ) / (k : ℂ)))⁻¹ = τ ^ ((1 : ℂ) / (k : ℂ)) := by
        rw [← Complex.cpow_neg τ]
        congr 1
        ring
      simp only [w, cNegOne, mul_inv_rev, hexp_inv, hcpow_inv]
      ring
    have hc1_eq : puiseuxInftyCoeffOne A u v κ * w =
        puiseuxInftyCoeffOneWith A u v κ (cNegOne j) * τ ^ (-(1 : ℂ) / (k : ℂ)) := by
      have hω_inv : (ω j)⁻¹ = Complex.exp (-2 * π * I * (j : ℂ) / (k : ℂ)) := by
        rw [← Complex.exp_neg]
        congr 1
        ring
      simp only [puiseuxInftyCoeffOne_def, puiseuxInftyCoeffOneWith_def, cNegOne, w]
      rw [← hω_inv]
      ring
    have hbdj' : ‖lam j τ -
        (puiseuxInftyCoeffNegOne A u v κ * w⁻¹ + puiseuxInftyCoeffZero A u v κ +
          puiseuxInftyCoeffOne A u v κ * w)‖ ≤ C₁ * ‖τ‖ ^ (-(2 : ℝ) / (k : ℝ)) := by
      simpa [w, hk_c_eq, hk_r_eq] using hbdj
    rw [hwinv, hc1_eq] at hbdj'
    simpa [hk_c_eq, hk_r_eq] using hbdj'

/-- Polar-coordinate asymptotic expansion, continuity, and cyclic monodromy of the `κ + 1`
eigenvalues diverging to `∞` along the circle `τ = t * exp (I * θ)` as `θ → 2 * π`. -/
theorem polar_asymptotic_and_monodromy_at_infty (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0) :
    ∃ T₀ > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ lamPolar : Fin (κ + 1) → ℝ → ℝ → ℂ,
      ∀ t > T₀,
        (∀ j : Fin (κ + 1), Continuous (fun θ : ℝ ↦ lamPolar j t θ)) ∧
        (∀ (j : Fin (κ + 1)) (θ : ℝ),
          lamPolar j t θ ∈
            spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * θ))) \ spectrum ℂ A) ∧
        (∀ θ : ℝ, Pairwise (fun j₁ j₂ ↦ lamPolar j₁ t θ ≠ lamPolar j₂ t θ)) ∧
        (∀ (j : Fin (κ + 1)) (θ : ℝ),
          (let w : ℂ :=
            (t : ℂ) ^ (-(1 : ℂ) / (κ + 1 : ℂ)) *
              Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (κ + 1 : ℂ))
          ‖lamPolar j t θ -
            (puiseuxInftyCoeffNegOne A u v κ * w⁻¹ +
              puiseuxInftyCoeffZero A u v κ +
              puiseuxInftyCoeffOne A u v κ * w)‖ ≤
            C₁ * t ^ (-(2 : ℝ) / (κ + 1 : ℝ)))) ∧
        (∀ (j : Fin (κ + 1)) (hj : (j : ℕ) + 1 < κ + 1),
          Filter.Tendsto (fun θ : ℝ ↦ lamPolar j t θ) (nhds (2 * π))
            (nhds (lamPolar ⟨(j : ℕ) + 1, hj⟩ t 0))) ∧
        Filter.Tendsto
          (fun θ : ℝ ↦ lamPolar ⟨κ, Nat.lt_succ_self κ⟩ t θ)
          (nhds (2 * π)) (nhds (lamPolar ⟨0, Nat.succ_pos κ⟩ t 0)) := by
  set k : ℕ := κ + 1
  have hk_pos : 0 < k := Nat.succ_pos κ
  have hk_c_eq : (k : ℂ) = (κ : ℂ) + 1 := Nat.cast_succ κ
  have hk_r_eq : (k : ℝ) = (κ : ℝ) + 1 := Nat.cast_succ κ
  obtain ⟨r, hr_pos, C₁, hC₁_nonneg, g, hg_an, _, hg_inj, _, hg_ball⟩ :=
    exists_puiseux_branch_at_infty A u v κ hzero hne
  obtain ⟨r₁, hr₁_pos, hr₁_an⟩ := Metric.eventually_nhds_iff.mp hg_an.eventually_analyticAt
  set r' : ℝ := min r r₁
  have hr'_pos : 0 < r' := lt_min hr_pos hr₁_pos
  set T₀ : ℝ := r' ^ (-(k : ℝ))
  have hT₀_pos : 0 < T₀ := Real.rpow_pos_of_pos hr'_pos _
  let wPolar : Fin k → ℝ → ℝ → ℂ := fun j t θ ↦
    (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) *
      Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ))
  let lamPolar : Fin k → ℝ → ℝ → ℂ := fun j t θ ↦ (g (wPolar j t θ))⁻¹
  refine ⟨T₀, hT₀_pos, C₁, hC₁_nonneg, lamPolar, fun t ht_gt ↦ ?_⟩
  have ht_pos : 0 < t := lt_trans hT₀_pos ht_gt
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hexp_neg : -(1 : ℝ) / (k : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hk_r_pos
  have hw_norm : ∀ (j : Fin k) (θ : ℝ), ‖wPolar j t θ‖ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
    intro j θ
    simp only [wPolar, norm_mul]
    have harg : -I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ) =
        (((-(θ + 2 * π * (j : ℝ)) / (k : ℝ) : ℝ) : ℂ)) * I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_c : -(1 : ℂ) / (k : ℂ) = (((-(1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp_c, norm_cpow_ofReal ht_ne, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hw_lt_r' : ∀ (j : Fin k) (θ : ℝ), ‖wPolar j t θ‖ < r' := by
    intro j θ
    rw [hw_norm j θ]
    calc t ^ (-(1 : ℝ) / (k : ℝ))
        < T₀ ^ (-(1 : ℝ) / (k : ℝ)) := Real.rpow_lt_rpow_of_neg hT₀_pos ht_gt hexp_neg
      _ = (r' ^ (-(k : ℝ))) ^ (-(1 : ℝ) / (k : ℝ)) := rfl
      _ = r' ^ ((-(k : ℝ)) * (-(1 : ℝ) / (k : ℝ))) := (Real.rpow_mul hr'_pos.le _ _).symm
      _ = r' ^ (1 : ℝ) := by congr 1; field_simp
      _ = r' := Real.rpow_one r'
  have hw_ball_r : ∀ (j : Fin k) (θ : ℝ), wPolar j t θ ∈ Metric.ball (0 : ℂ) r := fun j θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' j θ) (min_le_left _ _))
  have hw_ball_r₁ : ∀ (j : Fin k) (θ : ℝ), wPolar j t θ ∈ Metric.ball (0 : ℂ) r₁ := fun j θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' j θ) (min_le_right _ _))
  have hw_ne : ∀ (j : Fin k) (θ : ℝ), wPolar j t θ ≠ 0 := fun j θ ↦ by
    rw [← norm_pos_iff, hw_norm j θ]
    exact Real.rpow_pos_of_pos ht_pos _
  have hw_pow2 : (t ^ (-(1 : ℝ) / (k : ℝ))) ^ 2 = t ^ (-(2 : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    congr 1
    norm_num
    ring
  have hw_cont : ∀ j : Fin k, Continuous (fun θ : ℝ ↦ lamPolar j t θ) := by
    intro j
    have hwc : Continuous (fun θ : ℝ ↦ wPolar j t θ) := by
      change Continuous fun θ : ℝ ↦
        (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) *
          Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ))
      fun_prop
    rw [continuous_iff_continuousAt]
    intro θ
    have hg_ne := (hg_ball (wPolar j t θ) (hw_ball_r j θ) (hw_ne j θ)).1
    exact ((hr₁_an (Metric.mem_ball.mp (hw_ball_r₁ j θ))).continuousAt.comp
      hwc.continuousAt).inv₀ hg_ne
  refine ⟨hw_cont, ?_, ?_, ?_, ?_, ?_⟩
  · intro j θ
    obtain ⟨_, hnotA, _, hspec, _⟩ := hg_ball (wPolar j t θ) (hw_ball_r j θ) (hw_ne j θ)
    have hτw : ((t : ℂ) * Complex.exp (I * (θ : ℂ))) * (wPolar j t θ) ^ k = 1 := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      have h1 : ((t : ℂ) ^ (-(1 : ℂ) / (k : ℂ))) ^ k = (t : ℂ)⁻¹ := by
        rw [cpow_nat_pow, div_mul_cancel₀ _ hk_ne, Complex.cpow_neg_one]
      have h2 : (Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ))) ^ k =
          Complex.exp (-(I * (θ : ℂ))) := by
        rw [← Complex.exp_nat_mul]
        have hexp : (k : ℂ) * (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ)) =
            -(I * (θ : ℂ)) + ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
          rw [Int.cast_neg, Int.cast_natCast]
          field_simp
          ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      calc ((t : ℂ) * Complex.exp (I * (θ : ℂ))) * (wPolar j t θ) ^ k
          = ((t : ℂ) * (t : ℂ)⁻¹) *
              (Complex.exp (I * (θ : ℂ)) * Complex.exp (-(I * (θ : ℂ)))) := by
            dsimp only [wPolar]
            rw [mul_pow, h1, h2]
            ring
        _ = 1 := by
            rw [mul_inv_cancel₀ ht_ne, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
              mul_one]
    exact ⟨hspec _ hτw, hnotA⟩
  · intro θ j₁ j₂ hij hEq
    have hw_eq := hg_inj (hw_ball_r j₁ θ) (hw_ball_r j₂ θ) (inv_inj.mp hEq)
    have hc_ne : (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero ht_ne]
      exact Complex.exp_ne_zero _
    have hexp_eq := mul_left_cancel₀ hc_ne hw_eq
    have hsplit : ∀ j : Fin k,
        Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ)) =
          Complex.exp (-I * (θ : ℂ) / (k : ℂ)) *
            (Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ)))⁻¹ := by
      intro j
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      ring
    rw [hsplit j₁, hsplit j₂] at hexp_eq
    have hinv := mul_left_cancel₀ (Complex.exp_ne_zero _) hexp_eq
    exact hij (exp_two_pi_mul_I_div_inj hk_pos (inv_inj.mp hinv))
  · intro j θ
    obtain ⟨_, _, _, _, hbd⟩ := hg_ball (wPolar j t θ) (hw_ball_r j θ) (hw_ne j θ)
    rw [hw_norm j θ, hw_pow2] at hbd
    simpa [lamPolar, wPolar, hk_c_eq, hk_r_eq] using hbd
  · intro j hj
    have hlim : lamPolar j t (2 * π) = lamPolar ⟨(j : ℕ) + 1, hj⟩ t 0 := by
      simp only [lamPolar, wPolar]
      congr 3
      congr 1
      push_cast
      ring
    rw [← hlim]
    exact (hw_cont j).continuousAt
  · have hlim : lamPolar ⟨κ, Nat.lt_succ_self κ⟩ t (2 * π) = lamPolar ⟨0, hk_pos⟩ t 0 := by
      simp only [lamPolar, wPolar]
      congr 3
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      have hexp : -I * (((2 * π : ℝ) : ℂ) + 2 * π * (κ : ℂ)) / (k : ℂ) =
          -I * (((0 : ℝ) : ℂ) + 2 * π * ((0 : ℕ) : ℂ)) / (k : ℂ) +
            ((-1 : ℤ) : ℂ) * (2 * π * I) := by
        rw [Int.cast_neg, Int.cast_one]
        push_cast
        have hk_eq : (k : ℂ) = (κ : ℂ) + 1 := by push_cast [k]; ring
        rw [hk_eq]
        have hk_ne' : (κ : ℂ) + 1 ≠ 0 := by rwa [← hk_eq]
        field_simp
        ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [← hlim]
    exact (hw_cont ⟨κ, Nat.lt_succ_self κ⟩).continuousAt

end MainTheoremAndMonodromy

end Papers.arxiv_2203_07811

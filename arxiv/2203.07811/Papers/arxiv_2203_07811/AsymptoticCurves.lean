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

public import Papers.arxiv_2203_07811.Preliminaries
public import Papers.arxiv_2203_07811.PuiseuxRoots
public import Papers.arxiv_2203_07811.PuiseuxInftyBranch
public import Papers.arxiv_2203_07811.PuiseuxInfty
public import Papers.arxiv_2203_07811.RootConvergence
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Asymptotic Eigenvalue Curves and Global Perturbation Theorem

This module formalizes the global closed-curve parametrization of eigenvalues converging to
`∞`, the perturbed spectral circle union $\sigma(A, u, v; t)$, Corollary 1 on pairwise disjoint
asymptotic eigenvalue curves parametrized on $\theta \in [0, 2\pi]$, and the bundled Theorem 1
statement matching the paper's presentation.

## Main declarations

- `Papers.arxiv_2203_07811.exists_infty_curve_asymptotic`:
  closed-curve parametrization $\gamma_t(\theta)$ of the $\kappa + 1$ diverging eigenvalues of
  $B(t e^{i\varphi})$ with uniform $O(t^{-2/(\kappa+1)})$ asymptotic approximation.
- `Papers.arxiv_2203_07811.circlePerturbSpectrum`,
  `Papers.arxiv_2203_07811.circlePerturbSpectrum_def`,
  `Papers.arxiv_2203_07811.mem_circlePerturbSpectrum_iff`:
  the perturbed spectral union $\sigma(A, u, v; t) = \bigcup_{0 \le \theta \le 2\pi}
  \sigma(A + t e^{i\theta} u v^*) \setminus \sigma(A)$.
- `Papers.arxiv_2203_07811.cor_curves_circlePerturbSpectrum`:
  global Corollary 1 decomposing $\sigma(A, u, v; t)$ into pairwise disjoint curves
  $\Gamma_1, \dots, \Gamma_{\nu + 1}$ with uniform asymptotic expansions.
- `Papers.arxiv_2203_07811.theorem1_rank_one_perturbation`:
  complete bundled Theorem 1 covering both the completely degenerate case and parts (i)–(iv)
  of the nondegenerate case.

## Source correspondence

Corresponds to Section 2 (definition of $\sigma(A, u, v; t)$, Theorem 1, and Corollary 1) of
`Erratum_2021_12_13_arXiv_version.tex` (arXiv:2203.07811).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Polynomial Filter Metric Topology
open scoped Matrix NNReal Real

namespace Papers.arxiv_2203_07811

section AsymptoticCurves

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

private lemma exists_exp_I_mul_eq_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π), Complex.exp (I * (θ : ℂ)) = u := by
  by_cases harg : 0 ≤ u.arg
  · refine ⟨u.arg, ⟨harg, le_trans (Complex.arg_le_pi u) (by linarith [Real.pi_pos])⟩, ?_⟩
    simpa [mul_comm, hu] using Complex.norm_mul_exp_arg_mul_I u
  · push Not at harg
    have hlt := Complex.neg_pi_lt_arg u
    refine ⟨u.arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    have hexp : I * ((u.arg + 2 * π : ℝ) : ℂ) = (u.arg : ℂ) * I + 2 * π * I := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u

/-- Global closed-curve parametrization `γ t θ` (`0 ≤ θ ≤ 2π`) of the `κ + 1` eigenvalues of
`perturbMatrix A u v (t * exp (I * φ))` diverging to `∞` as `t → ∞`, with uniform
`O(t ^ (-2 / (κ + 1)))` asymptotic approximation and surjectivity onto all eigenvalues outside
`Metric.closedBall 0 Rcut`. -/
theorem exists_infty_curve_asymptotic (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_spec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ R₀) :
    ∃ Rcut ≥ R₀, ∃ T₀ > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ γ : ℝ → ℝ → ℂ,
      ∀ t > T₀,
        Continuous (γ t) ∧
        (∀ θ, γ t (θ + 2 * π) = γ t θ) ∧
        (∀ θ, R₀ < ‖γ t θ‖) ∧
        (∀ θ ∈ Set.Icc 0 (2 * π),
          ∃ φ ∈ Set.Icc 0 (2 * π),
            γ t θ ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) \ spectrum ℂ A) ∧
        (∀ θ : ℝ,
          ‖γ t θ -
            (puiseuxInftyCoeffNegOne A u v κ * (t : ℂ) ^ ((1 : ℂ) / (κ + 1 : ℂ)) *
              Complex.exp (I * θ) +
              puiseuxInftyCoeffZero A u v κ +
              puiseuxInftyCoeffOne A u v κ * (t : ℂ) ^ (-(1 : ℂ) / (κ + 1 : ℂ)) *
              Complex.exp (-I * θ))‖ ≤
            C₁ * t ^ (-(2 : ℝ) / (κ + 1 : ℝ))) ∧
        (∀ φ : ℝ, ∀ z : ℂ, Rcut < ‖z‖ →
          z ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) →
          ∃ θ ∈ Set.Icc 0 (2 * π), γ t θ = z) := by
  set k : ℕ := κ + 1
  have hk_pos : 0 < k := Nat.succ_pos κ
  have hk_c_eq : (k : ℂ) = (κ : ℂ) + 1 := Nat.cast_succ κ
  have hk_r_eq : (k : ℝ) = (κ : ℝ) + 1 := Nat.cast_succ κ
  obtain ⟨r, hr_pos, C₁, hC₁_nonneg, g, hg_an, hg0, _, ⟨δ, hδ_pos, hsurj⟩, hg_ball⟩ :=
    exists_puiseux_branch_at_infty A u v κ hzero hne
  obtain ⟨r₁, hr₁_pos, hr₁_an⟩ := Metric.eventually_nhds_iff.mp hg_an.eventually_analyticAt
  obtain ⟨r₂, hr₂_pos, hr₂_lt⟩ :=
    Metric.continuousAt_iff.mp hg_an.continuousAt R₀⁻¹ (inv_pos.mpr hR₀_pos)
  set r' : ℝ := min r (min r₁ r₂)
  have hr'_pos : 0 < r' := lt_min hr_pos (lt_min hr₁_pos hr₂_pos)
  set T₀ : ℝ := r' ^ (-(k : ℝ))
  have hT₀_pos : 0 < T₀ := Real.rpow_pos_of_pos hr'_pos _
  set Rcut : ℝ := max R₀ δ⁻¹
  have hRcut_ge : R₀ ≤ Rcut := le_max_left _ _
  let wcurve : ℝ → ℝ → ℂ :=
    fun t θ ↦ (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) * Complex.exp (-I * (θ : ℂ))
  let γ : ℝ → ℝ → ℂ := fun t θ ↦ (g (wcurve t θ))⁻¹
  refine ⟨Rcut, hRcut_ge, T₀, hT₀_pos, C₁, hC₁_nonneg, γ, fun t ht_gt ↦ ?_⟩
  have ht_pos : 0 < t := lt_trans hT₀_pos ht_gt
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hexp_neg : -(1 : ℝ) / (k : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hk_r_pos
  have hw_norm : ∀ θ : ℝ, ‖wcurve t θ‖ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
    intro θ
    simp only [wcurve, norm_mul]
    have harg : -I * (θ : ℂ) = (((-θ : ℝ) : ℂ)) * I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_c : -(1 : ℂ) / (k : ℂ) = (((-(1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp_c, norm_cpow_ofReal ht_ne, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hw_lt_r' : ∀ θ : ℝ, ‖wcurve t θ‖ < r' := by
    intro θ
    rw [hw_norm θ]
    calc t ^ (-(1 : ℝ) / (k : ℝ))
        < T₀ ^ (-(1 : ℝ) / (k : ℝ)) := Real.rpow_lt_rpow_of_neg hT₀_pos ht_gt hexp_neg
      _ = (r' ^ (-(k : ℝ))) ^ (-(1 : ℝ) / (k : ℝ)) := rfl
      _ = r' ^ ((-(k : ℝ)) * (-(1 : ℝ) / (k : ℝ))) := (Real.rpow_mul hr'_pos.le _ _).symm
      _ = r' ^ (1 : ℝ) := by congr 1; field_simp
      _ = r' := Real.rpow_one r'
  have hw_ball_r : ∀ θ : ℝ, wcurve t θ ∈ Metric.ball (0 : ℂ) r := fun θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' θ) (min_le_left _ _))
  have hw_ball_r₁ : ∀ θ : ℝ, wcurve t θ ∈ Metric.ball (0 : ℂ) r₁ := fun θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' θ) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hw_ball_r₂ : ∀ θ : ℝ, wcurve t θ ∈ Metric.ball (0 : ℂ) r₂ := fun θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' θ) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hw_ne : ∀ θ : ℝ, wcurve t θ ≠ 0 := fun θ ↦ by
    rw [← norm_pos_iff, hw_norm θ]
    exact Real.rpow_pos_of_pos ht_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hwc : Continuous (wcurve t) := by
      change Continuous fun θ : ℝ ↦
        (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) * Complex.exp (-I * (θ : ℂ))
      fun_prop
    rw [continuous_iff_continuousAt]
    intro θ
    have hg_ne := (hg_ball (wcurve t θ) (hw_ball_r θ) (hw_ne θ)).1
    exact ((hr₁_an (Metric.mem_ball.mp (hw_ball_r₁ θ))).continuousAt.comp
      hwc.continuousAt).inv₀ hg_ne
  · intro θ
    have hper : wcurve t (θ + 2 * π) = wcurve t θ := by
      simp only [wcurve]
      have hexp : -I * ((θ + 2 * π : ℝ) : ℂ) = -I * (θ : ℂ) + ((-1 : ℤ) : ℂ) * (2 * π * I) := by
        rw [Int.cast_neg, Int.cast_one]
        push_cast
        ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [γ, hper]
  · intro θ
    have hg_ne := (hg_ball (wcurve t θ) (hw_ball_r θ) (hw_ne θ)).1
    have hlt := hr₂_lt (Metric.mem_ball.mp (hw_ball_r₂ θ))
    rw [dist_eq_norm, hg0, sub_zero] at hlt
    have hgn_pos : 0 < ‖g (wcurve t θ)‖ := norm_pos_iff.mpr hg_ne
    change R₀ < ‖(g (wcurve t θ))⁻¹‖
    rw [norm_inv]
    exact (lt_inv_comm₀ hgn_pos hR₀_pos).mp hlt
  · intro θ _
    have hk_2pi_pos : 0 < 2 * π := by positivity
    let m : ℤ := ⌊(k : ℝ) * θ / (2 * π)⌋
    let φ : ℝ := (k : ℝ) * θ - (m : ℝ) * (2 * π)
    have hm_le : (m : ℝ) ≤ (k : ℝ) * θ / (2 * π) := Int.floor_le _
    have hm_lt : (k : ℝ) * θ / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hφ_nonneg : 0 ≤ φ := by
      have h1 : (m : ℝ) * (2 * π) ≤ (k : ℝ) * θ := (le_div_iff₀ hk_2pi_pos).mp hm_le
      linarith
    have hφ_le : φ ≤ 2 * π := by
      have h2 : (k : ℝ) * θ < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ hk_2pi_pos).mp hm_lt
      linarith
    refine ⟨φ, ⟨hφ_nonneg, hφ_le⟩, ?_⟩
    obtain ⟨_, hnotA, _, hspec, _⟩ := hg_ball (wcurve t θ) (hw_ball_r θ) (hw_ne θ)
    have hτw : ((t : ℂ) * Complex.exp (I * (φ : ℂ))) * (wcurve t θ) ^ k = 1 := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : ((t : ℂ) ^ (-(1 : ℂ) / (k : ℂ))) ^ k = (t : ℂ)⁻¹ := by
        rw [cpow_nat_pow, div_mul_cancel₀ _ hk_ne, Complex.cpow_neg_one]
      have h2 : (Complex.exp (-I * (θ : ℂ))) ^ k = Complex.exp (-I * ((k : ℝ) * θ : ℝ)) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h3 : Complex.exp (I * (φ : ℂ)) * Complex.exp (-I * ((k : ℝ) * θ : ℝ)) = 1 := by
        rw [← Complex.exp_add]
        have hexp : I * (φ : ℂ) + -I * ((k : ℝ) * θ : ℝ) = ((-m : ℤ) : ℂ) * (2 * π * I) := by
          simp only [φ]
          rw [Int.cast_neg]
          push_cast
          ring
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      calc ((t : ℂ) * Complex.exp (I * (φ : ℂ))) * (wcurve t θ) ^ k
          = ((t : ℂ) * (t : ℂ)⁻¹) *
              (Complex.exp (I * (φ : ℂ)) * Complex.exp (-I * ((k : ℝ) * θ : ℝ))) := by
            dsimp only [wcurve]
            rw [mul_pow, h1, h2]
            ring
        _ = 1 := by rw [mul_inv_cancel₀ ht_ne, h3, mul_one]
    exact ⟨hspec _ hτw, hnotA⟩
  · intro θ
    obtain ⟨_, _, _, _, hbd⟩ := hg_ball (wcurve t θ) (hw_ball_r θ) (hw_ne θ)
    have hwinv : (wcurve t θ)⁻¹ =
        (t : ℂ) ^ ((1 : ℂ) / (k : ℂ)) * Complex.exp (I * (θ : ℂ)) := by
      simp only [wcurve, mul_inv_rev, ← Complex.exp_neg, ← Complex.cpow_neg (t : ℂ)]
      rw [mul_comm]
      congr 1
      · congr 1
        ring
      · congr 1
        ring
    have hw_pow2 : ‖wcurve t θ‖ ^ 2 = t ^ (-(2 : ℝ) / (k : ℝ)) := by
      rw [hw_norm θ, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1
      norm_num
      ring
    rw [hw_pow2, hwinv] at hbd
    simpa [γ, wcurve, hk_c_eq, hk_r_eq, mul_assoc] using hbd
  · intro φ z hz_cut hz_spec
    have hz_R₀ : R₀ < ‖z‖ := lt_of_le_of_lt hRcut_ge hz_cut
    have hz_pos : 0 < ‖z‖ := lt_trans hR₀_pos hz_R₀
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hz_notA : z ∉ spectrum ℂ A := fun hzA ↦
      not_le_of_gt hz_R₀ (hR₀_spec z hzA)
    have hz_inv_δ : z⁻¹ ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      have hδ_inv : δ⁻¹ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz_cut
      exact (inv_lt_comm₀ hδ_pos hz_pos).mp hδ_inv
    obtain ⟨w₀, hw₀_ball, hw₀_eq⟩ := hsurj hz_inv_δ
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      rw [h0, hg0] at hw₀_eq
      exact inv_ne_zero hz_ne hw₀_eq.symm
    have hgw₀_inv : (g w₀)⁻¹ = z := by rw [hw₀_eq, inv_inv]
    have hQw₀ : resolventForm A u v z = w₀ ^ k := by
      rw [← hgw₀_inv]
      exact (hg_ball w₀ hw₀_ball hw₀_ne).2.2.1
    set τ : ℂ := (t : ℂ) * Complex.exp (I * (φ : ℂ))
    have hdet0 : (z • (1 : Matrix n n ℂ) - perturbMatrix A u v τ).det = 0 := by
      have hsc : z • (1 : Matrix n n ℂ) = Matrix.scalar n z := by
        ext i j
        obtain rfl | hij := eq_or_ne i j <;> simp [*]
      rw [hsc, ← Matrix.eval_charpoly, ← Polynomial.IsRoot.def,
        ← mem_spectrum_iff_isRoot_charpoly]
      exact hz_spec
    rw [det_sub_perturbMatrix_eq A u v τ hz_notA] at hdet0
    have hAdet_ne : (z • (1 : Matrix n n ℂ) - A).det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_sub_iff_notMem_spectrum]
      exact hz_notA
    have hτQ : τ * resolventForm A u v z = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_left hAdet_ne)).symm
    have hτw : τ * w₀ ^ k = 1 := by rwa [hQw₀] at hτQ
    have hτ_norm : ‖τ‖ = t := by
      simp only [τ, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have harg : I * (φ : ℂ) = (φ : ℂ) * I := mul_comm _ _
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw₀_norm : ‖w₀‖ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
      have hnorm_mul : t * ‖w₀‖ ^ k = 1 := by
        calc t * ‖w₀‖ ^ k = ‖τ‖ * ‖w₀ ^ k‖ := by rw [hτ_norm, norm_pow]
          _ = ‖τ * w₀ ^ k‖ := (norm_mul _ _).symm
          _ = 1 := by rw [hτw, norm_one]
      have hwk_eq : ‖w₀‖ ^ k = t⁻¹ := eq_inv_of_mul_eq_one_right hnorm_mul
      calc ‖w₀‖ = (‖w₀‖ ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w₀)]
            have hmul : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := mul_div_cancel₀ 1 hk_r_pos.ne'
            rw [hmul, Real.rpow_one]
        _ = (t⁻¹) ^ ((1 : ℝ) / (k : ℝ)) := by rw [hwk_eq]
        _ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
            rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
            congr 1
            ring
    set c : ℂ := (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ))
    have hc_norm : ‖c‖ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
      have hexp_c : -(1 : ℂ) / (k : ℂ) = (((-(1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
        push_cast
        ring
      dsimp only [c]
      rw [hexp_c, norm_cpow_ofReal ht_ne, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      rw [Complex.cpow_def_of_ne_zero ht_ne]
      exact Complex.exp_ne_zero _
    have hu_norm : ‖c / w₀‖ = 1 := by
      rw [norm_div, hc_norm, hw₀_norm, div_self (Real.rpow_pos_of_pos ht_pos _).ne']
    obtain ⟨θ, hθ_mem, hθ_exp⟩ := exists_exp_I_mul_eq_of_norm_one hu_norm
    refine ⟨θ, hθ_mem, ?_⟩
    have hw_eq : wcurve t θ = w₀ := by
      change c * Complex.exp (-I * (θ : ℂ)) = w₀
      have hneg : Complex.exp (-I * (θ : ℂ)) = w₀ / c := by
        rw [show (-I * (θ : ℂ)) = -(I * (θ : ℂ)) by ring, Complex.exp_neg, hθ_exp, inv_div]
      rw [hneg, mul_div_cancel₀ _ hc_ne]
    rw [show γ t θ = (g (wcurve t θ))⁻¹ from rfl, hw_eq, hgw₀_inv]

/-- The union of new eigenvalues of `A + t e^{iθ} u v*` as `θ` ranges over `[0, 2π]`:
`σ(A, u, v; t) = ⋃ θ ∈ Set.Icc 0 (2 * π),
  spectrum ℂ (perturbMatrix A u v (t * exp (I * θ))) \ spectrum ℂ A`. -/
noncomputable def circlePerturbSpectrum (A : Matrix n n ℂ) (u v : n → ℂ) (t : ℝ) : Set ℂ :=
  ⋃ θ ∈ Set.Icc (0 : ℝ) (2 * π),
    spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * θ))) \ spectrum ℂ A

/-- Defining formula for `circlePerturbSpectrum`. -/
theorem circlePerturbSpectrum_def (A : Matrix n n ℂ) (u v : n → ℂ) (t : ℝ) :
    circlePerturbSpectrum A u v t =
      ⋃ θ ∈ Set.Icc (0 : ℝ) (2 * π),
        spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * θ))) \ spectrum ℂ A :=
  rfl

/-- Membership characterization for `circlePerturbSpectrum`. -/
@[simp]
theorem mem_circlePerturbSpectrum_iff (A : Matrix n n ℂ) (u v : n → ℂ) (t : ℝ) (z : ℂ) :
    z ∈ circlePerturbSpectrum A u v t ↔
      ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π),
        z ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * θ))) \ spectrum ℂ A := by
  simp only [circlePerturbSpectrum, Set.mem_iUnion, exists_prop]

/-- Global parametrization of `circlePerturbSpectrum A u v t` by pairwise disjoint closed curves
`Γ 0, ..., Γ ν` (`θ ∈ [0, 2π]`) with uniform asymptotic approximations as `t → ∞`, when
`κ < (minpoly ℂ A).natDegree` is the minimal index with `v* A^κ u ≠ 0` and all roots of
`perturbPoly A u v` are disjoint from the roots of `minpoly ℂ A`. -/
theorem cor_curves_circlePerturbSpectrum (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hκ : κ < (minpoly ℂ A).natDegree)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0)
    (hdisj : ∀ z ∈ (perturbPoly A u v).roots, (minpoly ℂ A).eval z ≠ 0) :
    ∃ (ν : ℕ) (ζ : Fin ν → ℂ) (k : Fin ν → ℕ) (ε : Fin ν → ℝ) (R₀ : ℝ)
      (Γ : Fin (ν + 1) → ℝ → ℝ → ℂ) (T₀ : ℝ) (C : ℝ),
      0 < R₀ ∧ (∀ z ∈ spectrum ℂ A, ‖z‖ ≤ R₀) ∧
      0 < T₀ ∧ 0 ≤ C ∧
      Pairwise (fun j₁ j₂ ↦ ζ j₁ ≠ ζ j₂) ∧
      (∀ z : ℂ, z ∈ (perturbPoly A u v).roots ↔ ∃ j : Fin ν, ζ j = z) ∧
      (∀ j : Fin ν, 1 ≤ k j ∧ (perturbPoly A u v).rootMultiplicity (ζ j) = k j) ∧
      (∀ j : Fin ν,
        0 < ε j ∧ ‖ζ j‖ + ε j ≤ R₀ ∧ Metric.ball (ζ j) (ε j) ⊆ {z | z ∉ spectrum ℂ A}) ∧
      Pairwise
        (fun j₁ j₂ ↦ Disjoint (Metric.ball (ζ j₁) (ε j₁)) (Metric.ball (ζ j₂) (ε j₂))) ∧
      (∀ t > T₀,
        circlePerturbSpectrum A u v t =
          (⋃ m : Fin (ν + 1), (fun θ ↦ Γ m t θ) '' Set.Icc (0 : ℝ) (2 * π)) ∧
        Pairwise (fun m₁ m₂ ↦ Disjoint (Set.range (Γ m₁ t)) (Set.range (Γ m₂ t))) ∧
        (∀ m : Fin (ν + 1),
          Continuous (Γ m t) ∧ (∀ θ : ℝ, Γ m t (θ + 2 * π) = Γ m t θ)) ∧
        (∀ θ : ℝ, R₀ < ‖Γ (Fin.last ν) t θ‖) ∧
        (∀ (j : Fin ν) (θ : ℝ), Γ (Fin.castSucc j) t θ ∈ Metric.ball (ζ j) (ε j)) ∧
        (∀ φ : ℝ,
          (perturbMatrix A u v (t * Complex.exp (I * φ))).charpoly.roots.countP
            (fun z ↦ R₀ < ‖z‖) = κ + 1 ∧
          (∀ z : ℂ, R₀ < ‖z‖ →
            z ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) →
            ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π), Γ (Fin.last ν) t θ = z)) ∧
        (∀ (j : Fin ν) (φ : ℝ),
          (perturbMatrix A u v (t * Complex.exp (I * φ))).charpoly.roots.countP
            (fun z ↦ ‖z - ζ j‖ < ε j) = k j ∧
          (∀ z ∈ Metric.ball (ζ j) (ε j),
            z ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) →
            ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π), Γ (Fin.castSucc j) t θ = z)) ∧
        (∀ θ : ℝ,
          ‖Γ (Fin.last ν) t θ -
            (puiseuxInftyCoeffNegOne A u v κ * (t : ℂ) ^ ((1 : ℂ) / (κ + 1 : ℂ)) *
              Complex.exp (I * θ) +
              puiseuxInftyCoeffZero A u v κ +
              puiseuxInftyCoeffOne A u v κ * (t : ℂ) ^ (-(1 : ℂ) / (κ + 1 : ℂ)) *
              Complex.exp (-I * θ))‖ ≤
            C * t ^ (-(2 : ℝ) / (κ + 1 : ℝ))) ∧
        (∀ (j : Fin ν) (θ : ℝ),
          ‖Γ (Fin.castSucc j) t θ -
            (ζ j - puiseuxRootCoeffOne A u v (ζ j) (k j) *
                (t : ℂ) ^ (-(1 : ℂ) / (k j : ℂ)) * Complex.exp (I * θ) -
              puiseuxRootCoeffTwo A u v (ζ j) (k j) *
                (t : ℂ) ^ (-(2 : ℂ) / (k j : ℂ)) * Complex.exp (2 * I * θ))‖ ≤
            C * t ^ (-(3 : ℝ) / (k j : ℝ)))) := by
  classical
  let p := perturbPoly A u v
  obtain ⟨hp_ne, _, _⟩ := natDegree_perturbPoly_eq A u v κ hκ hzero hne
  let S_roots : Finset ℂ := p.roots.toFinset
  let ν : ℕ := S_roots.card
  let e_roots : Fin ν ≃ S_roots := (Fintype.equivFinOfCardEq (Fintype.card_coe S_roots)).symm
  let ζ : Fin ν → ℂ := fun j ↦ (e_roots j).1
  let k : Fin ν → ℕ := fun j ↦ p.rootMultiplicity (ζ j)
  have hζ_mem : ∀ j : Fin ν, ζ j ∈ p.roots := fun j ↦
    Multiset.mem_toFinset.mp (e_roots j).2
  have hζ_inj : Function.Injective ζ :=
    fun j₁ j₂ h ↦ e_roots.injective (Subtype.ext h)
  have hζ_pair : Pairwise (fun j₁ j₂ ↦ ζ j₁ ≠ ζ j₂) :=
    fun _ _ hij ↦ fun h ↦ hij (hζ_inj h)
  have hζ_iff : ∀ z : ℂ, z ∈ p.roots ↔ ∃ j : Fin ν, ζ j = z := by
    intro z
    constructor
    · intro hz
      refine ⟨e_roots.symm ⟨z, Multiset.mem_toFinset.mpr hz⟩, ?_⟩
      simp [ζ]
    · rintro ⟨j, rfl⟩
      exact hζ_mem j
  have hk_spec : ∀ j : Fin ν, 1 ≤ k j ∧ p.rootMultiplicity (ζ j) = k j := by
    intro j
    have hpos : 0 < p.rootMultiplicity (ζ j) :=
      (Polynomial.rootMultiplicity_pos hp_ne).mpr ((mem_roots hp_ne).mp (hζ_mem j))
    exact ⟨hpos, rfl⟩
  have hζ_min : ∀ j : Fin ν, (minpoly ℂ A).eval (ζ j) ≠ 0 :=
    fun j ↦ hdisj (ζ j) (hζ_mem j)
  -- Disjoint open balls around each `ζ j` outside `spectrum ℂ A`
  have hex_eps0 : ∀ j : Fin ν, ∃ ε₀ > (0 : ℝ),
      Metric.ball (ζ j) ε₀ ⊆ {z | z ∉ spectrum ℂ A} ∧
      (∀ z ∈ p.roots, z ≠ ζ j → ε₀ < ‖z - ζ j‖) ∧
      (∀ j' : Fin ν, j' ≠ j → ε₀ ≤ ‖ζ j' - ζ j‖ / 2) := by
    intro j
    have hj_notA : ζ j ∉ spectrum ℂ A :=
      notMem_spectrum_of_eval_minpoly_ne_zero A (hζ_min j)
    obtain ⟨εA, hεA_pos, hεA_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_compl_spectrum A) (ζ j) hj_notA
    let S_other : Finset ℂ := S_roots.erase (ζ j)
    let δ : ℝ := if h : S_other.Nonempty then
      S_other.inf' h (fun z ↦ ‖z - ζ j‖ / 3) else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with h
      · rw [Finset.lt_inf'_iff]
        intro z hz
        obtain ⟨hz_ne, _⟩ := Finset.mem_erase.mp hz
        exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)) (by norm_num)
      · exact one_pos
    let ε₀ : ℝ := min εA δ
    refine ⟨ε₀, lt_min hεA_pos hδ_pos, ?_, ?_, ?_⟩
    · exact fun z hz ↦ hεA_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
    · intro z hz hz_ne
      have hz_other : z ∈ S_other := Finset.mem_erase.mpr ⟨hz_ne, Multiset.mem_toFinset.mpr hz⟩
      have hne_S : S_other.Nonempty := ⟨z, hz_other⟩
      have hδ_le : δ ≤ ‖z - ζ j‖ / 3 := by
        dsimp only [δ]
        split_ifs
        exact Finset.inf'_le (fun w ↦ ‖w - ζ j‖ / 3) hz_other
      have hnorm_pos : 0 < ‖z - ζ j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
      linarith [min_le_right εA δ]
    · intro j' hj'
      have hj'_ne : ζ j' ≠ ζ j := hζ_pair hj'
      have hj'_other : ζ j' ∈ S_other :=
        Finset.mem_erase.mpr ⟨hj'_ne, Multiset.mem_toFinset.mpr (hζ_mem j')⟩
      have hne_S : S_other.Nonempty := ⟨ζ j', hj'_other⟩
      have hδ_le : δ ≤ ‖ζ j' - ζ j‖ / 3 := by
        dsimp only [δ]
        split_ifs
        exact Finset.inf'_le (fun w ↦ ‖w - ζ j‖ / 3) hj'_other
      have hnorm_pos : 0 ≤ ‖ζ j' - ζ j‖ := norm_nonneg _
      linarith [min_le_right εA δ]
  choose ε₀ hε₀_pos hε₀_notA hε₀_sep hε₀_half using hex_eps0
  -- Local curve around each `ζ j`
  have hloc_curve : ∀ j : Fin ν, ∃ ε ∈ Set.Ioo 0 (ε₀ j), ∃ T_j > (0 : ℝ), ∃ C_j ≥ (0 : ℝ),
      ∃ γ_j : ℝ → ℝ → ℂ, ∀ t > T_j,
        Continuous (γ_j t) ∧
        (∀ θ, γ_j t (θ + 2 * π) = γ_j t θ) ∧
        (∀ θ, γ_j t θ ∈ Metric.ball (ζ j) ε) ∧
        (∀ θ ∈ Set.Icc 0 (2 * π),
          ∃ φ ∈ Set.Icc 0 (2 * π),
            γ_j t θ ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) \
              spectrum ℂ A) ∧
        (∀ θ : ℝ,
          ‖γ_j t θ - (ζ j - puiseuxRootCoeffOne A u v (ζ j) (k j) *
                (t : ℂ) ^ (-(1 : ℂ) / (k j : ℂ)) * Complex.exp (I * θ) -
              puiseuxRootCoeffTwo A u v (ζ j) (k j) *
                (t : ℂ) ^ (-(2 : ℂ) / (k j : ℂ)) * Complex.exp (2 * I * θ))‖ ≤
            C_j * t ^ (-(3 : ℝ) / (k j : ℝ))) ∧
        (∀ φ : ℝ, ∀ z ∈ Metric.ball (ζ j) ε,
          z ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) →
          ∃ θ ∈ Set.Icc 0 (2 * π), γ_j t θ = z) :=
    fun j ↦ exists_root_curve_asymptotic A u v (hk_spec j).1 (hk_spec j).2 (hζ_min j)
      (hε₀_pos j) (hε₀_notA j)
  choose ε hε_mem T_loc hT_loc_pos C_loc hC_loc_nonneg γ_loc hγ_loc using hloc_curve
  -- Radius `R₀ > 0` bounding `spectrum ℂ A` and every `Metric.ball (ζ j) (ε j)`
  let S_norms : Finset ℝ :=
    insert (1 : ℝ)
      ((A.charpoly.roots.toFinset.image norm) ∪
        (Finset.univ.image fun j : Fin ν ↦ ‖ζ j‖ + ε j))
  let R₀ : ℝ := S_norms.max' (Finset.insert_nonempty _ _)
  have hR₀_pos : 0 < R₀ := by
    have h1 : (1 : ℝ) ≤ R₀ := Finset.le_max' S_norms 1 (Finset.mem_insert_self _ _)
    linarith
  have hR₀_spec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ R₀ := by
    intro z hz
    have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
    have hz_mem : z ∈ A.charpoly.roots.toFinset := Multiset.mem_toFinset.mpr
      ((mem_roots hchar_ne).mpr ((mem_spectrum_iff_isRoot_charpoly A z).mp hz))
    have hmem : ‖z‖ ∈ S_norms :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem norm hz_mem))
    exact Finset.le_max' S_norms _ hmem
  have hR₀_loc : ∀ j : Fin ν, ‖ζ j‖ + ε j ≤ R₀ := by
    intro j
    have hmem : ‖ζ j‖ + ε j ∈ S_norms :=
      Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact Finset.le_max' S_norms _ hmem
  have hε_prop : ∀ j : Fin ν,
      0 < ε j ∧ ‖ζ j‖ + ε j ≤ R₀ ∧ Metric.ball (ζ j) (ε j) ⊆ {z | z ∉ spectrum ℂ A} :=
    fun j ↦ ⟨(hε_mem j).1, hR₀_loc j,
      (Metric.ball_subset_ball (hε_mem j).2.le).trans (hε₀_notA j)⟩
  have hball_disj : Pairwise
      (fun j₁ j₂ ↦ Disjoint (Metric.ball (ζ j₁) (ε j₁)) (Metric.ball (ζ j₂) (ε j₂))) := by
    intro j₁ j₂ hj
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
    have h1 : ‖z - ζ j₁‖ < ε₀ j₁ := lt_trans hz₁ (hε_mem j₁).2
    have h2 : ‖z - ζ j₂‖ < ε₀ j₂ := lt_trans hz₂ (hε_mem j₂).2
    have htri : ‖ζ j₂ - ζ j₁‖ ≤ ‖z - ζ j₁‖ + ‖z - ζ j₂‖ := by
      calc ‖ζ j₂ - ζ j₁‖ = ‖(z - ζ j₁) - (z - ζ j₂)‖ := by ring_nf
        _ ≤ ‖z - ζ j₁‖ + ‖z - ζ j₂‖ := norm_sub_le _ _
    have hhalf₁ := hε₀_half j₁ j₂ hj.symm
    have hhalf₂ := hε₀_half j₂ j₁ hj
    rw [norm_sub_rev (ζ j₁) (ζ j₂)] at hhalf₂
    linarith
  -- Curve at infinity avoiding `Metric.closedBall 0 R₀`
  obtain ⟨Rcut, hRcut_ge, T_inf, hT_inf_pos, C_inf, hC_inf_nonneg, γ_inf, hγ_inf⟩ :=
    exists_infty_curve_asymptotic A u v κ hzero hne hR₀_pos hR₀_spec
  -- Global root-convergence splitting as `‖τ‖ → ∞`
  obtain ⟨α, μ, lam, R_conv, _, hR_conv_pos, _, hα_roots, hμ_tend, hlam_div, hconv_main⟩ :=
    tendsto_eigenvalues_roots_perturbPoly A u v κ hκ hzero hne
  let ε_min : ℝ :=
    if h : (Finset.univ : Finset (Fin ν)).Nonempty then
      (Finset.univ.image ε).min' (Finset.image_nonempty.mpr h)
    else 1
  have hε_min_pos : 0 < ε_min := by
    dsimp only [ε_min]
    split_ifs with h
    · rw [Finset.lt_min'_iff]
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hε_mem j).1
    · exact one_pos
  have hε_min_le : ∀ j : Fin ν, ε_min ≤ ε j := by
    intro j
    have hne_u : (Finset.univ : Finset (Fin ν)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [ε_min]
    split_ifs
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem ε (Finset.mem_univ j))
  have hev_μ : ∀ᶠ τ : ℂ in Bornology.cobounded ℂ, ∀ i, ‖μ i τ - α i‖ < ε_min :=
    eventually_all.mpr fun i ↦ by
      simpa [Metric.tendsto_nhds, dist_eq_norm] using
        (Metric.tendsto_nhds.mp (hμ_tend i)) ε_min hε_min_pos
  have hev_lam : ∀ᶠ τ : ℂ in Bornology.cobounded ℂ, ∀ q, Rcut < ‖lam q τ‖ :=
    eventually_all.mpr fun q ↦ (hlam_div q).eventually_gt_atTop Rcut
  obtain ⟨R_cob, _, hR_cob⟩ :=
    (atTop_basis_Ioi.cobounded_of_norm (E := ℂ)).eventually_iff.mp (hev_μ.and hev_lam)
  let T_loc_sup : ℝ :=
    (insert T_inf (Finset.univ.image T_loc)).max' (Finset.insert_nonempty _ _)
  let T₀ : ℝ := max (max T_loc_sup R_conv) (max R_cob 0)
  have hT₀_pos : 0 < T₀ := by
    have hT_inf_le : T_inf ≤ T_loc_sup :=
      Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    exact lt_of_lt_of_le hT_inf_pos
      (le_trans hT_inf_le (le_trans (le_max_left _ _) (le_max_left _ _)))
  let C : ℝ := (insert C_inf (Finset.univ.image C_loc)).max' (Finset.insert_nonempty _ _)
  have hC_nonneg : 0 ≤ C :=
    le_trans hC_inf_nonneg (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  let Γ : Fin (ν + 1) → ℝ → ℝ → ℂ := Fin.lastCases γ_inf γ_loc
  refine ⟨ν, ζ, k, ε, R₀, Γ, T₀, C, hR₀_pos, hR₀_spec, hT₀_pos, hC_nonneg, hζ_pair, hζ_iff,
    hk_spec, hε_prop, hball_disj, fun t ht_gt ↦ ?_⟩
  have ht_pos : 0 < t := lt_trans hT₀_pos ht_gt
  have ht_inf : T_inf < t := by
    have h1 : T_inf ≤ T_loc_sup := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have h2 : T_loc_sup ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have ht_loc : ∀ j : Fin ν, T_loc j < t := by
    intro j
    have h1 : T_loc j ≤ T_loc_sup := Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem T_loc (Finset.mem_univ j)))
    have h2 : T_loc_sup ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have ht_conv : R_conv < t := by
    have h1 : R_conv ≤ T₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have ht_cob : R_cob < t := by
    have h1 : R_cob ≤ T₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hC_inf_le : C_inf ≤ C := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hC_loc_le : ∀ j : Fin ν, C_loc j ≤ C := fun j ↦
    Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C_loc (Finset.mem_univ j)))
  obtain ⟨hinf_cont, hinf_per, hinf_R₀, hinf_spec, hinf_bd, hinf_surj⟩ := hγ_inf t ht_inf
  have hloc_spec_all : ∀ j : Fin ν,
      Continuous (γ_loc j t) ∧
      (∀ θ, γ_loc j t (θ + 2 * π) = γ_loc j t θ) ∧
      (∀ θ, γ_loc j t θ ∈ Metric.ball (ζ j) (ε j)) ∧
      (∀ θ ∈ Set.Icc 0 (2 * π),
        ∃ φ ∈ Set.Icc 0 (2 * π),
          γ_loc j t θ ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) \
            spectrum ℂ A) ∧
      (∀ θ : ℝ,
        ‖γ_loc j t θ - (ζ j - puiseuxRootCoeffOne A u v (ζ j) (k j) *
              (t : ℂ) ^ (-(1 : ℂ) / (k j : ℂ)) * Complex.exp (I * θ) -
            puiseuxRootCoeffTwo A u v (ζ j) (k j) *
              (t : ℂ) ^ (-(2 : ℂ) / (k j : ℂ)) * Complex.exp (2 * I * θ))‖ ≤
          C_loc j * t ^ (-(3 : ℝ) / (k j : ℝ))) ∧
      (∀ φ : ℝ, ∀ z ∈ Metric.ball (ζ j) (ε j),
        z ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) →
        ∃ θ ∈ Set.Icc 0 (2 * π), γ_loc j t θ = z) :=
    fun j ↦ hγ_loc j t (ht_loc j)
  have hcof_ne : charpolyCofactor A ≠ 0 := by
    intro hc0
    have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
    have hfac := charpoly_eq_charpolyCofactor_mul_minpoly A
    rw [hc0, zero_mul] at hfac
    exact hchar_ne hfac
  have hcof_norm : ∀ z ∈ (charpolyCofactor A).roots, ‖z‖ ≤ R₀ := by
    intro z hz
    have hz_cof : (charpolyCofactor A).eval z = 0 := (mem_roots hcof_ne).mp hz
    have hz_A : A.charpoly.eval z = 0 := by
      rw [charpoly_eq_charpolyCofactor_mul_minpoly, eval_mul, hz_cof, zero_mul]
    exact hR₀_spec z ((mem_spectrum_iff_isRoot_charpoly A z).mpr hz_A)
  have hτ_data : ∀ φ : ℝ,
      let τ : ℂ := (t : ℂ) * Complex.exp (I * (φ : ℂ))
      (∀ i, ‖μ i τ‖ < R₀) ∧
      (∀ q, Rcut < ‖lam q τ‖) ∧
      (perturbMatrix A u v τ).charpoly.roots =
        (charpolyCofactor A).roots +
          (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) +
          (List.ofFn (fun q ↦ lam q τ) : Multiset ℂ) ∧
      (∀ i j, ‖μ i τ - ζ j‖ < ε j ↔ α i = ζ j) := by
    intro φ τ
    have hτ_norm : ‖τ‖ = t := by
      simp only [τ, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have harg : I * (φ : ℂ) = (φ : ℂ) * I := mul_comm _ _
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hτ_conv : R_conv < ‖τ‖ := by rwa [hτ_norm]
    have hτ_cob : R_cob < ‖τ‖ := by rwa [hτ_norm]
    obtain ⟨hμ_bd, hlam_bd⟩ := hR_cob hτ_cob
    have hchar_roots := (hconv_main τ hτ_conv).2.1
    refine ⟨?_, hlam_bd, hchar_roots, ?_⟩
    · intro i
      have hα_mem : α i ∈ p.roots :=
        hα_roots ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      obtain ⟨j₀, hj₀⟩ := (hζ_iff (α i)).mp hα_mem
      have hdist : ‖μ i τ - ζ j₀‖ < ε j₀ := by
        rw [hj₀]
        exact lt_of_lt_of_le (hμ_bd i) (hε_min_le j₀)
      calc ‖μ i τ‖ = ‖(μ i τ - ζ j₀) + ζ j₀‖ := by ring_nf
        _ ≤ ‖μ i τ - ζ j₀‖ + ‖ζ j₀‖ := norm_add_le _ _
        _ < R₀ := by linarith [hdist, hR₀_loc j₀]
    · intro i j
      constructor
      · intro hlt
        have hα_mem : α i ∈ p.roots :=
          hα_roots ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
        obtain ⟨j₀, hj₀⟩ := (hζ_iff (α i)).mp hα_mem
        by_contra hne_α
        have hj_ne : j ≠ j₀ := fun heq ↦ hne_α (by rw [← hj₀, heq])
        have hmem_j : μ i τ ∈ Metric.ball (ζ j) (ε j) := by rwa [Metric.mem_ball, dist_eq_norm]
        have hmem_j₀ : μ i τ ∈ Metric.ball (ζ j₀) (ε j₀) := by
          rw [Metric.mem_ball, dist_eq_norm, hj₀]
          exact lt_of_lt_of_le (hμ_bd i) (hε_min_le j₀)
        exact Set.disjoint_left.mp (hball_disj hj_ne) hmem_j hmem_j₀
      · intro heq
        rw [← heq]
        exact lt_of_lt_of_le (hμ_bd i) (hε_min_le j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Exact equality `circlePerturbSpectrum A u v t = ⋃ m, Γ m t '' [0, 2π]`
    ext z
    constructor
    · intro hz
      rw [mem_circlePerturbSpectrum_iff] at hz
      obtain ⟨φ, _, hz_spec, hz_notA⟩ := hz
      set τ : ℂ := (t : ℂ) * Complex.exp (I * (φ : ℂ))
      have hτ_norm : ‖τ‖ = t := by
        simp only [τ, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have harg : I * (φ : ℂ) = (φ : ℂ) * I := mul_comm _ _
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hτ_conv : R_conv < ‖τ‖ := by rwa [hτ_norm]
      have hτ_cob : R_cob < ‖τ‖ := by rwa [hτ_norm]
      obtain ⟨hμ_bd, hlam_bd⟩ := hR_cob hτ_cob
      obtain ⟨hroots_sub, _, _, _, _⟩ := hconv_main τ hτ_conv
      have hz_mem_sub : z ∈ (minpoly ℂ A - Polynomial.C τ * p).roots := by
        have hchar_z : (perturbMatrix A u v τ).charpoly.eval z = 0 :=
          (mem_spectrum_iff_isRoot_charpoly _ z).mp hz_spec
        rw [charpoly_perturbMatrix, eval_mul] at hchar_z
        have hcof_ne' : (charpolyCofactor A).eval z ≠ 0 := by
          intro hc0
          have hAz : A.charpoly.eval z = 0 := by
            rw [charpoly_eq_charpolyCofactor_mul_minpoly, eval_mul, hc0, zero_mul]
          exact hz_notA ((mem_spectrum_iff_isRoot_charpoly A z).mpr hAz)
        have hsub_eval : (minpoly ℂ A - Polynomial.C τ * p).eval z = 0 :=
          (mul_eq_zero.mp hchar_z).resolve_left hcof_ne'
        have hsub_ne : minpoly ℂ A - Polynomial.C τ * p ≠ 0 := by
          intro h0
          obtain ⟨_, hp_deg, _⟩ := natDegree_perturbPoly_eq A u v κ hκ hzero hne
          have hlt : (Polynomial.C τ * p).natDegree < (minpoly ℂ A).natDegree := by
            calc (Polynomial.C τ * p).natDegree ≤ p.natDegree := natDegree_C_mul_le τ p
              _ = (minpoly ℂ A).natDegree - κ - 1 := hp_deg
              _ < (minpoly ℂ A).natDegree := by omega
          have hnat : (minpoly ℂ A - Polynomial.C τ * p).natDegree = (minpoly ℂ A).natDegree :=
            natDegree_sub_eq_left_of_natDegree_lt hlt
          rw [h0, natDegree_zero] at hnat
          omega
        exact (mem_roots hsub_ne).mpr hsub_eval
      rw [hroots_sub, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe,
        List.mem_ofFn, List.mem_ofFn] at hz_mem_sub
      rcases hz_mem_sub with ⟨i, hi⟩ | ⟨q, hq⟩
      · have hα_mem : α i ∈ p.roots :=
          hα_roots ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
        obtain ⟨j, hj⟩ := (hζ_iff (α i)).mp hα_mem
        have hz_ball : z ∈ Metric.ball (ζ j) (ε j) := by
          rw [Metric.mem_ball, dist_eq_norm, ← hi, hj]
          exact lt_of_lt_of_le (hμ_bd i) (hε_min_le j)
        obtain ⟨θ, hθ_mem, hθ_eq⟩ := (hloc_spec_all j).2.2.2.2.2 φ z hz_ball hz_spec
        refine Set.mem_iUnion.mpr ⟨Fin.castSucc j, θ, hθ_mem, ?_⟩
        simpa [Γ] using hθ_eq
      · have hz_cut : Rcut < ‖z‖ := by
          rw [← hq]
          exact hlam_bd q
        obtain ⟨θ, hθ_mem, hθ_eq⟩ := hinf_surj φ z hz_cut hz_spec
        refine Set.mem_iUnion.mpr ⟨Fin.last ν, θ, hθ_mem, ?_⟩
        simpa [Γ] using hθ_eq
    · intro hz
      obtain ⟨m, θ, hθ_mem, hθ_eq⟩ := Set.mem_iUnion.mp hz
      rw [mem_circlePerturbSpectrum_iff]
      induction m using Fin.lastCases with
      | last =>
        simp only [Γ, Fin.lastCases_last] at hθ_eq
        obtain ⟨φ, hφ_mem, hspec⟩ := hinf_spec θ hθ_mem
        exact ⟨φ, hφ_mem, hθ_eq ▸ hspec⟩
      | cast j =>
        simp only [Γ, Fin.lastCases_castSucc] at hθ_eq
        obtain ⟨φ, hφ_mem, hspec⟩ := (hloc_spec_all j).2.2.2.1 θ hθ_mem
        exact ⟨φ, hφ_mem, hθ_eq ▸ hspec⟩
  · -- Pairwise disjoint ranges of `Γ m t`
    intro m₁ m₂ hm
    rw [Set.disjoint_left]
    rintro z ⟨θ₁, rfl⟩ ⟨θ₂, hz₂⟩
    induction m₁ using Fin.lastCases with
    | last =>
      induction m₂ using Fin.lastCases with
      | last => exact hm rfl
      | cast j₂ =>
        simp only [Γ, Fin.lastCases_last, Fin.lastCases_castSucc] at hz₂
        have hlt_R₀ : ‖γ_inf t θ₁‖ < R₀ := by
          rw [← hz₂]
          have hball := (hloc_spec_all j₂).2.2.1 θ₂
          rw [Metric.mem_ball, dist_eq_norm] at hball
          have htri : ‖γ_loc j₂ t θ₂‖ ≤ ‖γ_loc j₂ t θ₂ - ζ j₂‖ + ‖ζ j₂‖ := by
            calc ‖γ_loc j₂ t θ₂‖ = ‖(γ_loc j₂ t θ₂ - ζ j₂) + ζ j₂‖ := by ring_nf
              _ ≤ ‖γ_loc j₂ t θ₂ - ζ j₂‖ + ‖ζ j₂‖ := norm_add_le _ _
          have hsum : ‖γ_loc j₂ t θ₂ - ζ j₂‖ + ‖ζ j₂‖ < ε j₂ + ‖ζ j₂‖ :=
            add_lt_add_left hball _
          linarith [hR₀_loc j₂]
        exact (lt_asymm (hinf_R₀ θ₁) hlt_R₀).elim
    | cast j₁ =>
      induction m₂ using Fin.lastCases with
      | last =>
        simp only [Γ, Fin.lastCases_castSucc, Fin.lastCases_last] at hz₂
        have hlt_R₀ : ‖γ_inf t θ₂‖ < R₀ := by
          rw [hz₂]
          have hball := (hloc_spec_all j₁).2.2.1 θ₁
          rw [Metric.mem_ball, dist_eq_norm] at hball
          have htri : ‖γ_loc j₁ t θ₁‖ ≤ ‖γ_loc j₁ t θ₁ - ζ j₁‖ + ‖ζ j₁‖ := by
            calc ‖γ_loc j₁ t θ₁‖ = ‖(γ_loc j₁ t θ₁ - ζ j₁) + ζ j₁‖ := by ring_nf
              _ ≤ ‖γ_loc j₁ t θ₁ - ζ j₁‖ + ‖ζ j₁‖ := norm_add_le _ _
          have hsum : ‖γ_loc j₁ t θ₁ - ζ j₁‖ + ‖ζ j₁‖ < ε j₁ + ‖ζ j₁‖ :=
            add_lt_add_left hball _
          linarith [hR₀_loc j₁]
        exact (lt_asymm (hinf_R₀ θ₂) hlt_R₀).elim
      | cast j₂ =>
        have hj : j₁ ≠ j₂ := fun h ↦ hm (congrArg Fin.castSucc h)
        simp only [Γ, Fin.lastCases_castSucc] at hz₂
        exact Set.disjoint_left.mp (hball_disj hj)
          ((hloc_spec_all j₁).2.2.1 θ₁) (hz₂ ▸ (hloc_spec_all j₂).2.2.1 θ₂)
  · -- Continuity and `2π`-periodicity of every curve `Γ m t`
    intro m
    induction m using Fin.lastCases with
    | last =>
      simpa [Γ] using And.intro hinf_cont hinf_per
    | cast j =>
      simpa [Γ] using And.intro (hloc_spec_all j).1 (hloc_spec_all j).2.1
  · -- Exterior containment of `Γ (Fin.last ν) t`
    intro θ
    simpa [Γ] using hinf_R₀ θ
  · -- Ball containment of each `Γ (Fin.castSucc j) t`
    intro j θ
    simpa [Γ] using (hloc_spec_all j).2.2.1 θ
  · -- Exterior count `κ + 1` and surjectivity of `Γ (Fin.last ν) t` onto `R₀ < ‖z‖`
    intro φ
    set τ : ℂ := (t : ℂ) * Complex.exp (I * (φ : ℂ))
    obtain ⟨hμ_norm, hlam_cut, hchar_roots, _⟩ := hτ_data φ
    refine ⟨?_, ?_⟩
    · rw [hchar_roots, Multiset.countP_add, Multiset.countP_add]
      have hcof_zero : (charpolyCofactor A).roots.countP (fun z ↦ R₀ < ‖z‖) = 0 := by
        rw [Multiset.countP_eq_zero]
        exact fun z hz ↦ not_lt.mpr (hcof_norm z hz)
      have hμ_zero : (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ).countP (fun z ↦ R₀ < ‖z‖) = 0 := by
        rw [Multiset.countP_eq_zero]
        intro z hz
        rw [Multiset.mem_coe, List.mem_ofFn] at hz
        obtain ⟨i, rfl⟩ := hz
        exact not_lt.mpr (hμ_norm i).le
      have hlam_all :
          (List.ofFn (fun q ↦ lam q τ) : Multiset ℂ).countP (fun z ↦ R₀ < ‖z‖) = κ + 1 := by
        rw [Multiset.coe_countP, List.countP_eq_length.mpr]
        · simp
        · intro z hz
          rw [List.mem_ofFn] at hz
          obtain ⟨q, rfl⟩ := hz
          exact decide_eq_true (lt_of_le_of_lt hRcut_ge (hlam_cut q))
      rw [hcof_zero, hμ_zero, hlam_all, zero_add, zero_add]
    · intro z hz_R₀ hz_spec
      have hz_mem : z ∈ (perturbMatrix A u v τ).charpoly.roots :=
        (mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
          ((mem_spectrum_iff_isRoot_charpoly _ z).mp hz_spec)
      rw [hchar_roots, Multiset.mem_add, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe,
        List.mem_ofFn, List.mem_ofFn] at hz_mem
      rcases hz_mem with (hz_cof | ⟨i, rfl⟩) | ⟨q, rfl⟩
      · exact (not_lt_of_ge (hcof_norm z hz_cof) hz_R₀).elim
      · exact (lt_asymm (hμ_norm i) hz_R₀).elim
      · obtain ⟨θ, hθ_mem, hθ_eq⟩ := hinf_surj φ (lam q τ) (hlam_cut q) hz_spec
        refine ⟨θ, hθ_mem, ?_⟩
        simpa [Γ] using hθ_eq
  · -- Local ball count `k j` and surjectivity of `Γ (Fin.castSucc j) t`
    intro j φ
    set τ : ℂ := (t : ℂ) * Complex.exp (I * (φ : ℂ))
    obtain ⟨_, hlam_cut, hchar_roots, hμ_iff⟩ := hτ_data φ
    refine ⟨?_, fun z hz_ball hz_spec ↦ ?_⟩
    · rw [hchar_roots, Multiset.countP_add, Multiset.countP_add]
      have hcof_zero :
          (charpolyCofactor A).roots.countP (fun z ↦ ‖z - ζ j‖ < ε j) = 0 := by
        rw [Multiset.countP_eq_zero]
        intro z hz hlt
        have hmem : z ∈ Metric.ball (ζ j) (ε j) := by rwa [Metric.mem_ball, dist_eq_norm]
        have hz_cof : (charpolyCofactor A).eval z = 0 := (mem_roots hcof_ne).mp hz
        have hz_A : A.charpoly.eval z = 0 := by
          rw [charpoly_eq_charpolyCofactor_mul_minpoly, eval_mul, hz_cof, zero_mul]
        exact (hε_prop j).2.2 hmem ((mem_spectrum_iff_isRoot_charpoly A z).mpr hz_A)
      have hlam_zero :
          (List.ofFn (fun q ↦ lam q τ) : Multiset ℂ).countP (fun z ↦ ‖z - ζ j‖ < ε j) = 0 := by
        rw [Multiset.countP_eq_zero]
        intro z hz hlt
        rw [Multiset.mem_coe, List.mem_ofFn] at hz
        obtain ⟨q, rfl⟩ := hz
        have hnorm_lt : ‖lam q τ‖ < R₀ := by
          calc ‖lam q τ‖ = ‖(lam q τ - ζ j) + ζ j‖ := by ring_nf
            _ ≤ ‖lam q τ - ζ j‖ + ‖ζ j‖ := norm_add_le _ _
            _ < R₀ := by linarith [hlt, hR₀_loc j]
        exact (lt_asymm hnorm_lt (lt_of_le_of_lt hRcut_ge (hlam_cut q))).elim
      have hμ_count :
          (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ).countP (fun z ↦ ‖z - ζ j‖ < ε j) = k j := by
        have h1 : (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) =
            Finset.univ.val.map (fun i ↦ μ i τ) := (Fin.univ_val_map _).symm
        have h2 : (List.ofFn α : Multiset ℂ) = Finset.univ.val.map α :=
          (Fin.univ_val_map _).symm
        have hfilt :
            (Multiset.filter (fun i ↦ ‖μ i τ - ζ j‖ < ε j) Finset.univ.val) =
              Multiset.filter (fun i ↦ α i = ζ j) Finset.univ.val :=
          Multiset.filter_congr fun i _ ↦ by simpa [Function.comp_def] using hμ_iff i j
        have hcard :
            (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ).countP (fun z ↦ ‖z - ζ j‖ < ε j) =
              (List.ofFn α : Multiset ℂ).countP (· = ζ j) := by
          rw [h1, h2, Multiset.countP_map, Multiset.countP_map]
          exact congrArg Multiset.card hfilt
        rw [hcard, hα_roots, ← (hk_spec j).2, ← count_roots]
        congr 1
        ext z
        simp [eq_comm]
      rw [hcof_zero, hμ_count, hlam_zero, zero_add, add_zero]
    · obtain ⟨θ, hθ_mem, hθ_eq⟩ := (hloc_spec_all j).2.2.2.2.2 φ z hz_ball hz_spec
      refine ⟨θ, hθ_mem, ?_⟩
      simpa [Γ] using hθ_eq
  · -- Uniform asymptotic expansion at `∞`
    intro θ
    have hbd := hinf_bd θ
    have hrpow_nonneg : 0 ≤ t ^ (-(2 : ℝ) / (κ + 1 : ℝ)) := Real.rpow_nonneg ht_pos.le _
    simp only [Γ, Fin.lastCases_last]
    exact hbd.trans (mul_le_mul_of_nonneg_right hC_inf_le hrpow_nonneg)
  · -- Uniform asymptotic expansion around each finite root `ζ j`
    intro j θ
    have hbd := (hloc_spec_all j).2.2.2.2.1 θ
    have hrpow_nonneg : 0 ≤ t ^ (-(3 : ℝ) / (k j : ℝ)) := Real.rpow_nonneg ht_pos.le _
    simp only [Γ, Fin.lastCases_castSucc]
    exact hbd.trans (mul_le_mul_of_nonneg_right (hC_loc_le j) hrpow_nonneg)

/-- Complete rank-one perturbation theorem unifying the degenerate invariant-spectrum case and
parts (i)–(iv) of the nondegenerate case for `B(τ) = A + τ u v*`. -/
theorem theorem1_rank_one_perturbation (A : Matrix n n ℂ) (u v : n → ℂ) :
    ((∀ j : ℕ, j < (minpoly ℂ A).natDegree → dotProduct (star v) ((A ^ j) *ᵥ u) = 0) →
      perturbPoly A u v = 0 ∧ ∀ τ : ℂ, spectrum ℂ (perturbMatrix A u v τ) = spectrum ℂ A) ∧
    (∀ κ : ℕ, κ < (minpoly ℂ A).natDegree →
      (∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0) →
      dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0 →
      -- (i) degree and leading coefficient of `p_{uv}`
      (perturbPoly A u v ≠ 0 ∧
        (perturbPoly A u v).natDegree = (minpoly ℂ A).natDegree - κ - 1 ∧
        (perturbPoly A u v).leadingCoeff = dotProduct (star v) ((A ^ κ) *ᵥ u)) ∧
      -- (ii) convergence of `deg(m_A) - κ - 1` eigenvalues to the roots of `p_{uv}`
      (∃ (α : Fin ((minpoly ℂ A).natDegree - κ - 1) → ℂ)
        (μ : Fin ((minpoly ℂ A).natDegree - κ - 1) → ℂ → ℂ)
        (lam : Fin (κ + 1) → ℂ → ℂ) (R : ℝ),
        0 < R ∧
        (List.ofFn α : Multiset ℂ) = (perturbPoly A u v).roots ∧
        (∀ i, Filter.Tendsto (fun τ ↦ μ i τ) (Bornology.cobounded ℂ) (nhds (α i))) ∧
        (∀ j, Filter.Tendsto (fun τ ↦ ‖lam j τ‖) (Bornology.cobounded ℂ) atTop) ∧
        (∀ τ : ℂ, R < ‖τ‖ →
          (minpoly ℂ A - Polynomial.C τ * perturbPoly A u v).roots =
            (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) +
              (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ) ∧
          (perturbMatrix A u v τ).charpoly.roots =
            (charpolyCofactor A).roots +
              (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) +
              (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ))) ∧
      -- (iii) Puiseux expansion of the `κ + 1` eigenvalues diverging to `∞`
      (∃ R > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ lam : Fin (κ + 1) → ℂ → ℂ,
        (∀ j : Fin (κ + 1),
          Filter.Tendsto (fun τ ↦ ‖lam j τ‖) (Bornology.cobounded ℂ) atTop) ∧
        (∀ τ : ℂ, R < ‖τ‖ →
          (∀ j, lam j τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A) ∧
          Pairwise (fun j₁ j₂ ↦ lam j₁ τ ≠ lam j₂ τ) ∧
          (∀ j : Fin (κ + 1),
            (let w := τ ^ (-(1 : ℂ) / (κ + 1 : ℂ)) *
                Complex.exp (-2 * π * I * (j : ℂ) / (κ + 1 : ℂ))
            τ * w ^ (κ + 1) = 1 ∧
            ‖lam j τ -
              (puiseuxInftyCoeffNegOne A u v κ * w⁻¹ +
                puiseuxInftyCoeffZero A u v κ +
                puiseuxInftyCoeffOne A u v κ * w)‖ ≤
              C₁ * ‖τ‖ ^ (-(2 : ℝ) / (κ + 1 : ℝ)))))) ∧
      -- (iv) Puiseux expansion of the `k` eigenvalues converging to any root `ζ` of `p_{uv}`
      -- not in the roots of `m_A`
      (∀ (ζ : ℂ) (k : ℕ),
        1 ≤ k → (perturbPoly A u v).rootMultiplicity ζ = k → (minpoly ℂ A).eval ζ ≠ 0 →
        resolventMoment A u v ζ (k + 1) ≠ 0 ∧
          ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ lam : Fin k → ℂ → ℂ,
            (∀ τ : ℂ, R < ‖τ‖ →
              (∀ j, lam j τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A) ∧
              Pairwise (fun j₁ j₂ ↦ lam j₁ τ ≠ lam j₂ τ) ∧
              (∀ j : Fin k,
                (let w := τ ^ (-(1 : ℂ) / (k : ℂ)) *
                    Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ))
                τ * w ^ k = 1 ∧
                ‖lam j τ -
                  (ζ - puiseuxRootCoeffOne A u v ζ k * w -
                    puiseuxRootCoeffTwo A u v ζ k * w ^ 2)‖ ≤
                  C * ‖τ‖ ^ (-(3 : ℝ) / (k : ℝ))))))) := by
  refine ⟨fun hvan ↦ perturbPoly_eq_zero_and_spectrum_eq A u v hvan, fun κ hκ hzero hne ↦ ?_⟩
  refine ⟨natDegree_perturbPoly_eq A u v κ hκ hzero hne, ?_, ?_, ?_⟩
  · obtain ⟨α, μ, lam, R, _, hR, _, hα, hμ, hlam, hmain⟩ :=
      tendsto_eigenvalues_roots_perturbPoly A u v κ hκ hzero hne
    exact ⟨α, μ, lam, R, hR, hα, hμ, hlam, fun τ hτ ↦
      ⟨(hmain τ hτ).1, (hmain τ hτ).2.1⟩⟩
  · obtain ⟨R, hR, C₁, hC₁, lam, hlam, hmain⟩ :=
      exists_eigenvalues_puiseux_at_infty A u v κ hzero hne
    exact ⟨R, hR, C₁, hC₁, lam, hlam, fun τ hτ ↦
      ⟨(hmain τ hτ).1, (hmain τ hτ).2.1, (hmain τ hτ).2.2.2⟩⟩
  · intro ζ k hk_pos hk_mult hmin
    obtain ⟨ha₁, R, hR, C, hC, _, lam, _, _, _, hmain⟩ :=
      exists_eigenvalues_puiseux_at_root A u v hk_pos hk_mult hmin
    exact ⟨ha₁, R, hR, C, hC, lam, fun τ hτ ↦
      ⟨(hmain τ hτ).1, (hmain τ hτ).2.1, (hmain τ hτ).2.2.2⟩⟩

end AsymptoticCurves

end Papers.arxiv_2203_07811

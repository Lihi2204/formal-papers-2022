module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, and Iryna Tarasenko,
"An extremal problem for odd univalent polynomials", arXiv:2208.02054 (2022-08-03),
https://arxiv.org/abs/2208.02054.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2208_02054.Univalence

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevIIDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Complex.Sqrt

/-!
# Koebe Radius Estimates, $T$-Symmetric Generalizations, Conjectures, and Asymptotics

This module formalizes the Koebe radius application from the Abstract and Section 4 of
Dmitrishin, Gray, Stokolos, and Tarasenko (`arXiv:2208.02054`, `2022-08-03`), together with the
$T$-symmetric polynomial extremal framework, open conjectures, asymptotic problem, and
unconditional asymptotics:

1. **Koebe radius estimates for odd univalent polynomials**:
   `Papers.arxiv_2208_02054.ball_half_subset_image_of_isOddSchlichtPoly` and
   `Papers.arxiv_2208_02054.half_le_koebeRadius_of_isOddSchlichtPoly` (the odd Koebe
   $1/2$-theorem via squaring lift to `Complex.ball_one_fourth_subset_image_of_isSchlicht`),
   `Papers.arxiv_2208_02054.koebeRadius_extPolynomial_le` (extremizer upper bound
   `≤ extremalValue N`), and exact `N = 1, 2` Koebe radius evaluations
   (`koebeRadius_extPolynomial_one`, `koebeRadius_extPolynomial_two`, and
   `two_thirds_le_koebeRadius_of_isOddSchlichtPoly_two`).
2. **$T$-symmetric polynomials and extremal problem**:
   `Papers.arxiv_2208_02054.tSymmRealPoly`,
   `Papers.arxiv_2208_02054.IsNormalizedTSymmRealPoly`,
   `Papers.arxiv_2208_02054.IsTSymmSchlichtPoly`, `Papers.arxiv_2208_02054.tSymmEvalAtRoot`,
   `Papers.arxiv_2208_02054.tSymmMinValue`, `Papers.arxiv_2208_02054.tSymmExtCoeff`, and
   `Papers.arxiv_2208_02054.tSymmExtPolynomial`, together with `T = 1` Chebyshev and Brandt-value
   identities (`tSymmExtCoeff_one`, `tSymmEvalAtRoot_one_tSymmExtPolynomial`) and exact `T = 2`
   reduction lemmas recovering the odd univalent polynomial objects.
3. **Section 4 conjectures and asymptotic problem**:
   `Papers.arxiv_2208_02054.TSymmExtremalConjecture`,
   `Papers.arxiv_2208_02054.TSymmAsymptoticProblem`, and
   `Papers.arxiv_2208_02054.TSymmKoebeRadiusConjecture`, stated as explicit
   `Prop` predicates alongside unconditional `T = 1, 2` verifications.
4. **Unconditional asymptotics**:
   `Papers.arxiv_2208_02054.tendsto_tSymmExtCoeff` (convergence of `tSymmExtCoeff T N s` to the
   $T$-symmetric Koebe coefficient `tSymmKoebeCoeff T s` for all `1 ≤ T`),
   `Papers.arxiv_2208_02054.tendsto_extCoeff` (`extCoeff N s → 1`),
   `Papers.arxiv_2208_02054.tendsto_extremalValue` (`extremalValue N → 1 / 2`), and
   `Papers.arxiv_2208_02054.tendsto_tSymmEvalAtRoot_one`,
   `Papers.arxiv_2208_02054.tendsto_tSymmEvalAtRoot_two`.

## Main declarations

* `Papers.arxiv_2208_02054.ball_half_subset_image_of_isOddSchlichtPoly`,
  `Papers.arxiv_2208_02054.half_le_koebeRadius_of_isOddSchlichtPoly`,
  `Papers.arxiv_2208_02054.koebeRadius_extPolynomial_le`,
  `Papers.arxiv_2208_02054.koebeRadius_extPolynomial_one`,
  `Papers.arxiv_2208_02054.koebeRadius_extPolynomial_two`,
  `Papers.arxiv_2208_02054.two_thirds_le_koebeRadius_of_isOddSchlichtPoly_two`.
* `Papers.arxiv_2208_02054.tSymmRealPoly`,
  `Papers.arxiv_2208_02054.IsNormalizedTSymmRealPoly`,
  `Papers.arxiv_2208_02054.IsTSymmSchlichtPoly`, `Papers.arxiv_2208_02054.tSymmEvalAtRoot`,
  `Papers.arxiv_2208_02054.tSymmMinValue`, `Papers.arxiv_2208_02054.tSymmExtCoeff`,
  `Papers.arxiv_2208_02054.tSymmExtCoeff_one`, `Papers.arxiv_2208_02054.tSymmExtPolynomial`,
  `Papers.arxiv_2208_02054.tSymmEvalAtRoot_one_tSymmExtPolynomial`,
  `Papers.arxiv_2208_02054.tSymmKoebeCoeff`.
* `Papers.arxiv_2208_02054.TSymmExtremalConjecture`,
  `Papers.arxiv_2208_02054.TSymmAsymptoticProblem`,
  `Papers.arxiv_2208_02054.TSymmKoebeRadiusConjecture`.
* `Papers.arxiv_2208_02054.tendsto_tSymmExtCoeff`, `Papers.arxiv_2208_02054.tendsto_extCoeff`,
  `Papers.arxiv_2208_02054.tendsto_extremalValue`,
  `Papers.arxiv_2208_02054.tendsto_tSymmEvalAtRoot_one`,
  `Papers.arxiv_2208_02054.tendsto_tSymmEvalAtRoot_two`.

## Source correspondence

In `Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054`):

* Abstract and Section 4 (Koebe radius for odd univalent polynomials):
  `Papers.arxiv_2208_02054.ball_half_subset_image_of_isOddSchlichtPoly`,
  `Papers.arxiv_2208_02054.half_le_koebeRadius_of_isOddSchlichtPoly`,
  `Papers.arxiv_2208_02054.koebeRadius_extPolynomial_le`.
* `\label{jng}`: `Papers.arxiv_2208_02054.tSymmRealPoly`,
  `Papers.arxiv_2208_02054.IsNormalizedTSymmRealPoly`,
  `Papers.arxiv_2208_02054.IsTSymmSchlichtPoly`,
  `Papers.arxiv_2208_02054.tSymmEvalAtRoot`, `Papers.arxiv_2208_02054.tSymmMinValue`.
* `\label{con1}` (and `\eqref{brn}`, `\eqref{extr1}` for `T = 1`):
  `Papers.arxiv_2208_02054.tSymmExtCoeff`, `Papers.arxiv_2208_02054.tSymmExtCoeff_one`,
  `Papers.arxiv_2208_02054.tSymmExtPolynomial`,
  `Papers.arxiv_2208_02054.tSymmEvalAtRoot_one_tSymmExtPolynomial`,
  `Papers.arxiv_2208_02054.TSymmExtremalConjecture`,
  `Papers.arxiv_2208_02054.tSymmExtremalConjecture_at_two`.
* `\label{prob}`: `Papers.arxiv_2208_02054.tSymmKoebeCoeff`,
  `Papers.arxiv_2208_02054.TSymmAsymptoticProblem`,
  `Papers.arxiv_2208_02054.tendsto_tSymmExtCoeff`,
  `Papers.arxiv_2208_02054.tendsto_extCoeff`,
  `Papers.arxiv_2208_02054.tendsto_extremalValue`,
  `Papers.arxiv_2208_02054.tendsto_tSymmEvalAtRoot_one`,
  `Papers.arxiv_2208_02054.tendsto_tSymmEvalAtRoot_two`.
* `\label{con2}`: `Papers.arxiv_2208_02054.TSymmKoebeRadiusConjecture`.

## Formalization Notes

* In Conjecture 2 (`\label{con2}`, line 724), the text writes "degree $N$" where Section 4
  (line 662) and the proposed values (line 727) require the $T$-symmetric polynomial order $N$
  (degree $(N - 1) T + 1$); `TSymmKoebeRadiusConjecture` uses `IsTSymmSchlichtPoly T N F`
  (degree at most $(N - 1) T + 1$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_02054

open Filter Metric Set
open scoped Polynomial Real Topology

/-! ### 1. Koebe radius estimates for odd univalent polynomials -/

private lemma isSchlicht_odd_square_lift {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℝ} (ha0 : a 0 = 1)
    (hS : Complex.IsSchlicht (fun z : ℂ ↦ ((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval z)) :
    Complex.IsSchlicht
      (fun w : ℂ ↦
        w * (∑ j ∈ Finset.range N, (a j : ℂ) * w ^ j) ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ ((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval z
  let Q : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range N, (a j : ℂ) * w ^ j
  let g : ℂ → ℂ := fun w ↦ w * (Q w) ^ 2
  have hfg : ∀ z : ℂ, f z ^ 2 = g (z ^ 2) := fun z ↦ by
    have hf_eq : f z = z * Q (z ^ 2) := by
      dsimp [f, Q]
      rw [oddRealPoly_complex_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, pow_mul, pow_one]
      ring
    dsimp [g]
    rw [hf_eq]
    ring
  have hQ_diff : Differentiable ℂ Q := by
    dsimp [Q]
    fun_prop
  have hg_diff : Differentiable ℂ g := differentiable_id.mul (hQ_diff.pow 2)
  have hQ0 : Q 0 = 1 := by
    dsimp [Q]
    rw [Finset.sum_eq_single 0]
    · simp [ha0]
    · intro j _ hj0
      simp [hj0]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hN) hmem
  have hg_deriv0 : deriv g 0 = 1 := by
    have hd : HasDerivAt g (1 * (Q 0) ^ 2 + 0 * (2 * (Q 0) ^ 1 * deriv Q 0)) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul ((hQ_diff 0).hasDerivAt.pow 2)
    simpa [hQ0] using hd.deriv
  refine Complex.isSchlicht_iff.mpr ⟨hg_diff.differentiableOn, ?_, by simp, hg_deriv0⟩
  intro w₁ hw₁ w₂ hw₂ heq
  let z₁ : ℂ := Complex.sqrt w₁
  let z₂ : ℂ := Complex.sqrt w₂
  have hz₁_sq : z₁ ^ 2 = w₁ := Complex.sq_sqrt w₁
  have hz₂_sq : z₂ ^ 2 = w₂ := Complex.sq_sqrt w₂
  have hz₁_mem : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hw₁ ⊢
    nlinarith [norm_nonneg z₁, show ‖z₁‖ ^ 2 = ‖w₁‖ by rw [← norm_pow, hz₁_sq]]
  have hz₂_mem : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hw₂ ⊢
    nlinarith [norm_nonneg z₂, show ‖z₂‖ ^ 2 = ‖w₂‖ by rw [← norm_pow, hz₂_sq]]
  have hnz₂_mem : -z₂ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using hz₂_mem
  have hfsq : f z₁ ^ 2 = f z₂ ^ 2 := by
    rw [hfg z₁, hfg z₂, hz₁_sq, hz₂_sq]
    exact heq
  have hfac : (f z₁ - f z₂) * (f z₁ + f z₂) = 0 := by linear_combination hfsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · have hz_eq : z₁ = z₂ := hS.injOn hz₁_mem hz₂_mem (sub_eq_zero.mp hsub)
    rw [← hz₁_sq, ← hz₂_sq, hz_eq]
  · have hf_neg : f z₁ = f (-z₂) := by
      dsimp [f]
      rw [oddRealPoly_complex_eval_neg]
      linear_combination hadd
    have hz_eq : z₁ = -z₂ := hS.injOn hz₁_mem hnz₂_mem hf_neg
    rw [← hz₁_sq, ← hz₂_sq, hz_eq, neg_sq]

/-- **Odd Koebe 1/2-Theorem (disc inclusion)**: the image of `Metric.ball (0 : ℂ) 1` under any
normalized odd schlicht polynomial contains `Metric.ball (0 : ℂ) (1 / 2)`. -/
theorem ball_half_subset_image_of_isOddSchlichtPoly {N : ℕ} {F : ℝ[X]}
    (hF : IsOddSchlichtPoly N F) :
    Metric.ball (0 : ℂ) (1 / 2) ⊆
      (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) '' Metric.ball 0 1 := by
  have hN : 1 ≤ N := hF.one_le
  rcases (isOddSchlichtPoly_iff.mp hF) with ⟨hnorm, hS⟩
  rcases (isNormalizedOddRealPoly_iff.mp hnorm) with ⟨a, ha0, rfl⟩
  let f : ℂ → ℂ := fun z ↦ ((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval z
  let Q : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range N, (a j : ℂ) * w ^ j
  let g : ℂ → ℂ := fun w ↦ w * (Q w) ^ 2
  have hfg : ∀ z : ℂ, f z ^ 2 = g (z ^ 2) := fun z ↦ by
    have hf_eq : f z = z * Q (z ^ 2) := by
      dsimp [f, Q]
      rw [oddRealPoly_complex_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, pow_mul, pow_one]
      ring
    dsimp [g]
    rw [hf_eq]
    ring
  have hg_sch : Complex.IsSchlicht g := isSchlicht_odd_square_lift hN ha0 hS
  intro u hu
  have hu2 : u ^ 2 ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_pow]
    nlinarith [norm_nonneg u]
  obtain ⟨w, hw_mem, hgw⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht hg_sch hu2
  let z : ℂ := Complex.sqrt w
  have hz_sq : z ^ 2 = w := Complex.sq_sqrt w
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hw_mem ⊢
    nlinarith [norm_nonneg z, show ‖z‖ ^ 2 = ‖w‖ by rw [← norm_pow, hz_sq]]
  have hfsq : f z ^ 2 = u ^ 2 := by rw [hfg z, hz_sq, hgw]
  have hfac : (f z - u) * (f z + u) = 0 := by linear_combination hfsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact ⟨z, hz_mem, sub_eq_zero.mp hsub⟩
  · refine ⟨-z, by simpa [mem_ball_zero_iff] using hz_mem, ?_⟩
    dsimp [f]
    rw [oddRealPoly_complex_eval_neg]
    linear_combination -hadd

/-- **Odd Koebe 1/2-Theorem (Koebe radius bound)**: every normalized odd schlicht polynomial has
Koebe in-radius at least `1 / 2`. -/
theorem half_le_koebeRadius_of_isOddSchlichtPoly {N : ℕ} {F : ℝ[X]}
    (hF : IsOddSchlichtPoly N F) :
    (1 / 2 : ℝ) ≤ Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
      Metric.ball 0 1) :=
  Complex.le_koebeRadius_of_ball_subset
    (Complex.nonempty_compl_image_ball_of_isSchlicht (isOddSchlichtPoly_iff.mp hF).2)
    (ball_half_subset_image_of_isOddSchlichtPoly hF)

/-- Upper bound `Complex.koebeRadius ((extPolynomial N) '' B(0, 1)) ≤ extremalValue N` for `1 ≤ N`,
witnessed by the boundary image at `Complex.I`. -/
theorem koebeRadius_extPolynomial_le {N : ℕ} (hN : 1 ≤ N) :
    Complex.koebeRadius ((fun z : ℂ ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z) ''
      Metric.ball 0 1) ≤ extremalValue N := by
  have hS := isOddSchlichtPoly_extPolynomial hN
  let f : ℂ → ℂ := fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z
  have hfc : ContinuousOn f (Metric.closedBall 0 1) :=
    ((extPolynomial N).map (algebraMap ℝ ℂ)).differentiable.continuous.continuousOn
  have hS' := (isOddSchlichtPoly_iff.mp hS).2
  rw [Complex.koebeRadius_image_ball_eq_infDist_sphere hfc hS'.differentiableOn hS'.injOn
    hS'.map_zero]
  have hI_mem : f Complex.I ∈ f '' Metric.sphere (0 : ℂ) 1 :=
    ⟨Complex.I, by simp, rfl⟩
  have hle : Metric.infDist (0 : ℂ) (f '' Metric.sphere (0 : ℂ) 1) ≤ dist (0 : ℂ) (f Complex.I) :=
    Metric.infDist_le_dist_of_mem hI_mem
  rw [dist_zero_left, norm_eval_I_eq_abs_imagEvalAtI (isNormalizedOddRealPoly_extPolynomial hN),
    imagEvalAtI_extPolynomial hN, abs_of_pos (extremalValue_pos hN)] at hle
  exact hle

/-- Exact Koebe radius `1` for `extPolynomial 1 = X`. -/
theorem koebeRadius_extPolynomial_one :
    Complex.koebeRadius ((fun z : ℂ ↦ ((extPolynomial 1).map (algebraMap ℝ ℂ)).eval z) ''
      Metric.ball 0 1) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa [extremalValue_one] using koebeRadius_extPolynomial_le (N := 1) le_rfl
  · let f : ℂ → ℂ := fun z ↦ ((extPolynomial 1).map (algebraMap ℝ ℂ)).eval z
    have hfc : ContinuousOn f (Metric.closedBall 0 1) :=
      ((extPolynomial 1).map (algebraMap ℝ ℂ)).differentiable.continuous.continuousOn
    have hS := (isOddSchlichtPoly_iff.mp (isOddSchlichtPoly_extPolynomial le_rfl)).2
    rw [Complex.koebeRadius_image_ball_eq_infDist_sphere hfc hS.differentiableOn hS.injOn
      hS.map_zero]
    have hne : (f '' Metric.sphere (0 : ℂ) 1).Nonempty := ⟨f 1, 1, by simp, rfl⟩
    refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    dsimp [f]
    rw [extPolynomial_one]
    simp [hz1]

/-- Sharp cubic Koebe radius lower bound (`2 / 3 ≤ koebeRadius`) for every normalized odd schlicht
cubic polynomial (`N = 2`). -/
theorem two_thirds_le_koebeRadius_of_isOddSchlichtPoly_two {F : ℝ[X]}
    (hF : IsOddSchlichtPoly 2 F) :
    (2 / 3 : ℝ) ≤ Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
      Metric.ball 0 1) := by
  rcases (isOddSchlichtPoly_iff.mp hF) with ⟨hnorm, hS⟩
  rcases (isNormalizedOddRealPoly_iff.mp hnorm) with ⟨a, ha0, rfl⟩
  let c : ℝ := a 1
  have hF_eq : oddRealPoly 2 a = Polynomial.X + Polynomial.C c * Polynomial.X ^ 3 := by
    rw [oddRealPoly_succ, oddRealPoly_one, ha0, map_one, one_mul]
  have hc_le : |c| ≤ 1 / 3 := by
    by_contra hgt
    push Not at hgt
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hgt
      linarith
    have hc_abs_gt : 1 < 3 * |c| := by linarith
    let A : ℝ := 1 / (3 * |c|)
    have hA_pos : 0 < A := by positivity
    have hA_lt : A < 1 := (div_lt_one (by positivity)).mpr hc_abs_gt
    let M : ℝ := 1 + |c|
    have hM_pos : 1 < M := by dsimp [M]; linarith [abs_pos.mpr hc0]
    let δ : ℝ := (1 - A) / (4 * M)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hA_lt) (by positivity)
    have hδ_lt_one : δ < 1 := by
      dsimp [δ]
      rw [div_lt_one (by positivity)]
      linarith
    let x : ℂ := Complex.sqrt (-(1 + (c : ℂ) * (δ : ℂ) ^ 2) / (3 * (c : ℂ)))
    have hx_sq : x ^ 2 = -(1 + (c : ℂ) * (δ : ℂ) ^ 2) / (3 * (c : ℂ)) := Complex.sq_sqrt _
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
    have hM_δ : |c| * δ ^ 2 < (1 - A) / 4 := by
      have h1 : |c| * δ ^ 2 ≤ |c| * δ :=
        mul_le_mul_of_nonneg_left (by nlinarith [hδ_pos, hδ_lt_one]) (abs_nonneg c)
      have h2 : |c| * δ < M * δ := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hδ_pos
      have h3 : M * δ = (1 - A) / 4 := by
        dsimp [δ]
        have hM_ne : M ≠ 0 := by linarith
        field_simp [hM_ne]
      linarith
    have hx_norm_sq : ‖x‖ ^ 2 < (1 - δ) ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ‖-(1 + (c : ℂ) * (δ : ℂ) ^ 2) / (3 * (c : ℂ))‖ := by
        rw [← norm_pow, hx_sq]
      have h2 : ‖-(1 + (c : ℂ) * (δ : ℂ) ^ 2) / (3 * (c : ℂ))‖ ≤ (1 + |c| * δ ^ 2) * A := by
        rw [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          div_eq_mul_inv, show (3 * |c|)⁻¹ = A by dsimp [A]; rw [one_div]]
        refine mul_le_mul_of_nonneg_right ?_ hA_pos.le
        calc ‖1 + (c : ℂ) * (δ : ℂ) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖(c : ℂ) * (δ : ℂ) ^ 2‖ := norm_add_le _ _
          _ = 1 + |c| * δ ^ 2 := by
              rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_of_nonneg hδ_pos.le]
      have h3 : (1 + |c| * δ ^ 2) * A < (1 + (1 - A) / 4) * A :=
        mul_lt_mul_of_pos_right (by linarith) hA_pos
      have h4 : (1 + (1 - A) / 4) * A ≤ A + (1 - A) / 4 := by nlinarith [hA_pos, hA_lt]
      have h5 : A + (1 - A) / 4 < 1 - 2 * δ := by
        have h6 : 2 * δ < (1 - A) / 2 := by
          have hM_ne : M ≠ 0 := by linarith
          have h2 : 2 * δ = (1 - A) / (2 * M) := by dsimp [δ]; field_simp [hM_ne]; ring
          rw [h2, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hA_lt]
        linarith
      have h7 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
      linarith
    have hx_lt : ‖x‖ < 1 - δ := by
      by_contra hle
      push Not at hle
      have hsq := mul_self_le_mul_self (by linarith) hle
      rw [← sq, ← sq] at hsq
      linarith
    let z₁ : ℂ := x + (δ : ℂ)
    let z₂ : ℂ := x - (δ : ℂ)
    have hz₁_mem : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      calc ‖x + (δ : ℂ)‖
          ≤ ‖x‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
        _ = ‖x‖ + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        _ < 1 := by linarith
    have hz₂_mem : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      calc ‖x - (δ : ℂ)‖
          ≤ ‖x‖ + ‖(δ : ℂ)‖ := norm_sub_le _ _
        _ = ‖x‖ + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        _ < 1 := by linarith
    have hfeq : ((oddRealPoly 2 a).map (algebraMap ℝ ℂ)).eval z₁ =
        ((oddRealPoly 2 a).map (algebraMap ℝ ℂ)).eval z₂ := by
      rw [hF_eq]
      simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Complex.coe_algebraMap]
      have hcalc : (z₁ + (c : ℂ) * z₁ ^ 3) - (z₂ + (c : ℂ) * z₂ ^ 3) =
          2 * (δ : ℂ) * (1 + (c : ℂ) * (3 * x ^ 2 + (δ : ℂ) ^ 2)) := by
        dsimp [z₁, z₂]; ring
      have hzero : 1 + (c : ℂ) * (3 * x ^ 2 + (δ : ℂ) ^ 2) = 0 := by
        rw [hx_sq]; field_simp [hcC]; ring
      rw [hzero, mul_zero] at hcalc
      exact sub_eq_zero.mp hcalc
    have hz_eq := hS.injOn hz₁_mem hz₂_mem hfeq
    have hdiff : z₁ - z₂ = 2 * (δ : ℂ) := by dsimp [z₁, z₂]; ring
    rw [sub_eq_zero.mpr hz_eq] at hdiff
    exact hδ_pos.ne' (Complex.ofReal_eq_zero.mp (by linear_combination -hdiff / 2))
  let f : ℂ → ℂ := fun z ↦ ((oddRealPoly 2 a).map (algebraMap ℝ ℂ)).eval z
  have hfc : ContinuousOn f (Metric.closedBall 0 1) :=
    ((oddRealPoly 2 a).map (algebraMap ℝ ℂ)).differentiable.continuous.continuousOn
  rw [Complex.koebeRadius_image_ball_eq_infDist_sphere hfc hS.differentiableOn hS.injOn
    hS.map_zero]
  have hne : (f '' Metric.sphere (0 : ℂ) 1).Nonempty := ⟨f 1, 1, by simp, rfl⟩
  refine (Metric.le_infDist hne).mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  dsimp [f]
  rw [hF_eq, dist_zero_left]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Complex.coe_algebraMap]
  have htri := norm_sub_norm_le z (-((c : ℂ) * z ^ 3))
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow, hz1, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at htri
  linarith

/-- Exact Koebe radius `2 / 3` for `extPolynomial 2 = X + (1 / 3) X^3`. -/
theorem koebeRadius_extPolynomial_two :
    Complex.koebeRadius ((fun z : ℂ ↦ ((extPolynomial 2).map (algebraMap ℝ ℂ)).eval z) ''
      Metric.ball 0 1) = 2 / 3 :=
  le_antisymm
    (by simpa [extremalValue_two] using koebeRadius_extPolynomial_le (N := 2) (by decide))
    (two_thirds_le_koebeRadius_of_isOddSchlichtPoly_two
      (isOddSchlichtPoly_extPolynomial (N := 2) (by decide)))

/-! ### 2. $T$-symmetric polynomials, extremal problem, and conjectures -/

/-- The $T$-symmetric real polynomial $\sum_{j=0}^{N-1} a_j X^{T j + 1}$ of order `N` (degree at
most `(N - 1) * T + 1`). -/
noncomputable def tSymmRealPoly (T N : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range N, Polynomial.C (a j) * Polynomial.X ^ (T * j + 1)

/-- Definitional formula for `Papers.arxiv_2208_02054.tSymmRealPoly`. -/
theorem tSymmRealPoly_def (T N : ℕ) (a : ℕ → ℝ) :
    tSymmRealPoly T N a =
      ∑ j ∈ Finset.range N, Polynomial.C (a j) * Polynomial.X ^ (T * j + 1) := by
  rfl

/-- At `T = 2`, `tSymmRealPoly 2 N a` coincides with `oddRealPoly N a`. -/
@[simp]
theorem tSymmRealPoly_two (N : ℕ) (a : ℕ → ℝ) :
    tSymmRealPoly 2 N a = oddRealPoly N a := by
  rw [tSymmRealPoly_def, oddRealPoly_def]

/-- Predicate for normalized $T$-symmetric real polynomials
$F(X) = \sum_{j=0}^{N-1} a_j X^{T j + 1}$ with $a_0 = 1$. -/
def IsNormalizedTSymmRealPoly (T N : ℕ) (F : ℝ[X]) : Prop :=
  ∃ a : ℕ → ℝ, a 0 = 1 ∧ F = tSymmRealPoly T N a

/-- Definitional formula for `Papers.arxiv_2208_02054.IsNormalizedTSymmRealPoly`. -/
theorem isNormalizedTSymmRealPoly_def (T N : ℕ) (F : ℝ[X]) :
    IsNormalizedTSymmRealPoly T N F = (∃ a : ℕ → ℝ, a 0 = 1 ∧ F = tSymmRealPoly T N a) := by
  rfl

@[simp, grind =]
theorem isNormalizedTSymmRealPoly_iff {T N : ℕ} {F : ℝ[X]} :
    IsNormalizedTSymmRealPoly T N F ↔ ∃ a : ℕ → ℝ, a 0 = 1 ∧ F = tSymmRealPoly T N a := by
  rfl

/-- At `T = 2`, `IsNormalizedTSymmRealPoly 2 N F` is equivalent to `IsNormalizedOddRealPoly N F`.
-/
theorem isNormalizedTSymmRealPoly_two_iff {N : ℕ} {F : ℝ[X]} :
    IsNormalizedTSymmRealPoly 2 N F ↔ IsNormalizedOddRealPoly N F := by
  simp [isNormalizedTSymmRealPoly_iff, isNormalizedOddRealPoly_iff]

/-- Normalized $T$-symmetric real polynomials of order `N` that are univalent (*schlicht*) on
`Metric.ball (0 : ℂ) 1`. -/
def IsTSymmSchlichtPoly (T N : ℕ) (F : ℝ[X]) : Prop :=
  IsNormalizedTSymmRealPoly T N F ∧
    Complex.IsSchlicht (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z)

/-- Definitional formula for `Papers.arxiv_2208_02054.IsTSymmSchlichtPoly`. -/
theorem isTSymmSchlichtPoly_def (T N : ℕ) (F : ℝ[X]) :
    IsTSymmSchlichtPoly T N F =
      (IsNormalizedTSymmRealPoly T N F ∧
        Complex.IsSchlicht (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z)) := by
  rfl

@[simp, grind =]
theorem isTSymmSchlichtPoly_iff {T N : ℕ} {F : ℝ[X]} :
    IsTSymmSchlichtPoly T N F ↔
      IsNormalizedTSymmRealPoly T N F ∧
        Complex.IsSchlicht (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) := by
  rfl

/-- At `T = 2`, `IsTSymmSchlichtPoly 2 N F` is equivalent to `IsOddSchlichtPoly N F`. -/
theorem isTSymmSchlichtPoly_two_iff {N : ℕ} {F : ℝ[X]} :
    IsTSymmSchlichtPoly 2 N F ↔ IsOddSchlichtPoly N F := by
  simp [isTSymmSchlichtPoly_iff, isOddSchlichtPoly_iff]

/-- The $T$-symmetric boundary evaluation norm $\lvert F_{\mathbb{C}}(e^{i\pi/T})\rvert$. -/
noncomputable def tSymmEvalAtRoot (T : ℕ) (F : ℝ[X]) : ℝ :=
  ‖(F.map (algebraMap ℝ ℂ)).eval (Complex.exp ((Real.pi / (T : ℝ) : ℂ) * Complex.I))‖

/-- Definitional formula for `Papers.arxiv_2208_02054.tSymmEvalAtRoot`. -/
theorem tSymmEvalAtRoot_def (T : ℕ) (F : ℝ[X]) :
    tSymmEvalAtRoot T F =
      ‖(F.map (algebraMap ℝ ℂ)).eval (Complex.exp ((Real.pi / (T : ℝ) : ℂ) * Complex.I))‖ := by
  rfl

/-- At `T = 2`, `tSymmEvalAtRoot 2 F = |imagEvalAtI F|` for normalized odd real polynomials `F`. -/
theorem tSymmEvalAtRoot_two {N : ℕ} {F : ℝ[X]} (hF : IsNormalizedOddRealPoly N F) :
    tSymmEvalAtRoot 2 F = |imagEvalAtI F| := by
  have hexp : Complex.exp ((Real.pi / ((2 : ℕ) : ℝ) : ℂ) * Complex.I) = Complex.I := by
    simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
  rw [tSymmEvalAtRoot_def, hexp, norm_eval_I_eq_abs_imagEvalAtI hF]

/-- Greatest lower bound $J^{(T)}_N$ of $\lvert F_{\mathbb{C}}(e^{i\pi/T})\rvert$ over
normalized $T$-symmetric schlicht polynomials of order `N`. -/
noncomputable def tSymmMinValue (T N : ℕ) : ℝ :=
  sInf (tSymmEvalAtRoot T '' {F : ℝ[X] | IsTSymmSchlichtPoly T N F})

/-- Definitional formula for `Papers.arxiv_2208_02054.tSymmMinValue`. -/
theorem tSymmMinValue_def (T N : ℕ) :
    tSymmMinValue T N = sInf (tSymmEvalAtRoot T '' {F : ℝ[X] | IsTSymmSchlichtPoly T N F}) := by
  rfl

/-- At `T = 2` and `1 ≤ N`, `tSymmMinValue 2 N` equals `extremalValue N`. -/
theorem tSymmMinValue_two {N : ℕ} (hN : 1 ≤ N) :
    tSymmMinValue 2 N = extremalValue N := by
  rw [tSymmMinValue_def]
  refine IsLeast.csInf_eq ⟨⟨extPolynomial N, ?_, ?_⟩, ?_⟩
  · exact isTSymmSchlichtPoly_two_iff.mpr (isOddSchlichtPoly_extPolynomial hN)
  · rw [tSymmEvalAtRoot_two (isNormalizedOddRealPoly_extPolynomial hN),
      imagEvalAtI_extPolynomial hN, abs_of_pos (extremalValue_pos hN)]
  · rintro _ ⟨F, hF, rfl⟩
    have hF' : IsOddSchlichtPoly N F := isTSymmSchlichtPoly_two_iff.mp hF
    rw [tSymmEvalAtRoot_two (isOddSchlichtPoly_iff.mp hF').1]
    have hle := extremalValue_le_imagEvalAtI_of_isOddSchlichtPoly hF'
    have hpos : 0 < imagEvalAtI F := lt_of_lt_of_le (extremalValue_pos hN) hle
    rwa [abs_of_pos hpos]

/-- Candidate $s$-th coefficient $a^{(0)}_{s+1}$ of the $T$-symmetric extremal polynomial:
$$\frac{U'_{T(N-s)}(\cos(\pi/(TN+2)))}{U'_{TN}(\cos(\pi/(TN+2)))}
  \prod_{k=1}^{s} \frac{\sin(\pi(2 + T(k-1))/(TN+2))}{\sin(\pi T k / (TN+2))}$$
for `s < N`, and `0` for `N ≤ s`. -/
noncomputable def tSymmExtCoeff (T N s : ℕ) : ℝ :=
  if s < N then
    ((Polynomial.Chebyshev.U ℝ (T * (N - s) : ℤ)).derivative.eval
        (Real.cos (Real.pi / ((T : ℝ) * (N : ℝ) + 2))) /
      (Polynomial.Chebyshev.U ℝ (T * N : ℤ)).derivative.eval
        (Real.cos (Real.pi / ((T : ℝ) * (N : ℝ) + 2)))) *
      ∏ k ∈ Finset.Icc 1 s,
        Real.sin (Real.pi * (2 + (T : ℝ) * ((k : ℝ) - 1)) / ((T : ℝ) * (N : ℝ) + 2)) /
          Real.sin (Real.pi * (T : ℝ) * (k : ℝ) / ((T : ℝ) * (N : ℝ) + 2))
  else 0

/-- Definitional formula for `Papers.arxiv_2208_02054.tSymmExtCoeff`. -/
theorem tSymmExtCoeff_def (T N s : ℕ) :
    tSymmExtCoeff T N s =
      if s < N then
        ((Polynomial.Chebyshev.U ℝ (T * (N - s) : ℤ)).derivative.eval
            (Real.cos (Real.pi / ((T : ℝ) * (N : ℝ) + 2))) /
          (Polynomial.Chebyshev.U ℝ (T * N : ℤ)).derivative.eval
            (Real.cos (Real.pi / ((T : ℝ) * (N : ℝ) + 2)))) *
          ∏ k ∈ Finset.Icc 1 s,
            Real.sin (Real.pi * (2 + (T : ℝ) * ((k : ℝ) - 1)) / ((T : ℝ) * (N : ℝ) + 2)) /
              Real.sin (Real.pi * (T : ℝ) * (k : ℝ) / ((T : ℝ) * (N : ℝ) + 2))
      else 0 := by
  rfl

@[simp]
theorem tSymmExtCoeff_of_le {T N s : ℕ} (hs : N ≤ s) : tSymmExtCoeff T N s = 0 := by
  rw [tSymmExtCoeff_def, ite_eq_right (by omega)]

private lemma sin_pi_div_T_mul_add_two_pos {T N : ℕ} :
    0 < Real.sin (Real.pi / ((T : ℝ) * (N : ℝ) + 2)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
  rw [div_lt_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ≤ (T : ℝ) * (N : ℝ) + 2 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (Nat.cast_nonneg (α := ℝ) N)]
  nlinarith [Real.pi_pos]

private lemma derivative_U_T_mul_eval_cos_pos {T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N) :
    0 < (Polynomial.Chebyshev.U ℝ (T * N : ℤ)).derivative.eval
      (Real.cos (Real.pi / ((T : ℝ) * (N : ℝ) + 2))) := by
  let α : ℝ := Real.pi / ((T : ℝ) * (N : ℝ) + 2)
  have hsinα : Real.sin α ≠ 0 := sin_pi_div_T_mul_add_two_pos.ne'
  have hTN_eq : ((T * N : ℕ) : ℤ) = (T * N : ℤ) := by omega
  rw [← hTN_eq, Polynomial.Chebyshev.derivative_U_natCast_eval_cos hsinα (T * N)]
  have hcast : ((T * N : ℕ) : ℝ) = (T : ℝ) * (N : ℝ) := by push_cast; ring
  have harg1 : (T : ℝ) * (N : ℝ) * α = Real.pi - 2 * α := by
    have hden : (T : ℝ) * (N : ℝ) + 2 ≠ 0 := by positivity
    dsimp [α]; field_simp [hden]; ring
  have harg2 : ((T : ℝ) * (N : ℝ) + 2) * α = Real.pi := by
    have hden : (T : ℝ) * (N : ℝ) + 2 ≠ 0 := by positivity
    dsimp [α]; field_simp [hden]
  rw [hcast, harg1, harg2, Real.sin_pi_sub, Real.sin_pi, mul_zero, sub_zero]
  have h2α_pos : 0 < 2 * α := mul_pos two_pos (div_pos Real.pi_pos (by positivity))
  have h2α_lt : 2 * α < Real.pi := by
    dsimp [α]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h3 : (3 : ℝ) ≤ (T : ℝ) * (N : ℝ) + 2 := by nlinarith
    nlinarith [Real.pi_pos]
  have hsin2 : 0 < Real.sin (2 * α) := Real.sin_pos_of_pos_of_lt_pi h2α_pos h2α_lt
  have hsinα_pos : 0 < Real.sin α := sin_pi_div_T_mul_add_two_pos
  positivity

@[simp]
theorem tSymmExtCoeff_zero {T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N) :
    tSymmExtCoeff T N 0 = 1 := by
  rw [tSymmExtCoeff_def, ite_eq_left (by omega)]
  simp only [Nat.cast_zero, sub_zero, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.prod_empty,
    mul_one]
  exact div_self (derivative_U_T_mul_eval_cos_pos hT hN).ne'

/-- At `T = 2`, `tSymmExtCoeff 2 N s` equals `extCoeff N s` for every `N` and `s`. -/
@[simp]
theorem tSymmExtCoeff_two (N s : ℕ) : tSymmExtCoeff 2 N s = extCoeff N s := by
  rw [tSymmExtCoeff_def, extCoeff_def]
  by_cases hs : s < N
  · simp only [hs, ↓reduceIte, Nat.cast_ofNat]
    have hprod : ∏ k ∈ Finset.Icc 1 s,
        Real.sin (Real.pi * (2 + 2 * ((k : ℝ) - 1)) / (2 * (N : ℝ) + 2)) /
          Real.sin (Real.pi * 2 * (k : ℝ) / (2 * (N : ℝ) + 2)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have harg_eq : Real.pi * (2 + 2 * ((k : ℝ) - 1)) / (2 * (N : ℝ) + 2) =
          Real.pi * 2 * (k : ℝ) / (2 * (N : ℝ) + 2) := by ring
      have harg_pos : 0 < Real.pi * 2 * (k : ℝ) / (2 * (N : ℝ) + 2) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        positivity
      have harg_lt : Real.pi * 2 * (k : ℝ) / (2 * (N : ℝ) + 2) < Real.pi := by
        rw [div_lt_iff₀ (by positivity)]
        have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hk.2.trans_lt hs).le
        nlinarith [Real.pi_pos]
      rw [harg_eq, div_self (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne']
    rw [hprod, mul_one]
  · rw [ite_eq_right hs, ite_eq_right hs]

/-- At `T = 1`, `tSymmExtCoeff 1 N s` (`s < N`) equals the Chebyshev second-kind ratio
`(U'_{N-s}(cos α) / U'_N(cos α)) * U_s(cos α)` for `α = π / (N + 2)`. -/
theorem tSymmExtCoeff_one {N s : ℕ} (hs : s < N) :
    tSymmExtCoeff 1 N s =
      ((Polynomial.Chebyshev.U ℝ ((N - s : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / ((N : ℝ) + 2))) /
        (Polynomial.Chebyshev.U ℝ (N : ℤ)).derivative.eval
          (Real.cos (Real.pi / ((N : ℝ) + 2)))) *
        (Polynomial.Chebyshev.U ℝ (s : ℤ)).eval (Real.cos (Real.pi / ((N : ℝ) + 2))) := by
  let α : ℝ := Real.pi / ((N : ℝ) + 2)
  have hsinα_pos : 0 < Real.sin α := by
    simpa [α] using sin_pi_div_T_mul_add_two_pos (T := 1) (N := N)
  have hprod : ∀ m : ℕ, m < N →
      ∏ k ∈ Finset.Icc 1 m,
        Real.sin (Real.pi * (2 + ((k : ℝ) - 1)) / ((N : ℝ) + 2)) /
          Real.sin (Real.pi * (k : ℝ) / ((N : ℝ) + 2)) =
        Real.sin (((m : ℝ) + 1) * α) / Real.sin α := by
    intro m hm
    induction m with
    | zero => simp [div_self hsinα_pos.ne']
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih (by omega)]
      have hk1_pos : 0 < ((k : ℝ) + 1) * α := by positivity
      have hk1_lt : ((k : ℝ) + 1) * α < Real.pi := by
        dsimp [α]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        have hkN : (k : ℝ) + 1 < (N : ℝ) + 2 := by exact_mod_cast show k + 1 < N + 2 by omega
        nlinarith [Real.pi_pos]
      have hsin_k1 : Real.sin (((k : ℝ) + 1) * α) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hk1_pos hk1_lt).ne'
      have hnum_arg : Real.pi * (2 + (((k + 1 : ℕ) : ℝ) - 1)) / ((N : ℝ) + 2) =
          ((k : ℝ) + 1 + 1) * α := by
        dsimp [α]; push_cast; ring
      have hden_arg : Real.pi * ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 2) = ((k : ℝ) + 1) * α := by
        dsimp [α]; push_cast; ring
      rw [hnum_arg, hden_arg]
      push_cast
      field_simp [hsinα_pos.ne', hsin_k1]
  have hU : (Polynomial.Chebyshev.U ℝ (s : ℤ)).eval (Real.cos α) =
      Real.sin (((s : ℝ) + 1) * α) / Real.sin α := by
    have h := Polynomial.Chebyshev.U_real_cos α (s : ℤ)
    rw [Int.cast_natCast] at h
    exact eq_div_of_mul_eq hsinα_pos.ne' h
  rw [tSymmExtCoeff_def, ite_eq_left hs]
  simp only [Nat.cast_one, one_mul, mul_one, ← Int.ofNat_sub hs.le]
  rw [hprod s hs, hU]

/-- The candidate $T$-symmetric extremal polynomial `tSymmExtPolynomial T N`. -/
noncomputable def tSymmExtPolynomial (T N : ℕ) : ℝ[X] :=
  tSymmRealPoly T N (tSymmExtCoeff T N)

/-- Definitional formula for `Papers.arxiv_2208_02054.tSymmExtPolynomial`. -/
theorem tSymmExtPolynomial_def (T N : ℕ) :
    tSymmExtPolynomial T N = tSymmRealPoly T N (tSymmExtCoeff T N) := by
  rfl

/-- At `T = 2`, `tSymmExtPolynomial 2 N` equals `extPolynomial N`. -/
@[simp]
theorem tSymmExtPolynomial_two (N : ℕ) : tSymmExtPolynomial 2 N = extPolynomial N := by
  rw [tSymmExtPolynomial_def, extPolynomial_def, tSymmRealPoly_two, oddRealPoly_eq_iff]
  exact fun s _ ↦ tSymmExtCoeff_two N s

/-- For `1 ≤ T` and `1 ≤ N`, `tSymmExtPolynomial T N` is normalized in the $T$-symmetric class. -/
theorem isNormalizedTSymmRealPoly_tSymmExtPolynomial {T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N) :
    IsNormalizedTSymmRealPoly T N (tSymmExtPolynomial T N) :=
  ⟨tSymmExtCoeff T N, tSymmExtCoeff_zero hT hN, rfl⟩

/-- The $s$-th coefficient of the $T$-symmetric Koebe function $K^{(T)}(z) = z / (1 - z^T)^{2/T}$
in powers of $z^T$: $\prod_{k=1}^s \frac{2 + T(k - 1)}{T k}$. -/
noncomputable def tSymmKoebeCoeff (T s : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 s, (2 + (T : ℝ) * ((k : ℝ) - 1)) / ((T : ℝ) * (k : ℝ))

/-- Definitional formula for `Papers.arxiv_2208_02054.tSymmKoebeCoeff`. -/
theorem tSymmKoebeCoeff_def (T s : ℕ) :
    tSymmKoebeCoeff T s =
      ∏ k ∈ Finset.Icc 1 s, (2 + (T : ℝ) * ((k : ℝ) - 1)) / ((T : ℝ) * (k : ℝ)) := by
  rfl

/-- At `T = 2`, `tSymmKoebeCoeff 2 s = 1` for every `s`. -/
@[simp]
theorem tSymmKoebeCoeff_two (s : ℕ) : tSymmKoebeCoeff 2 s = 1 := by
  rw [tSymmKoebeCoeff_def]
  refine Finset.prod_eq_one fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hk_ne]
  ring

/-- For all `1 ≤ T` and `1 ≤ N`, `tSymmExtPolynomial T N` is $T$-symmetric schlicht and is the
unique minimizer of `tSymmEvalAtRoot T` on `IsTSymmSchlichtPoly T N`. -/
def TSymmExtremalConjecture : Prop :=
  ∀ T N : ℕ, 1 ≤ T → 1 ≤ N →
    IsTSymmSchlichtPoly T N (tSymmExtPolynomial T N) ∧
      IsLeast (tSymmEvalAtRoot T '' {F : ℝ[X] | IsTSymmSchlichtPoly T N F})
        (tSymmEvalAtRoot T (tSymmExtPolynomial T N)) ∧
      ∀ F : ℝ[X], IsTSymmSchlichtPoly T N F →
        tSymmEvalAtRoot T F = tSymmEvalAtRoot T (tSymmExtPolynomial T N) →
          F = tSymmExtPolynomial T N

/-- Definitional formula for `Papers.arxiv_2208_02054.TSymmExtremalConjecture`. -/
theorem tSymmExtremalConjecture_def :
    TSymmExtremalConjecture =
      (∀ T N : ℕ, 1 ≤ T → 1 ≤ N →
        IsTSymmSchlichtPoly T N (tSymmExtPolynomial T N) ∧
          IsLeast (tSymmEvalAtRoot T '' {F : ℝ[X] | IsTSymmSchlichtPoly T N F})
            (tSymmEvalAtRoot T (tSymmExtPolynomial T N)) ∧
          ∀ F : ℝ[X], IsTSymmSchlichtPoly T N F →
            tSymmEvalAtRoot T F = tSymmEvalAtRoot T (tSymmExtPolynomial T N) →
              F = tSymmExtPolynomial T N) := by
  rfl

/-- Unconditional verification of the `T = 2` case of `TSymmExtremalConjecture`. -/
theorem tSymmExtremalConjecture_at_two {N : ℕ} (hN : 1 ≤ N) :
    IsTSymmSchlichtPoly 2 N (tSymmExtPolynomial 2 N) ∧
      IsLeast (tSymmEvalAtRoot 2 '' {F : ℝ[X] | IsTSymmSchlichtPoly 2 N F})
        (tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 N)) ∧
      ∀ F : ℝ[X], IsTSymmSchlichtPoly 2 N F →
        tSymmEvalAtRoot 2 F = tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 N) →
          F = tSymmExtPolynomial 2 N := by
  rw [tSymmExtPolynomial_two, isTSymmSchlichtPoly_two_iff]
  refine ⟨isOddSchlichtPoly_extPolynomial hN, ?_, ?_⟩
  · refine ⟨⟨extPolynomial N, isTSymmSchlichtPoly_two_iff.mpr (isOddSchlichtPoly_extPolynomial hN),
        rfl⟩, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    have hF' : IsOddSchlichtPoly N F := isTSymmSchlichtPoly_two_iff.mp hF
    rw [tSymmEvalAtRoot_two (isOddSchlichtPoly_iff.mp hF').1,
      tSymmEvalAtRoot_two (isNormalizedOddRealPoly_extPolynomial hN),
      imagEvalAtI_extPolynomial hN, abs_of_pos (extremalValue_pos hN)]
    have hle := extremalValue_le_imagEvalAtI_of_isOddSchlichtPoly hF'
    have hpos : 0 < imagEvalAtI F := lt_of_lt_of_le (extremalValue_pos hN) hle
    rwa [abs_of_pos hpos]
  · intro F hF heq
    have hF' : IsOddSchlichtPoly N F := isTSymmSchlichtPoly_two_iff.mp hF
    rw [tSymmEvalAtRoot_two (isOddSchlichtPoly_iff.mp hF').1,
      tSymmEvalAtRoot_two (isNormalizedOddRealPoly_extPolynomial hN),
      imagEvalAtI_extPolynomial hN, abs_of_pos (extremalValue_pos hN)] at heq
    have hle := extremalValue_le_imagEvalAtI_of_isOddSchlichtPoly hF'
    have hpos : 0 < imagEvalAtI F := lt_of_lt_of_le (extremalValue_pos hN) hle
    rw [abs_of_pos hpos] at heq
    exact (isOddSchlichtPoly_eq_iff hN hF').mpr heq

/-- Asymptotic convergence as `N → ∞` of `tSymmExtCoeff T N s` to the $T$-symmetric Koebe
coefficient `tSymmKoebeCoeff T s` and of $\lvert F^{(0)}_N(e^{i\pi/T})\rvert$ to $4^{-1/T}$. -/
def TSymmAsymptoticProblem : Prop :=
  (∀ T s : ℕ, 1 ≤ T →
    Filter.Tendsto (fun N : ℕ ↦ tSymmExtCoeff T N s) Filter.atTop (𝓝 (tSymmKoebeCoeff T s))) ∧
  (∀ T : ℕ, 1 ≤ T →
    Filter.Tendsto (fun N : ℕ ↦ tSymmEvalAtRoot T (tSymmExtPolynomial T N)) Filter.atTop
      (𝓝 ((4 : ℝ) ^ (-(1 : ℝ) / (T : ℝ)))))

/-- Definitional formula for `Papers.arxiv_2208_02054.TSymmAsymptoticProblem`. -/
theorem tSymmAsymptoticProblem_def :
    TSymmAsymptoticProblem =
      ((∀ T s : ℕ, 1 ≤ T →
        Filter.Tendsto (fun N : ℕ ↦ tSymmExtCoeff T N s) Filter.atTop
          (𝓝 (tSymmKoebeCoeff T s))) ∧
      (∀ T : ℕ, 1 ≤ T →
        Filter.Tendsto (fun N : ℕ ↦ tSymmEvalAtRoot T (tSymmExtPolynomial T N)) Filter.atTop
          (𝓝 ((4 : ℝ) ^ (-(1 : ℝ) / (T : ℝ)))))) := by
  rfl

/-- For all `1 ≤ T` and `1 ≤ N`, the image of `Metric.ball 0 1` under any `F` with
`IsTSymmSchlichtPoly T N F` contains an open disc about `0` of radius
`tSymmEvalAtRoot T (tSymmExtPolynomial T N)`, and this value is sharp (attained on the class). -/
def TSymmKoebeRadiusConjecture : Prop :=
  ∀ T N : ℕ, 1 ≤ T → 1 ≤ N →
    (∀ F : ℝ[X], IsTSymmSchlichtPoly T N F →
      tSymmEvalAtRoot T (tSymmExtPolynomial T N) ≤
        Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
          Metric.ball 0 1)) ∧
    Complex.koebeRadius
        ((fun z : ℂ ↦ ((tSymmExtPolynomial T N).map (algebraMap ℝ ℂ)).eval z) ''
          Metric.ball 0 1) =
      tSymmEvalAtRoot T (tSymmExtPolynomial T N)

/-- Definitional formula for `Papers.arxiv_2208_02054.TSymmKoebeRadiusConjecture`. -/
theorem tSymmKoebeRadiusConjecture_def :
    TSymmKoebeRadiusConjecture =
      (∀ T N : ℕ, 1 ≤ T → 1 ≤ N →
        (∀ F : ℝ[X], IsTSymmSchlichtPoly T N F →
          tSymmEvalAtRoot T (tSymmExtPolynomial T N) ≤
            Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
              Metric.ball 0 1)) ∧
        Complex.koebeRadius
            ((fun z : ℂ ↦ ((tSymmExtPolynomial T N).map (algebraMap ℝ ℂ)).eval z) ''
              Metric.ball 0 1) =
          tSymmEvalAtRoot T (tSymmExtPolynomial T N)) := by
  rfl

/-! ### 3. Unconditional asymptotics as `N → ∞` -/

private lemma tendsto_finset_prod_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (L i))) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ i ∈ s, f i N) Filter.atTop (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sin_mul_div_atTop (a : ℝ) (T : ℕ) (hT : 1 ≤ T) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((T : ℝ) * (N : ℝ) + 2) *
        Real.sin (Real.pi * a / ((T : ℝ) * (N : ℝ) + 2)))
      Filter.atTop (𝓝 (Real.pi * a)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hden_top : Filter.Tendsto (fun N : ℕ ↦ (T : ℝ) * (N : ℝ) + 2)
      Filter.atTop Filter.atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hT_pos).atTop_add tendsto_const_nhds
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have h_arg_0 : Filter.Tendsto (fun N : ℕ ↦ Real.pi * a / ((T : ℝ) * (N : ℝ) + 2))
        Filter.atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hden_top, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with N _
      have hden_pos : (0 : ℝ) < (T : ℝ) * (N : ℝ) + 2 := by positivity
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero ha0) hden_pos.ne'
    have hsl : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have h := (Real.hasDerivAt_sin 0).tendsto_slope
      rw [Real.cos_zero] at h
      refine h.congr fun x ↦ ?_
      rw [slope_def_field, sub_zero, Real.sin_zero, sub_zero]
    have hcomp : Filter.Tendsto
        (fun N : ℕ ↦ Real.sin (Real.pi * a / ((T : ℝ) * (N : ℝ) + 2)) /
          (Real.pi * a / ((T : ℝ) * (N : ℝ) + 2))) Filter.atTop (𝓝 1) :=
      hsl.comp h_arg_0
    have hmul := (tendsto_const_nhds (x := Real.pi * a)).mul hcomp
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    have hden_ne : (T : ℝ) * (N : ℝ) + 2 ≠ 0 := by positivity
    have hpa_ne : Real.pi * a ≠ 0 := mul_ne_zero Real.pi_ne_zero ha0
    field_simp [hden_ne, hpa_ne]

private lemma tendsto_tSymm_cheb_ratio {T s : ℕ} (hT : 1 ≤ T) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (Polynomial.Chebyshev.U ℝ (T * (N - s) : ℤ)).derivative.eval
          (Real.cos (Real.pi / ((T : ℝ) * (N : ℝ) + 2))) /
        (Polynomial.Chebyshev.U ℝ (T * N : ℤ)).derivative.eval
          (Real.cos (Real.pi / ((T : ℝ) * (N : ℝ) + 2))))
      Filter.atTop (𝓝 1) := by
  let α : ℕ → ℝ := fun N ↦ Real.pi / ((T : ℝ) * (N : ℝ) + 2)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hden_top : Filter.Tendsto (fun N : ℕ ↦ (T : ℝ) * (N : ℝ) + 2)
      Filter.atTop Filter.atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hT_pos).atTop_add tendsto_const_nhds
  have hnum_lim : Filter.Tendsto
      (fun N : ℕ ↦
        (((T * (N - s) : ℕ) : ℝ) + 2) * Real.sin (((T * (N - s) : ℕ) : ℝ) * α N) -
          ((T * (N - s) : ℕ) : ℝ) * Real.sin ((((T * (N - s) : ℕ) : ℝ) + 2) * α N))
      Filter.atTop (𝓝 (2 * Real.pi)) := by
    have hev : ∀ᶠ N in Filter.atTop,
        (((T * (N - s) : ℕ) : ℝ) + 2) * Real.sin (((T * (N - s) : ℕ) : ℝ) * α N) -
          ((T * (N - s) : ℕ) : ℝ) * Real.sin ((((T * (N - s) : ℕ) : ℝ) + 2) * α N) =
        (((T : ℝ) * (N : ℝ) + 2) *
            Real.sin (Real.pi * ((T : ℝ) * (s : ℝ) + 2) / ((T : ℝ) * (N : ℝ) + 2)) -
          (T : ℝ) * (s : ℝ) *
            Real.sin (Real.pi * ((T : ℝ) * (s : ℝ) + 2) / ((T : ℝ) * (N : ℝ) + 2))) -
          ((T : ℝ) * (N : ℝ) + 2) *
            Real.sin (Real.pi * ((T : ℝ) * (s : ℝ)) / ((T : ℝ) * (N : ℝ) + 2)) +
          ((T : ℝ) * (s : ℝ) + 2) *
            Real.sin (Real.pi * ((T : ℝ) * (s : ℝ)) / ((T : ℝ) * (N : ℝ) + 2)) := by
      filter_upwards [Filter.eventually_ge_atTop s] with N hNs
      have hcast : ((T * (N - s) : ℕ) : ℝ) = (T : ℝ) * (N : ℝ) - (T : ℝ) * (s : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hNs]
        ring
      have hden_ne : (T : ℝ) * (N : ℝ) + 2 ≠ 0 := by positivity
      have harg1 : ((T * (N - s) : ℕ) : ℝ) * α N =
          Real.pi - Real.pi * ((T : ℝ) * (s : ℝ) + 2) / ((T : ℝ) * (N : ℝ) + 2) := by
        rw [hcast]; dsimp [α]; field_simp [hden_ne]; ring
      have harg2 : (((T * (N - s) : ℕ) : ℝ) + 2) * α N =
          Real.pi - Real.pi * ((T : ℝ) * (s : ℝ)) / ((T : ℝ) * (N : ℝ) + 2) := by
        rw [hcast]; dsimp [α]; field_simp [hden_ne]; ring
      rw [harg1, harg2, Real.sin_pi_sub, Real.sin_pi_sub, hcast]
      ring
    have h1 := tendsto_sin_mul_div_atTop ((T : ℝ) * (s : ℝ) + 2) T hT
    have h2 := tendsto_sin_mul_div_atTop ((T : ℝ) * (s : ℝ)) T hT
    have h3 : Filter.Tendsto (fun N : ℕ ↦
        (T : ℝ) * (s : ℝ) *
          Real.sin (Real.pi * ((T : ℝ) * (s : ℝ) + 2) / ((T : ℝ) * (N : ℝ) + 2)))
        Filter.atTop (𝓝 ((T : ℝ) * (s : ℝ) * Real.sin 0)) := by
      refine tendsto_const_nhds.mul (Real.continuous_sin.continuousAt.tendsto.comp ?_)
      simpa using tendsto_const_nhds.div_atTop hden_top
    have h4 : Filter.Tendsto (fun N : ℕ ↦
        ((T : ℝ) * (s : ℝ) + 2) *
          Real.sin (Real.pi * ((T : ℝ) * (s : ℝ)) / ((T : ℝ) * (N : ℝ) + 2)))
        Filter.atTop (𝓝 (((T : ℝ) * (s : ℝ) + 2) * Real.sin 0)) := by
      refine tendsto_const_nhds.mul (Real.continuous_sin.continuousAt.tendsto.comp ?_)
      simpa using tendsto_const_nhds.div_atTop hden_top
    simp only [Real.sin_zero, mul_zero] at h3 h4
    have hcomb := ((h1.sub h3).sub h2).add h4
    rw [show Real.pi * ((T : ℝ) * (s : ℝ) + 2) - 0 - Real.pi * ((T : ℝ) * (s : ℝ)) + 0 =
      2 * Real.pi by ring] at hcomb
    exact hcomb.congr' (hev.mono fun _ h ↦ h.symm)
  have hden_lim : Filter.Tendsto
      (fun N : ℕ ↦
        (((T * N : ℕ) : ℝ) + 2) * Real.sin (((T * N : ℕ) : ℝ) * α N) -
          ((T * N : ℕ) : ℝ) * Real.sin ((((T * N : ℕ) : ℝ) + 2) * α N))
      Filter.atTop (𝓝 (2 * Real.pi)) := by
    have hev : ∀ᶠ N in Filter.atTop,
        (((T * N : ℕ) : ℝ) + 2) * Real.sin (((T * N : ℕ) : ℝ) * α N) -
          ((T * N : ℕ) : ℝ) * Real.sin ((((T * N : ℕ) : ℝ) + 2) * α N) =
        ((T : ℝ) * (N : ℝ) + 2) * Real.sin (2 * Real.pi / ((T : ℝ) * (N : ℝ) + 2)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N _
      have hcast : ((T * N : ℕ) : ℝ) = (T : ℝ) * (N : ℝ) := by push_cast; ring
      have hden_ne : (T : ℝ) * (N : ℝ) + 2 ≠ 0 := by positivity
      have harg1 : ((T * N : ℕ) : ℝ) * α N =
          Real.pi - 2 * Real.pi / ((T : ℝ) * (N : ℝ) + 2) := by
        rw [hcast]; dsimp [α]; field_simp [hden_ne]; ring
      have harg2 : (((T * N : ℕ) : ℝ) + 2) * α N = Real.pi := by
        rw [hcast]; dsimp [α]; field_simp [hden_ne]
      rw [harg1, harg2, Real.sin_pi_sub, Real.sin_pi, hcast]
      ring
    have h1 := tendsto_sin_mul_div_atTop 2 T hT
    rw [mul_comm Real.pi 2] at h1
    exact h1.congr' (hev.mono fun _ h ↦ h.symm)
  have hdiv := hnum_lim.div hden_lim (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max s 1)] with N hN
  have hsinα : Real.sin (α N) ≠ 0 := sin_pi_div_T_mul_add_two_pos.ne'
  have h1 := Polynomial.Chebyshev.derivative_U_natCast_eval_cos hsinα (T * (N - s))
  have h2 := Polynomial.Chebyshev.derivative_U_natCast_eval_cos hsinα (T * N)
  have he1 : ((T * (N - s) : ℕ) : ℤ) = (T : ℤ) * ((N : ℤ) - (s : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_trans (le_max_left s 1) hN)]
  have he2 : ((T * N : ℕ) : ℤ) = (T : ℤ) * (N : ℤ) := by rw [Nat.cast_mul]
  rw [he1] at h1
  rw [he2] at h2
  simp only [Pi.div_apply]
  change _ = (Polynomial.Chebyshev.U ℝ ((T : ℤ) * ((N : ℤ) - (s : ℤ)))).derivative.eval
      (Real.cos (α N)) /
    (Polynomial.Chebyshev.U ℝ ((T : ℤ) * (N : ℤ))).derivative.eval (Real.cos (α N))
  rw [h1, h2, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero (pow_ne_zero 3 hsinα))]

/-- For every `1 ≤ T` and `s : ℕ`, `tSymmExtCoeff T N s` converges to the $T$-symmetric Koebe
coefficient `tSymmKoebeCoeff T s` as `N → ∞`. -/
theorem tendsto_tSymmExtCoeff {T : ℕ} (hT : 1 ≤ T) (s : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ tSymmExtCoeff T N s) Filter.atTop (𝓝 (tSymmKoebeCoeff T s)) := by
  have hrat := tendsto_tSymm_cheb_ratio (T := T) (s := s) hT
  have hprod : Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 1 s,
        Real.sin (Real.pi * (2 + (T : ℝ) * ((k : ℝ) - 1)) / ((T : ℝ) * (N : ℝ) + 2)) /
          Real.sin (Real.pi * (T : ℝ) * (k : ℝ) / ((T : ℝ) * (N : ℝ) + 2)))
      Filter.atTop (𝓝 (tSymmKoebeCoeff T s)) := by
    rw [tSymmKoebeCoeff_def]
    refine tendsto_finset_prod_atTop (Finset.Icc 1 s) _ _ fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hnum := tendsto_sin_mul_div_atTop (2 + (T : ℝ) * ((k : ℝ) - 1)) T hT
    have hden := tendsto_sin_mul_div_atTop ((T : ℝ) * (k : ℝ)) T hT
    have hpi_den_ne : Real.pi * ((T : ℝ) * (k : ℝ)) ≠ 0 := by positivity
    have hq := hnum.div hden hpi_den_ne
    have hlim_eq : Real.pi * (2 + (T : ℝ) * ((k : ℝ) - 1)) / (Real.pi * ((T : ℝ) * (k : ℝ))) =
        (2 + (T : ℝ) * ((k : ℝ) - 1)) / ((T : ℝ) * (k : ℝ)) := by
      field_simp [Real.pi_ne_zero]
    rw [hlim_eq] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    have hden_pos : (0 : ℝ) < (T : ℝ) * (N : ℝ) + 2 := by positivity
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ hden_pos.ne']
    ring_nf
  have hfull := hrat.mul hprod
  rw [one_mul] at hfull
  refine hfull.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (s + 1)] with N hN
  rw [tSymmExtCoeff_def, ite_eq_left (by omega)]

/-- For every fixed `s : ℕ`, `extCoeff N s → 1` as `N → ∞`. -/
theorem tendsto_extCoeff (s : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ extCoeff N s) Filter.atTop (𝓝 1) := by
  simpa only [tSymmExtCoeff_two, tSymmKoebeCoeff_two] using
    tendsto_tSymmExtCoeff (T := 2) (by omega) s

/-- As `N → ∞`, `extremalValue N = 1 / (2 * cos^2 (π / (2N + 2))) → 1 / 2`. -/
theorem tendsto_extremalValue :
    Filter.Tendsto extremalValue Filter.atTop (𝓝 (1 / 2)) := by
  have hden_top : Filter.Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 2) Filter.atTop Filter.atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two).atTop_add
      tendsto_const_nhds
  have harg : Filter.Tendsto (fun N : ℕ ↦ Real.pi / (2 * (N : ℝ) + 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_top
  have hcos : Filter.Tendsto (fun N : ℕ ↦ Real.cos (Real.pi / (2 * (N : ℝ) + 2)))
      Filter.atTop (𝓝 1) := by
    have h := Real.continuous_cos.continuousAt.tendsto.comp harg
    rw [Real.cos_zero] at h
    exact h
  have hdenom : Filter.Tendsto (fun N : ℕ ↦ 2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)
      Filter.atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hcos.pow 2)
  have hquot := (tendsto_const_nhds (x := (1 : ℝ))).div hdenom two_ne_zero
  exact hquot.congr fun N ↦ (extremalValue_def N).symm

/-- At `T = 1` and `1 ≤ N`, `tSymmEvalAtRoot 1 (tSymmExtPolynomial 1 N)` equals
`1 / (4 * cos^2 (π / (N + 2)))`. -/
theorem tSymmEvalAtRoot_one_tSymmExtPolynomial {N : ℕ} (hN : 1 ≤ N) :
    tSymmEvalAtRoot 1 (tSymmExtPolynomial 1 N) =
      1 / (4 * Real.cos (Real.pi / ((N : ℝ) + 2)) ^ 2) := by
  let α : ℝ := Real.pi / ((N : ℝ) + 2)
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt : α < Real.pi / 2 := by
    dsimp [α]
    rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hexp : Complex.exp ((Real.pi / ((1 : ℕ) : ℝ) : ℂ) * Complex.I) = -1 := by
    simp [Complex.exp_pi_mul_I]
  have heval : ((tSymmExtPolynomial 1 N).map (algebraMap ℝ ℂ)).eval (-1) =
      ((-∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * tSymmExtCoeff 1 N s : ℝ) : ℂ) := by
    rw [tSymmExtPolynomial_def, tSymmRealPoly_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.coe_algebraMap, one_mul, pow_succ, mul_neg, mul_one]
    ring
  rw [tSymmEvalAtRoot_def, hexp, heval, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  let D : ℝ := (Polynomial.Chebyshev.U ℝ (N : ℤ)).derivative.eval (Real.cos α)
  have hD_pos : 0 < D := by
    simpa [D, α] using derivative_U_T_mul_eval_cos_pos (T := 1) (N := N) le_rfl hN
  have hD_eq : D = ((N : ℝ) + 2) * Real.cos α / Real.sin α ^ 2 := by
    dsimp [D]
    rw [Polynomial.Chebyshev.derivative_U_natCast_eval_cos hsinα_pos.ne' N]
    have harg1 : (N : ℝ) * α = Real.pi - 2 * α := by dsimp [α]; field_simp [hN2]; ring
    have harg2 : ((N : ℝ) + 2) * α = Real.pi := by dsimp [α]; field_simp [hN2]
    rw [harg1, harg2, Real.sin_pi_sub, Real.sin_pi, Real.sin_two_mul, mul_zero, sub_zero]
    field_simp [hsinα_pos.ne']
  let A : ℕ → ℝ := fun s ↦
    2 * Real.cos α + ((N : ℝ) - (s : ℝ)) * Real.cos ((2 * (s : ℝ) + 1) * α) -
      ((N : ℝ) - (s : ℝ) + 2) * Real.cos ((2 * (s : ℝ) + 3) * α)
  have hterm : ∀ s ∈ Finset.range N,
      4 * Real.sin α ^ 4 * D * tSymmExtCoeff 1 N s = A s := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [tSymmExtCoeff_one hs]
    change 4 * Real.sin α ^ 4 * D *
        ((Polynomial.Chebyshev.U ℝ ((N - s : ℕ) : ℤ)).derivative.eval (Real.cos α) / D *
          (Polynomial.Chebyshev.U ℝ (s : ℤ)).eval (Real.cos α)) = A s
    rw [Polynomial.Chebyshev.derivative_U_natCast_eval_cos hsinα_pos.ne' (N - s)]
    have hU : (Polynomial.Chebyshev.U ℝ (s : ℤ)).eval (Real.cos α) =
        Real.sin (((s : ℝ) + 1) * α) / Real.sin α := by
      have h := Polynomial.Chebyshev.U_real_cos α (s : ℤ)
      rw [Int.cast_natCast] at h
      exact eq_div_of_mul_eq hsinα_pos.ne' h
    have hNs : ((N - s : ℕ) : ℝ) = (N : ℝ) - (s : ℝ) := by
      rw [Nat.cast_sub hs.le]
    have harg1 : ((N - s : ℕ) : ℝ) * α = Real.pi - ((s : ℝ) + 2) * α := by
      rw [hNs]; dsimp [α]; field_simp [hN2]; ring
    have harg2 : (((N - s : ℕ) : ℝ) + 2) * α = Real.pi - (s : ℝ) * α := by
      rw [hNs]; dsimp [α]; field_simp [hN2]; ring
    rw [hU, harg1, harg2, Real.sin_pi_sub, Real.sin_pi_sub, hNs]
    have hsin_prod : ∀ u v : ℝ,
        2 * Real.sin u * Real.sin v = Real.cos (u - v) - Real.cos (u + v) :=
      fun u v ↦ by rw [Real.cos_sub, Real.cos_add]; ring
    have hsp1 := hsin_prod (((s : ℝ) + 2) * α) (((s : ℝ) + 1) * α)
    have hsp2 := hsin_prod ((s : ℝ) * α) (((s : ℝ) + 1) * α)
    rw [show ((s : ℝ) + 2) * α - ((s : ℝ) + 1) * α = α by ring,
      show ((s : ℝ) + 2) * α + ((s : ℝ) + 1) * α = (2 * (s : ℝ) + 3) * α by ring] at hsp1
    rw [show (s : ℝ) * α - ((s : ℝ) + 1) * α = -α by ring, Real.cos_neg,
      show (s : ℝ) * α + ((s : ℝ) + 1) * α = (2 * (s : ℝ) + 1) * α by ring] at hsp2
    have hclear : 4 * Real.sin α ^ 4 * D *
        (((((N : ℝ) - (s : ℝ) + 2) * Real.sin (((s : ℝ) + 2) * α) -
            ((N : ℝ) - (s : ℝ)) * Real.sin ((s : ℝ) * α)) / (2 * Real.sin α ^ 3)) / D *
          (Real.sin (((s : ℝ) + 1) * α) / Real.sin α)) =
        ((N : ℝ) - (s : ℝ) + 2) *
            (2 * Real.sin (((s : ℝ) + 2) * α) * Real.sin (((s : ℝ) + 1) * α)) -
          ((N : ℝ) - (s : ℝ)) *
            (2 * Real.sin ((s : ℝ) * α) * Real.sin (((s : ℝ) + 1) * α)) := by
      field_simp [hD_pos.ne', hsinα_pos.ne']
      ring
    rw [hclear, hsp1, hsp2]
    dsimp [A]
    ring
  have hcos_sum_even :
      2 * ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * Real.cos ((2 * (s : ℝ) + 2) * α) =
        1 + (-1 : ℝ) ^ N - 2 * (-1 : ℝ) ^ N * Real.cos (2 * α) := by
    let g : ℕ → ℝ := fun s ↦ (-1 : ℝ) ^ s * Real.cos ((2 * (s : ℝ) + 1) * α)
    have hdiff : ∀ s : ℕ, 2 * Real.cos α * ((-1 : ℝ) ^ s * Real.cos ((2 * (s : ℝ) + 2) * α)) =
        g s - g (s + 1) := fun s ↦ by
      have hc := Real.two_mul_cos_mul_cos ((2 * (s : ℝ) + 2) * α) α
      rw [show (2 * (s : ℝ) + 2) * α - α = (2 * (s : ℝ) + 1) * α by ring,
        show (2 * (s : ℝ) + 2) * α + α = (2 * (s : ℝ) + 3) * α by ring] at hc
      dsimp [g]
      push_cast
      rw [pow_succ, show (2 * ((s : ℝ) + 1) + 1) * α = (2 * (s : ℝ) + 3) * α by ring]
      linear_combination (-1 : ℝ) ^ s * hc
    have htele : 2 * Real.cos α *
        ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * Real.cos ((2 * (s : ℝ) + 2) * α) = g 0 - g N := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ ↦ hdiff s,
        Finset.sum_range_sub' g N]
    have hN_arg : (2 * (N : ℝ) + 1) * α = 2 * Real.pi - 3 * α := by
      dsimp [α]; field_simp [hN2]; ring
    have hcos3 : Real.cos (3 * α) = Real.cos α * (2 * Real.cos (2 * α) - 1) := by
      have hc := Real.two_mul_cos_mul_cos (2 * α) α
      rw [show 2 * α - α = α by ring, show 2 * α + α = 3 * α by ring] at hc
      linarith
    have hg0 : g 0 = Real.cos α := by simp [g]
    have hgN : g N = (-1 : ℝ) ^ N * (Real.cos α * (2 * Real.cos (2 * α) - 1)) := by
      dsimp [g]
      rw [hN_arg, Real.cos_two_pi_sub, hcos3]
    rw [hg0, hgN] at htele
    have hmul_eq : Real.cos α *
        (2 * ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * Real.cos ((2 * (s : ℝ) + 2) * α)) =
        Real.cos α * (1 + (-1 : ℝ) ^ N - 2 * (-1 : ℝ) ^ N * Real.cos (2 * α)) := by
      linarith
    exact mul_left_cancel₀ hcosα_pos.ne' hmul_eq
  let h0 : ℕ → ℝ := fun s ↦ (-1 : ℝ) ^ s
  let h1 : ℕ → ℝ := fun s ↦ (-1 : ℝ) ^ s *
    (((N : ℝ) - (s : ℝ)) * Real.cos (2 * (s : ℝ) * α) -
      ((N : ℝ) - (s : ℝ) + 3) * Real.cos ((2 * (s : ℝ) + 2) * α))
  have hsum_alt : ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * (2 + 2 * Real.cos (2 * α)) =
      (1 - (-1 : ℝ) ^ N) * (1 + Real.cos (2 * α)) := by
    have hdiff0 : ∀ s : ℕ, (-1 : ℝ) ^ s * (2 + 2 * Real.cos (2 * α)) =
        (1 + Real.cos (2 * α)) * (h0 s - h0 (s + 1)) := fun s ↦ by
      dsimp [h0]; rw [pow_succ]; ring
    rw [Finset.sum_congr rfl fun s _ ↦ hdiff0 s, ← Finset.mul_sum, Finset.sum_range_sub' h0 N]
    dsimp [h0]
    rw [pow_zero]
    ring
  have hsum_h1 : ∑ s ∈ Finset.range N, (h1 s - h1 (s + 1)) =
      (N : ℝ) - ((N : ℝ) + 3) * Real.cos (2 * α) + 3 * (-1 : ℝ) ^ N * Real.cos (2 * α) := by
    rw [Finset.sum_range_sub' h1 N]
    have hN_arg : (2 * (N : ℝ) + 2) * α = 2 * Real.pi - 2 * α := by
      dsimp [α]; field_simp [hN2]; ring
    dsimp [h1]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, sub_zero, zero_add, mul_one,
      pow_zero, one_mul, sub_self]
    rw [hN_arg, Real.cos_two_pi_sub]
    ring
  have hstep : ∀ s : ℕ, 2 * Real.cos α * ((-1 : ℝ) ^ s * A s) =
      (-1 : ℝ) ^ s * (2 + 2 * Real.cos (2 * α)) + (h1 s - h1 (s + 1)) +
        2 * ((-1 : ℝ) ^ s * Real.cos ((2 * (s : ℝ) + 2) * α)) := fun s ↦ by
    have hc1 := Real.two_mul_cos_mul_cos ((2 * (s : ℝ) + 1) * α) α
    have hc2 := Real.two_mul_cos_mul_cos ((2 * (s : ℝ) + 3) * α) α
    rw [show (2 * (s : ℝ) + 1) * α - α = 2 * (s : ℝ) * α by ring,
      show (2 * (s : ℝ) + 1) * α + α = (2 * (s : ℝ) + 2) * α by ring] at hc1
    rw [show (2 * (s : ℝ) + 3) * α - α = (2 * (s : ℝ) + 2) * α by ring,
      show (2 * (s : ℝ) + 3) * α + α = (2 * (s : ℝ) + 4) * α by ring] at hc2
    have hcsq : 4 * Real.cos α ^ 2 = 2 + 2 * Real.cos (2 * α) := by
      rw [Real.cos_two_mul]; ring
    have h1_diff : h1 s - h1 (s + 1) = (-1 : ℝ) ^ s *
        (((N : ℝ) - (s : ℝ)) * Real.cos (2 * (s : ℝ) * α) -
          4 * Real.cos ((2 * (s : ℝ) + 2) * α) -
          ((N : ℝ) - (s : ℝ) + 2) * Real.cos ((2 * (s : ℝ) + 4) * α)) := by
      dsimp [h1]
      push_cast
      rw [pow_succ, show 2 * ((s : ℝ) + 1) * α = (2 * (s : ℝ) + 2) * α by ring,
        show (2 * ((s : ℝ) + 1) + 2) * α = (2 * (s : ℝ) + 4) * α by ring]
      ring
    dsimp [A]
    rw [h1_diff]
    linear_combination (-1 : ℝ) ^ s * hcsq + (-1 : ℝ) ^ s * ((N : ℝ) - (s : ℝ)) * hc1 -
      (-1 : ℝ) ^ s * ((N : ℝ) - (s : ℝ) + 2) * hc2
  have hsum_A : 2 * Real.cos α * ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * A s =
      2 * ((N : ℝ) + 2) * Real.sin α ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ ↦ hstep s, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum_alt, hsum_h1, hcos_sum_even]
    have hsin_sq : 1 - Real.cos (2 * α) = 2 * Real.sin α ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq α]
    linear_combination ((N : ℝ) + 2) * hsin_sq
  have hsum_coeff_eq :
      2 * Real.cos α * (4 * Real.sin α ^ 4 * D) *
          ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * tSymmExtCoeff 1 N s =
        2 * ((N : ℝ) + 2) * Real.sin α ^ 2 := by
    rw [mul_assoc (2 * Real.cos α), Finset.mul_sum]
    have hcon : ∑ s ∈ Finset.range N,
        (4 * Real.sin α ^ 4 * D) * ((-1 : ℝ) ^ s * tSymmExtCoeff 1 N s) =
        ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * A s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← hterm s hs]
      ring
    rwa [hcon]
  have hsum_val :
      ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * tSymmExtCoeff 1 N s =
        1 / (4 * Real.cos α ^ 2) := by
    rw [hD_eq] at hsum_coeff_eq
    have hfac : 2 * ((N : ℝ) + 2) * Real.sin α ^ 2 *
        (4 * Real.cos α ^ 2 * ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * tSymmExtCoeff 1 N s) =
        2 * ((N : ℝ) + 2) * Real.sin α ^ 2 * 1 := by
      have hclear : 2 * Real.cos α *
          (4 * Real.sin α ^ 4 * (((N : ℝ) + 2) * Real.cos α / Real.sin α ^ 2)) =
          2 * ((N : ℝ) + 2) * Real.sin α ^ 2 * (4 * Real.cos α ^ 2) := by
        field_simp [hsinα_pos.ne']
      linear_combination hsum_coeff_eq - hclear *
        (∑ s ∈ Finset.range N, (-1 : ℝ) ^ s * tSymmExtCoeff 1 N s)
    have hnz : 2 * ((N : ℝ) + 2) * Real.sin α ^ 2 ≠ 0 := by positivity
    have h1 := mul_left_cancel₀ hnz hfac
    exact eq_div_of_mul_eq (by positivity) (by linarith)
  rw [hsum_val, abs_of_pos (by positivity)]

/-- Asymptotics of the `T = 1` extremizer value at `e^{i\pi} = -1`, verifying the second
conjunct of `TSymmAsymptoticProblem` at `T = 1`. -/
theorem tendsto_tSymmEvalAtRoot_one :
    Filter.Tendsto (fun N : ℕ ↦ tSymmEvalAtRoot 1 (tSymmExtPolynomial 1 N))
      Filter.atTop (𝓝 ((4 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)))) := by
  have hden_top : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) + 2) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have harg : Filter.Tendsto (fun N : ℕ ↦ Real.pi / ((N : ℝ) + 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_top
  have hcos : Filter.Tendsto (fun N : ℕ ↦ Real.cos (Real.pi / ((N : ℝ) + 2)))
      Filter.atTop (𝓝 1) := by
    have h := Real.continuous_cos.continuousAt.tendsto.comp harg
    rw [Real.cos_zero] at h
    exact h
  have hdenom : Filter.Tendsto (fun N : ℕ ↦ 4 * Real.cos (Real.pi / ((N : ℝ) + 2)) ^ 2)
      Filter.atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (hcos.pow 2)
  have hquot : Filter.Tendsto (fun N : ℕ ↦ 1 / (4 * Real.cos (Real.pi / ((N : ℝ) + 2)) ^ 2))
      Filter.atTop (𝓝 (1 / 4 : ℝ)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hdenom (by norm_num)
  have hpow : ((4 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) = 1 / 4 := by
    rw [show (-(1 : ℝ) / (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_one, one_div]
  rw [hpow]
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (tSymmEvalAtRoot_one_tSymmExtPolynomial hN).symm

/-- Asymptotics of the `T = 2` extremizer value at `e^{i\pi/2} = i`, verifying the second
conjunct of `TSymmAsymptoticProblem` at `T = 2`. -/
theorem tendsto_tSymmEvalAtRoot_two :
    Filter.Tendsto (fun N : ℕ ↦ tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 N))
      Filter.atTop (𝓝 ((4 : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)))) := by
  have hpow : ((4 : ℝ) ^ (-(1 : ℝ) / (2 : ℝ))) = 1 / 2 := by
    rw [neg_div, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hpow]
  refine tendsto_extremalValue.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [tSymmExtPolynomial_two, tSymmEvalAtRoot_two (isNormalizedOddRealPoly_extPolynomial hN),
    imagEvalAtI_extPolynomial hN, abs_of_pos (extremalValue_pos hN)]

end Papers.arxiv_2208_02054

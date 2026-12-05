module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02167.BSplineBiorthogonality
public import Papers.arxiv_2208_02167.L1InvariantProfile
public import Papers.arxiv_2208_02167.TorusPosDef

import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Divided-Difference and Positive-Definite Characterizations of $\ell^1$-Invariant Functions

This module formalizes Section 4 (`main.tex` lines 859–947) of Buhmann--Jäger--Xu
(`arXiv:2208.02167v1`) under standard Lean axioms, establishing:

1. Three genuine-carrier counterexamples documenting imprecise statements in Theorem 4.2 and
   `\label{eq:Fd=}` / Theorem 4.3 (`l1Invariant_L1_not_dividedDiff_counterexample`,
   `fd_literal_zero_mode_even_counterexample`, and `fd_literal_sign_posDef_counterexample`).
2. **Repaired Theorem 4.2a** (`isL1Invariant_continuous_iff_exists_hermiteGenocchi`): for every
   $d \ge 2$, a real-valued function $f : \mathbb{T}^d \to \mathbb{R}$ is continuous and
   $\ell^1$-invariant if and only if $f(\theta) = [\cos\theta_1, \ldots, \cos\theta_d] F$ in the
   Hermite--Genocchi sense (`torusHermiteGenocchi d F θ`, equivalently
   `Lagrange.hermiteGenocchi (d - 1) F (torusCosKnots d θ)`) for some $F \in C^{d-1}(\mathbb{R})$,
   together with the classical `Lagrange.dividedDiff` form on pairwise distinct cosine knots and
   the radial Fourier formula $\mathrm{Re}(\hat{f}_n) = \int_{-1}^1 F^{(d-1)}(u) m_{n,d}(u)\,du$.
3. **Repaired Theorem 4.2b** (`isL1Invariant_and_summable_iff`): for $d \ge 2$, $f$ is continuous,
   $\ell^1$-invariant, and has summable Fourier series if and only if $f$ arises as the
   Hermite--Genocchi divided difference of `l1ProfileExt d a` (which agrees on $[-1, 1]$ with the
   repaired trigonometric series `l1ProfileFun d a`) for a sequence $(a_n)_{n \ge 0}$ satisfying
   $\sum_{n=0}^\infty |a_n| N_d(n) < \infty$, with $a_n = \mathrm{Re}(\hat{f}_n)$.
4. **Theorem 4.3** (`isPosDefOnTorus_iff_l1Profile_of_isL1Invariant`): for $d \ge 2$ and any
   continuous $\ell^1$-invariant $f : \mathbb{T}^d \to \mathbb{R}$ (with no extra summability
   assumption), $f$ is positive definite (`IsPosDefOnTorus f`) if and only if
   $\mathrm{Re}(\hat{f}_n) \ge 0$ for all $n \in \mathbb{N}$, equivalently if and only if $f$ is
   given by `torusHermiteGenocchi d (l1ProfileExt d a)` for a nonnegative sequence $a_n \ge 0$
   with $\sum_{n=0}^\infty a_n N_d(n) < \infty$ and $a_n = \mathrm{Re}(\hat{f}_n)$.
5. **Theorem 4.4** (`isStrictlyPosDefOnTorus_iff_l1Profile_of_isL1Invariant`): for $d \ge 2$ and
   continuous $\ell^1$-invariant $f$, $f$ is strictly positive definite
   (`IsStrictlyPosDefOnTorus f`) if and only if $f$ admits the nonnegative summable profile
   representation above, is positive definite, and for every $n < l$ there exists $m \in \mathbb{N}$
   such that $\mathrm{Re}(\hat{f}_{n + ml}) > 0$ or $\mathrm{Re}(\hat{f}_{(l - n) + ml}) > 0$.
6. **Intended-domain joint non-vacuity** on the product Poisson kernel `poissonProd d r` for all
   $d \ge 2$ and $r \in (0, 1)$ (and concretely $r = 1 / 2$), simultaneously instantiating
   Theorems 4.2, 4.3, and 4.4.

## Main declarations

* `l1Invariant_L1_not_dividedDiff_counterexample`,
  `fd_literal_zero_mode_even_counterexample`,
  `fd_literal_sign_posDef_counterexample`: genuine-carrier counterexamples for Section 4 errata.
* `isL1Invariant_continuous_iff_exists_hermiteGenocchi`,
  `isL1Invariant_and_summable_iff`: repaired Theorem 4.2 (`C(𝕋^d)` and Fourier-summable forms).
* `isPosDefOnTorus_iff_l1Profile_of_isL1Invariant`: Theorem 4.3 ($\ell^1$-invariant PDFs).
* `isStrictlyPosDefOnTorus_iff_l1Profile_of_isL1Invariant`: Theorem 4.4 ($\ell^1$-invariant SPDFs).
* `torusFourierCoeffReal_poissonProd`, `isL1Invariant_poissonProd`,
  `l1FourierCoeff_poissonProd`, `isPosDefOnTorus_poissonProd`,
  `isStrictlyPosDefOnTorus_poissonProd`, `poissonProd_joint_characterizations`,
  `poissonProd_half_joint_witness`: intended-domain joint non-vacuity.

## Source correspondence

* `main.tex` (Section 4, lines 859–947):
  - Theorem 4.2 (`\label{eq:f=divideFd}`, `\label{eq:Fd=}`, lines 862–892):
    `isL1Invariant_continuous_iff_exists_hermiteGenocchi`,
    `isL1Invariant_and_summable_iff`.
  - Theorem 4.3 (lines 898–901):
    `isPosDefOnTorus_iff_l1Profile_of_isL1Invariant`.
  - Theorem 4.4 (lines 913–947):
    `isStrictlyPosDefOnTorus_iff_l1Profile_of_isL1Invariant`.

-/

public section

noncomputable section

open ComplexConjugate Filter Finset MeasureTheory Polynomial Set Topology WithLp
open scoped ComplexOrder ENNReal Nat Real

namespace Papers.arxiv_2208_02167

private local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Genuine-carrier counterexamples for Section 4 source discrepancies -/

private lemma coordinateSimplex_fin_one_eq :
    TauCeti.coordinateSimplex (Fin 1) = {y : Fin 1 → ℝ | y 0 ∈ Set.Icc (0 : ℝ) 1} := by
  ext y
  rw [TauCeti.mem_coordinateSimplex, Fin.sum_univ_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0 0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ by fin_cases i; exact h0, h1⟩⟩

private lemma hermiteGenocchi_one_le_of_differentiableOn {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Set.Icc (-1 : ℝ) 1)) :
    ∃ δ B : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < B ∧
      ∀ x₀ ∈ Set.Ioo (-δ) 0, ∀ x₁ ∈ Set.Ioo 0 δ,
        |Lagrange.dividedDiff ![x₀, x₁] F| ≤ B ∧
          |Lagrange.hermiteGenocchi 1 F ![x₀, x₁]| ≤ B := by
  have hIcc_nhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hdiff0 : DifferentiableAt ℝ F 0 := (hF 0 (by norm_num)).differentiableAt hIcc_nhds
  have hhd := hdiff0.hasDerivAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hhd
  have hbound_nhds := hhd.bound (show (0 : ℝ) < 1 by norm_num)
  rw [Metric.eventually_nhds_iff] at hbound_nhds
  obtain ⟨r, hr_pos, hr_bd⟩ := hbound_nhds
  let δ : ℝ := min (r / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let B : ℝ := |deriv F 0| + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hval_le {x : ℝ} (hx : |x| < δ) : |F x - F 0| ≤ B * |x| := by
    have hxr : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hx ((min_le_left _ _).trans (half_le_self hr_pos.le))
    have h1 := hr_bd hxr
    simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, one_mul] at h1
    have htri : |F x - F 0| ≤ |F x - F 0 - x * deriv F 0| + |x * deriv F 0| := by
      have hdecomp : F x - F 0 = (F x - F 0 - x * deriv F 0) + x * deriv F 0 := by ring
      conv_lhs => rw [hdecomp]
      exact abs_add_le (F x - F 0 - x * deriv F 0) (x * deriv F 0)
    rw [abs_mul] at htri
    dsimp only [B]
    nlinarith [abs_nonneg x, abs_nonneg (deriv F 0)]
  refine ⟨δ, B, hδ_pos, hδ_lt_half, hB_pos, fun x₀ hx₀ x₁ hx₁ ↦ ?_⟩
  have hx₀_abs : |x₀| < δ := abs_lt.mpr ⟨hx₀.1, lt_trans hx₀.2 hδ_pos⟩
  have hx₁_abs : |x₁| < δ := abs_lt.mpr ⟨lt_trans (neg_lt_zero.mpr hδ_pos) hx₁.1, hx₁.2⟩
  have hlt : x₀ < x₁ := lt_trans hx₀.2 hx₁.1
  have hsub_pos : 0 < x₁ - x₀ := sub_pos.mpr hlt
  have hquot_le : |(F x₁ - F x₀) / (x₁ - x₀)| ≤ B := by
    rw [abs_div, abs_of_pos hsub_pos, div_le_iff₀ hsub_pos]
    have htri : |F x₁ - F x₀| ≤ |F x₁ - F 0| + |F x₀ - F 0| := by
      have : F x₁ - F x₀ = (F x₁ - F 0) - (F x₀ - F 0) := by ring
      rw [this]; exact abs_sub _ _
    have habs_sum : |x₁| + |x₀| = x₁ - x₀ := by
      rw [abs_of_pos hx₁.1, abs_of_neg hx₀.2]; ring
    calc |F x₁ - F x₀| ≤ |F x₁ - F 0| + |F x₀ - F 0| := htri
      _ ≤ B * |x₁| + B * |x₀| := add_le_add (hval_le hx₁_abs) (hval_le hx₀_abs)
      _ = B * (x₁ - x₀) := by rw [← mul_add, habs_sum]
  have hdd_eq : Lagrange.dividedDiff ![x₀, x₁] F = (F x₁ - F x₀) / (x₁ - x₀) := by
    rw [Lagrange.dividedDiff_apply, Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne01 : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hne10 : x₁ - x₀ ≠ 0 := hsub_pos.ne'
    field_simp [hne01, hne10]; ring
  refine ⟨by rwa [hdd_eq], ?_⟩
  rw [Lagrange.hermiteGenocchi_apply, Lagrange.simplexAverage_apply, iteratedDeriv_one]
  have hcoord :
      ∫ u in TauCeti.fullSimplex 1, deriv F (Lagrange.simplexBarycenter ![x₀, x₁] u) =
        ∫ y in TauCeti.coordinateSimplex (Fin 1), deriv F (x₀ + y 0 * (x₁ - x₀)) := by
    refine (setIntegral_congr_fun (TauCeti.isClosed_fullSimplex 1).measurableSet fun u _ ↦ ?_).trans
      (TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex 1
        (fun y : Fin 1 → ℝ ↦ deriv F (x₀ + y 0 * (x₁ - x₀)))).symm
    rw [Lagrange.simplexBarycenter_eq_add_sum_sub, Fin.sum_univ_one]
    simp [smul_eq_mul]
  rw [hcoord]
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Set.Icc (0 : ℝ) 1 = TauCeti.coordinateSimplex (Fin 1) := by
    rw [coordinateSimplex_fin_one_eq]; ext y; rfl
  have h1d : ∫ y in TauCeti.coordinateSimplex (Fin 1), deriv F (x₀ + y 0 * (x₁ - x₀)) =
      ∫ t in Set.Icc (0 : ℝ) 1, deriv F (x₀ + t * (x₁ - x₀)) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun t : ℝ ↦ deriv F (x₀ + t * (x₁ - x₀))) (Set.Icc 0 1)]
    rfl
  rw [h1d, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hint : IntervalIntegrable (fun t : ℝ ↦ deriv F (x₀ + t * (x₁ - x₀))) volume 0 1
  · have hmul := intervalIntegral.integral_comp_mul_right
      (f := fun s : ℝ ↦ deriv F (x₀ + s)) (a := 0) (b := 1) hsub_pos.ne'
    have hadd := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ ↦ deriv F y) (a := 0 * (x₁ - x₀)) (b := 1 * (x₁ - x₀)) x₀
    simp only [zero_mul, one_mul, zero_add, smul_eq_mul] at hmul hadd
    have hshift : (fun s : ℝ ↦ deriv F (x₀ + s)) = fun s : ℝ ↦ deriv F (s + x₀) :=
      funext fun s ↦ by rw [add_comm]
    have hint_s : IntervalIntegrable (fun s : ℝ ↦ deriv F (s + x₀)) volume 0 (x₁ - x₀) := by
      rw [← hshift]
      have h1 := hint.comp_mul_right (c := (x₁ - x₀)⁻¹)
      simpa [mul_assoc, inv_mul_cancel₀ hsub_pos.ne'] using h1
    have hint_F : IntervalIntegrable (deriv F) volume x₀ x₁ := by
      have h1 := hint_s.comp_add_right (-x₀)
      simpa [sub_add_cancel] using h1
    have hdiff_on : ∀ y ∈ Set.uIcc x₀ x₁, DifferentiableAt ℝ F y := fun y hy ↦ by
      rw [Set.uIcc_of_le hlt.le] at hy
      have hy1 : -1 < y := by linarith [hy.1, hx₀.1, hδ_lt_half]
      have hy2 : y < 1 := by linarith [hy.2, hx₁.2, hδ_lt_half]
      exact (hF y ⟨hy1.le, hy2.le⟩).differentiableAt (Icc_mem_nhds hy1 hy2)
    rw [hmul, hshift, hadd, sub_add_cancel,
      intervalIntegral.integral_deriv_eq_sub hdiff_on hint_F, inv_mul_eq_div]
    exact hquot_le
  · rw [intervalIntegral.integral_undef hint, abs_zero]
    exact hB_pos.le

/-- **Counterexample to $L^1(\mathbb{T}^d)$ divided-difference representability without
continuity:** `f := torusBSpline 2 0` belongs to $L^1(\mathbb{T}^2)$ and is $\ell^1$-invariant, yet
there is no function `F : ℝ → ℝ` differentiable on `[-1, 1]` whose divided difference or
Hermite--Genocchi integral at `(cos θ₁, cos θ₂)` agrees almost everywhere with `f`. -/
theorem l1Invariant_L1_not_dividedDiff_counterexample :
    Integrable (torusBSpline 2 0) (torusMeasure 2) ∧
    IsL1Invariant (torusBSpline 2 0) ∧
    (¬ ∃ F : ℝ → ℝ, DifferentiableOn ℝ F (Set.Icc (-1 : ℝ) 1) ∧
      torusBSpline 2 0 =ᵐ[torusMeasure 2]
        fun θ : Torus 2 ↦ Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) F) ∧
    (¬ ∃ F : ℝ → ℝ, DifferentiableOn ℝ F (Set.Icc (-1 : ℝ) 1) ∧
      torusBSpline 2 0 =ᵐ[torusMeasure 2]
        fun θ : Torus 2 ↦ Lagrange.hermiteGenocchi 1 F (fun i ↦ cosCircle (θ i))) := by
  have hint : Integrable (torusBSpline 2 0) (torusMeasure 2) :=
    integrable_torusBSpline_all le_rfl 0
  have hinv : IsL1Invariant (torusBSpline 2 0) := isL1Invariant_torusBSpline le_rfl 0
  have hrefute (K : (ℝ → ℝ) → (Fin 2 → ℝ) → ℝ)
      (hK_symm : ∀ F (x : Fin 2 → ℝ), K F (x ∘ Equiv.swap 0 1) = K F x)
      (hK_bd : ∀ F : ℝ → ℝ, DifferentiableOn ℝ F (Set.Icc (-1 : ℝ) 1) →
        ∃ δ B : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < B ∧
          ∀ x₀ ∈ Set.Ioo (-δ) 0, ∀ x₁ ∈ Set.Ioo 0 δ, |K F ![x₀, x₁]| ≤ B) :
      ¬ ∃ F : ℝ → ℝ, DifferentiableOn ℝ F (Set.Icc (-1 : ℝ) 1) ∧
        torusBSpline 2 0 =ᵐ[torusMeasure 2] fun θ : Torus 2 ↦ K F (fun i ↦ cosCircle (θ i)) := by
    rintro ⟨F, hF, hae⟩
    obtain ⟨δ, B, hδ_pos, hδ_half, hB_pos, hbd⟩ := hK_bd F hF
    let η : ℝ := min (δ / 2) (1 / (4 * B))
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by positivity)
    have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hη_le_inv : η ≤ 1 / (4 * B) := min_le_right _ _
    let U : Set (Torus 2) :=
      {θ | cosCircle (θ 1) ∈ Set.Ioo (-η) 0 ∧ cosCircle (θ 0) ∈ Set.Ioo 0 η}
    have hU_open : IsOpen U :=
      (isOpen_Ioo.preimage (continuous_cosCircle.comp (continuous_apply 1))).inter
        (isOpen_Ioo.preimage (continuous_cosCircle.comp (continuous_apply 0)))
    have hU_nonempty : U.Nonempty := by
      have hη_lt_one : η < 1 := lt_trans hη_lt_δ (by linarith)
      let θ₀ : Torus 2 := ![(Real.arccos (η / 2) : AddCircle (2 * Real.pi)),
        (Real.arccos (-(η / 2)) : AddCircle (2 * Real.pi))]
      refine ⟨θ₀, ?_, ?_⟩
      · have hθ1 : θ₀ 1 = (Real.arccos (-(η / 2)) : AddCircle (2 * Real.pi)) := rfl
        rw [hθ1, cosCircle_coe, Real.cos_arccos (by linarith) (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · have hθ0 : θ₀ 0 = (Real.arccos (η / 2) : AddCircle (2 * Real.pi)) := rfl
        rw [hθ0, cosCircle_coe, Real.cos_arccos (by linarith) (by linarith)]
        exact ⟨by linarith, by linarith⟩
    have hU_pos : 0 < torusMeasure 2 U := hU_open.measure_pos (torusMeasure 2) hU_nonempty
    have hdisj : ∀ θ ∈ U, torusBSpline 2 0 θ ≠ K F (fun i ↦ cosCircle (θ i)) := by
      intro θ ⟨h1, h0⟩ heq
      let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hswap :
          ((fun i : Fin 2 ↦ cosCircle (θ i)) ∘ σ) = ![cosCircle (θ 1), cosCircle (θ 0)] := by
        ext i; fin_cases i <;> rfl
      have hlt : cosCircle (θ 1) < cosCircle (θ 0) := lt_trans h1.2 h0.1
      have hspline : torusBSpline 2 0 θ = (cosCircle (θ 0) - cosCircle (θ 1))⁻¹ := by
        rw [torusBSpline_succ, ← peanoBSpline_comp_equiv 1 0 _ σ, hswap, peanoBSpline_one_of_lt hlt]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1.2.le, h0.1, and_self, ↓reduceIte]
      have hdiff_lt : cosCircle (θ 0) - cosCircle (θ 1) < 2 * η := by linarith [h0.2, h1.1]
      have hdiff_pos : 0 < cosCircle (θ 0) - cosCircle (θ 1) := sub_pos.mpr hlt
      have hbig : B < torusBSpline 2 0 θ := by
        rw [hspline]
        have h2η : 2 * η ≤ 1 / (2 * B) := by
          calc 2 * η ≤ 2 * (1 / (4 * B)) := mul_le_mul_of_nonneg_left hη_le_inv zero_le_two
            _ = 1 / (2 * B) := by ring
        have hlt_inv : cosCircle (θ 0) - cosCircle (θ 1) < 1 / (2 * B) :=
          lt_of_lt_of_le hdiff_lt h2η
        have h2B : 2 * B < (cosCircle (θ 0) - cosCircle (θ 1))⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) hdiff_pos]
          simpa [one_div] using hlt_inv
        linarith
      have h1_δ : cosCircle (θ 1) ∈ Set.Ioo (-δ) 0 := ⟨by linarith [h1.1], h1.2⟩
      have h0_δ : cosCircle (θ 0) ∈ Set.Ioo 0 δ := ⟨h0.1, lt_trans h0.2 hη_lt_δ⟩
      have hsmall : |K F (fun i ↦ cosCircle (θ i))| ≤ B := by
        rw [← hK_symm F (fun i ↦ cosCircle (θ i)), hswap]
        exact hbd (cosCircle (θ 1)) h1_δ (cosCircle (θ 0)) h0_δ
      linarith [le_abs_self (K F (fun i ↦ cosCircle (θ i)))]
    have hzero : torusMeasure 2 {θ | ¬(θ ∉ U)} = 0 :=
      ae_iff.mp (hae.mono fun θ hθ hU ↦ hdisj θ hU hθ)
    have hset_eq : {θ : Torus 2 | ¬(θ ∉ U)} = U := by ext θ; simp
    rw [hset_eq] at hzero
    exact hU_pos.ne' hzero
  refine ⟨hint, hinv, ?_, ?_⟩
  · refine hrefute (fun F x ↦ Lagrange.dividedDiff x F)
      (fun F x ↦ Lagrange.dividedDiff_comp_equiv x (Equiv.swap 0 1) F)
      fun F hF ↦ ?_
    obtain ⟨δ, B, hδ, hδ2, hB, hbd⟩ := hermiteGenocchi_one_le_of_differentiableOn hF
    exact ⟨δ, B, hδ, hδ2, hB, fun x₀ hx₀ x₁ hx₁ ↦ (hbd x₀ hx₀ x₁ hx₁).1⟩
  · refine hrefute (fun F x ↦ Lagrange.hermiteGenocchi 1 F x)
      (fun F x ↦ Lagrange.hermiteGenocchi_comp_perm 1 F x (Equiv.swap 0 1))
      fun F hF ↦ ?_
    obtain ⟨δ, B, hδ, hδ2, hB, hbd⟩ := hermiteGenocchi_one_le_of_differentiableOn hF
    exact ⟨δ, B, hδ, hδ2, hB, fun x₀ hx₀ x₁ hx₁ ↦ (hbd x₀ hx₀ x₁ hx₁).2⟩

/-- **Counterexample to an unseparated $n = 0$ sine term in even dimension $d = 2$:**
the constant function `1` on `Torus 2` is continuous, $\ell^1$-invariant, and positive definite,
yet for every `F : ℝ → ℝ` and `a : ℕ → ℝ` whose cosine evaluation has an overall `sin t` factor
multiplying `∑' n, a n * (-sin (n * t))`, one has `F 1 = 0` and `F (-1) = 0`, so the divided
difference at `(0, π)` vanishes and cannot equal `1`. -/
theorem fd_literal_zero_mode_even_counterexample :
    let f : Torus 2 → ℝ := fun _ ↦ 1
    let θ₀ : Torus 2 := ![0, (Real.pi : AddCircle (2 * Real.pi))]
    Continuous f ∧ IsL1Invariant f ∧ IsPosDefOnTorus f ∧
      Function.Injective (fun i : Fin 2 ↦ cosCircle (θ₀ i)) ∧
      ∀ (F : ℝ → ℝ) (a : ℕ → ℝ),
        (∀ t : ℝ,
          F (Real.cos t) =
            2 * (-1 : ℝ) ^ ((2 + 1) / 2) * (Real.sin t) ^ (2 - 1) *
              ∑' n : ℕ, a n * (-Real.sin ((n : ℝ) * t))) →
        F 1 = 0 ∧ F (-1) = 0 ∧
          Lagrange.dividedDiff (fun i ↦ cosCircle (θ₀ i)) F ≠ f θ₀ := by
  intro f θ₀
  have hf_eq : f = l1ShellSum 2 0 := funext fun θ ↦ (l1ShellSum_zero_index 2 θ).symm
  have hcont : Continuous f := continuous_const
  have hinv : IsL1Invariant f := hf_eq ▸ isL1Invariant_l1ShellSum 2 0
  have hpd : IsPosDefOnTorus f := by
    rw [isPosDefOnTorus_iff_forall_fourierCoeff_nonneg hcont]
    intro α
    rw [hf_eq, torusFourierCoeffReal_l1ShellSum]
    split_ifs <;> simp
  have hcos0 : cosCircle (θ₀ 0) = 1 := by simp [θ₀]
  have hcos1 : cosCircle (θ₀ 1) = -1 := by
    have hθ1 : θ₀ 1 = (Real.pi : AddCircle (2 * Real.pi)) := rfl
    rw [hθ1, cosCircle_coe, Real.cos_pi]
  have hinj : Function.Injective (fun i : Fin 2 ↦ cosCircle (θ₀ i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; change cosCircle (θ₀ 0) = cosCircle (θ₀ 1) at hij
      rw [hcos0, hcos1] at hij; norm_num at hij
    · exfalso; change cosCircle (θ₀ 1) = cosCircle (θ₀ 0) at hij
      rw [hcos1, hcos0] at hij; norm_num at hij
    · rfl
  refine ⟨hcont, hinv, hpd, hinj, fun F a hFd ↦ ?_⟩
  have hF1 : F 1 = 0 := by
    have h0 := hFd 0
    simpa [Real.cos_zero, Real.sin_zero] using h0
  have hFm1 : F (-1) = 0 := by
    have hpi := hFd Real.pi
    simpa [Real.cos_pi, Real.sin_pi] using hpi
  refine ⟨hF1, hFm1, ?_⟩
  rw [Lagrange.dividedDiff_apply, Fin.sum_univ_two, hcos0, hcos1, hF1, hFm1]
  simp [f]

/-- **Counterexample to the sign factor `(-1)^⌊(d+1)/2⌋` for positive definiteness at `d = 2`:**
with nonnegative sequence `a_1 = 1`, `a_n = 0` (`n ≠ 1`), using sign `(-1)^⌊(2+1)/2⌋ = -1` produces
`F(u) = 2(1 - u^2) ∈ C^1(ℝ)` and `f = -l1ShellSum 2 1`, which is continuous and $\ell^1$-invariant
yet has `(l1FourierCoeff f 1).re = -1 < 0`, `f 0 = -4`, and is not positive definite. -/
theorem fd_literal_sign_posDef_counterexample :
    let a : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    let F : ℝ → ℝ := fun u ↦ 2 * (1 - u ^ 2)
    let f : Torus 2 → ℝ := fun θ ↦ Lagrange.hermiteGenocchi 1 F (fun i ↦ cosCircle (θ i))
    (∀ n : ℕ, 0 ≤ a n) ∧
    ContDiff ℝ 1 F ∧
    (∀ t : ℝ,
      F (Real.cos t) =
        2 * (-1 : ℝ) ^ ((2 + 1) / 2) * (Real.sin t) ^ (2 - 1) *
          ∑' n : ℕ, a n * (-Real.sin ((n : ℝ) * t))) ∧
    f = -l1ShellSum 2 1 ∧
    Continuous f ∧
    IsL1Invariant f ∧
    (l1FourierCoeff f 1).re = -1 ∧
    f 0 = -4 ∧
    ¬ IsPosDefOnTorus f := by
  intro a F f
  have ha_nn (n : ℕ) : 0 ≤ a n := by dsimp only [a]; split_ifs <;> norm_num
  have hF_cd : ContDiff ℝ 1 F := by dsimp only [F]; fun_prop
  have hFd (t : ℝ) :
      F (Real.cos t) =
        2 * (-1 : ℝ) ^ ((2 + 1) / 2) * (Real.sin t) ^ (2 - 1) *
          ∑' n : ℕ, a n * (-Real.sin ((n : ℝ) * t)) := by
    have htsum : (∑' n : ℕ, a n * (-Real.sin ((n : ℝ) * t))) = -Real.sin t := by
      have hite : (fun n : ℕ ↦ a n * (-Real.sin ((n : ℝ) * t))) =
          fun n : ℕ ↦ if n = 1 then -Real.sin t else 0 := by
        funext n; dsimp only [a]; split_ifs with hn
        · subst hn; simp
        · simp
      rw [hite, tsum_ite_eq]
    rw [htsum]
    have hexp1 : (2 + 1) / 2 = 1 := by decide
    have hexp2 : 2 - 1 = 1 := by decide
    rw [hexp1, hexp2, pow_one, pow_one]
    dsimp only [F]
    linarith [Real.sin_sq_add_cos_sq t]
  have hH21 : ∀ u : ℝ, (HPoly 2 1).eval u = -F u := fun u ↦ by
    have hev : Even 2 := ⟨1, rfl⟩
    simp only [HPoly_def, hev, ↓reduceIte, one_ne_zero, Nat.sub_self, CharP.cast_eq_zero,
      Polynomial.Chebyshev.U_zero, mul_one, show 2 / 2 = 1 by decide, pow_one]
    simp [F]
  have hf_eq : f = -l1ShellSum 2 1 := by
    funext θ
    dsimp only [f]
    rw [Pi.neg_apply, l1ShellSum_eq_hermiteGenocchi_HPoly (m := 1) le_rfl le_rfl θ]
    have hfun : (fun u : ℝ ↦ (HPoly 2 1).eval u) = fun u ↦ (-1 : ℝ) • F u :=
      funext fun u ↦ by rw [hH21 u, neg_one_smul]
    rw [hfun, Lagrange.hermiteGenocchi_const_smul, neg_one_smul, neg_neg]
  have hcont : Continuous f := by
    rw [hf_eq]; exact (continuous_l1ShellSum 2 1).neg
  have hcoeff (α : Fin 2 → ℤ) :
      torusFourierCoeffReal f α = -(torusFourierCoeffReal (l1ShellSum 2 1) α) := by
    rw [hf_eq, torusFourierCoeffReal_def, torusFourierCoeffReal_def, ← integral_neg]
    exact integral_congr_ae (.of_forall fun θ ↦ by simp)
  have hinv : IsL1Invariant f := fun α β h ↦ by
    rw [hcoeff α, hcoeff β, isL1Invariant_l1ShellSum 2 1 α β h]
  have hl1 : (l1FourierCoeff f 1).re = -1 := by
    simp only [l1FourierCoeff_def, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte]
    rw [hcoeff, torusFourierCoeffReal_l1ShellSum, l1Norm_single_zero (by decide) 1]
    simp
  have hf0 : f 0 = -4 := by
    rw [hf_eq, Pi.neg_apply, l1ShellSum_zero_apply, l1SphereCard_two_eq le_rfl]
    norm_num
  have hnot_pd : ¬ IsPosDefOnTorus f := fun hpd ↦ by
    have hnn := (isPosDefOnTorus_iff_forall_fourierCoeff_real_nonneg hcont).mp hpd
      (fun i : Fin 2 ↦ if i.val = 0 then (1 : ℤ) else 0)
    have hre : (torusFourierCoeffReal f (fun i : Fin 2 ↦ if i.val = 0 then (1 : ℤ) else 0)).re =
        (l1FourierCoeff f 1).re := by
      simp [l1FourierCoeff_def]
    linarith [hnn.2, hl1]
  exact ⟨ha_nn, hF_cd, hFd, hf_eq, hcont, hinv, hl1, hf0, hnot_pd⟩

/-! ### 2. Repaired Theorem 4.2: Divided-difference and series characterizations -/

private lemma integral_sub_left_torusMeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Torus d → E) (θ : Torus d) :
    ∫ y, g (θ - y) ∂torusMeasure d = ∫ ψ, g ψ ∂torusMeasure d := by
  have hmp_neg : MeasurePreserving (Neg.neg : Torus d → Torus d)
      (torusMeasure d) (torusMeasure d) :=
    AddMonoidHom.measurePreserving (f := AddEquiv.neg (Torus d) |>.toAddMonoidHom)
      continuous_neg (AddEquiv.neg (Torus d)).surjective (by simp)
  have hneg : ∫ y, g (θ + -y) ∂torusMeasure d = ∫ ψ, g (θ + ψ) ∂torusMeasure d :=
    hmp_neg.integral_comp (MeasurableEquiv.neg (Torus d)).measurableEmbedding (fun ψ ↦ g (θ + ψ))
  simp_rw [sub_eq_add_neg]
  exact hneg.trans (MeasureTheory.integral_add_left_eq_self g θ)

private lemma poissonConv_eq_tsum_l1ShellSum {d : ℕ} (hd : 1 ≤ d) {f : Torus d → ℝ}
    (hf : Continuous f) (hinv : IsL1Invariant f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : Torus d) :
    ∫ y, poissonProd d r y * f (θ - y) ∂torusMeasure d =
      ∑' k : ℕ, r ^ k * (l1FourierCoeff f k).re * l1ShellSum d k θ := by
  obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_abs.comp hf).continuousOn
  let M : ℝ := |f θ₀|
  have hM (ψ : Torus d) : |f ψ| ≤ M := hmax (Set.mem_univ ψ)
  have hsum_card : Summable fun k : ℕ ↦ (l1SphereCard d k : ℝ) * r ^ k := by
    simpa [l1ShellSum_zero_apply] using (hasSum_l1ShellSum_mul_pow d hr0 hr1 0).summable
  have hrew : (fun y : Torus d ↦ poissonProd d r y * f (θ - y)) =
      fun y ↦ ∑' k : ℕ, (l1ShellSum d k y * r ^ k) * f (θ - y) :=
    funext fun y ↦ ((hasSum_l1ShellSum_mul_pow d hr0 hr1 y).mul_right (f (θ - y))).tsum_eq.symm
  rw [hrew]
  have hint_k (k : ℕ) : Integrable
      (fun y : Torus d ↦ (l1ShellSum d k y * r ^ k) * f (θ - y)) (torusMeasure d) :=
    (((continuous_l1ShellSum d k).mul continuous_const).mul
      (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_sum : Summable fun k : ℕ ↦
      ∫ y, ‖(l1ShellSum d k y * r ^ k) * f (θ - y)‖ ∂torusMeasure d := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hsum_card.mul_right M)
    calc ∫ y, ‖(l1ShellSum d k y * r ^ k) * f (θ - y)‖ ∂torusMeasure d
        ≤ ∫ _y, ((l1SphereCard d k : ℝ) * r ^ k) * M ∂torusMeasure d :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun y ↦ by
              dsimp only
              rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (pow_nonneg hr0 k)]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_l1ShellSum_le d k y)
                (pow_nonneg hr0 k)) (hM (θ - y)) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 k)))
      _ = ((l1SphereCard d k : ℝ) * r ^ k) * M := by simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_k hnorm_sum]
  refine tsum_congr fun k ↦ ?_
  have hterm : ∫ y, (l1ShellSum d k y * r ^ k) * f (θ - y) ∂torusMeasure d =
      r ^ k * ∫ ψ, f ψ * l1ShellSum d k (θ - ψ) ∂torusMeasure d := by
    have h1 : (fun y : Torus d ↦ (l1ShellSum d k y * r ^ k) * f (θ - y)) =
        fun y ↦ r ^ k * (f (θ - y) * l1ShellSum d k (θ - (θ - y))) :=
      funext fun y ↦ by rw [sub_sub_cancel]; ring
    rw [h1, integral_const_mul,
      integral_sub_left_torusMeasure (fun ψ ↦ f ψ * l1ShellSum d k (θ - ψ)) θ]
  rw [hterm]
  have hshell_conv : ∫ ψ, f ψ * l1ShellSum d k (θ - ψ) ∂torusMeasure d =
      (l1FourierCoeff f k).re * l1ShellSum d k θ := by
    have hC : ((∫ ψ, f ψ * l1ShellSum d k (θ - ψ) ∂torusMeasure d : ℝ) : ℂ) =
        ∑ α ∈ l1Sphere d k, torusFourierCoeffReal f α * torusChar α θ := by
      rw [← integral_complex_ofReal]
      have hchar (α : Fin d → ℤ) :
          torusFourierCoeffReal f α * torusChar α θ =
            ∫ ψ, (f ψ : ℂ) * torusChar α (θ - ψ) ∂torusMeasure d := by
        rw [torusFourierCoeffReal_def, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun ψ ↦ by
          dsimp only; rw [torusChar_apply_sub, torusChar_neg]; ring)
      simp_rw [hchar]
      have hint_α (α : Fin d → ℤ) :
          Integrable (fun ψ : Torus d ↦ (f ψ : ℂ) * torusChar α (θ - ψ)) (torusMeasure d) :=
        ((Complex.continuous_ofReal.comp hf).mul
          ((torusChar α).continuous.comp
            (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum _ fun α _ ↦ hint_α α]
      refine integral_congr_ae (.of_forall fun ψ ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum, sum_l1Sphere_torusChar_eq_ofReal, Complex.ofReal_mul]
    have hrhs : ∑ α ∈ l1Sphere d k, torusFourierCoeffReal f α * torusChar α θ =
        (((l1FourierCoeff f k).re * l1ShellSum d k θ : ℝ) : ℂ) := by
      have hα_eq (α : Fin d → ℤ) (hα : α ∈ l1Sphere d k) :
          torusFourierCoeffReal f α * torusChar α θ =
            ((l1FourierCoeff f k).re : ℂ) * torusChar α θ := by
        rw [hinv.torusFourierCoeffReal_eq hd α, mem_l1Sphere_iff.mp hα]
        congr 1
        exact Complex.ext rfl (by simpa using hinv.l1FourierCoeff_im_eq_zero k)
      rw [Finset.sum_congr rfl hα_eq, ← Finset.mul_sum, sum_l1Sphere_torusChar_eq_ofReal,
        Complex.ofReal_mul]
    exact Complex.ofReal_injective (hC.trans hrhs)
  rw [hshell_conv]; ring

/-- **$C(\mathbb{T}^d)$ divided-difference characterization of $\ell^1$-invariant functions:** for
every `2 ≤ d` and `f : Torus d → ℝ`, `f` is continuous and $\ell^1$-invariant if and only if there
exists `F ∈ C^{d-1}(ℝ)` such that `f θ = torusHermiteGenocchi d F θ` (equivalently
`Lagrange.hermiteGenocchi (d - 1) F (torusCosKnots d θ)`) for all `θ : Torus d`. Moreover, any such
`F` satisfies `f θ = Lagrange.dividedDiff (cosCircle ∘ θ) F` on pairwise distinct cosine knots and
`(l1FourierCoeff f n).re = ∫ u in -1..1, iteratedDeriv (d - 1) F u * bsplineFourierMean d n u`. -/
theorem isL1Invariant_continuous_iff_exists_hermiteGenocchi {d : ℕ} (hd : 2 ≤ d)
    (f : Torus d → ℝ) :
    (Continuous f ∧ IsL1Invariant f) ↔
      ∃ F : ℝ → ℝ, ContDiff ℝ (d - 1 : ℕ) F ∧
        (∀ θ : Torus d, f θ = torusHermiteGenocchi d F θ) ∧
        (∀ θ : Torus d, f θ = Lagrange.hermiteGenocchi (d - 1) F (torusCosKnots d θ)) ∧
        (∀ θ : Torus d, Function.Injective (fun i ↦ cosCircle (θ i)) →
          f θ = Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) F) ∧
        (∀ n : ℕ, (l1FourierCoeff f n).re =
          ∫ u in (-1 : ℝ)..1, iteratedDeriv (d - 1) F u * bsplineFourierMean d n u) := by
  constructor
  · rintro ⟨hf, hinv⟩
    let diag : ℝ → Torus d := fun u _ ↦ (Real.arccos u : AddCircle (2 * Real.pi))
    have hdiag_cont : Continuous diag :=
      continuous_pi fun _ ↦ continuous_quot_mk.comp Real.continuous_arccos
    let g₀ : ℝ → ℝ := fun u ↦ (((d - 1)! : ℕ) : ℝ) * f (diag u)
    have hg₀_cont : Continuous g₀ := continuous_const.mul (hf.comp hdiag_cont)
    let F : ℝ → ℝ := antiderivIter (d - 1) g₀
    have hF_cd : ContDiff ℝ (d - 1 : ℕ) F := contDiff_antiderivIter (d - 1) hg₀_cont
    have hF_deriv : iteratedDeriv (d - 1) F = g₀ := iteratedDeriv_antiderivIter (d - 1) hg₀_cont
    obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_abs.comp hf).continuousOn
    let M : ℝ := |f θ₀|
    have hM_nn : 0 ≤ M := abs_nonneg _
    have hM (ψ : Torus d) : |f ψ| ≤ M := hmax (Set.mem_univ ψ)
    have hcoeff_bd (k : ℕ) : |(l1FourierCoeff f k).re| ≤ M := by
      have hd0 : d ≠ 0 := by omega
      simp only [l1FourierCoeff_def, hd0, ↓reduceDIte]
      calc |(torusFourierCoeffReal f (fun i ↦ if i.val = 0 then (k : ℤ) else 0)).re|
          ≤ ‖torusFourierCoeffReal f (fun i ↦ if i.val = 0 then (k : ℤ) else 0)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ∫ ψ, ‖torusChar (-(fun i ↦ if i.val = 0 then (k : ℤ) else 0)) ψ * (f ψ : ℂ)‖
              ∂torusMeasure d := norm_integral_le_integral_norm _
        _ ≤ ∫ _ψ, M ∂torusMeasure d :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
              (.of_forall fun ψ ↦ by
                dsimp only
                rw [norm_mul, norm_torusChar_apply, one_mul, Complex.norm_real, Real.norm_eq_abs]
                exact hM ψ)
        _ = M := by simp
    have hmom (n : ℕ) : ∫ u in (-1 : ℝ)..1, g₀ u * bsplineFourierMean d n u =
        (l1FourierCoeff f n).re := by
      let fr : ℝ → Torus d → ℝ := fun r θ ↦ ∫ y, poissonProd d r y * f (θ - y) ∂torusMeasure d
      let gr : ℝ → ℝ → ℝ := fun r u ↦ ((((d - 1)! : ℕ) : ℝ) * fr r (diag u)) *
        bsplineFourierMean d n u
      have hr_int {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
          ∫ u in Set.Ioc (-1 : ℝ) 1, gr r u = r ^ n * (l1FourierCoeff f n).re := by
        have hr0 : 0 ≤ r := hr.1.le
        have hr1 : r < 1 := hr.2
        have hsum_card : Summable fun k : ℕ ↦ (l1SphereCard d k : ℝ) * r ^ k := by
          simpa [l1ShellSum_zero_apply] using (hasSum_l1ShellSum_mul_pow d hr0 hr1 0).summable
        have hdiag_eq {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
            (((d - 1)! : ℕ) : ℝ) * fr r (diag u) =
              ∑' k : ℕ, r ^ k * (l1FourierCoeff f k).re * (hPoly d k).eval u := by
          dsimp only [fr]
          rw [poissonConv_eq_tsum_l1ShellSum (by omega) hf hinv hr0 hr1 (diag u), ← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [eval_hPoly_eq_factorial_mul_l1ShellSum_arccos hd k hu]; ring
        have hcongr : ∫ u in Set.Ioc (-1 : ℝ) 1, gr r u =
            ∫ u in Set.Ioc (-1 : ℝ) 1,
              ∑' k : ℕ, (r ^ k * (l1FourierCoeff f k).re) *
                ((hPoly d k).eval u * bsplineFourierMean d n u) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          dsimp only [gr]
          rw [hdiag_eq (Set.Ioc_subset_Icc_self hu), ← tsum_mul_right]
          exact tsum_congr fun k ↦ by ring
        rw [hcongr]
        have hm_int : IntegrableOn (bsplineFourierMean d n) (Set.Ioc (-1 : ℝ) 1) volume :=
          integrableOn_bsplineFourierMean hd n
        have hint_k (k : ℕ) : IntegrableOn
            (fun u : ℝ ↦ (r ^ k * (l1FourierCoeff f k).re) *
              ((hPoly d k).eval u * bsplineFourierMean d n u))
            (Set.Ioc (-1 : ℝ) 1) volume :=
          (hm_int.bdd_mul ((hPoly d k).continuous.aestronglyMeasurable)
            (c := (((d - 1)! : ℕ) : ℝ) * (l1SphereCard d k : ℝ))
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
              rw [Real.norm_eq_abs]
              exact abs_eval_hPoly_le_factorial_mul_l1SphereCard hd k
                (Set.Ioc_subset_Icc_self hu))).const_mul _
        have hnorm_sum : Summable fun k : ℕ ↦
            ∫ u in Set.Ioc (-1 : ℝ) 1,
              ‖(r ^ k * (l1FourierCoeff f k).re) *
                ((hPoly d k).eval u * bsplineFourierMean d n u)‖ := by
          let C₀ : ℝ := ∫ u in Set.Ioc (-1 : ℝ) 1, |bsplineFourierMean d n u|
          refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun k ↦ ?_) ((hsum_card.mul_right M).mul_right ((((d - 1)! : ℕ) : ℝ) * C₀))
          calc ∫ u in Set.Ioc (-1 : ℝ) 1,
                ‖(r ^ k * (l1FourierCoeff f k).re) *
                  ((hPoly d k).eval u * bsplineFourierMean d n u)‖
              ≤ ∫ u in Set.Ioc (-1 : ℝ) 1,
                  (((l1SphereCard d k : ℝ) * r ^ k * M * (((d - 1)! : ℕ) : ℝ)) *
                    |bsplineFourierMean d n u|) := by
                refine setIntegral_mono_on (hint_k k).norm
                  (hm_int.norm.const_mul _) measurableSet_Ioc fun u hu ↦ ?_
                simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 k)]
                have hh := abs_eval_hPoly_le_factorial_mul_l1SphereCard hd k
                  (Set.Ioc_subset_Icc_self hu)
                have hc := hcoeff_bd k
                calc r ^ k * |(l1FourierCoeff f k).re| *
                      (|(hPoly d k).eval u| * |bsplineFourierMean d n u|)
                    ≤ r ^ k * M *
                        (((((d - 1)! : ℕ) : ℝ) * (l1SphereCard d k : ℝ)) *
                          |bsplineFourierMean d n u|) := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_left hc (pow_nonneg hr0 k))
                        (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) (by positivity)
                        (mul_nonneg (pow_nonneg hr0 k) hM_nn)
                  _ = ((l1SphereCard d k : ℝ) * r ^ k * M * (((d - 1)! : ℕ) : ℝ)) *
                        |bsplineFourierMean d n u| := by ring
            _ = (l1SphereCard d k : ℝ) * r ^ k * M * ((((d - 1)! : ℕ) : ℝ) * C₀) := by
                rw [integral_const_mul]; dsimp only [C₀]; ring
        rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_k hnorm_sum]
        have hterm (k : ℕ) :
            ∫ u in Set.Ioc (-1 : ℝ) 1,
                (r ^ k * (l1FourierCoeff f k).re) *
                  ((hPoly d k).eval u * bsplineFourierMean d n u) =
              if k = n then r ^ n * (l1FourierCoeff f n).re else 0 := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            show (fun u ↦ (hPoly d k).eval u * bsplineFourierMean d n u) =
              fun u ↦ bsplineFourierMean d n u * (hPoly d k).eval u
              from funext fun _ ↦ mul_comm _ _,
            integral_bsplineFourierMean_mul_hPoly hd n k]
          by_cases hkn : k = n
          · subst hkn; simp
          · simp [hkn, Ne.symm hkn]
        simp_rw [hterm, tsum_ite_eq]
      let bound : ℝ → ℝ := fun u ↦ ((((d - 1)! : ℕ) : ℝ) * M) * |bsplineFourierMean d n u|
      have hbound_int : IntegrableOn bound (Set.Ioc (-1 : ℝ) 1) volume :=
        (integrableOn_bsplineFourierMean hd n).norm.const_mul _
      have hmeas_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
          AEStronglyMeasurable (gr r) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
          with r hr hr1
        have hfr_cont : Continuous (fr r) := by
          have hcont_prod : Continuous
              (Function.uncurry fun (θ y : Torus d) ↦ poissonProd d r y * f (θ - y)) :=
            ((continuous_poissonProd d hr.1.le hr1).comp continuous_snd).mul
              (hf.comp (continuous_fst.sub continuous_snd))
          simpa [fr] using continuous_parametric_integral_of_continuous
            (μ := torusMeasure d) (s := Set.univ) hcont_prod isCompact_univ
        exact ((continuous_const.mul (hfr_cont.comp hdiag_cont)).aestronglyMeasurable.mul
          (integrableOn_bsplineFourierMean hd n).aestronglyMeasurable)
      have hbd_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
          ∀ᵐ u ∂volume.restrict (Set.Ioc (-1 : ℝ) 1), ‖gr r u‖ ≤ bound u := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
          with r hr hr1
        refine .of_forall fun u ↦ ?_
        have hr0 : 0 ≤ r := hr.1.le
        have hint_P : ∫ y, poissonProd d r y ∂torusMeasure d = 1 := by
          simpa [l1ShellSum_zero_index, l1SphereCard_zero] using
            integral_poissonProd_mul_l1ShellSum (by omega : 1 ≤ d) hr0 hr1 0
        have hfr_le : |fr r (diag u)| ≤ M := by
          calc |∫ y, poissonProd d r y * f (diag u - y) ∂torusMeasure d|
              ≤ ∫ y, |poissonProd d r y * f (diag u - y)| ∂torusMeasure d :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y, poissonProd d r y * M ∂torusMeasure d :=
                integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
                  (((continuous_poissonProd d hr0 hr1).mul
                    continuous_const).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (.of_forall fun y ↦ by
                    dsimp only
                    rw [abs_mul, abs_of_nonneg (poissonProd_nonneg d hr0 hr1 y)]
                    exact mul_le_mul_of_nonneg_left (hM _) (poissonProd_nonneg d hr0 hr1 y))
            _ = M := by rw [integral_mul_const, hint_P, one_mul]
        dsimp only [gr, bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfr_le (Nat.cast_nonneg _)) (abs_nonneg _)
      have hlim_ae : ∀ᵐ u ∂volume.restrict (Set.Ioc (-1 : ℝ) 1),
          Tendsto (fun r ↦ gr r u) (𝓝[<] (1 : ℝ)) (𝓝 (g₀ u * bsplineFourierMean d n u)) := by
        refine .of_forall fun u ↦ ?_
        have hconv_tend : Tendsto (fun r ↦ fr r (diag u)) (𝓝[<] (1 : ℝ)) (𝓝 (f (diag u))) := by
          have h := tendsto_integral_poissonProd_mul
            (f := fun y ↦ f (diag u - y)) (hf.comp (continuous_const.sub continuous_id))
          simpa using h
        exact ((hconv_tend.const_mul (((d - 1)! : ℕ) : ℝ)).mul_const _)
      have htend_int := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        bound hmeas_ev hbd_ev hbound_int hlim_ae
      have htend_rhs : Tendsto (fun r : ℝ ↦ r ^ n * (l1FourierCoeff f n).re)
          (𝓝[<] (1 : ℝ)) (𝓝 ((l1FourierCoeff f n).re)) := by
        have hc : Continuous fun r : ℝ ↦ r ^ n * (l1FourierCoeff f n).re := by fun_prop
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hev_eq : (fun r : ℝ ↦ ∫ u in Set.Ioc (-1 : ℝ) 1, gr r u) =ᶠ[𝓝[<] (1 : ℝ)]
          fun r : ℝ ↦ r ^ n * (l1FourierCoeff f n).re := by
        rw [eventuallyEq_nhdsWithin_iff]
        filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
          with r hr hr1
        exact hr_int ⟨hr.1, hr1⟩
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact tendsto_nhds_unique htend_int (htend_rhs.congr' hev_eq.symm)
    have hfour_eq (α : Fin d → ℤ) :
        torusFourierCoeffReal (torusHermiteGenocchi d F) α = torusFourierCoeffReal f α := by
      rw [torusFourierCoeffReal_torusHermiteGenocchi hd hF_cd α, hF_deriv, hmom (l1Norm α),
        hinv.torusFourierCoeffReal_eq (by omega) α]
      exact Complex.ext rfl (by simpa using (hinv.l1FourierCoeff_im_eq_zero (l1Norm α)).symm)
    have hdiff_zero : (fun θ : Torus d ↦ (f θ : ℂ) - (torusHermiteGenocchi d F θ : ℂ)) = 0 := by
      refine eq_zero_of_forall_torusFourierCoeff_eq_zero
        ((Complex.continuous_ofReal.comp hf).sub
          (Complex.continuous_ofReal.comp (continuous_torusHermiteGenocchi hF_cd))) fun α ↦ ?_
      rw [torusFourierCoeff_def]
      have hi1 : Integrable (fun θ : Torus d ↦ torusChar (-α) θ * (f θ : ℂ)) (torusMeasure d) :=
        ((torusChar (-α)).continuous.mul
          (Complex.continuous_ofReal.comp hf)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable
          (fun θ : Torus d ↦ torusChar (-α) θ * (torusHermiteGenocchi d F θ : ℂ))
          (torusMeasure d) :=
        ((torusChar (-α)).continuous.mul
          (Complex.continuous_ofReal.comp
            (continuous_torusHermiteGenocchi hF_cd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub_fn : (fun θ : Torus d ↦ torusChar (-α) θ •
          ((f θ : ℂ) - (torusHermiteGenocchi d F θ : ℂ))) =
          fun θ ↦ torusChar (-α) θ * (f θ : ℂ) -
            torusChar (-α) θ * (torusHermiteGenocchi d F θ : ℂ) :=
        funext fun _ ↦ by simp [smul_eq_mul, mul_sub]
      rw [hsub_fn, integral_sub hi1 hi2, ← torusFourierCoeffReal_def,
        ← torusFourierCoeffReal_def, hfour_eq α, sub_self]
    have hf_eq (θ : Torus d) : f θ = torusHermiteGenocchi d F θ := by
      have h := congrFun hdiff_zero θ
      exact sub_eq_zero.mp (Complex.ofReal_injective (by simpa using h))
    refine ⟨F, hF_cd, hf_eq,
      fun θ ↦ (hf_eq θ).trans (torusHermiteGenocchi_eq_hermiteGenocchi (by omega) F θ),
      fun θ hinj ↦ (hf_eq θ).trans (torusHermiteGenocchi_eq_dividedDiff (by omega) hF_cd hinj),
      fun n ↦ ?_⟩
    rw [hF_deriv, hmom n]
  · rintro ⟨F, hF_cd, hf_eq, _, _, _⟩
    have hfun : f = torusHermiteGenocchi d F := funext hf_eq
    rw [hfun]
    exact ⟨continuous_torusHermiteGenocchi hF_cd, isL1Invariant_torusHermiteGenocchi hd hF_cd⟩

/-- **Fourier-summable trigonometric-profile characterization of $\ell^1$-invariant functions:** for
`2 ≤ d` and `f : Torus d → ℝ`, `f` is continuous, $\ell^1$-invariant, and has summable Fourier
coefficients on $\mathbb{Z}^d$ if and only if there exists `a : ℕ → ℝ` with `∑ |a n| N_d(n) < ∞`
such that `f θ = torusHermiteGenocchi d (l1ProfileExt d a) θ` for all `θ : Torus d` (where
`l1ProfileExt d a` agrees on `[-1, 1]` with `l1ProfileFun d a`). Moreover, any such sequence
satisfies `a n = (l1FourierCoeff f n).re`. -/
theorem isL1Invariant_and_summable_iff {d : ℕ} (hd : 2 ≤ d) (f : Torus d → ℝ) :
    (Continuous f ∧ IsL1Invariant f ∧ Summable (torusFourierCoeffReal f)) ↔
      ∃ a : ℕ → ℝ,
        Summable (fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) ∧
        (∀ θ : Torus d, f θ = torusHermiteGenocchi d (l1ProfileExt d a) θ) ∧
        (∀ θ : Torus d, Function.Injective (fun i ↦ cosCircle (θ i)) →
          f θ = Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (l1ProfileFun d a)) ∧
        (∀ n : ℕ, a n = (l1FourierCoeff f n).re) := by
  constructor
  · rintro ⟨hf, hinv, hsum⟩
    let a : ℕ → ℝ := fun n ↦ (l1FourierCoeff f n).re
    have ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ) :=
      (summable_torusFourierCoeffReal_iff_of_isL1Invariant (by omega) hinv).mp hsum
    have hf_tsum (θ : Torus d) : f θ = ∑' n : ℕ, a n * l1ShellSum d n θ :=
      ((hinv.hasSum_l1ShellSum_of_summable (by omega) hf hsum θ).1).tsum_eq.symm
    refine ⟨a, ha,
      fun θ ↦ (hf_tsum θ).trans
        (torusHermiteGenocchi_l1ProfileExt_eq_tsum_l1ShellSum hd ha θ).symm,
      fun θ hinj ↦ (hf_tsum θ).trans
        (dividedDiff_l1ProfileFun_eq_tsum_l1ShellSum hd ha hinj).symm,
      fun _ ↦ rfl⟩
  · rintro ⟨a, ha, hf_eq, _, _⟩
    have hfun : f = torusHermiteGenocchi d (l1ProfileExt d a) := funext hf_eq
    rw [hfun]
    have hcont : Continuous (torusHermiteGenocchi d (l1ProfileExt d a)) :=
      continuous_torusHermiteGenocchi (contDiff_l1ProfileExt hd ha)
    have hinv : IsL1Invariant (torusHermiteGenocchi d (l1ProfileExt d a)) :=
      isL1Invariant_torusHermiteGenocchi_l1ProfileExt hd ha
    have hsum : Summable (torusFourierCoeffReal (torusHermiteGenocchi d (l1ProfileExt d a))) := by
      rw [summable_torusFourierCoeffReal_iff_of_isL1Invariant (by omega) hinv]
      refine ha.congr fun n ↦ ?_
      rw [l1FourierCoeff_torusHermiteGenocchi_l1ProfileExt hd ha n, Complex.ofReal_re]
    exact ⟨hcont, hinv, hsum⟩

/-! ### 3. Theorem 4.3: Positive definite $\ell^1$-invariant functions -/

/-- **Characterization of positive definite continuous $\ell^1$-invariant functions on `Torus d`:**
let `2 ≤ d` and let `f : Torus d → ℝ` be continuous and $\ell^1$-invariant (with no extra
summability assumption). Then `IsPosDefOnTorus f` holds if and only if
`(l1FourierCoeff f n).re ≥ 0` for all `n : ℕ`, and if and only if `f` is given by the
Hermite--Genocchi divided difference of `l1ProfileExt d a` (and `Lagrange.dividedDiff` of
`l1ProfileFun d a` on distinct cosine knots) for a nonnegative sequence `a : ℕ → ℝ` with
`∑ a n * N_d(n) < ∞` and `a n = (l1FourierCoeff f n).re`. -/
theorem isPosDefOnTorus_iff_l1Profile_of_isL1Invariant {d : ℕ} (hd : 2 ≤ d) {f : Torus d → ℝ}
    (hf : Continuous f) (hinv : IsL1Invariant f) :
    (IsPosDefOnTorus f ↔ ∀ n : ℕ, 0 ≤ (l1FourierCoeff f n).re) ∧
    (IsPosDefOnTorus f ↔
      ∃ a : ℕ → ℝ,
        (∀ n : ℕ, 0 ≤ a n) ∧
        Summable (fun n : ℕ ↦ a n * (l1SphereCard d n : ℝ)) ∧
        (∀ θ : Torus d, f θ = torusHermiteGenocchi d (l1ProfileExt d a) θ) ∧
        (∀ θ : Torus d, Function.Injective (fun i ↦ cosCircle (θ i)) →
          f θ = Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (l1ProfileFun d a)) ∧
        (∀ n : ℕ, a n = (l1FourierCoeff f n).re)) := by
  have h1 : IsPosDefOnTorus f ↔ ∀ n : ℕ, 0 ≤ (l1FourierCoeff f n).re := by
    rw [isPosDefOnTorus_iff_forall_fourierCoeff_real_nonneg hf]
    constructor
    · intro hall n
      have h := hall (fun i : Fin d ↦ if i.val = 0 then (n : ℤ) else 0)
      rw [hinv.torusFourierCoeffReal_eq (by omega), l1Norm_single_zero (by omega) n] at h
      exact h.2
    · intro hnn α
      refine ⟨hinv.torusFourierCoeffReal_im_eq_zero α, ?_⟩
      rw [hinv.torusFourierCoeffReal_eq (by omega)]
      exact hnn (l1Norm α)
  refine ⟨h1, ?_⟩
  constructor
  · intro hpd
    have hnn := h1.mp hpd
    have hsum_re : Summable (fun α : Fin d → ℤ ↦ (torusFourierCoeffReal f α).re) :=
      hpd.summable_fourierCoeffReal_re hf
    have hsumC : Summable (torusFourierCoeffReal f) := by
      have heq : torusFourierCoeffReal f = fun α ↦ ((torusFourierCoeffReal f α).re : ℂ) :=
        funext fun α ↦ Complex.ext rfl (by simpa using hinv.torusFourierCoeffReal_im_eq_zero α)
      rw [heq]
      exact Complex.summable_ofReal.mpr hsum_re
    obtain ⟨a, ha_abs, hf_hg, hf_dd, ha_eq⟩ :=
      (isL1Invariant_and_summable_iff hd f).mp ⟨hf, hinv, hsumC⟩
    have ha_nn (n : ℕ) : 0 ≤ a n := by rw [ha_eq n]; exact hnn n
    have ha_sum : Summable (fun n : ℕ ↦ a n * (l1SphereCard d n : ℝ)) :=
      ha_abs.congr fun n ↦ by rw [abs_of_nonneg (ha_nn n)]
    exact ⟨a, ha_nn, ha_sum, hf_hg, hf_dd, ha_eq⟩
  · rintro ⟨a, ha_nn, ha_sum, hf_hg, _, _⟩
    have ha_abs : Summable (fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) :=
      ha_sum.congr fun n ↦ by rw [abs_of_nonneg (ha_nn n)]
    refine h1.mpr fun n ↦ ?_
    have hfun : f = torusHermiteGenocchi d (l1ProfileExt d a) := funext hf_hg
    rw [hfun, l1FourierCoeff_torusHermiteGenocchi_l1ProfileExt hd ha_abs n, Complex.ofReal_re]
    exact ha_nn n

/-! ### 4. Theorem 4.4: Strictly positive definite $\ell^1$-invariant functions -/

/-- **Characterization of strictly positive definite continuous $\ell^1$-invariant functions:** let
`2 ≤ d` and let `f : Torus d → ℝ` be continuous and $\ell^1$-invariant. Then
`IsStrictlyPosDefOnTorus f` holds if and only if `f` admits the nonnegative summable `l1ProfileExt`
divided-difference representation, `IsPosDefOnTorus f`, and for every `n < l` there exists `m : ℕ`
with `(l1FourierCoeff f (n + m * l)).re > 0` or `(l1FourierCoeff f ((l - n) + m * l)).re > 0`. -/
theorem isStrictlyPosDefOnTorus_iff_l1Profile_of_isL1Invariant {d : ℕ} (hd : 2 ≤ d)
    {f : Torus d → ℝ} (hf : Continuous f) (hinv : IsL1Invariant f) :
    IsStrictlyPosDefOnTorus f ↔
      (∃ a : ℕ → ℝ,
        (∀ n : ℕ, 0 ≤ a n) ∧
        Summable (fun n : ℕ ↦ a n * (l1SphereCard d n : ℝ)) ∧
        (∀ θ : Torus d, f θ = torusHermiteGenocchi d (l1ProfileExt d a) θ) ∧
        (∀ θ : Torus d, Function.Injective (fun i ↦ cosCircle (θ i)) →
          f θ = Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (l1ProfileFun d a)) ∧
        (∀ n : ℕ, a n = (l1FourierCoeff f n).re)) ∧
      IsPosDefOnTorus f ∧
      (∀ n l : ℕ, n < l →
        ∃ m : ℕ, 0 < (l1FourierCoeff f (n + m * l)).re ∨
          0 < (l1FourierCoeff f ((l - n) + m * l)).re) := by
  rw [isStrictlyPosDefOnTorus_iff_of_isL1Invariant (by omega) hf hinv]
  have hpdf := (isPosDefOnTorus_iff_l1Profile_of_isL1Invariant hd hf hinv).2
  exact ⟨fun ⟨hpd, hcond⟩ ↦ ⟨hpdf.mp hpd, hpd, hcond⟩,
    fun ⟨_, hpd, hcond⟩ ↦ ⟨hpd, hcond⟩⟩

/-! ### 5. Intended-domain joint non-vacuity on `poissonProd d r` -/

/-- Individual Fourier coefficients of the product Poisson kernel `poissonProd d r` (`0 ≤ r < 1`):
`torusFourierCoeffReal (poissonProd d r) α = r ^ l1Norm α`. -/
theorem torusFourierCoeffReal_poissonProd (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (α : Fin d → ℤ) :
    torusFourierCoeffReal (poissonProd d r) α = ((r ^ l1Norm α : ℝ) : ℂ) := by
  obtain ⟨_, hsum_r⟩ := hasSum_poisson_pi d hr0 hr1 0
  rw [torusFourierCoeffReal_def]
  have hrew : (fun θ : Torus d ↦ torusChar (-α) θ * (poissonProd d r θ : ℂ)) =
      fun θ ↦ ∑' β : Fin d → ℤ, ((r : ℂ) ^ l1Norm β) * (torusChar (-α) θ * torusChar β θ) := by
    funext θ
    rw [← (hasSum_poisson_pi d hr0 hr1 θ).1.tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun β ↦ by ring
  rw [hrew]
  have hint_β (β : Fin d → ℤ) : Integrable
      (fun θ : Torus d ↦ ((r : ℂ) ^ l1Norm β) * (torusChar (-α) θ * torusChar β θ))
      (torusMeasure d) :=
    ((continuous_const.mul ((torusChar (-α)).continuous.mul
      (torusChar β).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hnorm_sum : Summable fun β : Fin d → ℤ ↦
      ∫ θ, ‖((r : ℂ) ^ l1Norm β) * (torusChar (-α) θ * torusChar β θ)‖ ∂torusMeasure d := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun β ↦ ?_) hsum_r
    calc ∫ θ, ‖((r : ℂ) ^ l1Norm β) * (torusChar (-α) θ * torusChar β θ)‖ ∂torusMeasure d
        ≤ ∫ _θ, r ^ l1Norm β ∂torusMeasure d :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun θ ↦ by simp [abs_of_nonneg hr0])
      _ = r ^ l1Norm β := by simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_β hnorm_sum]
  have hterm (β : Fin d → ℤ) :
      ∫ θ, ((r : ℂ) ^ l1Norm β) * (torusChar (-α) θ * torusChar β θ) ∂torusMeasure d =
        if β = α then ((r ^ l1Norm α : ℝ) : ℂ) else 0 := by
    have horth : ∫ θ, torusChar (-α) θ * torusChar β θ ∂torusMeasure d =
        if α = β then 1 else 0 := torusFourierCoeff_torusChar α β
    rw [integral_const_mul, horth]
    by_cases h : β = α
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm, tsum_ite_eq]

/-- `poissonProd d r` is $\ell^1$-invariant for `0 ≤ r < 1`. -/
theorem isL1Invariant_poissonProd (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsL1Invariant (poissonProd d r) :=
  fun α β h ↦ by
    rw [torusFourierCoeffReal_poissonProd d hr0 hr1 α,
      torusFourierCoeffReal_poissonProd d hr0 hr1 β, h]

/-- Radial $\ell^1$-Fourier coefficients of `poissonProd d r` (`1 ≤ d`, `0 ≤ r < 1`):
`l1FourierCoeff (poissonProd d r) n = r ^ n`. -/
theorem l1FourierCoeff_poissonProd {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) :
    l1FourierCoeff (poissonProd d r) n = ((r ^ n : ℝ) : ℂ) := by
  have hd0 : d ≠ 0 := by omega
  simp only [l1FourierCoeff_def, hd0, ↓reduceDIte]
  rw [torusFourierCoeffReal_poissonProd d hr0 hr1, l1Norm_single_zero hd n]

/-- `poissonProd d r` is positive definite on `Torus d` for `0 ≤ r < 1`. -/
theorem isPosDefOnTorus_poissonProd (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsPosDefOnTorus (poissonProd d r) := by
  rw [isPosDefOnTorus_iff_forall_fourierCoeff_nonneg (continuous_poissonProd d hr0 hr1)]
  intro α
  rw [torusFourierCoeffReal_poissonProd d hr0 hr1 α, Complex.nonneg_iff, Complex.ofReal_re,
    Complex.ofReal_im]
  exact ⟨pow_nonneg hr0 (l1Norm α), rfl⟩

/-- `poissonProd d r` is strictly positive definite on `Torus d` for `1 ≤ d` and `r ∈ (0, 1)`. -/
theorem isStrictlyPosDefOnTorus_poissonProd {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictlyPosDefOnTorus (poissonProd d r) := by
  rw [isStrictlyPosDefOnTorus_iff_of_isL1Invariant hd
    (continuous_poissonProd d hr.1.le hr.2) (isL1Invariant_poissonProd d hr.1.le hr.2)]
  refine ⟨isPosDefOnTorus_poissonProd d hr.1.le hr.2, fun n l _ ↦ ⟨0, Or.inl ?_⟩⟩
  rw [l1FourierCoeff_poissonProd hd hr.1.le hr.2, Complex.ofReal_re]
  exact pow_pos hr.1 _

/-- **Joint intended-domain instantiation on `poissonProd d r`:** for every `2 ≤ d` and
`r ∈ (0, 1)`, `poissonProd d r` is simultaneously continuous, $\ell^1$-invariant, Fourier-summable,
positive definite, and strictly positive definite, and satisfies the canonical `l1ProfileExt` /
`l1ProfileFun` divided-difference representation with radial coefficients `r ^ n`. -/
theorem poissonProd_joint_characterizations {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (poissonProd d r) ∧
    IsL1Invariant (poissonProd d r) ∧
    Summable (torusFourierCoeffReal (poissonProd d r)) ∧
    IsPosDefOnTorus (poissonProd d r) ∧
    IsStrictlyPosDefOnTorus (poissonProd d r) ∧
    Summable (fun n : ℕ ↦ r ^ n * (l1SphereCard d n : ℝ)) ∧
    (∀ θ : Torus d,
      poissonProd d r θ = torusHermiteGenocchi d (l1ProfileExt d (fun n ↦ r ^ n)) θ) ∧
    (∀ θ : Torus d, Function.Injective (fun i ↦ cosCircle (θ i)) →
      poissonProd d r θ =
        Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (l1ProfileFun d (fun n ↦ r ^ n))) := by
  have hd1 : 1 ≤ d := by omega
  have hcont := continuous_poissonProd d hr.1.le hr.2
  have hinv := isL1Invariant_poissonProd d hr.1.le hr.2
  have hpd := isPosDefOnTorus_poissonProd d hr.1.le hr.2
  have hspd := isStrictlyPosDefOnTorus_poissonProd hd1 hr
  obtain ⟨a, _, ha_sum, hhg, hdd, ha_eq⟩ :=
    ((isStrictlyPosDefOnTorus_iff_l1Profile_of_isL1Invariant hd hcont hinv).mp hspd).1
  have ha_pow : a = fun n : ℕ ↦ r ^ n := funext fun n ↦ by
    rw [ha_eq n, l1FourierCoeff_poissonProd hd1 hr.1.le hr.2 n, Complex.ofReal_re]
  subst ha_pow
  have hsumC : Summable (torusFourierCoeffReal (poissonProd d r)) := by
    rw [summable_torusFourierCoeffReal_iff_of_isL1Invariant hd1 hinv]
    refine ha_sum.congr fun n ↦ ?_
    rw [l1FourierCoeff_poissonProd hd1 hr.1.le hr.2 n, Complex.ofReal_re,
      abs_of_pos (pow_pos hr.1 n)]
  exact ⟨hcont, hinv, hsumC, hpd, hspd, ha_sum, hhg, hdd⟩

/-- Concrete joint witness at `r = 1 / 2` for every `2 ≤ d`: `poissonProd d (1 / 2)` is
continuous, $\ell^1$-invariant, Fourier-summable, positive definite, and strictly positive
definite, with `l1ProfileExt` / `l1ProfileFun` radial coefficients `(1 / 2) ^ n`. -/
theorem poissonProd_half_joint_witness {d : ℕ} (hd : 2 ≤ d) :
    Continuous (poissonProd d (1 / 2)) ∧
    IsL1Invariant (poissonProd d (1 / 2)) ∧
    Summable (torusFourierCoeffReal (poissonProd d (1 / 2))) ∧
    IsPosDefOnTorus (poissonProd d (1 / 2)) ∧
    IsStrictlyPosDefOnTorus (poissonProd d (1 / 2)) ∧
    (∀ θ : Torus d,
      poissonProd d (1 / 2) θ =
        torusHermiteGenocchi d (l1ProfileExt d (fun n ↦ (1 / 2 : ℝ) ^ n)) θ) ∧
    (∀ θ : Torus d, Function.Injective (fun i ↦ cosCircle (θ i)) →
      poissonProd d (1 / 2) θ =
        Lagrange.dividedDiff (fun i ↦ cosCircle (θ i))
          (l1ProfileFun d (fun n ↦ (1 / 2 : ℝ) ^ n))) := by
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ :=
    poissonProd_joint_characterizations hd (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨h1, h2, h3, h4, h5, h7, h8⟩

end Papers.arxiv_2208_02167

end

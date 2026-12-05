module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.Defs
public import Papers.arxiv_2211_06359.ShiftedLaplacianKernels

import Papers.arxiv_2211_06359.General
import Papers.arxiv_2211_06359.LocalAdmissibility

/-!
# Pointwise Fractional Powers of the Shifted Laplacian `-Δ + R`

Formalization of Section 5 (`\label{S_other}`) and Theorem 5.2 (`\label{th3}`) of Flores,
Garrigós, Signes, and Viviani (`arXiv:2211.06359v1`) for the shifted Laplacian `L = -Δ + R`
(`R > 0`) on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`).

## Main declarations

* `Papers.«arxiv-2211.06359».exists_bounds_shiftedLaplacianPoissonKernel`: two-sided optimal
  Poisson kernel estimate `c₁ * Φ^L_σ(y) ≤ p^{σ, L}_t(x, y) ≤ c₂ * Φ^L_σ(y)` (`\eqref{pkL}`).
* `Papers.«arxiv-2211.06359».isRegularPositiveEigenfunction_shiftedLaplacian`: regular positive
  eigenfunction property of the constant function `ψ ≡ 1` with eigenvalue `R`.
* `Papers.«arxiv-2211.06359».isFractionalAdmissible_shiftedLaplacian`: global `L^σ`-admissibility at
  `x₀` for `f ∈ L^1(Φ^L_σ) ∩ 𝒟^{2σ}(x₀)`.
* `Papers.«arxiv-2211.06359».shiftedLaplacian_fractionalPower_eq_stingaTorrea`: Theorem 5.2
  (`\label{th3}`), proving that `L^σ f(x₀)` is well defined both as an absolutely convergent Bochner
  integral and as the Stinga–Torrea boundary limit as `t → 0⁺`, and that both coincide.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`, Section 5 / `\label{S_other}`):
  * `\eqref{pkL}`: `Papers.«arxiv-2211.06359».exists_bounds_shiftedLaplacianPoissonKernel`.
  * Section 5 (`\psi(y) \equiv 1`):
    `Papers.«arxiv-2211.06359».isRegularPositiveEigenfunction_shiftedLaplacian`.
  * Theorem 5.2 (`\label{th3}`):
    `Papers.«arxiv-2211.06359».isFractionalAdmissible_shiftedLaplacian`,
    `Papers.«arxiv-2211.06359».shiftedLaplacian_fractionalPower_eq_stingaTorrea`.

-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set Filter Topology

/-! ### Optimal Poisson kernel bounds and eigenfunction admissibility -/

section PoissonAndEigenfunction

/-- **Optimal two-sided Poisson kernel estimate (`\eqref{pkL}`)** for the shifted Laplacian
`L = -Δ + R`: for `R > 0`, `σ ∈ (0, 1)`, `t > 0`, and `x ∈ ℝ^d`, there exist constants
`c₁, c₂ > 0` such that `c₁ * Φ^L_σ(y) ≤ p^{σ, L}_t(x, y) ≤ c₂ * Φ^L_σ(y)` for all `y ∈ ℝ^d`. -/
theorem exists_bounds_shiftedLaplacianPoissonKernel (d : ℕ) {R σ t : ℝ}
    (hR : 0 < R) (hσ0 : 0 < σ) (hσ1 : σ < 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      c₁ * shiftedLaplacianWeight d R σ y ≤
        poissonKernel (shiftedLaplacianHeatKernel d R) σ t x y ∧
      poissonKernel (shiftedLaplacianHeatKernel d R) σ t x y ≤
        c₂ * shiftedLaplacianWeight d R σ y := by
  simpa only [poissonKernel_def] using
    exists_bounds_shiftedLaplacianPoissonIntegral d hR hσ0 hσ1 ht x

/-- The constant function `ψ ≡ 1` is a regular positive eigenfunction of the shifted Laplacian
heat semigroup `e^{-t(-Δ + R)}` with eigenvalue `R ≥ 0`. -/
theorem isRegularPositiveEigenfunction_shiftedLaplacian (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsRegularPositiveEigenfunction (shiftedLaplacianHeatKernel d R)
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) R := by
  rw [isRegularPositiveEigenfunction_def]
  refine ⟨contDiff_const, fun _ ↦ zero_lt_one, hR, fun t ht x ↦ ?_⟩
  rw [heatSemigroup_def]
  exact integral_shiftedLaplacianHeatKernel_const_one d R ht x

end PoissonAndEigenfunction

/-! ### Global `L^σ`-admissibility and Theorem 5.2 (`\label{th3}`) -/

section Theorem52

private lemma aestronglyMeasurable_of_weightedL1 {d : ℕ} {R σ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : weightedL1 (shiftedLaplacianWeight d R σ) f) :
    AEStronglyMeasurable f volume := by
  have hf_int := (weightedL1_def (shiftedLaplacianWeight d R σ) f).mp hf
  exact (hf_int.aestronglyMeasurable.mul
    (measurable_shiftedLaplacianWeight d R σ).inv.aestronglyMeasurable).congr
    (Filter.Eventually.of_forall fun y ↦
      mul_inv_cancel_right₀ (shiftedLaplacianWeight_pos d R σ y).ne' (f y))

private lemma exists_shiftedLaplacianHeatKernel_le_weight {d : ℕ} {R σ s : ℝ}
    (hR : 0 < R) (hσ0 : 0 < σ) (hs : 0 < s) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      shiftedLaplacianHeatKernel d R s x₀ y ≤ C * shiftedLaplacianWeight d R σ y := by
  let p : ℝ := ((d : ℝ) + 1) / 2 + σ
  have hp : 0 < p := by dsimp only [p]; positivity
  let A : ℝ := Real.sqrt R + p
  have hA : 0 < A := add_pos (Real.sqrt_pos.mpr hR) hp
  let C : ℝ := Real.exp (-(s * R)) * (4 * Real.pi * s) ^ (-(d : ℝ) / 2) *
    Real.exp (A * (1 + ‖x₀‖) + s * A ^ 2)
  refine ⟨C, by positivity, fun y ↦ ?_⟩
  have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hpow_le : (1 + ‖y‖) ^ p ≤ Real.exp (p * (1 + ‖y‖)) := by
    have h1 : 1 + ‖y‖ ≤ Real.exp (1 + ‖y‖) := by linarith [Real.add_one_le_exp (1 + ‖y‖)]
    calc (1 + ‖y‖) ^ p
        ≤ (Real.exp (1 + ‖y‖)) ^ p := Real.rpow_le_rpow (by positivity) h1 hp.le
      _ = Real.exp ((1 + ‖y‖) * p) := (Real.exp_mul (1 + ‖y‖) p).symm
      _ = Real.exp (p * (1 + ‖y‖)) := by ring
  have hsqrt_le : Real.sqrt (R * (1 + ‖y‖ ^ 2)) ≤ Real.sqrt R * (1 + ‖y‖) := by
    rw [Real.sqrt_mul hR.le]
    have h1 : Real.sqrt (1 + ‖y‖ ^ 2) ≤ 1 + ‖y‖ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + ‖y‖)]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y])
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg R)
  have htri_y : 1 + ‖y‖ ≤ 1 + ‖x₀‖ + ‖x₀ - y‖ := by
    have h : ‖y‖ ≤ ‖x₀‖ + ‖x₀ - y‖ := by
      simpa [sub_sub_cancel] using norm_sub_le x₀ (x₀ - y)
    linarith
  have hquad : A * ‖x₀ - y‖ - ‖x₀ - y‖ ^ 2 / (4 * s) ≤ s * A ^ 2 := by
    have hsq : 0 ≤ (‖x₀ - y‖ - 2 * s * A) ^ 2 := sq_nonneg _
    have hcancel : 4 * s * (‖x₀ - y‖ ^ 2 / (4 * s)) = ‖x₀ - y‖ ^ 2 :=
      mul_div_cancel₀ _ (by positivity)
    have hdiv : 4 * s * (A * ‖x₀ - y‖ - ‖x₀ - y‖ ^ 2 / (4 * s)) ≤ 4 * s * (s * A ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left hdiv (by positivity)
  have hexp_arg : -‖x₀ - y‖ ^ 2 / (4 * s) +
      (Real.sqrt (R * (1 + ‖y‖ ^ 2)) + p * (1 + ‖y‖)) ≤ A * (1 + ‖x₀‖) + s * A ^ 2 := by
    have h1 : Real.sqrt (R * (1 + ‖y‖ ^ 2)) + p * (1 + ‖y‖) ≤ A * (1 + ‖y‖) := by
      dsimp only [A]; linarith
    have h2 : A * (1 + ‖y‖) ≤ A * (1 + ‖x₀‖ + ‖x₀ - y‖) :=
      mul_le_mul_of_nonneg_left htri_y hA.le
    have h3 : A * (1 + ‖x₀‖ + ‖x₀ - y‖) = A * (1 + ‖x₀‖) + A * ‖x₀ - y‖ := by ring
    have h4 : -‖x₀ - y‖ ^ 2 / (4 * s) = -(‖x₀ - y‖ ^ 2 / (4 * s)) := neg_div _ _
    linarith
  have hexp_mul : Real.exp (-‖x₀ - y‖ ^ 2 / (4 * s)) *
      (Real.exp (Real.sqrt (R * (1 + ‖y‖ ^ 2))) * (1 + ‖y‖) ^ p) ≤
      Real.exp (A * (1 + ‖x₀‖) + s * A ^ 2) := by
    calc Real.exp (-‖x₀ - y‖ ^ 2 / (4 * s)) *
            (Real.exp (Real.sqrt (R * (1 + ‖y‖ ^ 2))) * (1 + ‖y‖) ^ p)
        ≤ Real.exp (-‖x₀ - y‖ ^ 2 / (4 * s)) *
            (Real.exp (Real.sqrt (R * (1 + ‖y‖ ^ 2))) * Real.exp (p * (1 + ‖y‖))) := by gcongr
      _ = Real.exp (-‖x₀ - y‖ ^ 2 / (4 * s) +
            (Real.sqrt (R * (1 + ‖y‖ ^ 2)) + p * (1 + ‖y‖))) := by
            rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (A * (1 + ‖x₀‖) + s * A ^ 2) := Real.exp_le_exp.mpr hexp_arg
  have hden_pos : 0 < Real.exp (Real.sqrt (R * (1 + ‖y‖ ^ 2))) * (1 + ‖y‖) ^ p := by positivity
  have hgauss : Real.exp (-‖x₀ - y‖ ^ 2 / (4 * s)) ≤
      Real.exp (A * (1 + ‖x₀‖) + s * A ^ 2) * shiftedLaplacianWeight d R σ y := by
    rw [shiftedLaplacianWeight_def]
    change Real.exp (-‖x₀ - y‖ ^ 2 / (4 * s)) ≤ Real.exp (A * (1 + ‖x₀‖) + s * A ^ 2) *
      (Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) / (1 + ‖y‖) ^ p)
    rw [Real.exp_neg, div_eq_mul_inv _ ((1 + ‖y‖) ^ p), ← mul_inv_rev, mul_comm ((1 + ‖y‖) ^ p),
      ← div_eq_mul_inv, le_div_iff₀ hden_pos]
    exact hexp_mul
  rw [shiftedLaplacianHeatKernel_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  calc Real.exp (-(s * R)) *
          ((4 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * s)))
      ≤ Real.exp (-(s * R)) * ((4 * Real.pi * s) ^ (-(d : ℝ) / 2) *
          (Real.exp (A * (1 + ‖x₀‖) + s * A ^ 2) * shiftedLaplacianWeight d R σ y)) := by gcongr
    _ = C * shiftedLaplacianWeight d R σ y := by dsimp only [C]; ring

private lemma heatSemigroup_sub_mul_exp_eq_integral {d : ℕ} {R σ s : ℝ}
    (hR : 0 < R) (hσ0 : 0 < σ) (hs : 0 < s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : weightedL1 (shiftedLaplacianWeight d R σ) f)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    heatSemigroup (shiftedLaplacianHeatKernel d R) s f x₀ - f x₀ * Real.exp (-s * R) =
      localHeatDiffIntegral (shiftedLaplacianHeatKernel d R) (3 * max ‖x₀‖ 1) f x₀ s +
        ∫ y in (Metric.ball x₀ (3 * max ‖x₀‖ 1))ᶜ,
          shiftedLaplacianHeatKernel d R s x₀ y * (f y - f x₀) := by
  obtain ⟨C, _, hC⟩ := exists_shiftedLaplacianHeatKernel_le_weight hR hσ0 hs x₀
  have hm_s : Measurable (fun y ↦ shiftedLaplacianHeatKernel d R s x₀ y) :=
    (measurable_shiftedLaplacianHeatKernel_uncurry d R x₀).comp
      (measurable_const.prodMk measurable_id)
  have hf_int := (weightedL1_def (shiftedLaplacianWeight d R σ) f).mp hf
  have hf_meas := aestronglyMeasurable_of_weightedL1 hf
  have hint_hf : Integrable (fun y ↦ shiftedLaplacianHeatKernel d R s x₀ y * f y) := by
    refine (hf_int.norm.const_mul C).mono' (hm_s.aestronglyMeasurable.mul hf_meas) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (shiftedLaplacianHeatKernel_nonneg d R hs x₀ y),
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (shiftedLaplacianWeight_pos d R σ y)]
    calc shiftedLaplacianHeatKernel d R s x₀ y * |f y|
        ≤ (C * shiftedLaplacianWeight d R σ y) * |f y| := by gcongr; exact hC y
      _ = C * (|f y| * shiftedLaplacianWeight d R σ y) := by ring
  have hint_hc : Integrable (fun y ↦ shiftedLaplacianHeatKernel d R s x₀ y * f x₀) := by
    refine ((integrable_shiftedLaplacianWeight d hR σ).const_mul (C * |f x₀|)).mono'
      (hm_s.aestronglyMeasurable.mul aestronglyMeasurable_const) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (shiftedLaplacianHeatKernel_nonneg d R hs x₀ y),
      Real.norm_eq_abs]
    calc shiftedLaplacianHeatKernel d R s x₀ y * |f x₀|
        ≤ (C * shiftedLaplacianWeight d R σ y) * |f x₀| := by gcongr; exact hC y
      _ = C * |f x₀| * shiftedLaplacianWeight d R σ y := by ring
  have hint_diff : Integrable (fun y ↦ shiftedLaplacianHeatKernel d R s x₀ y * (f y - f x₀)) :=
    (hint_hf.sub hint_hc).congr
      (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  have hconst_int : ∫ y, shiftedLaplacianHeatKernel d R s x₀ y * f x₀ =
      f x₀ * Real.exp (-s * R) := by
    rw [show (fun y ↦ shiftedLaplacianHeatKernel d R s x₀ y * f x₀) =
        fun y ↦ f x₀ * (shiftedLaplacianHeatKernel d R s x₀ y * 1) by ext y; ring,
      integral_const_mul, integral_shiftedLaplacianHeatKernel_const_one d R hs x₀, mul_one]
  rw [heatSemigroup_def, ← hconst_int, ← integral_sub hint_hf hint_hc,
    show (fun y ↦ shiftedLaplacianHeatKernel d R s x₀ y * f y -
      shiftedLaplacianHeatKernel d R s x₀ y * f x₀) =
      fun y ↦ shiftedLaplacianHeatKernel d R s x₀ y * (f y - f x₀) by ext y; ring,
    ← integral_add_compl measurableSet_ball hint_diff, localHeatDiffIntegral_def]

private lemma integrableOn_far_shiftedLaplacianHeatDiff {d : ℕ} {R σ : ℝ}
    (hR : 0 < R) (hσ0 : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : weightedL1 (shiftedLaplacianWeight d R σ) f)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun s : ℝ ↦
        (∫ y in (Metric.ball x₀ (3 * max ‖x₀‖ 1))ᶜ,
          shiftedLaplacianHeatKernel d R s x₀ y * (f y - f x₀)) / s ^ (1 + σ))
      (Set.Ioi 0) volume := by
  let δ : ℝ := 3 * max ‖x₀‖ 1
  let E : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball x₀ δ)ᶜ
  obtain ⟨c, _, hK⟩ := exists_shiftedLaplacianKernel_le_weight d hR hσ0 x₀
  have hf_int := (weightedL1_def (shiftedLaplacianWeight d R σ) f).mp hf
  have hf_meas := aestronglyMeasurable_of_weightedL1 hf
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    shiftedLaplacianHeatKernel d R p.1 x₀ p.2 * (f p.2 - f x₀) / p.1 ^ (1 + σ)
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict E)) :=
    (((measurable_shiftedLaplacianHeatKernel_uncurry d R x₀).aestronglyMeasurable.mul
      (hf_meas.restrict.sub aestronglyMeasurable_const).comp_snd).mul
      (measurable_fst.pow_const _).inv.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  have hy_far : ∀ y ∈ E, 2 * max ‖x₀‖ 1 ≤ ‖y‖ := by
    intro y (hy : y ∉ Metric.ball x₀ δ)
    have hdist : δ ≤ dist y x₀ := le_of_not_gt (by simpa [Metric.mem_ball] using hy)
    have htri : dist y x₀ ≤ ‖y‖ + ‖x₀‖ := by
      rw [dist_eq_norm, sub_eq_add_neg]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    have hx0 : ‖x₀‖ ≤ max ‖x₀‖ 1 := le_max_left _ _
    dsimp only [δ] at hdist
    linarith
  have hG_int : Integrable G ((volume.restrict (Set.Ioi 0)).prod (volume.restrict E)) := by
    rw [integrable_prod_iff' hG_meas]
    have h_inner : ∀ y ∈ E, Integrable (fun s ↦ G (s, y)) (volume.restrict (Set.Ioi 0)) ∧
        (∫ s in Set.Ioi (0 : ℝ), ‖G (s, y)‖) ≤
          c * (‖f y * shiftedLaplacianWeight d R σ y‖ +
            |f x₀| * shiftedLaplacianWeight d R σ y) := by
      intro y hyE
      have hKy := hK y (hy_far y hyE)
      refine ⟨(hKy.1.const_mul (f y - f x₀)).congr
        (Filter.Eventually.of_forall fun s ↦ by dsimp only [G]; ring), ?_⟩
      have heq_norm : (∫ s in Set.Ioi (0 : ℝ), ‖G (s, y)‖) =
          |f y - f x₀| * ∫ s in Set.Ioi (0 : ℝ),
            shiftedLaplacianHeatKernel d R s x₀ y / s ^ (1 + σ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs _), abs_mul,
          abs_of_nonneg (shiftedLaplacianHeatKernel_nonneg d R hs x₀ y)]
        ring
      have hint_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ),
          shiftedLaplacianHeatKernel d R s x₀ y / s ^ (1 + σ) :=
        setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
          div_nonneg (shiftedLaplacianHeatKernel_nonneg d R hs x₀ y)
            (Real.rpow_pos_of_pos hs _).le
      have htri_f : |f y - f x₀| ≤ |f y| + |f x₀| := by
        rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      rw [heq_norm, Real.norm_eq_abs, abs_mul,
        abs_of_pos (shiftedLaplacianWeight_pos d R σ y)]
      calc |f y - f x₀| * ∫ s in Set.Ioi (0 : ℝ),
              shiftedLaplacianHeatKernel d R s x₀ y / s ^ (1 + σ)
          ≤ (|f y| + |f x₀|) * (c * shiftedLaplacianWeight d R σ y) := by
            gcongr; exact (shiftedLaplacianKernel_def d R σ x₀ y) ▸ hKy.2
        _ = c * (|f y| * shiftedLaplacianWeight d R σ y +
              |f x₀| * shiftedLaplacianWeight d R σ y) := by ring
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hyE
      exact (h_inner y hyE).1
    · have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          c * (‖f y * shiftedLaplacianWeight d R σ y‖ +
            |f x₀| * shiftedLaplacianWeight d R σ y)) (volume.restrict E) :=
        ((hf_int.norm.add ((integrable_shiftedLaplacianWeight d hR σ).const_mul |f x₀|)).const_mul
          c).restrict
      refine hdom.mono' hG_meas.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hyE
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)]
      exact (h_inner y hyE).2
  refine IntegrableOn.congr_fun hG_int.integral_prod_left (fun s _ ↦ ?_) measurableSet_Ioi
  change (∫ y in E, G (s, y)) =
    (∫ y in E, shiftedLaplacianHeatKernel d R s x₀ y * (f y - f x₀)) / s ^ (1 + σ)
  rw [show (fun y ↦ G (s, y)) = fun y ↦ (s ^ (1 + σ))⁻¹ *
      (shiftedLaplacianHeatKernel d R s x₀ y * (f y - f x₀)) by ext y; dsimp only [G]; ring,
    integral_const_mul, div_eq_inv_mul]

/-- **Global `L^σ`-admissibility for the shifted Laplacian `L = -Δ + R`** (first conclusion of
Theorem 5.2, `\label{th3}`): for `R > 0`, `σ ∈ (0, 1)`, `f ∈ L^1(Φ^L_σ)`, and `f ∈ 𝒟^{2σ}(x₀)`,
`s ↦ (e^{-s L} f(x₀) - f(x₀)) / s^{1 + σ}` is integrable on `(0, ∞)`. -/
theorem isFractionalAdmissible_shiftedLaplacian (d : ℕ) {R σ : ℝ}
    (hR : 0 < R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : weightedL1 (shiftedLaplacianWeight d R σ) f)
    (hsmooth : IsAlphaSmoothAt (2 * σ) f x₀) :
    IsFractionalAdmissible (shiftedLaplacianHeatKernel d R) σ f x₀ := by
  let δ : ℝ := 3 * max ‖x₀‖ 1
  have hδ : 0 < δ := by
    have : (1 : ℝ) ≤ max ‖x₀‖ 1 := le_max_right _ _
    dsimp only [δ]; linarith
  have h_near : IntegrableOn (fun s : ℝ ↦
      localHeatDiffIntegral (shiftedLaplacianHeatKernel d R) δ f x₀ s / s ^ (1 + σ))
      (Set.Ioi 0) volume := by
    refine integrableOn_localHeatDiffIntegral_of_radial_isAlphaSmoothAt hδ
      measurableSet_Ioi Subset.rfl
      (measurable_shiftedLaplacianHeatKernel_uncurry d R x₀)
      (fun _ hs y ↦ shiftedLaplacianHeatKernel_nonneg d R hs x₀ y)
      (fun s _ z ↦ shiftedLaplacianHeatKernel_radial d R s x₀ z)
      ?_ ?_ hsmooth
    · obtain ⟨C, _, hC⟩ := exists_shiftedLaplacianHeatKernel_le d hR
      exact fun s hs ↦ ⟨C * (1 + s ^ (-(d : ℝ) / 2)), fun y _ ↦ hC s hs x₀ y⟩
    · obtain ⟨c₁, hc₁, hK⟩ := exists_shiftedLaplacianKernel_le_rpow d hR hσ0
      refine ⟨c₁, hc₁, fun y _ hy0 ↦ ?_⟩
      have hne : x₀ ≠ x₀ + y := fun heq ↦ hy0 (by simpa using heq.symm)
      obtain ⟨hint, hle⟩ := hK x₀ (x₀ + y) hne
      rw [shiftedLaplacianKernel_def] at hle
      have hnorm : ‖x₀ - (x₀ + y)‖ = ‖y‖ := by rw [sub_add_cancel_left, norm_neg]
      rw [hnorm] at hle
      exact ⟨hint, hle⟩
  have h_far : IntegrableOn (fun s : ℝ ↦
      (∫ y in (Metric.ball x₀ δ)ᶜ, shiftedLaplacianHeatKernel d R s x₀ y * (f y - f x₀)) /
        s ^ (1 + σ))
      (Set.Ioi 0) volume :=
    integrableOn_far_shiftedLaplacianHeatDiff hR hσ0 hf x₀
  have h_eig : IntegrableOn (fun s : ℝ ↦ (f x₀ * Real.exp (-s * R) - f x₀) / s ^ (1 + σ))
      (Set.Ioi 0) volume := by
    have hψ := (isFractionalAdmissible_def _ _ _ _).mp
      (isFractionalAdmissible_of_isRegularPositiveEigenfunction hσ0 hσ1
        (isRegularPositiveEigenfunction_shiftedLaplacian d hR.le) x₀)
    refine IntegrableOn.congr_fun (hψ.const_mul (f x₀)) (fun s (hs : 0 < s) ↦ ?_)
      measurableSet_Ioi
    rw [heatSemigroup_def, integral_shiftedLaplacianHeatKernel_const_one d R hs x₀]
    ring
  rw [isFractionalAdmissible_def]
  refine IntegrableOn.congr_fun ((h_near.add h_far).add h_eig) (fun s (hs : 0 < s) ↦ ?_)
    measurableSet_Ioi
  dsimp only [Pi.add_apply]
  rw [← add_div, ← add_div, ← heatSemigroup_sub_mul_exp_eq_integral hR hσ0 hs hf x₀]
  ring_nf

/-- **Theorem 5.2 (`\label{th3}`)** for the shifted Laplacian `L = -Δ + R` (`R > 0`):
for `σ ∈ (0, 1)`, `f ∈ L^1(Φ^L_σ)`, and `f ∈ 𝒟^{2σ}(x₀)`, `f` is `L^σ`-admissible at `x₀` and the
Stinga–Torrea boundary derivative `-c_σ t^{1 - 2σ} ∂_t P^{σ, L}_t f(x₀)` converges to `L^σ f(x₀)`
as `t → 0⁺`. -/
theorem shiftedLaplacian_fractionalPower_eq_stingaTorrea (d : ℕ) {R σ : ℝ}
    (hR : 0 < R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : weightedL1 (shiftedLaplacianWeight d R σ) f)
    (hsmooth : IsAlphaSmoothAt (2 * σ) f x₀) :
    IsFractionalAdmissible (shiftedLaplacianHeatKernel d R) σ f x₀ ∧
      Tendsto (fun t : ℝ ↦ -stingaTorreaConst σ * t ^ (1 - 2 * σ) *
          deriv (fun τ ↦ poissonSemigroup (shiftedLaplacianHeatKernel d R) σ τ f x₀) t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fractionalPower (shiftedLaplacianHeatKernel d R) σ f x₀)) := by
  have hadm := isFractionalAdmissible_shiftedLaplacian d hR hσ0 hσ1 hf hsmooth
  refine ⟨hadm, ?_⟩
  obtain ⟨C, hC, hcrude⟩ := exists_shiftedLaplacianHeatKernel_le d hR
  exact tendsto_stingaTorrea_poissonSemigroup hσ0 hσ1
    (measurable_shiftedLaplacianHeatKernel_uncurry d R x₀)
    (fun _ hs y ↦ shiftedLaplacianHeatKernel_nonneg d R hs x₀ y)
    ⟨C, hC, fun s hs z ↦ hcrude s hs x₀ z⟩
    (measurable_shiftedLaplacianWeight d R σ)
    (shiftedLaplacianWeight_pos d R σ)
    (fun τ hτ ↦
      let ⟨_, _, c₂, hc₂, hbd⟩ := exists_bounds_shiftedLaplacianPoissonKernel d hR hσ0 hσ1 hτ x₀
      ⟨c₂, hc₂, fun y ↦ (hbd y).2⟩)
    hf hadm

end Theorem52

end Papers.arxiv_2211_06359

end

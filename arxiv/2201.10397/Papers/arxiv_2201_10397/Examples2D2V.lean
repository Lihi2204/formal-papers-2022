module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10397.ContinuousBalance

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2201_10397.ContinuousWeightedL2

/-!
# Section 5 2D2V Vlasov--Poisson Initial Conditions and Exact Moments

Formalizes the Section 5 2D2V continuous initial conditions (2D2V weak Landau damping and
two-stream instability) and their exact macroscopic moments ($\rho$, $\mathbf{J}$, $\kappa$)
from Guo--Qiu (`arXiv:2201.10397`, Section 5; `numerical.tex`, Examples 5.4--5.5).

## Main declarations

* `weakLandauInit2D`, `weakLandauInit2D_default`, `weakLandauInit2D_moments`
  (`\label{ex:weak2d}`, `\label{eq:weak}`).
* `twoStreamInit2D`, `twoStreamInit2D_default`, `twoStreamInit2D_moments`
  (`\label{ex:two2d}`, `\label{eq:two2d}`).
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open MeasureTheory Polynomial

/-! ### 1. 2D2V Continuous Initial Conditions and Exact Moments (`ex:weak2d`, `ex:two2d`) -/

section Examples2D2V

/-- 2D2V weak Landau damping initial condition (`\label{ex:weak2d}`, `\label{eq:weak}`):
$f(\mathbf{x}, \mathbf{v}, 0) = \frac{1}{2\pi}(1 + \alpha(\cos(k x_1) + \cos(k x_2)))
\exp(-|\mathbf{v}|^2 / 2)$. -/
noncomputable def weakLandauInit2D (α k : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * (1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1))) *
    Real.exp (-(‖v‖ ^ 2 / 2))

theorem weakLandauInit2D_def (α k : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    weakLandauInit2D α k x v =
      (2 * Real.pi)⁻¹ * (1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1))) *
        Real.exp (-(‖v‖ ^ 2 / 2)) := rfl

/-- Default Example 5.4 (`\label{ex:weak2d}`) parameters: $\alpha = 0.01$, $k = 0.5$. -/
noncomputable def weakLandauInit2D_default :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  weakLandauInit2D (1 / 100) (1 / 2)

/-- 2D2V two-stream instability initial condition (`\label{ex:two2d}`, `\label{eq:two2d}`):
$f(\mathbf{x}, \mathbf{v}, 0) = \frac{1}{8\pi}(1 + \alpha(\cos(k x_1) + \cos(k x_2)))
\prod_{m=1}^2 (\exp(-(v_m - v_0)^2/2) + \exp(-(v_m + v_0)^2/2))$. -/
noncomputable def twoStreamInit2D (α k v₀ : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * (2 * Real.pi))⁻¹ * (1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1))) *
    ((Real.exp (-((v 0 - v₀) ^ 2 / 2)) + Real.exp (-((v 0 + v₀) ^ 2 / 2))) *
      (Real.exp (-((v 1 - v₀) ^ 2 / 2)) + Real.exp (-((v 1 + v₀) ^ 2 / 2))))

theorem twoStreamInit2D_def (α k v₀ : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    twoStreamInit2D α k v₀ x v =
      (4 * (2 * Real.pi))⁻¹ * (1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1))) *
        ((Real.exp (-((v 0 - v₀) ^ 2 / 2)) + Real.exp (-((v 0 + v₀) ^ 2 / 2))) *
          (Real.exp (-((v 1 - v₀) ^ 2 / 2)) + Real.exp (-((v 1 + v₀) ^ 2 / 2)))) := rfl

/-- Default Example 5.5 (`\label{ex:two2d}`) parameters: $\alpha = 0.001$, $k = 0.2$,
$v_0 = 2.4$. -/
noncomputable def twoStreamInit2D_default :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  twoStreamInit2D (1 / 1000) (1 / 5) (12 / 5)

private lemma integral_euclidean2_sep (g₁ g₂ : ℝ → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 2), g₁ (v 0) * g₂ (v 1)) =
      (∫ u : ℝ, g₁ u) * (∫ u : ℝ, g₂ u) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 2) ↦ g₁ (v 0) * g₂ (v 1)) =
      fun v ↦ g₁ (e v).1 * g₂ (e v).2 := rfl
  rw [hcomp, he.integral_comp' (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2)]
  exact integral_prod_mul g₁ g₂

private lemma integral_even_smul_eq_zero {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (heven : ∀ v, h (-v) = h v) :
    (∫ v : EuclideanSpace ℝ (Fin d), h v • v) = 0 := by
  have hneg : (∫ v : EuclideanSpace ℝ (Fin d), h v • v) =
      -(∫ v : EuclideanSpace ℝ (Fin d), h v • v) := by
    calc (∫ v : EuclideanSpace ℝ (Fin d), h v • v)
        = ∫ v : EuclideanSpace ℝ (Fin d), h (-v) • (-v) := (integral_neg_eq_self _ _).symm
      _ = ∫ v : EuclideanSpace ℝ (Fin d), -(h v • v) := by
          refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only; rw [heven v, smul_neg]
      _ = -(∫ v : EuclideanSpace ℝ (Fin d), h v • v) := integral_neg _
  have h2 : (2 : ℝ) • (∫ v : EuclideanSpace ℝ (Fin d), h v • v) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma euclidean2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma integrable_euclidean2_sep {g₁ g₂ : ℝ → ℝ} (h₁ : Integrable g₁) (h₂ : Integrable g₂) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ g₁ (v 0) * g₂ (v 1)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact (he.integrable_comp_emb e.measurableEmbedding).mpr (h₁.mul_prod h₂)

private lemma twoStream1D_factor_integrals (v₀ : ℝ) :
    let g : ℝ → ℝ := fun u ↦
      Real.exp (-((u - v₀) ^ 2 / 2)) + Real.exp (-((u + v₀) ^ 2 / 2))
    Integrable g ∧ Integrable (fun u ↦ u ^ 2 * g u) ∧
      (∫ u, g u) = 2 * Real.sqrt (2 * Real.pi) ∧
      (∫ u, u ^ 2 * g u) = 2 * (1 + v₀ ^ 2) * Real.sqrt (2 * Real.pi) := by
  intro g
  have h0s : Integrable stdGaussianWeight := (integrable_poly_mul_gaussianWeight (a := 1 / 2)
    (by norm_num) 1).congr (ae_of_all _ fun u ↦ by simp [stdGaussianWeight_def])
  have h1s : Integrable (fun u ↦ u * stdGaussianWeight u) := (integrable_poly_mul_gaussianWeight
    (a := 1 / 2) (by norm_num) X).congr (ae_of_all _ fun u ↦ by simp [stdGaussianWeight_def])
  have h2s : Integrable (fun u ↦ u ^ 2 * stdGaussianWeight u) := (integrable_poly_mul_gaussianWeight
    (a := 1 / 2) (by norm_num) (X ^ 2)).congr (ae_of_all _ fun u ↦ by simp [stdGaussianWeight_def])
  obtain ⟨m0, _, m2, _, m1, _, _⟩ := contWeightedMoments_std
  simp only [contWeightedNormSq_def, contWeightedInner_def, one_mul, id_eq] at m0 m2 m1
  have hshift : ∀ a : ℝ,
      Integrable (fun u ↦ Real.exp (-((u - a) ^ 2 / 2))) ∧
      Integrable (fun u ↦ u ^ 2 * Real.exp (-((u - a) ^ 2 / 2))) ∧
      (∫ u, Real.exp (-((u - a) ^ 2 / 2))) = Real.sqrt (2 * Real.pi) ∧
      (∫ u, u ^ 2 * Real.exp (-((u - a) ^ 2 / 2))) =
        (1 + a ^ 2) * Real.sqrt (2 * Real.pi) := fun a ↦ by
    have heq0 : (fun u ↦ Real.exp (-((u - a) ^ 2 / 2))) = fun u ↦ stdGaussianWeight (u - a) := by
      ext u; simp [stdGaussianWeight_apply]
    have hi0 : Integrable (fun u ↦ stdGaussianWeight (u - a)) := h0s.comp_sub_right a
    have hi1 : Integrable (fun u ↦ (u - a) * stdGaussianWeight (u - a)) := h1s.comp_sub_right a
    have hi2 : Integrable (fun u ↦ (u - a) ^ 2 * stdGaussianWeight (u - a)) := h2s.comp_sub_right a
    have heq2 : (fun u ↦ u ^ 2 * Real.exp (-((u - a) ^ 2 / 2))) =
        fun u ↦ ((u - a) ^ 2 * stdGaussianWeight (u - a) +
          (2 * a) * ((u - a) * stdGaussianWeight (u - a))) +
          a ^ 2 * stdGaussianWeight (u - a) := by
      ext u; rw [stdGaussianWeight_apply]; ring
    have hi12 : Integrable (fun u ↦ (u - a) ^ 2 * stdGaussianWeight (u - a) +
        (2 * a) * ((u - a) * stdGaussianWeight (u - a))) := hi2.add (hi1.const_mul (2 * a))
    refine ⟨heq0 ▸ hi0, heq2 ▸ hi12.add (hi0.const_mul (a ^ 2)), ?_, ?_⟩
    · rw [heq0, integral_sub_right_eq_self stdGaussianWeight a, m0]
    · rw [heq2, integral_add hi12 (hi0.const_mul _), integral_add hi2 (hi1.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_sub_right_eq_self (fun u ↦ u ^ 2 * stdGaussianWeight u) a,
        integral_sub_right_eq_self (fun u ↦ u * stdGaussianWeight u) a,
        integral_sub_right_eq_self stdGaussianWeight a, m2, m1, m0]; ring
  obtain ⟨h0p, h2p, hp0, hp2⟩ := hshift v₀
  obtain ⟨h0m, h2m, hm0, hm2⟩ := hshift (-v₀)
  have hsub_neg : ∀ u : ℝ, u - -v₀ = u + v₀ := fun u ↦ sub_neg_eq_add u v₀
  simp_rw [hsub_neg] at h0m h2m hm0 hm2
  have hg2 : (fun u ↦ u ^ 2 * g u) =
      fun u ↦ u ^ 2 * Real.exp (-((u - v₀) ^ 2 / 2)) +
        u ^ 2 * Real.exp (-((u + v₀) ^ 2 / 2)) := by ext u; dsimp only [g]; ring
  refine ⟨h0p.add h0m, hg2 ▸ h2p.add h2m, ?_, ?_⟩
  · rw [show g = _ from rfl, integral_add h0p h0m, hp0, hm0]; ring
  · rw [hg2, integral_add h2p h2m, hp2, hm2]; ring

/-- **Exact macroscopic moments `(ρ, J, κ)` of Example 5.4 (`weakLandauInit2D`)**
(`\label{ex:weak2d}`, `\label{eq:weak}`). -/
theorem weakLandauInit2D_moments (α k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    contMassDensity (weakLandauInit2D α k) x =
        1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1)) ∧
    contCurrentDensity (weakLandauInit2D α k) x = 0 ∧
    contKineticEnergy (weakLandauInit2D α k) x =
        1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1)) := by
  let A : ℝ := 1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1))
  have h0s : Integrable stdGaussianWeight := (integrable_poly_mul_gaussianWeight (a := 1 / 2)
    (by norm_num) 1).congr (ae_of_all _ fun u ↦ by simp [stdGaussianWeight_def])
  have h2s : Integrable (fun u ↦ u ^ 2 * stdGaussianWeight u) := (integrable_poly_mul_gaussianWeight
    (a := 1 / 2) (by norm_num) (X ^ 2)).congr (ae_of_all _ fun u ↦ by simp [stdGaussianWeight_def])
  obtain ⟨m0, _, m2, _⟩ := contWeightedMoments_std
  simp only [contWeightedNormSq_def, contWeightedInner_def, one_mul] at m0 m2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt hpi.le
  have hsep : ∀ v : EuclideanSpace ℝ (Fin 2),
      weakLandauInit2D α k x v =
        ((2 * Real.pi)⁻¹ * A) * (stdGaussianWeight (v 0) * stdGaussianWeight (v 1)) := fun v ↦ by
    rw [weakLandauInit2D_def, euclidean2_norm_sq, stdGaussianWeight_apply, stdGaussianWeight_apply,
      ← Real.exp_add]; congr 1; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [contMassDensity_def]
    simp_rw [hsep, integral_const_mul, integral_euclidean2_sep, m0, hsq]
    have hne : (2 * Real.pi) ≠ 0 := hpi.ne'; dsimp only [A]; field_simp
  · rw [contCurrentDensity_def]
    exact integral_even_smul_eq_zero (weakLandauInit2D α k x) fun v ↦ by simp [weakLandauInit2D_def]
  · rw [contKineticEnergy_def]
    have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2 * weakLandauInit2D α k x v) =
        fun v ↦ ((2 * Real.pi)⁻¹ * A) *
          (((v 0) ^ 2 * stdGaussianWeight (v 0)) * stdGaussianWeight (v 1) +
            stdGaussianWeight (v 0) * ((v 1) ^ 2 * stdGaussianWeight (v 1))) := by
      ext v; rw [hsep, euclidean2_norm_sq]; ring
    rw [hfun, integral_const_mul,
      integral_add (integrable_euclidean2_sep h2s h0s) (integrable_euclidean2_sep h0s h2s),
      integral_euclidean2_sep (fun u ↦ u ^ 2 * stdGaussianWeight u) stdGaussianWeight,
      integral_euclidean2_sep stdGaussianWeight (fun u ↦ u ^ 2 * stdGaussianWeight u),
      m0, m2, hsq]
    have hne : (2 * Real.pi) ≠ 0 := hpi.ne'; dsimp only [A]; field_simp; ring

/-- **Exact macroscopic moments `(ρ, J, κ)` of Example 5.5 (`twoStreamInit2D`)**
(`\label{ex:two2d}`, `\label{eq:two2d}`). -/
theorem twoStreamInit2D_moments (α k v₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    contMassDensity (twoStreamInit2D α k v₀) x =
        1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1)) ∧
    contCurrentDensity (twoStreamInit2D α k v₀) x = 0 ∧
    contKineticEnergy (twoStreamInit2D α k v₀) x =
        (1 + v₀ ^ 2) * (1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1))) := by
  let A : ℝ := 1 + α * (Real.cos (k * x 0) + Real.cos (k * x 1))
  let g : ℝ → ℝ := fun u ↦ Real.exp (-((u - v₀) ^ 2 / 2)) + Real.exp (-((u + v₀) ^ 2 / 2))
  obtain ⟨hg0, hg2, hm0, hm2⟩ := twoStream1D_factor_integrals v₀
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt hpi.le
  have hsep : ∀ v : EuclideanSpace ℝ (Fin 2),
      twoStreamInit2D α k v₀ x v = ((4 * (2 * Real.pi))⁻¹ * A) * (g (v 0) * g (v 1)) := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [contMassDensity_def]
    simp_rw [hsep]; rw [integral_const_mul, integral_euclidean2_sep g g]
    dsimp only [g]; rw [hm0]
    have hne : (2 * Real.pi) ≠ 0 := hpi.ne'
    calc (4 * (2 * Real.pi))⁻¹ * A * (2 * Real.sqrt (2 * Real.pi) * (2 * Real.sqrt (2 * Real.pi)))
        = (4 * (2 * Real.pi))⁻¹ * A * (4 * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) :=
          by ring
      _ = A := by rw [hsq]; field_simp
  · rw [contCurrentDensity_def]
    exact integral_even_smul_eq_zero (twoStreamInit2D α k v₀ x) fun v ↦ by
      simp only [twoStreamInit2D_def, PiLp.neg_apply]
      congr 1; congr 1 <;> (rw [show (-v _ - v₀) ^ 2 = (v _ + v₀) ^ 2 by ring,
        show (-v _ + v₀) ^ 2 = (v _ - v₀) ^ 2 by ring, add_comm])
  · rw [contKineticEnergy_def]
    have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2 * twoStreamInit2D α k v₀ x v) =
        fun v ↦ ((4 * (2 * Real.pi))⁻¹ * A) *
          (((v 0) ^ 2 * g (v 0)) * g (v 1) + g (v 0) * ((v 1) ^ 2 * g (v 1))) := by
      ext v; rw [hsep, euclidean2_norm_sq]; ring
    rw [hfun, integral_const_mul,
      integral_add (integrable_euclidean2_sep hg2 hg0) (integrable_euclidean2_sep hg0 hg2),
      integral_euclidean2_sep (fun u ↦ u ^ 2 * g u) g,
      integral_euclidean2_sep g (fun u ↦ u ^ 2 * g u)]
    dsimp only [g]; rw [hm0, hm2]
    have hne : (2 * Real.pi) ≠ 0 := hpi.ne'
    calc (1 / 2 : ℝ) * ((4 * (2 * Real.pi))⁻¹ * A *
          (2 * (1 + v₀ ^ 2) * Real.sqrt (2 * Real.pi) * (2 * Real.sqrt (2 * Real.pi)) +
            2 * Real.sqrt (2 * Real.pi) * (2 * (1 + v₀ ^ 2) * Real.sqrt (2 * Real.pi))))
        = (4 * (2 * Real.pi))⁻¹ * ((1 + v₀ ^ 2) * A) *
            (4 * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) := by ring
      _ = (1 + v₀ ^ 2) * A := by rw [hsq]; field_simp

end Examples2D2V

end Papers.arxiv_2201_10397

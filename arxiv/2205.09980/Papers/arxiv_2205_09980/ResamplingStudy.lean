module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Michel Mandjes, Liron
   Ravner, "Input estimation from discrete workload observations in a L\'evy-driven storage
   system", arXiv:2205.09980, https://arxiv.org/abs/2205.09980, DOI:
   https://doi.org/10.1016/j.spl.2024.110250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09980.CentralLimit
public import PaperLib.Probability.LevyProcess.ParametricSubordinator

import PaperLib.Probability.LevyProcess.SubordinatorFourier
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.InverseGaussian.Moments

/-!
# Section 6: Superposition Model, Compound-Poisson Truncation, Resampling, and Errata

Formalizes the mathematical content of Section 6 (`\ref{sec:sim}`,
`Input_estimation_arxiv.tex:417–576`) in Nieman, Mandjes, and Ravner:
- Superposition `J = J_1 + J_2` of a Gamma subordinator `(γ, β)` and an inverse Gaussian
  subordinator `(λ, μ)`: Lévy density, Laplace exponents, exact first moment `γ / β + μ`, and
  Blumenthal–Getoor index `1 / 2`.
- Compound-Poisson truncation `\eqref{e:apprPois}` (`compoundTruncMeasure Q ε`): finite intensity,
  convergence of Lévy exponents and first moments as `ε → 0⁺`, `blumenthalGetoorIndex = 0`, and
  both consistency (`\ref{t:cons}`) and CLT (`\ref{t:clt}`) for `J_ε`.
- Resampling estimator `resamplingEstimator`: almost-sure consistency for fixed `K ≥ 1` and exact
  `1 / K` variance reduction across independent resampling replicates.
- Formal disproofs and repairs for the numerical parameter choice
  `(\gamma, \beta, \mu, \lambda) = (2, 5, 1, 2/5)` (`Input_estimation_arxiv.tex:427`, repaired to
  `(2, 5, 2/5, 1)`), the CLT scaling-exponent assertion at `β = 1 / 2`
  (`Input_estimation_arxiv.tex:445`), and the `(\delta, \epsilon) = (\beta_0, \beta_0^2)` step in
  the proof of Theorem `\ref{t:clt}` (`Input_estimation_arxiv.tex:405`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_09980

/-! ### Gamma + Inverse Gaussian Input Superposition (`\ref{sec:sim}`) -/

section GammaAddInverseGaussian

private theorem integrableOn_one_sub_exp_neg {Q : Measure ℝ}
    (hQ : ProbabilityTheory.IsSubordinatorLevyMeasure Q) {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-α * x)) (Ioi (0 : ℝ)) Q := by
  refine (hQ.integrableOn_min_one.const_mul (max 1 α)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le])))]
  rcases le_total 1 x with hx1 | hx1
  · rw [min_eq_left hx1, mul_one]; linarith [Real.exp_pos (-α * x), le_max_left (1 : ℝ) α]
  · rw [min_eq_right hx1]
    exact (by linarith [Real.add_one_le_exp (-α * x)] :
      1 - Real.exp (-α * x) ≤ α * x).trans (mul_le_mul_of_nonneg_right (le_max_right 1 α) hx.le)

/-- Combined Lévy density of the independent Gamma`(γ, β)` and inverse Gaussian`(μ, lam)`
subordinator superposition (`Input_estimation_arxiv.tex:426`). -/
def gammaAddIGDensity (γ β μ lam x : ℝ) : ℝ :=
  ProbabilityTheory.gammaLevyDensity γ β⁻¹ x +
    ProbabilityTheory.inverseGaussianLevyDensity (Real.sqrt lam) (Real.sqrt lam / μ) x

theorem gammaAddIGDensity_def (γ β μ lam : ℝ) :
    gammaAddIGDensity γ β μ lam = fun x ↦ ProbabilityTheory.gammaLevyDensity γ β⁻¹ x +
      ProbabilityTheory.inverseGaussianLevyDensity (Real.sqrt lam) (Real.sqrt lam / μ) x := by
  ext x; rw [gammaAddIGDensity]

@[simp] theorem gammaAddIGDensity_apply (γ β μ lam x : ℝ) :
    gammaAddIGDensity γ β μ lam x = ProbabilityTheory.gammaLevyDensity γ β⁻¹ x +
      ProbabilityTheory.inverseGaussianLevyDensity (Real.sqrt lam) (Real.sqrt lam / μ) x := by
  rw [gammaAddIGDensity]

theorem gammaAddIGDensity_of_pos {γ β μ lam x : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 < μ)
    (hlam : 0 < lam) (hx : 0 < x) :
    gammaAddIGDensity γ β μ lam x = γ * x⁻¹ * Real.exp (-β * x) +
      Real.sqrt (lam / (2 * Real.pi)) * x ^ (-(3 / 2 : ℝ)) *
        Real.exp (-lam * x / (2 * μ ^ 2)) := by
  have hδ : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hγ_ig : 0 < Real.sqrt lam / μ := div_pos hδ hμ
  rw [gammaAddIGDensity,
    ProbabilityTheory.gammaLevyDensity_of_pos hγ (inv_pos.mpr hβ) hx,
    ProbabilityTheory.inverseGaussianLevyDensity_of_pos hδ hγ_ig hx]
  have h1 : γ / x * Real.exp (-(x / β⁻¹)) = γ * x⁻¹ * Real.exp (-β * x) := by
    rw [div_eq_mul_inv, show -(x / β⁻¹) = -β * x by field_simp [hβ.ne']]
  have h2 : Real.sqrt lam / Real.sqrt (2 * Real.pi * x ^ 3) =
      Real.sqrt (lam / (2 * Real.pi)) * x ^ (-(3 / 2 : ℝ)) := by
    have hx3 : x ^ (-(3 / 2 : ℝ)) = (Real.sqrt (x ^ 3))⁻¹ := by
      rw [show -(3 / 2 : ℝ) = -((3 : ℕ) * (1 / 2 : ℝ)) by norm_num, Real.rpow_neg hx.le,
        Real.rpow_natCast_mul hx.le, ← Real.sqrt_eq_rpow]
    rw [hx3, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_div hlam.le, div_eq_mul_inv]
    ring
  have h3 : -(1 / 2 : ℝ) * (Real.sqrt lam / μ) ^ 2 * x = -lam * x / (2 * μ ^ 2) := by
    rw [div_pow, Real.sq_sqrt hlam.le]
    ring
  rw [h1, h2, h3]

/-- Combined Lévy measure `gammaLevyMeasure γ β⁻¹ + inverseGaussianLevyMeasure (√lam) (√lam / μ)`
of the Section 6 superposition model. -/
def gammaAddIGLevyMeasure (γ β μ lam : ℝ) : Measure ℝ :=
  ProbabilityTheory.gammaLevyMeasure γ β⁻¹ +
    ProbabilityTheory.inverseGaussianLevyMeasure (Real.sqrt lam) (Real.sqrt lam / μ)

theorem gammaAddIGLevyMeasure_def (γ β μ lam : ℝ) :
    gammaAddIGLevyMeasure γ β μ lam =
      ProbabilityTheory.gammaLevyMeasure γ β⁻¹ +
        ProbabilityTheory.inverseGaussianLevyMeasure (Real.sqrt lam) (Real.sqrt lam / μ) := by
  rw [gammaAddIGLevyMeasure]

theorem gammaAddIGLevyMeasure_eq_withDensity (γ β μ lam : ℝ) :
    gammaAddIGLevyMeasure γ β μ lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (gammaAddIGDensity γ β μ lam x) := by
  have hadd : (fun x ↦ ENNReal.ofReal (gammaAddIGDensity γ β μ lam x)) =
      (fun x ↦ ENNReal.ofReal (ProbabilityTheory.gammaLevyDensity γ β⁻¹ x)) +
        fun x ↦ ENNReal.ofReal
          (ProbabilityTheory.inverseGaussianLevyDensity (Real.sqrt lam) (Real.sqrt lam / μ) x) :=
    funext fun x ↦ ENNReal.ofReal_add (ProbabilityTheory.gammaLevyDensity_nonneg _ _ x)
      (ProbabilityTheory.inverseGaussianLevyDensity_nonneg _ _ x)
  rw [gammaAddIGLevyMeasure_def, ProbabilityTheory.gammaLevyMeasure_def,
    ProbabilityTheory.inverseGaussianLevyMeasure_def, hadd,
    withDensity_add_left (ProbabilityTheory.measurable_gammaLevyDensity γ β⁻¹).ennreal_ofReal]

/-- Gamma input subordinator Laplace exponent `γ * log (β / (β + α))`
(`Input_estimation_arxiv.tex:420`). -/
theorem gammaStorage_laplace_subordinator {γ β t α : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (ht : 0 ≤ t)
    (hα : 0 ≤ α) :
    ∫ ω, Real.exp (-α * ProbabilityTheory.gammaProcess γ β⁻¹ t ω)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod
          (ProbabilityTheory.gammaLevyMeasure γ β⁻¹)).poissonLaw =
      Real.exp (t * (γ * Real.log (β / (β + α)))) := by
  have hlaw := ProbabilityTheory.hasZeroDriftSubordinatorLaw_gammaProcess hγ (inv_pos.mpr hβ)
  rw [hlaw.2.2 ht hα,
    ProbabilityTheory.integral_Ioi_one_sub_exp_gammaLevyMeasure hγ (inv_pos.mpr hβ) hα]
  have hinv : (1 + β⁻¹ * α)⁻¹ = β / (β + α) := by field_simp [hβ.ne']
  congr 1
  rw [show -t * (γ * Real.log (1 + β⁻¹ * α)) = t * (γ * -Real.log (1 + β⁻¹ * α)) by ring,
    ← Real.log_inv, hinv]

/-- Inverse Gaussian input subordinator Laplace exponent
`(lam / μ) * (1 - √(1 + 2 * μ ^ 2 * α / lam))` (`Input_estimation_arxiv.tex:424`). -/
theorem inverseGaussianStorage_laplace_subordinator {lam μ t α : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (ht : 0 ≤ t) (hα : 0 ≤ α) :
    ∫ ω, Real.exp (-α * ProbabilityTheory.inverseGaussianProcess
          (Real.sqrt lam) (Real.sqrt lam / μ) t ω)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod
          (ProbabilityTheory.inverseGaussianLevyMeasure
            (Real.sqrt lam) (Real.sqrt lam / μ))).poissonLaw =
      Real.exp (t * ((lam / μ) * (1 - Real.sqrt (1 + 2 * μ ^ 2 * α / lam)))) := by
  have hδ : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hγ_ig : 0 < Real.sqrt lam / μ := div_pos hδ hμ
  have hlaw := ProbabilityTheory.hasZeroDriftSubordinatorLaw_inverseGaussianProcess hδ hγ_ig
  rw [hlaw.2.2 ht hα,
    ProbabilityTheory.integral_Ioi_one_sub_exp_inverseGaussianLevyMeasure hδ hγ_ig hα]
  have hrad : (Real.sqrt lam / μ) ^ 2 + 2 * α =
      (lam / μ ^ 2) * (1 + 2 * μ ^ 2 * α / lam) := by
    rw [div_pow, Real.sq_sqrt hlam.le]
    field_simp [hlam.ne', hμ.ne']
  have hsq : Real.sqrt ((Real.sqrt lam / μ) ^ 2 + 2 * α) =
      (Real.sqrt lam / μ) * Real.sqrt (1 + 2 * μ ^ 2 * α / lam) := by
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div hlam.le, Real.sqrt_sq hμ.le]
  rw [hsq]
  congr 1
  have hsq2 : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  calc -t * (Real.sqrt lam * ((Real.sqrt lam / μ) *
          Real.sqrt (1 + 2 * μ ^ 2 * α / lam) - Real.sqrt lam / μ))
      = (Real.sqrt lam * Real.sqrt lam) * (t / μ *
          (1 - Real.sqrt (1 + 2 * μ ^ 2 * α / lam))) := by ring
    _ = lam * (t / μ * (1 - Real.sqrt (1 + 2 * μ ^ 2 * α / lam))) := by rw [hsq2]
    _ = t * ((lam / μ) * (1 - Real.sqrt (1 + 2 * μ ^ 2 * α / lam))) := by ring

/-- Integrability of `id` on `(0, ∞)` under `inverseGaussianLevyMeasure δ γ`. -/
theorem integrableOn_id_inverseGaussianLevyMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    IntegrableOn id (Ioi (0 : ℝ)) (ProbabilityTheory.inverseGaussianLevyMeasure δ γ) := by
  have hmul : IntegrableOn (fun x : ℝ ↦ x * ProbabilityTheory.inverseGaussianLevyDensity δ γ x)
      (Ioi (0 : ℝ)) := by
    have hunion : Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]; constructor
      · intro hx; by_cases hx1 : x < 1
        · exact Or.inl ⟨hx, hx1⟩
        · exact Or.inr (not_lt.mp hx1)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · linarith
    have h1 : IntegrableOn (fun x : ℝ ↦ x * ProbabilityTheory.inverseGaussianLevyDensity δ γ x)
        (Ioo (0 : ℝ) 1) := by
      have hpow : IntegrableOn (fun x : ℝ ↦ (δ / Real.sqrt (2 * Real.pi)) * x ^ (-(1 / 2 : ℝ)))
          (Ioo 0 1) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num)).const_mul _
      refine hpow.mono'
        (measurable_id.mul (ProbabilityTheory.measurable_inverseGaussianLevyDensity δ γ)
          |>.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [ProbabilityTheory.inverseGaussianLevyDensity_of_pos hδ hγ hx.1,
        Real.norm_of_nonneg (mul_nonneg hx.1.le (mul_nonneg (div_nonneg hδ.le (Real.sqrt_nonneg _))
          (Real.exp_nonneg _)))]
      have hx3 : Real.sqrt (2 * Real.pi * x ^ 3) =
          Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by
        rw [Real.sqrt_mul (by positivity), show x ^ 3 = x ^ 2 * x by ring,
          Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.1.le]
      have hxpow : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
        rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
      rw [hx3, hxpow,
        show x * (δ / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) *
            Real.exp (-(1 / 2) * γ ^ 2 * x)) =
            (δ / Real.sqrt (2 * Real.pi) * (Real.sqrt x)⁻¹) *
              Real.exp (-(1 / 2) * γ ^ 2 * x) by
          field_simp [hx.1.ne', (Real.sqrt_pos.mpr hx.1).ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [hx.1.le, sq_nonneg γ]))
    have h2 : IntegrableOn (fun x : ℝ ↦ x * ProbabilityTheory.inverseGaussianLevyDensity δ γ x)
        (Ici (1 : ℝ)) := by
      have hexp : IntegrableOn
          (fun x : ℝ ↦ (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(γ ^ 2 / 2) * x)) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          (integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hγ]) 1)).const_mul _
      refine hexp.mono'
        (measurable_id.mul (ProbabilityTheory.measurable_inverseGaussianLevyDensity δ γ)
          |>.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx1 : (1 : ℝ) ≤ x)
      have hx0 : 0 < x := zero_lt_one.trans_le hx1
      rw [ProbabilityTheory.inverseGaussianLevyDensity_of_pos hδ hγ hx0,
        Real.norm_of_nonneg (mul_nonneg hx0.le (mul_nonneg (div_nonneg hδ.le (Real.sqrt_nonneg _))
          (Real.exp_nonneg _)))]
      have hx3 : Real.sqrt (2 * Real.pi * x ^ 3) =
          Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by
        rw [Real.sqrt_mul (by positivity), show x ^ 3 = x ^ 2 * x by ring,
          Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le]
      have hsq1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
      rw [hx3,
        show x * (δ / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) *
            Real.exp (-(1 / 2) * γ ^ 2 * x)) =
            (δ / (Real.sqrt (2 * Real.pi) * Real.sqrt x)) * Real.exp (-(γ ^ 2 / 2) * x) by
          field_simp [hx0.ne', (Real.sqrt_pos.mpr hx0).ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hδ.le (Real.sqrt_pos.mpr (by positivity))
          (le_mul_of_one_le_right (Real.sqrt_nonneg _) hsq1))
        (Real.exp_nonneg _)
    rw [hunion]
    exact h1.union h2
  rw [IntegrableOn, ProbabilityTheory.inverseGaussianLevyMeasure_def,
    restrict_withDensity measurableSet_Ioi]
  exact (integrable_withDensity_iff
    (ProbabilityTheory.measurable_inverseGaussianLevyDensity δ γ).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr (IntegrableOn.congr_fun hmul
      (fun x _ ↦ by
        rw [id_eq,
          ENNReal.toReal_ofReal (ProbabilityTheory.inverseGaussianLevyDensity_nonneg δ γ x),
          mul_comm])
      measurableSet_Ioi)

/-- First moment of the inverse Gaussian Lévy measure: `∫_{x > 0} x dQ = δ / γ`. -/
theorem integral_Ioi_id_inverseGaussianLevyMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), x ∂ProbabilityTheory.inverseGaussianLevyMeasure δ γ = δ / γ := by
  have hlaw := ProbabilityTheory.hasZeroDriftSubordinatorLaw_inverseGaussianProcess hδ hγ
  have hmean := integrableOn_id_inverseGaussianLevyMeasure hδ hγ
  have h1 := hlaw.integral_eval_eq zero_le_one hmean
  have h2 := TauCeti.Probability.integral_of_hasLaw_inverseGaussianMeasure
    (μ := δ * 1 / γ) (lam := δ ^ 2 * 1 ^ 2) (by positivity) (by positivity)
    (ProbabilityTheory.hasLaw_inverseGaussianProcess hδ hγ zero_lt_one)
  rw [one_mul] at h1
  rw [mul_one] at h2
  exact h1.symm.trans h2

/-- Superposition `J(t)(p₁, p₂) = J₁(t)(p₁) + J₂(t)(p₂)` of independent Gamma`(γ, β)` and inverse
Gaussian`(μ, lam)` subordinators has zero-drift subordinator law with Lévy measure
`gammaAddIGLevyMeasure γ β μ lam`. -/
theorem hasZeroDriftSubordinatorLaw_gammaAddIG {γ β μ lam : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : 0 < μ) (hlam : 0 < lam) :
    ProbabilityTheory.HasZeroDriftSubordinatorLaw
      ((((volume.restrict (Ioi (0 : ℝ))).prod
          (ProbabilityTheory.gammaLevyMeasure γ β⁻¹)).poissonLaw).prod
        (((volume.restrict (Ioi (0 : ℝ))).prod
          (ProbabilityTheory.inverseGaussianLevyMeasure
            (Real.sqrt lam) (Real.sqrt lam / μ))).poissonLaw))
      (fun t p ↦ ProbabilityTheory.gammaProcess γ β⁻¹ t p.1 +
        ProbabilityTheory.inverseGaussianProcess (Real.sqrt lam) (Real.sqrt lam / μ) t p.2)
      (gammaAddIGLevyMeasure γ β μ lam) :=
  ProbabilityTheory.hasZeroDriftSubordinatorLaw_prod_add
    (ProbabilityTheory.hasZeroDriftSubordinatorLaw_gammaProcess hγ (inv_pos.mpr hβ))
    (ProbabilityTheory.hasZeroDriftSubordinatorLaw_inverseGaussianProcess
      (Real.sqrt_pos.mpr hlam) (div_pos (Real.sqrt_pos.mpr hlam) hμ))

theorem integrableOn_id_gammaAddIG {γ β μ lam : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 < μ)
    (hlam : 0 < lam) :
    IntegrableOn id (Ioi (0 : ℝ)) (gammaAddIGLevyMeasure γ β μ lam) :=
  integrableOn_add_measure.mpr
    ⟨ProbabilityTheory.integrableOn_id_gammaLevyMeasure hγ (inv_pos.mpr hβ),
      integrableOn_id_inverseGaussianLevyMeasure (Real.sqrt_pos.mpr hlam)
        (div_pos (Real.sqrt_pos.mpr hlam) hμ)⟩

/-- Exact expected unit input `𝔼[J(1)] = γ / β + μ` (`Input_estimation_arxiv.tex:427`). -/
theorem integral_Ioi_id_gammaAddIG {γ β μ lam : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 < μ)
    (hlam : 0 < lam) :
    ∫ x in Ioi (0 : ℝ), x ∂gammaAddIGLevyMeasure γ β μ lam = γ / β + μ := by
  have h1 : Integrable (fun x : ℝ ↦ x)
      ((ProbabilityTheory.gammaLevyMeasure γ β⁻¹).restrict (Ioi (0 : ℝ))) :=
    ProbabilityTheory.integrableOn_id_gammaLevyMeasure hγ (inv_pos.mpr hβ)
  have hδ : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hγ_ig : 0 < Real.sqrt lam / μ := div_pos hδ hμ
  have h2 : Integrable (fun x : ℝ ↦ x)
      ((ProbabilityTheory.inverseGaussianLevyMeasure
        (Real.sqrt lam) (Real.sqrt lam / μ)).restrict (Ioi (0 : ℝ))) :=
    integrableOn_id_inverseGaussianLevyMeasure hδ hγ_ig
  rw [gammaAddIGLevyMeasure_def, Measure.restrict_add, integral_add_measure h1 h2,
    ProbabilityTheory.integral_Ioi_id_gammaLevyMeasure hγ (inv_pos.mpr hβ),
    integral_Ioi_id_inverseGaussianLevyMeasure hδ hγ_ig]
  field_simp [hβ.ne', hδ.ne', hμ.ne']

/-- Exact net-input storage Laplace exponent of the Section 6 Gamma + inverse Gaussian model
(`Input_estimation_arxiv.tex:420,424`). -/
theorem levyExponent_gammaAddIG {γ β μ lam α : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 < μ)
    (hlam : 0 < lam) (hα : 0 ≤ α) :
    levyExponent (gammaAddIGLevyMeasure γ β μ lam) α =
      α + γ * Real.log (β / (β + α)) +
        (lam / μ) * (1 - Real.sqrt (1 + 2 * μ ^ 2 * α / lam)) := by
  have hδ : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hγ_ig : 0 < Real.sqrt lam / μ := div_pos hδ hμ
  have hQ1 := ProbabilityTheory.isSubordinatorLevyMeasure_gammaLevyMeasure hγ (inv_pos.mpr hβ)
  have hQ2 := ProbabilityTheory.isSubordinatorLevyMeasure_inverseGaussianLevyMeasure hδ hγ_ig
  have hint1 := integrableOn_one_sub_exp_neg hQ1 hα
  have hint2 := integrableOn_one_sub_exp_neg hQ2 hα
  rw [levyExponent_apply, ProbabilityTheory.subordinatorStorageExponent_def,
    gammaAddIGLevyMeasure_def, Measure.restrict_add, integral_add_measure hint1 hint2,
    ProbabilityTheory.integral_Ioi_one_sub_exp_gammaLevyMeasure hγ (inv_pos.mpr hβ) hα,
    ProbabilityTheory.integral_Ioi_one_sub_exp_inverseGaussianLevyMeasure hδ hγ_ig hα]
  have hinv : (1 + β⁻¹ * α)⁻¹ = β / (β + α) := by field_simp [hβ.ne']
  have hrad : (Real.sqrt lam / μ) ^ 2 + 2 * α =
      (lam / μ ^ 2) * (1 + 2 * μ ^ 2 * α / lam) := by
    rw [div_pow, Real.sq_sqrt hlam.le]; field_simp [hlam.ne', hμ.ne']
  have hsq : Real.sqrt ((Real.sqrt lam / μ) ^ 2 + 2 * α) =
      (Real.sqrt lam / μ) * Real.sqrt (1 + 2 * μ ^ 2 * α / lam) := by
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div hlam.le, Real.sqrt_sq hμ.le]
  have hlog : -(γ * Real.log (1 + β⁻¹ * α)) = γ * Real.log (β / (β + α)) := by
    rw [← mul_neg, ← Real.log_inv, hinv]
  have hsq2 : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  rw [hsq]
  have hig : -(Real.sqrt lam * ((Real.sqrt lam / μ) * Real.sqrt (1 + 2 * μ ^ 2 * α / lam) -
      Real.sqrt lam / μ)) = (lam / μ) * (1 - Real.sqrt (1 + 2 * μ ^ 2 * α / lam)) := by
    calc -(Real.sqrt lam * ((Real.sqrt lam / μ) * Real.sqrt (1 + 2 * μ ^ 2 * α / lam) -
            Real.sqrt lam / μ))
        = (Real.sqrt lam * Real.sqrt lam) / μ * (1 - Real.sqrt (1 + 2 * μ ^ 2 * α / lam)) := by
          ring
      _ = (lam / μ) * (1 - Real.sqrt (1 + 2 * μ ^ 2 * α / lam)) := by rw [hsq2]
  linarith

/-- Blumenthal–Getoor index `1 / 2` for `J = J₁ + J₂` (`Input_estimation_arxiv.tex:445`). -/
theorem blumenthalGetoorIndex_gammaAddIG {γ β μ lam : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 < μ)
    (hlam : 0 < lam) :
    ProbabilityTheory.blumenthalGetoorIndex (gammaAddIGLevyMeasure γ β μ lam) = 1 / 2 := by
  have hδ : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hγ_ig : 0 < Real.sqrt lam / μ := div_pos hδ hμ
  have hQ1 :=
    (ProbabilityTheory.isSubordinatorLevyMeasure_gammaLevyMeasure hγ (inv_pos.mpr hβ)).1.1
  have hQ2 :=
    (ProbabilityTheory.isSubordinatorLevyMeasure_inverseGaussianLevyMeasure hδ hγ_ig).1.1
  rw [gammaAddIGLevyMeasure_def, hQ1.blumenthalGetoorIndex_add hQ2,
    ProbabilityTheory.blumenthalGetoorIndex_gammaLevyMeasure hγ (inv_pos.mpr hβ),
    ProbabilityTheory.blumenthalGetoorIndex_inverseGaussianLevyMeasure hδ hγ_ig,
    max_eq_right (by norm_num)]

end GammaAddInverseGaussian

/-! ### Compound-Poisson Truncation Approximation (`\eqref{e:apprPois}`) -/

section CompoundPoissonTruncation

/-- Truncated subordinator `J_ε = prmSubordinator (compoundTruncMeasure Q ε)` has zero-drift
subordinator law for every `ε > 0` (`\eqref{e:apprPois}`). -/
theorem hasZeroDriftSubordinatorLaw_compoundTrunc {Q : Measure ℝ}
    (hQ : ProbabilityTheory.IsSubordinatorLevyMeasure Q) {ε : ℝ} (hε : 0 < ε) :
    let _hfin : IsFiniteMeasure (compoundTruncMeasure Q ε) :=
      isFiniteMeasure_compoundTruncMeasure hQ.1.1 hε
    ProbabilityTheory.HasZeroDriftSubordinatorLaw
      ((volume.restrict (Ioi (0 : ℝ))).prod (compoundTruncMeasure Q ε)).poissonLaw
      (ProbabilityTheory.prmSubordinator (compoundTruncMeasure Q ε))
      (compoundTruncMeasure Q ε) := by
  intro _hfin
  exact ProbabilityTheory.hasZeroDriftSubordinatorLaw_prmSubordinator
    (isSubordinatorLevyMeasure_compoundTruncMeasure hQ hε.le)

/-- For every `ε > 0`, the truncated compound-Poisson measure has Blumenthal–Getoor index `0`. -/
theorem blumenthalGetoorIndex_compoundTruncMeasure {Q : Measure ℝ}
    (hQ : ProbabilityTheory.IsLevyMeasure Q) {ε : ℝ} (hε : 0 < ε) :
    ProbabilityTheory.blumenthalGetoorIndex (compoundTruncMeasure Q ε) = 0 := by
  have _hfin := isFiniteMeasure_compoundTruncMeasure hQ hε
  exact ProbabilityTheory.blumenthalGetoorIndex_eq_zero_of_isFiniteMeasure _

/-- Monotonicity of first moment under truncation: `∫_{x > 0} x dQ_ε ≤ ∫_{x > 0} x dQ`. -/
theorem integrableOn_id_compoundTruncMeasure {Q : Measure ℝ}
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (ε : ℝ) :
    IntegrableOn id (Ioi (0 : ℝ)) (compoundTruncMeasure Q ε) := by
  rw [IntegrableOn, compoundTruncMeasure_def,
    Measure.restrict_restrict measurableSet_Ioi]
  exact hmean.mono_set inter_subset_left

theorem integral_Ioi_id_compoundTruncMeasure_le {Q : Measure ℝ}
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (ε : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ∂compoundTruncMeasure Q ε ≤ ∫ x in Ioi (0 : ℝ), x ∂Q := by
  rw [compoundTruncMeasure_def, Measure.restrict_restrict measurableSet_Ioi]
  exact setIntegral_mono_set hmean (ae_restrict_mem measurableSet_Ioi |>.mono fun _ hx ↦ hx.le)
    (ae_of_all _ fun _ hx ↦ hx.1)

private theorem setIntegral_compoundTruncMeasure_eq_indicator {Q : Measure ℝ}
    (f : ℝ → ℝ) (ε : ℝ) :
    ∫ x in Ioi (0 : ℝ), f x ∂compoundTruncMeasure Q ε =
      ∫ x in Ioi (0 : ℝ), (Ioi ε).indicator f x ∂Q := by
  rw [compoundTruncMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
    setIntegral_indicator measurableSet_Ioi]

/-- Convergence of Lévy exponents `levyExponent (compoundTruncMeasure Q ε) α → levyExponent Q α`
as `ε → 0⁺` for every subordinator Lévy measure `Q` and `α ≥ 0`
(`Input_estimation_arxiv.tex:431,441`). -/
theorem tendsto_levyExponent_compoundTruncMeasure {Q : Measure ℝ}
    (hQ : ProbabilityTheory.IsSubordinatorLevyMeasure Q) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun ε : ℝ ↦ levyExponent (compoundTruncMeasure Q ε) α) (𝓝[>] 0)
      (𝓝 (levyExponent Q α)) := by
  have hint := integrableOn_one_sub_exp_neg hQ hα
  let f : ℝ → ℝ := fun x ↦ 1 - Real.exp (-α * x)
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (0 : ℝ), (Ioi ε).indicator f x ∂Q) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), f x ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
      (Eventually.of_forall fun ε ↦ (hint.1.aemeasurable.indicator measurableSet_Ioi
        |>.aestronglyMeasurable))
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ by
        exact norm_indicator_le_norm_self f x)
      hint.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
    rw [Set.indicator_of_mem hε.2]
  simp_rw [levyExponent_apply, ProbabilityTheory.subordinatorStorageExponent_def,
    setIntegral_compoundTruncMeasure_eq_indicator]
  exact tendsto_const_nhds.sub hlim

/-- Convergence of truncated input means `∫_{x > 0} x dQ_ε → ∫_{x > 0} x dQ` as `ε → 0⁺`
(`Input_estimation_arxiv.tex:436–437`). -/
theorem tendsto_integral_Ioi_id_compoundTruncMeasure {Q : Measure ℝ}
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (0 : ℝ), x ∂compoundTruncMeasure Q ε) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), x ∂Q)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (0 : ℝ), (Ioi ε).indicator (fun x ↦ x) x ∂Q)
      (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), (fun x : ℝ ↦ x) x ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖x‖)
      (Eventually.of_forall fun ε ↦
        (measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ x)
      hmean.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
    rw [Set.indicator_of_mem hε.2]
  simpa only [setIntegral_compoundTruncMeasure_eq_indicator] using hlim

/-- Both Theorem `\ref{t:cons}` and Theorem `\ref{t:clt}` apply to the compound-Poisson
truncation `J_ε` (`\eqref{e:apprPois}`) for every `ε > 0` and every `γ ∈ (1 / 2, 1)`. -/
theorem consistent_and_clt_compoundTrunc {Ω₀ ΩT Ω' : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace ΩT] [MeasurableSpace Ω'] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P_T : Measure ΩT} [IsProbabilityMeasure P_T] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Measure ℝ} (hQ : ProbabilityTheory.IsSubordinatorLevyMeasure Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let Qε := compoundTruncMeasure Q ε
    let _hfin : IsFiniteMeasure Qε := isFiniteMeasure_compoundTruncMeasure hQ.1.1 hε
    let Jε := ProbabilityTheory.prmSubordinator Qε
    let Pε := ((volume.restrict (Ioi (0 : ℝ))).prod Qε).poissonLaw
    let _hPε : IsProbabilityMeasure Pε :=
      (hasZeroDriftSubordinatorLaw_compoundTrunc hQ hε).isLevyProcess.isProbabilityMeasure
    ∀ {v₀ : Ω₀ → ℝ}, Measurable v₀ →
      ProbabilityTheory.HasLaw v₀ (ProbabilityTheory.stationaryStorageLaw Pε Jε) P₀ →
      ∀ {T : ℕ → ΩT → ℝ}, ProbabilityTheory.iIndepFun T P_T →
      (∀ j, Measurable (T j)) →
      ∀ {ξ Δ γ α : ℝ}, (∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T) →
      ∀ (hξ : 0 < ξ), 0 < Δ → γ ∈ Set.Ioo (1 / 2 : ℝ) 1 → 0 < α →
      ∀ {Y : Ω' → ℝ},
      ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 ⟨asympVar Qε ξ α,
        asympVar_nonneg (isSubordinatorLevyMeasure_compoundTruncMeasure hQ hε.le)
          (integrableOn_id_compoundTruncMeasure hmean ε)
          ((integral_Ioi_id_compoundTruncMeasure_le hmean ε).trans_lt hlt)
          hξ.le α⟩) P' →
      (∀ᵐ p ∂((P₀.prod Pε).prod P_T),
        Tendsto (fun n : ℕ ↦ gridEstimator v₀ Jε T Δ ξ α n p) atTop (𝓝 (levyExponent Qε α))) ∧
      MeasureTheory.TendstoInDistribution (fun (n : ℕ) p ↦
          Real.sqrt (n : ℝ) * (gridEstimator v₀ Jε T ((n : ℝ) ^ (-γ)) ξ α n p -
            levyExponent Qε α))
        atTop Y (fun _ ↦ (P₀.prod Pε).prod P_T) P' := by
  intro Qε _hfin Jε Pε _hPε v₀ hv₀_m hv₀_law T hind hT_m ξ Δ γ α hT hξ hΔ hγ hα Y hY
  have hlaw : ProbabilityTheory.HasZeroDriftSubordinatorLaw Pε Jε Qε :=
    hasZeroDriftSubordinatorLaw_compoundTrunc hQ hε
  have hmeanε := integrableOn_id_compoundTruncMeasure hmean ε
  have hltε := (integral_Ioi_id_compoundTruncMeasure_le hmean ε).trans_lt hlt
  have hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀ := by
    rw [ae_iff]
    refine measure_mono_null (fun _ hx ↦ mem_preimage.mpr (mem_Iio.mpr (not_le.mp hx))) ?_
    rw [← Measure.map_apply hv₀_m measurableSet_Iio, hv₀_law.map_eq]
    exact ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero hlaw.isLevyProcess
  have hβ0 : ProbabilityTheory.blumenthalGetoorIndex Qε = 0 :=
    blumenthalGetoorIndex_compoundTruncMeasure hQ.1.1 hε
  have hβ : ProbabilityTheory.blumenthalGetoorIndex Qε < 1 / 4 := by rw [hβ0]; norm_num
  have hγ' : γ ∈ Set.Ioo
      (1 / (2 - 2 * Real.sqrt (ProbabilityTheory.blumenthalGetoorIndex Qε))) 1 := by
    rw [hβ0, Real.sqrt_zero]; simpa using hγ
  exact ⟨consistent_gridEstimator hv₀_m hv₀_nn hlaw hmeanε hltε hind hT_m hT hξ hΔ hα.le,
    clt_gridEstimator hv₀_m hlaw hv₀_law hmeanε hltε hβ hγ' hind hT_m hT hξ hα hY⟩

end CompoundPoissonTruncation

/-! ### Resampling Consistency and Variance Reduction -/

section Resampling

/-- **Consistency of the resampling estimator** (`Input_estimation_arxiv.tex:450–452`):
for any fixed `K ≥ 1`, averaging `K` realizations of the grid estimator with independent probing
sequences `T_k` and probe counts `n_probes m k → ∞` converges a.s. to `levyExponent Q α`. -/
theorem consistent_resamplingEstimator {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j))
    {ξ Δ α : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hΔ : 0 < Δ) (hα : 0 ≤ α) {K : ℕ} (hK : 1 ≤ K)
    {n_probes : ℕ → ℕ → ℕ} (hn_tendsto : ∀ k < K, Tendsto (fun m ↦ n_probes m k) atTop atTop) :
    ∀ᵐ p ∂((P₀.prod P).prod (Measure.infinitePi fun _ : ℕ ↦ P_T)),
      Tendsto (fun m : ℕ ↦
        resamplingEstimator (fun t ↦ workload (v₀ p.1.1) J t p.1.2)
          (fun k j ↦ T j (p.2 k)) (n_probes m) Δ ξ α K)
        atTop (𝓝 (levyExponent Q α)) := by
  let P_samp := Measure.infinitePi fun _ : ℕ ↦ P_T
  have hbase := consistent_gridEstimator hv₀_m hv₀_nn h hmean hlt hind hT_m hT hξ hΔ hα
  have hcoord (k : ℕ) : ∀ᵐ p ∂((P₀.prod P).prod P_samp),
      Tendsto (fun n : ℕ ↦ gridEstimator v₀ J T Δ ξ α n (p.1, p.2 k)) atTop
        (𝓝 (levyExponent Q α)) := by
    have hmp : MeasurePreserving (fun p : (Ω₀ × Ω) × (ℕ → ΩT) ↦ (p.1, p.2 k))
        ((P₀.prod P).prod P_samp) ((P₀.prod P).prod P_T) :=
      (MeasurePreserving.id (P₀.prod P)).prod (measurePreserving_eval_infinitePi _ k)
    exact hmp.quasiMeasurePreserving.ae hbase
  filter_upwards [ae_all_iff.mpr hcoord] with p hp
  have heq (m : ℕ) :
      resamplingEstimator (fun t ↦ workload (v₀ p.1.1) J t p.1.2)
          (fun k j ↦ T j (p.2 k)) (n_probes m) Δ ξ α K =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          gridEstimator v₀ J T Δ ξ α (n_probes m k) (p.1, p.2 k) := by
    rw [resamplingEstimator_workload_eq]
    refine congrArg ((K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hpt (i : ℕ) : probeTime (fun j u ↦ T j (p.2 u)) i k = probeTime T i (p.2 k) := by
      simp [probeTime_apply]
    simp only [gridEstimator_apply, gridWorkload_apply, hpt]
  simp_rw [heq]
  have hsum_gen : ∀ s : Finset ℕ, (∀ k ∈ s, k < K) →
      Tendsto (fun m : ℕ ↦ ∑ k ∈ s, gridEstimator v₀ J T Δ ξ α (n_probes m k) (p.1, p.2 k))
        atTop (𝓝 (∑ _k ∈ s, levyExponent Q α)) := by
    intro s
    refine Finset.induction_on s (fun _ ↦ by simp) fun k s hks ih hmem ↦ ?_
    simp only [Finset.sum_insert hks]
    exact ((hp k).comp (hn_tendsto k (hmem k (Finset.mem_insert_self k s)))).add
      (ih fun j hj ↦ hmem j (Finset.mem_insert_of_mem hj))
  have hsum := hsum_gen (Finset.range K) fun k hk ↦ Finset.mem_range.mp hk
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlim_eq : (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, levyExponent Q α = levyExponent Q α := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hK_ne]
  simpa only [hlim_eq] using hsum.const_mul (K : ℝ)⁻¹

/-- **General `1 / K` variance reduction for i.i.d. coordinate averages** over
`Measure.infinitePi (fun _ : ℕ ↦ P_T)`. -/
theorem resampling_variance_div_eq {ΩT : Type*} [MeasurableSpace ΩT] {P_T : Measure ΩT}
    [IsProbabilityMeasure P_T] {f : ΩT → ℝ} (hf_m : Measurable f) (hf_lp : MemLp f 2 P_T)
    {K : ℕ} (hK : 1 ≤ K) :
    ProbabilityTheory.variance (fun s : ℕ → ΩT ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f (s k))
        (Measure.infinitePi fun _ : ℕ ↦ P_T) =
      (K : ℝ)⁻¹ * ProbabilityTheory.variance f P_T := by
  let P_samp := Measure.infinitePi fun _ : ℕ ↦ P_T
  let X (k : ℕ) (s : ℕ → ΩT) : ℝ := f (s k)
  have hind : ProbabilityTheory.iIndepFun X P_samp :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ hf_m
  have hident (k : ℕ) : ProbabilityTheory.IdentDistrib (X k) f P_samp P_T :=
    ⟨(hf_m.comp (measurable_pi_apply k)).aemeasurable, hf_m.aemeasurable, by
      rw [show X k = f ∘ (fun s : ℕ → ΩT ↦ s k) from rfl,
        ← Measure.map_map hf_m (measurable_pi_apply k),
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P_T) k).map_eq]⟩
  have hX_lp (k : ℕ) : MemLp (X k) 2 P_samp := (hident k).symm.memLp_snd hf_lp
  have hcov (i j : ℕ) (hij : i ≠ j) : cov[X i, X j; P_samp] = 0 :=
    (hind.indepFun hij).covariance_eq_zero (hX_lp i) (hX_lp j)
  have hvar_sum :
      ProbabilityTheory.variance (fun s : ℕ → ΩT ↦ ∑ k ∈ Finset.range K, X k s) P_samp =
        (K : ℝ) * ProbabilityTheory.variance f P_T := by
    rw [ProbabilityTheory.variance_fun_sum' fun k _ ↦ hX_lp k]
    calc ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, cov[X i, X j; P_samp]
        = ∑ i ∈ Finset.range K, cov[X i, X i; P_samp] := Finset.sum_congr rfl fun i hi ↦
          Finset.sum_eq_single i (fun j _ hji ↦ hcov i j hji.symm)
            (fun hni ↦ absurd hi hni)
      _ = ∑ i ∈ Finset.range K, ProbabilityTheory.variance (X i) P_samp :=
          Finset.sum_congr rfl fun i _ ↦ ProbabilityTheory.covariance_self (hX_lp i).aemeasurable
      _ = ∑ _i ∈ Finset.range K, ProbabilityTheory.variance f P_T :=
          Finset.sum_congr rfl fun i _ ↦ (hident i).variance_eq
      _ = (K : ℝ) * ProbabilityTheory.variance f P_T := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ProbabilityTheory.variance_const_mul, show (fun s ↦ ∑ k ∈ Finset.range K, f (s k)) =
      fun s ↦ ∑ k ∈ Finset.range K, X k s from rfl, hvar_sum]
  field_simp [hK_ne]

private theorem measurable_resamplingSingle {ΩT : Type*} [MeasurableSpace ΩT] {V : ℝ → ℝ}
    (hV_m : Measurable V) {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j)) (Δ ξ α : ℝ) (n : ℕ) :
    Measurable (fun ωT : ΩT ↦
      resamplingEstimator V (fun _ j ↦ T j ωT) (fun _ ↦ n) Δ ξ α 1) := by
  have hV_pt (i : ℕ) : Measurable (fun ωT : ΩT ↦
      V (roundedProbeTime Δ (probeTime (fun j (_ : Unit) ↦ T j ωT) i ()))) := by
    have heq : (fun ωT : ΩT ↦ V (roundedProbeTime Δ
        (probeTime (fun j (_ : Unit) ↦ T j ωT) i ()))) =
        fun ωT ↦ V (roundedProbeTime Δ (probeTime T i ωT)) := by
      ext ωT; simp [probeTime_apply]
    rw [heq]
    exact hV_m.comp ((measurable_roundedProbeTime Δ).comp (measurable_probeTime hT_m i))
  have he (i : ℕ) : Measurable (fun ωT : ΩT ↦ Real.exp (-α * V (roundedProbeTime Δ
      (probeTime (fun j (_ : Unit) ↦ T j ωT) i ())))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hV_pt i))
  have hi (i : ℕ) : Measurable (fun ωT : ΩT ↦ if V (roundedProbeTime Δ
      (probeTime (fun j (_ : Unit) ↦ T j ωT) i ())) = 0 then (1 : ℝ) else 0) :=
    Measurable.ite ((hV_pt i) (measurableSet_singleton 0)) measurable_const measurable_const
  simp_rw [resamplingEstimator_apply, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
    inv_one, one_mul]
  exact ((measurable_const.mul ((he n).sub (he 0))).add
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hi i))).div
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ he i))

/-- **`1 / K` variance reduction of `resamplingEstimator`** when the single-replicate estimator is
in `L²(P_T)` (`Input_estimation_arxiv.tex:450–453`). -/
theorem resamplingEstimator_variance_div_eq_of_memLp {ΩT : Type*} [MeasurableSpace ΩT]
    {P_T : Measure ΩT} [IsProbabilityMeasure P_T] {V : ℝ → ℝ} (hV_m : Measurable V)
    {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j)) {Δ ξ α : ℝ} {n K : ℕ} (hK : 1 ≤ K)
    (hLp : MemLp (fun ωT : ΩT ↦
      resamplingEstimator V (fun _ j ↦ T j ωT) (fun _ ↦ n) Δ ξ α 1) 2 P_T) :
    ProbabilityTheory.variance (fun s : ℕ → ΩT ↦
        resamplingEstimator V (fun k j ↦ T j (s k)) (fun _ ↦ n) Δ ξ α K)
        (Measure.infinitePi fun _ : ℕ ↦ P_T) =
      (K : ℝ)⁻¹ * ProbabilityTheory.variance (fun ωT : ΩT ↦
        resamplingEstimator V (fun _ j ↦ T j ωT) (fun _ ↦ n) Δ ξ α 1) P_T := by
  let f : ΩT → ℝ := fun ωT ↦ resamplingEstimator V (fun _ j ↦ T j ωT) (fun _ ↦ n) Δ ξ α 1
  have hf_m : Measurable f := measurable_resamplingSingle hV_m hT_m Δ ξ α n
  have heq : (fun s : ℕ → ΩT ↦
      resamplingEstimator V (fun k j ↦ T j (s k)) (fun _ ↦ n) Δ ξ α K) =
      fun s ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f (s k) := by
    ext s
    simp only [resamplingEstimator_apply, f, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
      inv_one, one_mul]
  rw [heq]
  exact resampling_variance_div_eq hf_m hLp hK

/-- **`1 / K` variance reduction of `resamplingEstimator` for bounded paths** `0 ≤ V t ≤ M`
(`Input_estimation_arxiv.tex:450–453`), verifying `L²` integrability automatically. -/
theorem resamplingEstimator_variance_div_eq_of_bdd {ΩT : Type*} [MeasurableSpace ΩT]
    {P_T : Measure ΩT} [IsProbabilityMeasure P_T] {V : ℝ → ℝ} (hV_m : Measurable V) {M : ℝ}
    (hV_bd : ∀ t : ℝ, 0 ≤ V t ∧ V t ≤ M) {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j))
    {Δ ξ α : ℝ} (hα : 0 ≤ α) {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) :
    ProbabilityTheory.variance (fun s : ℕ → ΩT ↦
        resamplingEstimator V (fun k j ↦ T j (s k)) (fun _ ↦ n) Δ ξ α K)
        (Measure.infinitePi fun _ : ℕ ↦ P_T) =
      (K : ℝ)⁻¹ * ProbabilityTheory.variance (fun ωT : ΩT ↦
        resamplingEstimator V (fun _ j ↦ T j ωT) (fun _ ↦ n) Δ ξ α 1) P_T := by
  let f : ΩT → ℝ := fun ωT ↦ resamplingEstimator V (fun _ j ↦ T j ωT) (fun _ ↦ n) Δ ξ α 1
  have hf_m : Measurable f := measurable_resamplingSingle hV_m hT_m Δ ξ α n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < Real.exp (-α * M) := Real.exp_pos _
  have hf_lp : MemLp f 2 P_T := by
    refine MemLp.of_bound hf_m.aestronglyMeasurable (((n : ℝ)⁻¹ * |ξ| + α) / Real.exp (-α * M))
      (ae_of_all _ fun ωT ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [f]
    simp only [resamplingEstimator_apply, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
      inv_one, one_mul, abs_div]
    let w : ℕ → ℝ := fun i ↦ V (roundedProbeTime Δ (probeTime (fun j _ ↦ T j ωT) i ()))
    have hw_bd (i : ℕ) : 0 ≤ w i ∧ w i ≤ M := hV_bd _
    have hnum : |(n : ℝ)⁻¹ * ξ * (Real.exp (-α * w n) - Real.exp (-α * w 0)) +
        α * (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, if w i = 0 then (1 : ℝ) else 0| ≤
        (n : ℝ)⁻¹ * |ξ| + α := by
      have h1 : |Real.exp (-α * w n) - Real.exp (-α * w 0)| ≤ 1 := by
        have ha : Real.exp (-α * w n) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (hw_bd n).1)
        have hb : Real.exp (-α * w 0) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (hw_bd 0).1)
        exact abs_le.mpr ⟨by linarith [Real.exp_pos (-α * w n)],
          by linarith [Real.exp_pos (-α * w 0)]⟩
      have h2 : ∑ i ∈ Finset.Icc 1 n, |if w i = 0 then (1 : ℝ) else 0| ≤ (n : ℝ) := by
        calc ∑ i ∈ Finset.Icc 1 n, |if w i = 0 then (1 : ℝ) else 0|
            ≤ ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
          _ = (n : ℝ) := by simp [Nat.card_Icc]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact mul_le_of_le_one_right (by positivity) h1
      · rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
          ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp [hn_pos.ne']))
    have hden : Real.exp (-α * M) ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * w i)| := by
      have hpos : 0 < (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * w i) :=
        mul_pos (inv_pos.mpr hn_pos)
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩)
      rw [abs_of_pos hpos]
      have hsum : (n : ℝ) * Real.exp (-α * M) ≤ ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * w i) := by
        calc (n : ℝ) * Real.exp (-α * M)
            = ∑ _i ∈ Finset.Icc 1 n, Real.exp (-α * M) := by simp [Nat.card_Icc, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * w i) :=
              Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (by nlinarith [(hw_bd i).2])
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq'
        (by field_simp [hn_pos.ne'])
    exact div_le_div₀ (by positivity) hnum hden_pos hden
  exact resamplingEstimator_variance_div_eq_of_memLp hV_m hT_m hK hf_lp

end Resampling

/-! ### Preprint Errata (`Input_estimation_arxiv.tex:405,427,445`) -/

section SourceErrata

/-- **Disproof (`Input_estimation_arxiv.tex:427`)**:
The parameter tuple `(γ, β, μ, λ) = (2, 5, 1, 2/5)` stated in `Input_estimation_arxiv.tex:427`
has unit input mean `7 / 5 = 1.4 > 1`, violating the subcritical stability condition `𝔼[J(1)] < 1`.
-/
theorem resampling_param_erratum_disproof :
    let Q_bad := gammaAddIGLevyMeasure 2 5 1 (2 / 5)
    ∫ x in Ioi (0 : ℝ), x ∂Q_bad = 7 / 5 ∧ ¬ (∫ x in Ioi (0 : ℝ), x ∂Q_bad < 1) := by
  intro Q_bad
  have hval : ∫ x in Ioi (0 : ℝ), x ∂Q_bad = 7 / 5 := by
    rw [show Q_bad = gammaAddIGLevyMeasure 2 5 1 (2 / 5) from rfl,
      integral_Ioi_id_gammaAddIG (by norm_num) (by norm_num) one_pos (by norm_num)]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Repair (`Input_estimation_arxiv.tex:427,437`)**:
With `(μ, λ) = (2/5, 1)` (i.e. `(γ, β, μ, λ) = (2, 5, 2/5, 1)`), the Gamma + inverse Gaussian
superposition has unit mean `4 / 5 < 1` (true drift `-0.2 = -1 / 5`, matching
`Input_estimation_arxiv.tex:437`), Blumenthal–Getoor index `1 / 2`, and satisfies consistency
(`consistent_gridEstimator`). -/
theorem resampling_param_repaired :
    let Q_rep := gammaAddIGLevyMeasure 2 5 (2 / 5) 1
    let P₁ := ((volume.restrict (Ioi (0 : ℝ))).prod
      (ProbabilityTheory.gammaLevyMeasure 2 (5⁻¹ : ℝ))).poissonLaw
    let P₂ := ((volume.restrict (Ioi (0 : ℝ))).prod
      (ProbabilityTheory.inverseGaussianLevyMeasure
        (Real.sqrt 1) (Real.sqrt 1 / (2 / 5)))).poissonLaw
    let P_rep := P₁.prod P₂
    let J_rep : ℝ → Measure (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ := fun t p ↦
      ProbabilityTheory.gammaProcess 2 (5⁻¹ : ℝ) t p.1 +
        ProbabilityTheory.inverseGaussianProcess (Real.sqrt 1) (Real.sqrt 1 / (2 / 5)) t p.2
    let P₀ : Measure ℝ := ProbabilityTheory.expMeasure 1
    let P_T : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1
    let T : ℕ → (ℕ → ℝ) → ℝ := fun j ω_T ↦ ω_T j
    ProbabilityTheory.HasZeroDriftSubordinatorLaw P_rep J_rep Q_rep ∧
      ∫ x in Ioi (0 : ℝ), x ∂Q_rep = 4 / 5 ∧
      ∫ x in Ioi (0 : ℝ), x ∂Q_rep < 1 ∧
      ∫ x in Ioi (0 : ℝ), x ∂Q_rep - 1 = -(1 / 5) ∧
      ProbabilityTheory.blumenthalGetoorIndex Q_rep = 1 / 2 ∧
      (∀ᵐ p ∂((P₀.prod P_rep).prod P_T),
        Tendsto (fun n : ℕ ↦ gridEstimator id J_rep T (1 / 2) 1 1 n p) atTop
          (𝓝 (levyExponent Q_rep 1))) := by
  intro Q_rep P₁ P₂ P_rep J_rep P₀ P_T T
  have hlaw : ProbabilityTheory.HasZeroDriftSubordinatorLaw P_rep J_rep Q_rep :=
    hasZeroDriftSubordinatorLaw_gammaAddIG (by norm_num) (by norm_num) (by norm_num) one_pos
  have _hP_rep : IsProbabilityMeasure P_rep := hlaw.isLevyProcess.isProbabilityMeasure
  have _hExp : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hmean : IntegrableOn id (Ioi (0 : ℝ)) Q_rep :=
    integrableOn_id_gammaAddIG (by norm_num) (by norm_num) (by norm_num) one_pos
  have hval : ∫ x in Ioi (0 : ℝ), x ∂Q_rep = 4 / 5 := by
    rw [show Q_rep = gammaAddIGLevyMeasure 2 5 (2 / 5) 1 from rfl,
      integral_Ioi_id_gammaAddIG (by norm_num) (by norm_num) (by norm_num) one_pos]
    norm_num
  have hlt : ∫ x in Ioi (0 : ℝ), x ∂Q_rep < 1 := by rw [hval]; norm_num
  have hdrift : ∫ x in Ioi (0 : ℝ), x ∂Q_rep - 1 = -(1 / 5) := by rw [hval]; norm_num
  have hβ : ProbabilityTheory.blumenthalGetoorIndex Q_rep = 1 / 2 :=
    blumenthalGetoorIndex_gammaAddIG (by norm_num) (by norm_num) (by norm_num) one_pos
  have hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ (id : ℝ → ℝ) ω₀ := (ae_pos_expMeasure 1).mono fun _ h ↦ h.le
  have hind : ProbabilityTheory.iIndepFun T P_T :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hT_m : ∀ j, Measurable (T j) := fun j ↦ measurable_pi_apply j
  have hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure 1) P_T :=
    fun j ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) j).hasLaw
  exact ⟨hlaw, hval, hlt, hdrift, hβ,
    consistent_gridEstimator measurable_id hv₀_nn hlaw hmean hlt hind hT_m hT
      one_pos (by norm_num) zero_le_one⟩

/-- **Disproof (`Input_estimation_arxiv.tex:445`)**:
For the Gamma + inverse Gaussian input `Q_rep`, the Blumenthal–Getoor index equals `1 / 2`, which
violates the hypothesis `β < 1 / 4` of Theorem `\ref{t:clt}`, makes the Theorem `\ref{t:clt}`
scaling interval `(1 / (2 - 2 √β), 1)` empty, and makes `1 / (2 - √2) > 0` have the opposite sign
from `-1.707` (whereas the negated reciprocal `-1 / (2 - √2)` lies in `(-1.708, -1.706)`). -/
theorem resampling_bg_exponent_erratum_disproof :
    let Q_rep := gammaAddIGLevyMeasure 2 5 (2 / 5) 1
    ProbabilityTheory.blumenthalGetoorIndex Q_rep = 1 / 2 ∧
      ¬ (ProbabilityTheory.blumenthalGetoorIndex Q_rep < 1 / 4) ∧
      Set.Ioo (1 / (2 - 2 * Real.sqrt (1 / 2 : ℝ))) 1 = ∅ ∧
      0 < 1 / (2 - Real.sqrt 2) ∧
      -(1 / (2 - Real.sqrt 2)) ∈ Set.Ioo (-1.708 : ℝ) (-1.706) := by
  intro Q_rep
  have hβ : ProbabilityTheory.blumenthalGetoorIndex Q_rep = 1 / 2 :=
    blumenthalGetoorIndex_gammaAddIG (by norm_num) (by norm_num) (by norm_num) one_pos
  have hsq2_eq : 2 * Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq zero_le_two]
    rw [← Real.sqrt_mul (sq_nonneg 2)]
    norm_num
  have hlo : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_pos : 0 < 2 - Real.sqrt 2 := by linarith
  have hden_lt1 : 2 - Real.sqrt 2 < 1 := by linarith
  have hgt1 : 1 < 1 / (2 - Real.sqrt 2) := (one_lt_div hden_pos).mpr hden_lt1
  have hempty : Set.Ioo (1 / (2 - 2 * Real.sqrt (1 / 2 : ℝ))) 1 = ∅ := by
    rw [hsq2_eq, Set.Ioo_eq_empty_iff]
    exact not_lt.mpr hgt1.le
  have hpos : 0 < 1 / (2 - Real.sqrt 2) := one_div_pos.mpr hden_pos
  have hbd1 : (1.706 : ℝ) < 1 / (2 - Real.sqrt 2) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hbd2 : 1 / (2 - Real.sqrt 2) < (1.708 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  exact ⟨hβ, by rw [hβ]; norm_num, hempty, hpos, ⟨by linarith, by linarith⟩⟩

/-- **Disproof (`Input_estimation_arxiv.tex:405`)**:
With `β = 1 / 9 < 1 / 4` and `γ = 4 / 5 ∈ (1 / (2 - 2 √β), 1) = (3 / 4, 1)`, the parameter
`β₀ = ((2 γ - 1) / (2 γ)) ^ 2 = 9 / 64` satisfies `β < β₀ < 1`, yet `β₀ ^ 2 = 81 / 4096 < β`,
so invoking `\eqref{e:bg2}` with `(δ, ε) = (β₀, β₀ ^ 2)` violates the hypothesis `β < ε`.
Theorem `\ref{t:clt}` itself remains valid and is proved in `CentralLimit.lean`
(`clt_gridEstimator`) via `ε = (β + (1 - 1 / (2 γ))) / 2` and
`probReal_storageWorkload_zero_pos_le_rpow`. -/
theorem clt_bg_sq_step_erratum_disproof :
    let β : ℝ := 1 / 9
    let γ : ℝ := 4 / 5
    let β₀ : ℝ := ((2 * γ - 1) / (2 * γ)) ^ 2
    β < 1 / 4 ∧ γ ∈ Set.Ioo (1 / (2 - 2 * Real.sqrt β)) 1 ∧
      β < β₀ ∧ β₀ < 1 ∧ ¬ (β < β₀ ^ 2) := by
  intro β γ β₀
  have hsq : Real.sqrt β = 1 / 3 := by
    rw [show β = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ : γ ∈ Set.Ioo (1 / (2 - 2 * Real.sqrt β)) 1 := by
    rw [hsq]; constructor <;> norm_num
  refine ⟨by norm_num, hγ, ?_, ?_, ?_⟩ <;> norm_num [β, γ, β₀]

end SourceErrata

end Papers.arxiv_2205_09980

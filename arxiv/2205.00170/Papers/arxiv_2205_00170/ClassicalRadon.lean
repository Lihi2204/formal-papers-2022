module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.RadonTransform.RealPlanar

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Classical Radon Transform on $\mathbb{R}^2$ and Scaling Erratum

Formalization of Section 3.3 (classical planar Radon transform) of Ciaglia, Di Cosmo, Ibort, and
Marmo, *Quantum Tomography and Schwinger's Picture of Quantum Mechanics* (`arXiv:2205.00170v1`),
under standard Lean axioms on top of Mathlib:

1. **Planar Radon transform** (`classicalRadon`): line integral
   $$\tilde{f}(\lambda; \mu, \nu) = \int_{\mathbb{R}}
     \frac{f\!\left(\frac{\lambda\mu + \nu t}{\mu^2 + \nu^2},\,
     \frac{\lambda\nu - \mu t}{\mu^2 + \nu^2}\right)}{\mu^2 + \nu^2}\,\mathrm{d}t$$
   for $(\mu, \nu) \neq (0, 0)$ (guarded to `0` at $(\mu, \nu) = (0, 0)$), together with its
   arc-length parameterization and nonnegativity.
2. **Integrability, mass preservation, and Fourier slice theorem**: $L^1(\mathbb{R})$
   integrability and total-mass preservation $\int_{\mathbb{R}} \tilde{f}(\lambda; \mu, \nu)\,
   \mathrm{d}\lambda = \int_{\mathbb{R}^2} f(q, p)\,\mathrm{d}q\,\mathrm{d}p$ via orthogonal
   change of variables and Fubini's theorem, followed by the Fourier slice identity
   $\int_{\mathbb{R}} \tilde{f}(\lambda; \mu, \nu) e^{i\lambda}\,\mathrm{d}\lambda =
   \int_{\mathbb{R}^2} f(q, p) e^{i(\mu q + \nu p)}\,\mathrm{d}q\,\mathrm{d}p$.
3. **Homogeneity and scaling counterexample**: repaired joint degree-$(-1)$ homogeneity
   $\tilde{f}(c\lambda; c\mu, c\nu) = c^{-1}\tilde{f}(\lambda; \mu, \nu)$ for $c > 0$, and an
   explicit counterexample showing that literal single-argument scaling fails on the standard
   two-dimensional Gaussian probability density.

## Main declarations

- `Papers.arxiv_2205_00170.classicalRadon`,
  `Papers.arxiv_2205_00170.classicalRadon_eq_arcLength_integral`,
  `Papers.arxiv_2205_00170.classicalRadon_nonneg`
- `Papers.arxiv_2205_00170.classicalRadon_integrable_and_integral_eq`,
  `Papers.arxiv_2205_00170.classicalRadon_fourierSlice`
- `Papers.arxiv_2205_00170.classicalRadon_homog`,
  `Papers.arxiv_2205_00170.stdGaussian2D`,
  `Papers.arxiv_2205_00170.classicalRadon_stdGaussian2D_single_scaling_ne`,
  `Papers.arxiv_2205_00170.exists_classicalRadon_single_scaling_counterexample`

## Source correspondence

- `Tomography_koopman_revision_submitted.tex`:
  Section 3 (*Weyl-Wigner correspondence*, lines 197–225).
-/

public section

namespace Papers.arxiv_2205_00170

/-! ### Section 3.3: Classical Radon Transform on $\mathbb{R}^2$ & Scaling Erratum -/

section ClassicalRadonTransform

open MeasureTheory

/-- Classical planar Radon transform (tomogram) of `f : ℝ × ℝ → ℝ` at `(lam, mu, nu)`:
$$\tilde{f}(\lambda; \mu, \nu) = \int_{\mathbb{R}}
  \frac{f\!\left(\frac{\lambda \mu + \nu t}{\mu^2 + \nu^2},\,
  \frac{\lambda \nu - \mu t}{\mu^2 + \nu^2}\right)}{\mu^2 + \nu^2}\,\mathrm{d}t$$
for `(mu, nu) ≠ (0, 0)`, and guarded to `0` at `(mu, nu) = (0, 0)`. -/
noncomputable def classicalRadon (f : ℝ × ℝ → ℝ) (lam mu nu : ℝ) : ℝ :=
  if (mu, nu) = (0, 0) then 0
  else ∫ t : ℝ,
    f ((lam * mu + nu * t) / (mu ^ 2 + nu ^ 2),
       (lam * nu - mu * t) / (mu ^ 2 + nu ^ 2)) / (mu ^ 2 + nu ^ 2)

/-- Definitional unfolding of `classicalRadon`. -/
lemma classicalRadon_def (f : ℝ × ℝ → ℝ) (lam mu nu : ℝ) :
    classicalRadon f lam mu nu =
      if (mu, nu) = (0, 0) then 0
      else ∫ t : ℝ,
        f ((lam * mu + nu * t) / (mu ^ 2 + nu ^ 2),
           (lam * nu - mu * t) / (mu ^ 2 + nu ^ 2)) / (mu ^ 2 + nu ^ 2) := by rfl

/-- Evaluation of `classicalRadon` when `(mu, nu) ≠ (0, 0)`. -/
@[simp]
lemma classicalRadon_of_ne (f : ℝ × ℝ → ℝ) (lam : ℝ) {mu nu : ℝ} (h : (mu, nu) ≠ (0, 0)) :
    classicalRadon f lam mu nu =
      ∫ t : ℝ,
        f ((lam * mu + nu * t) / (mu ^ 2 + nu ^ 2),
           (lam * nu - mu * t) / (mu ^ 2 + nu ^ 2)) / (mu ^ 2 + nu ^ 2) := by
  rw [classicalRadon_def]; split_ifs with h0
  · exact absurd h0 h
  · rfl

/-- Guarded value of `classicalRadon` at `(mu, nu) = (0, 0)`. -/
@[simp]
lemma classicalRadon_zero_right (f : ℝ × ℝ → ℝ) (lam : ℝ) :
    classicalRadon f lam 0 0 = 0 := by
  rw [classicalRadon_def]; split_ifs with h0
  · rfl
  · exact absurd rfl h0

private lemma sum_sq_pos_of_pair_ne_zero {mu nu : ℝ} (h : (mu, nu) ≠ (0, 0)) :
    0 < mu ^ 2 + nu ^ 2 := by
  by_cases hmu : mu = 0
  · have hnu : nu ≠ 0 := fun h0 ↦ h (Prod.ext hmu h0)
    rw [hmu, zero_pow two_ne_zero, zero_add]; exact sq_pos_of_ne_zero hnu
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hmu) (sq_nonneg nu)

/-- Arc-length parameterization identity for `classicalRadon`. -/
theorem classicalRadon_eq_arcLength_integral (f : ℝ × ℝ → ℝ) (lam : ℝ)
    {mu nu : ℝ} (h : (mu, nu) ≠ (0, 0)) :
    let r := Real.sqrt (mu ^ 2 + nu ^ 2)
    classicalRadon f lam mu nu =
      r⁻¹ * ∫ s : ℝ,
        f ((lam * mu) / (mu ^ 2 + nu ^ 2) + (nu / r) * s,
           (lam * nu) / (mu ^ 2 + nu ^ 2) - (mu / r) * s) := by
  intro r
  have hr2_pos : 0 < mu ^ 2 + nu ^ 2 := sum_sq_pos_of_pair_ne_zero h
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = mu ^ 2 + nu ^ 2 := Real.sq_sqrt hr2_pos.le
  rw [classicalRadon_of_ne f lam h]
  simp_rw [div_eq_mul_inv (f _), integral_mul_const]
  have hsub :
      (∫ s : ℝ, f ((lam * mu + nu * (r * s)) / (mu ^ 2 + nu ^ 2),
        (lam * nu - mu * (r * s)) / (mu ^ 2 + nu ^ 2))) =
      r⁻¹ * ∫ t : ℝ, f ((lam * mu + nu * t) / (mu ^ 2 + nu ^ 2),
        (lam * nu - mu * t) / (mu ^ 2 + nu ^ 2)) := by
    simpa [smul_eq_mul, abs_of_pos hr_pos] using
      Measure.integral_comp_smul (volume : Measure ℝ)
        (fun t : ℝ ↦ f ((lam * mu + nu * t) / (mu ^ 2 + nu ^ 2),
          (lam * nu - mu * t) / (mu ^ 2 + nu ^ 2))) r
  have hint :
      (∫ s : ℝ, f ((lam * mu + nu * (r * s)) / (mu ^ 2 + nu ^ 2),
        (lam * nu - mu * (r * s)) / (mu ^ 2 + nu ^ 2))) =
      ∫ s : ℝ, f ((lam * mu) / (mu ^ 2 + nu ^ 2) + (nu / r) * s,
        (lam * nu) / (mu ^ 2 + nu ^ 2) - (mu / r) * s) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only
    rw [show (lam * mu + nu * (r * s)) / (mu ^ 2 + nu ^ 2) =
        (lam * mu) / (mu ^ 2 + nu ^ 2) + (nu / r) * s by rw [← hr_sq]; field_simp [hr_pos.ne'],
      show (lam * nu - mu * (r * s)) / (mu ^ 2 + nu ^ 2) =
        (lam * nu) / (mu ^ 2 + nu ^ 2) - (mu / r) * s by rw [← hr_sq]; field_simp [hr_pos.ne']]
  rw [← hint, hsub, ← hr_sq]; field_simp [hr_pos.ne']

/-- Unit normal vector `ω = (μ / r, ν / r) ∈ 𝕊¹` associated to `(μ, ν) ≠ (0, 0)`, where
`r = √(μ² + ν²)`. -/
noncomputable def unitNormalOfPair (mu nu : ℝ) (h : (mu, nu) ≠ (0, 0)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![mu / Real.sqrt (mu ^ 2 + nu ^ 2), nu / Real.sqrt (mu ^ 2 + nu ^ 2)], by
    have hr2_pos : 0 < mu ^ 2 + nu ^ 2 := sum_sq_pos_of_pair_ne_zero h
    have hr_sq : Real.sqrt (mu ^ 2 + nu ^ 2) ^ 2 = mu ^ 2 + nu ^ 2 := Real.sq_sqrt hr2_pos.le
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    calc (mu / Real.sqrt (mu ^ 2 + nu ^ 2)) ^ 2 + (nu / Real.sqrt (mu ^ 2 + nu ^ 2)) ^ 2
        = (mu ^ 2 + nu ^ 2) / Real.sqrt (mu ^ 2 + nu ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hr_sq, div_self hr2_pos.ne']⟩

/-- Bridge between `classicalRadon` and `MeasureTheory.realRadonTransform`: for `(mu, nu) ≠ (0, 0)`
and $r = \sqrt{\mu^2 + \nu^2}$,
$$\tilde{f}(\lambda; \mu, \nu) = r^{-1} (R f)(\omega, \lambda / r)$$
where $\omega = (\mu / r, \nu / r) \in \mathbb{S}^1$. -/
theorem classicalRadon_eq_realRadonTransform (f : ℝ × ℝ → ℝ) (lam : ℝ)
    {mu nu : ℝ} (h : (mu, nu) ≠ (0, 0)) :
    let r := Real.sqrt (mu ^ 2 + nu ^ 2)
    classicalRadon f lam mu nu =
      r⁻¹ * MeasureTheory.realRadonTransform
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x 0, x 1))
        (unitNormalOfPair mu nu h) (lam / r) := by
  intro r
  have hr2_pos : 0 < mu ^ 2 + nu ^ 2 := sum_sq_pos_of_pair_ne_zero h
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = mu ^ 2 + nu ^ 2 := Real.sq_sqrt hr2_pos.le
  rw [classicalRadon_eq_arcLength_integral f lam h, MeasureTheory.realRadonTransform_apply]
  dsimp only
  congr 1
  have hneg :
      (∫ s : ℝ,
        f ((lam * mu) / (mu ^ 2 + nu ^ 2) + (nu / r) * (-s),
           (lam * nu) / (mu ^ 2 + nu ^ 2) - (mu / r) * (-s))) =
      ∫ s : ℝ,
        f ((lam * mu) / (mu ^ 2 + nu ^ 2) + (nu / r) * s,
           (lam * nu) / (mu ^ 2 + nu ^ 2) - (mu / r) * s) := by
    have hsmul := Measure.integral_comp_smul (volume : Measure ℝ)
      (fun s : ℝ ↦
        f ((lam * mu) / (mu ^ 2 + nu ^ 2) + (nu / r) * s,
           (lam * nu) / (mu ^ 2 + nu ^ 2) - (mu / r) * s))
      (-1 : ℝ)
    simpa [neg_one_smul] using hsmul
  rw [← hneg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  congr 1
  refine Prod.ext ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitNormalOfPair,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.perpUnit2_ofLp_one]
  · have hr_def : Real.sqrt (mu ^ 2 + nu ^ 2) = r := rfl
    rw [hr_def, ← hr_sq]; field_simp [hr_pos.ne']
  · have hr_def : Real.sqrt (mu ^ 2 + nu ^ 2) = r := rfl
    rw [hr_def, ← hr_sq]; field_simp [hr_pos.ne']; ring

/-- Nonnegativity of `classicalRadon`. -/
theorem classicalRadon_nonneg (f : ℝ × ℝ → ℝ) (hf : ∀ x : ℝ × ℝ, 0 ≤ f x)
    (lam mu nu : ℝ) : 0 ≤ classicalRadon f lam mu nu := by
  by_cases h : (mu, nu) = (0, 0)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · rw [classicalRadon_of_ne f lam h]
    exact integral_nonneg fun t ↦ div_nonneg (hf _) (by positivity)

private lemma ortho_inv_coord {mu nu r : ℝ} (hr_sq : r ^ 2 = mu ^ 2 + nu ^ 2) (hr : r ≠ 0)
    (x y : ℝ) :
    ((x * mu + y * nu) / r * mu + (x * nu - y * mu) / r * nu) / r = x ∧
      ((x * mu + y * nu) / r * nu - (x * nu - y * mu) / r * mu) / r = y := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  constructor
  · calc ((x * mu + y * nu) / r * mu + (x * nu - y * mu) / r * nu) / r
        = (x * (mu ^ 2 + nu ^ 2)) / r ^ 2 := by ring
      _ = x := by rw [← hr_sq]; field_simp [hr2]
  · calc ((x * mu + y * nu) / r * nu - (x * nu - y * mu) / r * mu) / r
        = (y * (mu ^ 2 + nu ^ 2)) / r ^ 2 := by ring
      _ = y := by rw [← hr_sq]; field_simp [hr2]

private noncomputable def radonOrthoEquiv (mu nu : ℝ) (h : (mu, nu) ≠ (0, 0)) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let r : ℝ := Real.sqrt (mu ^ 2 + nu ^ 2)
  have hr2 : 0 < mu ^ 2 + nu ^ 2 := sum_sq_pos_of_pair_ne_zero h
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hr_sq : r ^ 2 = mu ^ 2 + nu ^ 2 := Real.sq_sqrt hr2.le
  { toFun := fun v ↦ WithLp.toLp 2 ![(v 0 * mu + v 1 * nu) / r, (v 0 * nu - v 1 * mu) / r]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
    invFun := fun w ↦ WithLp.toLp 2 ![(w 0 * mu + w 1 * nu) / r, (w 0 * nu - w 1 * mu) / r]
    left_inv := fun v ↦ by
      ext i; fin_cases i
      · exact (ortho_inv_coord hr_sq hr_pos.ne' (v 0) (v 1)).1
      · exact (ortho_inv_coord hr_sq hr_pos.ne' (v 0) (v 1)).2
    right_inv := fun w ↦ by
      ext i; fin_cases i
      · exact (ortho_inv_coord hr_sq hr_pos.ne' (w 0) (w 1)).1
      · exact (ortho_inv_coord hr_sq hr_pos.ne' (w 0) (w 1)).2
    norm_map' := fun v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      calc ((v 0 * mu + v 1 * nu) / r) ^ 2 + ((v 0 * nu - v 1 * mu) / r) ^ 2
          = ((v 0 ^ 2 + v 1 ^ 2) * (mu ^ 2 + nu ^ 2)) / r ^ 2 := by ring
        _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hr_sq]; field_simp [hr2.ne'] }

private noncomputable def radonProdEquiv (mu nu : ℝ) (h : (mu, nu) ≠ (0, 0)) :
    (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.finTwoArrow.symm).trans
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).trans
      ((radonOrthoEquiv mu nu h).toHomeomorph.toMeasurableEquiv.trans
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow)))

private lemma radonProdEquiv_apply (mu nu : ℝ) (h : (mu, nu) ≠ (0, 0)) (st : ℝ × ℝ) :
    radonProdEquiv mu nu h st =
      ((st.1 * mu + st.2 * nu) / Real.sqrt (mu ^ 2 + nu ^ 2),
       (st.1 * nu - st.2 * mu) / Real.sqrt (mu ^ 2 + nu ^ 2)) := rfl

private lemma measurePreserving_radonProdEquiv (mu nu : ℝ) (h : (mu, nu) ≠ (0, 0)) :
    MeasurePreserving (radonProdEquiv mu nu h)
      (volume.prod volume) (volume.prod volume) :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    ((PiLp.volume_preserving_toLp (Fin 2)).trans
      ((radonOrthoEquiv mu nu h).measurePreserving.trans
        ((PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ))))

private lemma integral_comp_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) {r : ℝ} (hr : 0 < r) :
    (∫ u : ℝ, h (u / r)) = r • ∫ t : ℝ, h t := by
  simp_rw [div_eq_inv_mul]
  simpa [smul_eq_mul, abs_of_pos hr] using Measure.integral_comp_inv_smul (volume : Measure ℝ) h r

/-- $L^1$ integrability and total-mass preservation of `classicalRadon` for `(mu, nu) ≠ (0, 0)`. -/
theorem classicalRadon_integrable_and_integral_eq {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (volume : Measure (ℝ × ℝ)))
    {mu nu : ℝ} (h : (mu, nu) ≠ (0, 0)) :
    Integrable (fun lam : ℝ ↦ classicalRadon f lam mu nu) volume ∧
      ∫ lam : ℝ, classicalRadon f lam mu nu = ∫ p : ℝ × ℝ, f p := by
  let r : ℝ := Real.sqrt (mu ^ 2 + nu ^ 2)
  have hr2_pos : 0 < mu ^ 2 + nu ^ 2 := sum_sq_pos_of_pair_ne_zero h
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = mu ^ 2 + nu ^ 2 := Real.sq_sqrt hr2_pos.le
  let Φ := radonProdEquiv mu nu h
  have hmp : MeasurePreserving Φ (volume.prod volume) (volume.prod volume) :=
    measurePreserving_radonProdEquiv mu nu h
  let g : ℝ × ℝ → ℝ := fun p ↦ f (Φ p)
  have hg_int : Integrable g (volume.prod volume) :=
    (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hf
  have hg_eq : ∫ p : ℝ × ℝ, g p = ∫ p : ℝ × ℝ, f p := hmp.integral_comp' f
  let G : ℝ → ℝ := fun s ↦ ∫ t : ℝ, g (s, t)
  have hG_int : Integrable G volume := hg_int.integral_prod_left
  have hG_eq : ∫ s : ℝ, G s = ∫ p : ℝ × ℝ, f p := (integral_prod g hg_int).symm.trans hg_eq
  have hradon_eq : ∀ lam : ℝ, classicalRadon f lam mu nu = r⁻¹ * G (lam / r) := by
    intro lam; rw [classicalRadon_of_ne f lam h]
    have hpt :
        (fun u : ℝ ↦
          f ((lam * mu + nu * u) / (mu ^ 2 + nu ^ 2),
             (lam * nu - mu * u) / (mu ^ 2 + nu ^ 2)) / (mu ^ 2 + nu ^ 2)) =
        fun u : ℝ ↦ (r ^ 2)⁻¹ * g (lam / r, u / r) := by
      ext u; simp only [g, Φ, radonProdEquiv_apply, div_eq_mul_inv, hr_sq]
      rw [show (lam * mu + nu * u) * (mu ^ 2 + nu ^ 2)⁻¹ =
          (lam * r⁻¹ * mu + u * r⁻¹ * nu) * r⁻¹ by rw [← hr_sq]; field_simp [hr_pos.ne'],
        show (lam * nu - mu * u) * (mu ^ 2 + nu ^ 2)⁻¹ =
          (lam * r⁻¹ * nu - u * r⁻¹ * mu) * r⁻¹ by rw [← hr_sq]; field_simp [hr_pos.ne'],
        mul_comm (f _)]
    rw [hpt, integral_const_mul, integral_comp_div_real (fun t ↦ g (lam / r, t)) hr_pos,
      smul_eq_mul, ← mul_assoc]
    congr 1; field_simp [hr_pos.ne']
  simp_rw [hradon_eq]
  refine ⟨(hG_int.comp_div hr_pos.ne').const_mul r⁻¹, ?_⟩
  rw [integral_const_mul, integral_comp_div_real G hr_pos, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul, hG_eq]

/-- Fourier slice theorem for `classicalRadon`. -/
theorem classicalRadon_fourierSlice {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (volume : Measure (ℝ × ℝ)))
    {mu nu : ℝ} (h : (mu, nu) ≠ (0, 0)) :
    ∫ lam : ℝ, (classicalRadon f lam mu nu : ℂ) * Complex.exp (Complex.I * (lam : ℂ)) =
      ∫ p : ℝ × ℝ, (f p : ℂ) *
        Complex.exp (Complex.I * ((mu * p.1 + nu * p.2 : ℝ) : ℂ)) := by
  have hden : mu ^ 2 + nu ^ 2 ≠ 0 := (sum_sq_pos_of_pair_ne_zero h).ne'
  let fcos : ℝ × ℝ → ℝ := fun p ↦ f p * Real.cos (mu * p.1 + nu * p.2)
  let fsin : ℝ × ℝ → ℝ := fun p ↦ f p * Real.sin (mu * p.1 + nu * p.2)
  have hfcos_int : Integrable fcos (volume : Measure (ℝ × ℝ)) :=
    hf.mul_bdd (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Real.cos (mu * p.1 + nu * p.2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hfsin_int : Integrable fsin (volume : Measure (ℝ × ℝ)) :=
    hf.mul_bdd (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Real.sin (mu * p.1 + nu * p.2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hline_arg : ∀ lam t : ℝ,
      mu * ((lam * mu + nu * t) / (mu ^ 2 + nu ^ 2)) +
        nu * ((lam * nu - mu * t) / (mu ^ 2 + nu ^ 2)) = lam := fun lam t ↦ by
    field_simp [hden]; ring
  have hrcos : ∀ lam : ℝ, classicalRadon fcos lam mu nu =
      classicalRadon f lam mu nu * Real.cos lam := fun lam ↦ by
    rw [classicalRadon_of_ne fcos lam h, classicalRadon_of_ne f lam h, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [fcos]; rw [hline_arg lam t]; ring
  have hrsin : ∀ lam : ℝ, classicalRadon fsin lam mu nu =
      classicalRadon f lam mu nu * Real.sin lam := fun lam ↦ by
    rw [classicalRadon_of_ne fsin lam h, classicalRadon_of_ne f lam h, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [fsin]; rw [hline_arg lam t]; ring
  obtain ⟨hLcos_int, hLcos_eq⟩ := classicalRadon_integrable_and_integral_eq hfcos_int h
  obtain ⟨hLsin_int, hLsin_eq⟩ := classicalRadon_integrable_and_integral_eq hfsin_int h
  simp_rw [hrcos] at hLcos_int hLcos_eq
  simp_rw [hrsin] at hLsin_int hLsin_eq
  have h1 : Integrable (fun lam : ℝ ↦ ((classicalRadon f lam mu nu * Real.cos lam : ℝ) : ℂ))
      volume := Complex.ofRealCLM.integrable_comp hLcos_int
  have h2 : Integrable (fun lam : ℝ ↦
      Complex.I * ((classicalRadon f lam mu nu * Real.sin lam : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp hLsin_int).const_mul Complex.I
  have h3 : Integrable (fun p : ℝ × ℝ ↦ ((fcos p : ℝ) : ℂ)) (volume : Measure (ℝ × ℝ)) :=
    Complex.ofRealCLM.integrable_comp hfcos_int
  have h4 : Integrable (fun p : ℝ × ℝ ↦ Complex.I * ((fsin p : ℝ) : ℂ))
      (volume : Measure (ℝ × ℝ)) :=
    (Complex.ofRealCLM.integrable_comp hfsin_int).const_mul Complex.I
  have hi1 : (∫ lam : ℝ, ((classicalRadon f lam mu nu * Real.cos lam : ℝ) : ℂ)) =
      ↑(∫ lam : ℝ, classicalRadon f lam mu nu * Real.cos lam) :=
    Complex.ofRealCLM.integral_comp_comm hLcos_int
  have hi2 : (∫ lam : ℝ, ((classicalRadon f lam mu nu * Real.sin lam : ℝ) : ℂ)) =
      ↑(∫ lam : ℝ, classicalRadon f lam mu nu * Real.sin lam) :=
    Complex.ofRealCLM.integral_comp_comm hLsin_int
  have hi3 : (∫ p : ℝ × ℝ, ((fcos p : ℝ) : ℂ)) = ↑(∫ p : ℝ × ℝ, fcos p) :=
    Complex.ofRealCLM.integral_comp_comm hfcos_int
  have hi4 : (∫ p : ℝ × ℝ, ((fsin p : ℝ) : ℂ)) = ↑(∫ p : ℝ × ℝ, fsin p) :=
    Complex.ofRealCLM.integral_comp_comm hfsin_int
  have hLsplit :
      (fun lam : ℝ ↦ (classicalRadon f lam mu nu : ℂ) * Complex.exp (Complex.I * (lam : ℂ))) =
      fun lam : ℝ ↦
        ((classicalRadon f lam mu nu * Real.cos lam : ℝ) : ℂ) +
          Complex.I * ((classicalRadon f lam mu nu * Real.sin lam : ℝ) : ℂ) := by
    ext lam; rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hRsplit :
      (fun p : ℝ × ℝ ↦ (f p : ℂ) *
        Complex.exp (Complex.I * ((mu * p.1 + nu * p.2 : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦ ((fcos p : ℝ) : ℂ) + Complex.I * ((fsin p : ℝ) : ℂ) := by
    ext p; rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [fcos, fsin]; push_cast; ring
  rw [hLsplit, integral_add h1 h2, integral_const_mul, hi1, hi2, hLcos_eq, hLsin_eq,
    hRsplit, integral_add h3 h4, integral_const_mul, hi3, hi4]

/-- **Planar Radon Fourier Inversion Formula** (`Tomography_koopman_revision_submitted.tex`,
Section 3, Eq. (13), line 202): for any continuous integrable
$f : \mathbb{R}^2 \to \mathbb{R}$ whose 2D Fourier transform is integrable,
$$f(q, p) = \frac{1}{(2\pi)^2} \int_{\mathbb{R}^2}
  \left(\int_{\mathbb{R}} \tilde{f}(\lambda; \mu, \nu)\, e^{i\lambda}\,\mathrm{d}\lambda\right)
  e^{-i(\mu q + \nu p)}\,\mathrm{d}(\mu, \nu).$$ -/
theorem classicalRadon_inversion {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_int : Integrable f (volume : Measure (ℝ × ℝ)))
    (hf_fourier_int :
      Integrable
        (FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) ↦ (f (x 0, x 1) : ℂ)))
        volume)
    (q p : ℝ) :
    ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ ξ : ℝ × ℝ,
        (∫ lam : ℝ, (classicalRadon f lam ξ.1 ξ.2 : ℂ) * Complex.exp (Complex.I * (lam : ℂ))) *
          Complex.exp (-Complex.I * ((ξ.1 * q + ξ.2 * p : ℝ) : ℂ)) =
      (f (q, p) : ℂ) := by
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he2_mp : MeasurePreserving e2 volume (volume.prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)
  have he2_apply : ∀ w : EuclideanSpace ℝ (Fin 2), e2 w = (w 0, w 1) := fun _ ↦ rfl
  let fEucl : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (f (x 0, x 1) : ℂ)
  have hfEucl_cont : Continuous fEucl :=
    Complex.continuous_ofReal.comp
      (hf_cont.comp
        (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk
          ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))))
  have hfEucl_int : Integrable fEucl volume := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (f p : ℂ)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact Complex.ofRealCLM.integrable_comp hf_int
    exact (he2_mp.integrable_comp_emb e2.measurableEmbedding
      (g := fun p : ℝ × ℝ ↦ (f p : ℂ))).mpr hprod_int
  have hinv := congrFun (hfEucl_cont.fourierInv_fourier_eq hfEucl_int hf_fourier_int)
    (WithLp.toLp 2 ![q, p])
  rw [Real.fourierInv_eq'] at hinv
  have hfourier_slice :
      ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 →
        FourierTransform.fourier fEucl w =
          ∫ lam : ℝ,
            (classicalRadon f lam (-2 * Real.pi * w 0) (-2 * Real.pi * w 1) : ℂ) *
              Complex.exp (Complex.I * (lam : ℂ)) := by
    intro w hw
    have hpair_ne : (-2 * Real.pi * w 0, -2 * Real.pi * w 1) ≠ (0, 0) := by
      intro h0
      rcases Prod.mk.inj h0 with ⟨h1, h2⟩
      have h2pi : (-2 * Real.pi : ℝ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      apply hw
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp h1).resolve_left h2pi
      · exact (mul_eq_zero.mp h2).resolve_left h2pi
    rw [Real.fourier_eq', classicalRadon_fourierSlice hf_int hpair_ne, Measure.volume_eq_prod,
      ← he2_mp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [fEucl, he2_apply, smul_eq_mul, mul_comm (Complex.exp _),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial]
    congr 2
    push_cast
    ring
  have hae_ne_zero : ∀ᵐ w : EuclideanSpace ℝ (Fin 2) ∂volume, w ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  let g : ℝ × ℝ → ℂ := fun ξ ↦
    (∫ lam : ℝ, (classicalRadon f lam ξ.1 ξ.2 : ℂ) * Complex.exp (Complex.I * (lam : ℂ))) *
      Complex.exp (-Complex.I * ((ξ.1 * q + ξ.2 * p : ℝ) : ℂ))
  have hstep1 :
      (∫ w : EuclideanSpace ℝ (Fin 2), g (e2 ((-2 * Real.pi) • w))) =
        (f (q, p) : ℂ) := by
    change _ = fEucl (WithLp.toLp 2 ![q, p])
    rw [← hinv]
    refine integral_congr_ae (hae_ne_zero.mono fun w hw ↦ ?_)
    dsimp only [g]
    rw [he2_apply ((-2 * Real.pi) • w)]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hfourier_slice w hw, mul_comm (Complex.exp _)]
    congr 2
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  have hscale :
      (∫ w : EuclideanSpace ℝ (Fin 2), g (e2 ((-2 * Real.pi) • w))) =
        ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ ξ : ℝ × ℝ, g ξ := by
    rw [Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ g (e2 u)) (-2 * Real.pi)]
    have he2_int :
        (∫ u : EuclideanSpace ℝ (Fin 2), g (e2 u)) = ∫ ξ : ℝ × ℝ, g ξ := by
      rw [Measure.volume_eq_prod, ← he2_mp.integral_comp' g]
    rw [he2_int]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul]
    congr 1
    have h2pi_sq : ((-2 * Real.pi) ^ 2)⁻¹ = ((2 * Real.pi) ^ 2)⁻¹ := by ring
    have hpos : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹ := by positivity
    rw [h2pi_sq, abs_of_nonneg hpos]
    push_cast
    rfl
  rw [← hscale]
  exact hstep1

/-- Repaired joint degree-$(-1)$ homogeneity of `classicalRadon`: for all `c > 0`,
`classicalRadon f (c * lam) (c * mu) (c * nu) = c⁻¹ * classicalRadon f lam mu nu`. -/
theorem classicalRadon_homog (f : ℝ × ℝ → ℝ) (lam mu nu : ℝ) {c : ℝ} (hc : 0 < c) :
    classicalRadon f (c * lam) (c * mu) (c * nu) = c⁻¹ * classicalRadon f lam mu nu := by
  by_cases h : (mu, nu) = (0, 0)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · have hc_pair : (c * mu, c * nu) ≠ (0, 0) := fun h0 ↦ by
      rcases Prod.mk.inj h0 with ⟨h1, h2⟩
      exact h (Prod.ext ((mul_eq_zero.mp h1).resolve_left hc.ne')
        ((mul_eq_zero.mp h2).resolve_left hc.ne'))
    rw [classicalRadon_of_ne f (c * lam) hc_pair, classicalRadon_of_ne f lam h]
    let hfun : ℝ → ℝ := fun t ↦
      f (((c * lam) * (c * mu) + (c * nu) * t) / ((c * mu) ^ 2 + (c * nu) ^ 2),
         ((c * lam) * (c * nu) - (c * mu) * t) / ((c * mu) ^ 2 + (c * nu) ^ 2)) /
        ((c * mu) ^ 2 + (c * nu) ^ 2)
    have hsub : (∫ u : ℝ, hfun (c * u)) = c⁻¹ * ∫ t : ℝ, hfun t := by
      simpa [hfun, smul_eq_mul, abs_of_pos hc] using
        Measure.integral_comp_smul (volume : Measure ℝ) hfun c
    have hpt :
        (fun u : ℝ ↦ hfun (c * u)) =
        fun u : ℝ ↦
          c⁻¹ * (c⁻¹ * (f ((lam * mu + nu * u) / (mu ^ 2 + nu ^ 2),
            (lam * nu - mu * u) / (mu ^ 2 + nu ^ 2)) / (mu ^ 2 + nu ^ 2))) := by
      ext u
      have hden : (c * mu) ^ 2 + (c * nu) ^ 2 = c ^ 2 * (mu ^ 2 + nu ^ 2) := by ring
      have h1 : ((c * lam) * (c * mu) + (c * nu) * (c * u)) / ((c * mu) ^ 2 + (c * nu) ^ 2) =
          (lam * mu + nu * u) / (mu ^ 2 + nu ^ 2) := by
        rw [hden, show (c * lam) * (c * mu) + (c * nu) * (c * u) =
          c ^ 2 * (lam * mu + nu * u) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
      have h2 : ((c * lam) * (c * nu) - (c * mu) * (c * u)) / ((c * mu) ^ 2 + (c * nu) ^ 2) =
          (lam * nu - mu * u) / (mu ^ 2 + nu ^ 2) := by
        rw [hden, show (c * lam) * (c * nu) - (c * mu) * (c * u) =
          c ^ 2 * (lam * nu - mu * u) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
      dsimp only [hfun]; rw [h1, h2, hden]; simp only [div_eq_mul_inv, mul_inv, sq]; ring
    have hint_eq : (∫ t : ℝ, hfun t) = c * ∫ u : ℝ, hfun (c * u) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [hint_eq, hpt, integral_const_mul, integral_const_mul, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul]

/-- Standard two-dimensional isotropic Gaussian probability density
$f(q, p) = \frac{1}{2\pi} \exp\!\left(-\frac{q^2 + p^2}{2}\right)$. -/
noncomputable def stdGaussian2D (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)

/-- Nonnegativity of `stdGaussian2D`. -/
theorem stdGaussian2D_nonneg (p : ℝ × ℝ) : 0 ≤ stdGaussian2D p := by
  unfold stdGaussian2D; positivity

private lemma integrable_stdGaussian1D :
    Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
  integrable_exp_neg_mul_sq (by norm_num)

private lemma integral_stdGaussian1D :
    ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussian (1 / 2 : ℝ), div_eq_mul_inv, one_div, inv_inv, mul_comm]

/-- Lebesgue integrability of `stdGaussian2D` over `ℝ × ℝ`. -/
theorem integrable_stdGaussian2D : Integrable stdGaussian2D (volume : Measure (ℝ × ℝ)) := by
  have hsep : stdGaussian2D =
      fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi)) *
        (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) := by
    ext ⟨q, p⟩; simp only [stdGaussian2D, ← Real.exp_add]; congr 2; ring
  rw [hsep]; exact (integrable_stdGaussian1D.mul_prod integrable_stdGaussian1D).const_mul _

/-- Total mass normalization `∫ p : ℝ × ℝ, stdGaussian2D p = 1`. -/
theorem integral_stdGaussian2D : ∫ p : ℝ × ℝ, stdGaussian2D p = 1 := by
  have hsep : stdGaussian2D =
      fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi)) *
        (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) := by
    ext ⟨q, p⟩; simp only [stdGaussian2D, ← Real.exp_add]; congr 2; ring
  rw [hsep, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2)),
    integral_stdGaussian1D, Real.mul_self_sqrt (by positivity), one_div_mul_cancel]
  exact mul_ne_zero two_ne_zero Real.pi_ne_zero

/-- Explicit evaluation of `classicalRadon stdGaussian2D` at `(mu, nu) = (1, 0)`. -/
theorem classicalRadon_stdGaussian2D_one_zero (lam : ℝ) :
    classicalRadon stdGaussian2D lam 1 0 =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-lam ^ 2 / 2) := by
  rw [classicalRadon_of_ne stdGaussian2D lam (by simp)]
  have hpt :
      (fun t : ℝ ↦
        stdGaussian2D ((lam * 1 + 0 * t) / (1 ^ 2 + 0 ^ 2),
          (lam * 0 - 1 * t) / (1 ^ 2 + 0 ^ 2)) / (1 ^ 2 + 0 ^ 2)) =
      fun t : ℝ ↦
        ((1 / (2 * Real.pi)) * Real.exp (-lam ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; simp only [stdGaussian2D]; rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [hpt, integral_const_mul, integral_stdGaussian1D]
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  calc ((1 / (2 * Real.pi)) * Real.exp (-lam ^ 2 / 2)) * Real.sqrt (2 * Real.pi)
      = (Real.sqrt (2 * Real.pi) / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
          Real.exp (-lam ^ 2 / 2) := by rw [hsq]; ring
    _ = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-lam ^ 2 / 2) := by
      rw [div_mul_cancel_left₀ hsqrt, one_div]

/-- Central-line evaluation `classicalRadon stdGaussian2D 0 1 0 = 1 / √(2π)`. -/
theorem classicalRadon_stdGaussian2D_zero_one_zero :
    classicalRadon stdGaussian2D 0 1 0 = 1 / Real.sqrt (2 * Real.pi) := by
  rw [classicalRadon_stdGaussian2D_one_zero 0]; simp

/-- Counterexample to literal single-argument scaling on `stdGaussian2D`. -/
theorem classicalRadon_stdGaussian2D_single_scaling_ne :
    classicalRadon stdGaussian2D (2 * 0) 1 0 ≠
      (2 : ℝ)⁻¹ * classicalRadon stdGaussian2D 0 1 0 := by
  rw [mul_zero, classicalRadon_stdGaussian2D_zero_one_zero]; intro heq
  have hpos : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  linarith

/-- Existential counterexample witness showing that literal single-argument scaling fails even for
nonnegative normalized probability densities on `ℝ × ℝ`. -/
theorem exists_classicalRadon_single_scaling_counterexample :
    ∃ (f : ℝ × ℝ → ℝ),
      (∀ p : ℝ × ℝ, 0 ≤ f p) ∧
      Integrable f (volume : Measure (ℝ × ℝ)) ∧
      (∫ p : ℝ × ℝ, f p = 1) ∧
      ∃ (lam mu nu c : ℝ), (mu, nu) ≠ (0, 0) ∧ 0 < c ∧
        classicalRadon f (c * lam) mu nu ≠ c⁻¹ * classicalRadon f lam mu nu :=
  ⟨stdGaussian2D, stdGaussian2D_nonneg, integrable_stdGaussian2D, integral_stdGaussian2D,
    0, 1, 0, 2, by simp, by norm_num, classicalRadon_stdGaussian2D_single_scaling_ne⟩

/-- Non-vacuity instantiation of `classicalRadon_inversion` on the smooth 2D Gaussian probability
density `stdGaussian2D`. -/
theorem classicalRadon_inversion_stdGaussian2D (q p : ℝ) :
    ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ ξ : ℝ × ℝ,
        (∫ lam : ℝ,
          (classicalRadon stdGaussian2D lam ξ.1 ξ.2 : ℂ) * Complex.exp (Complex.I * (lam : ℂ))) *
          Complex.exp (-Complex.I * ((ξ.1 * q + ξ.2 * p : ℝ) : ℂ)) =
      (stdGaussian2D (q, p) : ℂ) := by
  have hcont : Continuous stdGaussian2D := by
    unfold stdGaussian2D
    fun_prop
  have hfourier_int :
      Integrable
        (FourierTransform.fourier
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ (stdGaussian2D (x 0, x 1) : ℂ)))
        volume := by
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (stdGaussian2D (x 0, x 1) : ℂ)) =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) •
            (fun x : EuclideanSpace ℝ (Fin 2) ↦
              Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
      ext x
      simp only [stdGaussian2D, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_exp]
      congr 2
      have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hnormC : (‖x‖ : ℂ) ^ 2 = ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hnorm
      rw [hnormC]
      push_cast
      ring
    have hfour_eq :
        FourierTransform.fourier
            (fun x : EuclideanSpace ℝ (Fin 2) ↦ (stdGaussian2D (x 0, x 1) : ℂ)) =
          fun w : EuclideanSpace ℝ (Fin 2) ↦
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^
                (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / 2 : ℂ)) *
              ((Real.exp (-(2 * Real.pi ^ 2) * (w 0 ^ 2 + w 1 ^ 2)) : ℝ) : ℂ) := by
      rw [hfun]
      ext w
      have hsmul_f :
          FourierTransform.fourier
            (((1 / (2 * Real.pi) : ℝ) : ℂ) •
              fun x : EuclideanSpace ℝ (Fin 2) ↦
                Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2)) w =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            FourierTransform.fourier
              (fun x : EuclideanSpace ℝ (Fin 2) ↦
                Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2)) w := by
        simp only [Real.fourier_eq', Pi.smul_apply, smul_eq_mul]
        simp_rw [← mul_assoc, mul_comm (_ : ℂ) (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc]
        exact integral_const_mul _ _
      rw [hsmul_f, fourier_gaussian_innerProductSpace (by norm_num : 0 < (1 / 2 : ℂ).re) w,
        ← mul_assoc]
      congr 1
      rw [Complex.ofReal_exp]
      congr 1
      have hnorm : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hnormC : (‖w‖ : ℂ) ^ 2 = ((w 0 ^ 2 + w 1 ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hnorm
      rw [hnormC]
      push_cast
      ring
    rw [hfour_eq]
    let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he2_mp : MeasurePreserving e2 volume (volume.prod volume) :=
      (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)
    have h1d : Integrable (fun t : ℝ ↦ Real.exp (-(2 * Real.pi ^ 2) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have h2d_prod :
        Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(2 * Real.pi ^ 2) * (p.1 ^ 2 + p.2 ^ 2)))
          (volume.prod volume) := by
      have hsep :
          (fun p : ℝ × ℝ ↦ Real.exp (-(2 * Real.pi ^ 2) * (p.1 ^ 2 + p.2 ^ 2))) =
          fun p : ℝ × ℝ ↦
            Real.exp (-(2 * Real.pi ^ 2) * p.1 ^ 2) *
              Real.exp (-(2 * Real.pi ^ 2) * p.2 ^ 2) := by
        ext p; rw [← Real.exp_add]; congr 1; ring
      rw [hsep]
      exact h1d.mul_prod h1d
    have h2d_eucl :
        Integrable
          (fun w : EuclideanSpace ℝ (Fin 2) ↦
            ((Real.exp (-(2 * Real.pi ^ 2) * (w 0 ^ 2 + w 1 ^ 2)) : ℝ) : ℂ))
          volume :=
      Complex.ofRealCLM.integrable_comp
        ((he2_mp.integrable_comp_emb e2.measurableEmbedding
          (g := fun p : ℝ × ℝ ↦ Real.exp (-(2 * Real.pi ^ 2) * (p.1 ^ 2 + p.2 ^ 2)))).mpr
          h2d_prod)
    exact h2d_eucl.const_mul _
  exact classicalRadon_inversion hcont integrable_stdGaussian2D hfourier_int q p

end ClassicalRadonTransform

attribute [nolint defsWithUnderscore] classicalRadon stdGaussian2D unitNormalOfPair

end Papers.arxiv_2205_00170

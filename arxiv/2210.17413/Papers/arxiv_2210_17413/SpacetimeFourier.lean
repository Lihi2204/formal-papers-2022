module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.PDESolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Spacetime Fourier Inversion and Exponential Parametric Integrals

Formalizes spacetime Fourier inversion with the paper's Lorentzian phase convention and smooth
differentiation of oscillatory linear-phase parametric integrals for Sections 2–3 of
M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic equation*
(`arXiv:2210.17413`).

## Main declarations

- `timeReflectEquiv`, `paperFourierTransformSchwartz`: Schwartz-space realization of the
  spacetime Fourier transform with Lorentzian phase sign.
- `paperInvFourierTransform_paperFourierTransform`: spacetime Fourier inversion
  $\mathcal{F}^{-1}(\mathcal{F} f) = f$ on $\mathcal{S}(\mathbb{R}^{d+n}, \mathbb{C})$.
- `ultrahyperbolicOp_eq_sum_iteratedFDeriv`: orthonormal-basis second-derivative expansion of
  $(\Delta_t - \Delta_x + m^2) u$.
- `contDiff_integral_cexp_linear`, `ultrahyperbolicOp_integral_cexp_linear`: $C^\infty$ regularity
  and differential-operator interchange for linear-phase oscillatory integrals.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 135–144 and 444–456.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform InnerProductSpace Laplacian RealInnerProductSpace
open scoped SchwartzMap

section SpacetimeFourierInversion

/-- Time-reflection continuous linear equivalence $(x, t) \mapsto (x, -t)$ bridging
`WithLp 2 (SpacetimeVec d n)` (which carries an inner product) and `SpacetimeVec d n`. -/
noncomputable def timeReflectEquiv (d n : ℕ) :
    WithLp 2 (SpacetimeVec d n) ≃L[ℝ] SpacetimeVec d n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ((WithLp.ofLp z).1, -(WithLp.ofLp z).2)
      invFun := fun q ↦ WithLp.toLp 2 (q.1, -q.2)
      left_inv := fun z ↦ by apply WithLp.ofLp_injective; ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      map_add' := fun z₁ z₂ ↦ by ext <;> simp [add_comm]
      map_smul' := fun c z ↦ by ext <;> simp }

@[simp]
lemma timeReflectEquiv_apply {d n : ℕ} (z : WithLp 2 (SpacetimeVec d n)) :
    timeReflectEquiv d n z = ((WithLp.ofLp z).1, -(WithLp.ofLp z).2) := rfl

@[simp]
lemma timeReflectEquiv_symm_apply {d n : ℕ} (q : SpacetimeVec d n) :
    (timeReflectEquiv d n).symm q = WithLp.toLp 2 (q.1, -q.2) := rfl

lemma measurePreserving_timeReflectEquiv (d n : ℕ) :
    MeasurePreserving (timeReflectEquiv d n) volume volume := by
  have h1 : MeasurePreserving (fun q : SpacetimeVec d n ↦ (q.1, -q.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure (SpaceVec d))).prod
      (Measure.measurePreserving_neg (volume : Measure (TimeVec n)))
  have heq : (⇑(timeReflectEquiv d n)) =
      (fun q : SpacetimeVec d n ↦ (q.1, -q.2)) ∘ WithLp.ofLp := rfl
  rw [heq]
  exact h1.comp (WithLp.volume_preserving_ofLp (U := SpaceVec d) (V := TimeVec n))

/-- The spacetime Fourier transform `paperFourierTransform f` as a Schwartz function on
`SpacetimeVec d n`. -/
noncomputable def paperFourierTransformSchwartz {d n : ℕ} (f : 𝓢(SpacetimeVec d n, ℂ)) :
    𝓢(SpacetimeVec d n, ℂ) :=
  let g : 𝓢(WithLp 2 (SpacetimeVec d n), ℂ) :=
    f.compCLMOfContinuousLinearEquiv ℝ (timeReflectEquiv d n)
  let scale : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n) :=
    (2 * Real.pi)⁻¹ •
      (WithLp.linearEquiv 2 ℝ (SpacetimeVec d n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  (𝓕 g).compCLM ℂ scale.hasTemperateGrowth ⟨1, 2 * Real.pi, fun w ↦ by
    have hpi : 0 < 2 * Real.pi := by positivity
    have hle_lp : ‖w‖ ≤ ‖WithLp.toLp 2 w‖ := by
      rw [WithLp.prod_norm_eq_add (p := (2 : ENNReal)) (by norm_num), Prod.norm_def, max_le_iff]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, WithLp.toLp_fst, WithLp.toLp_snd,
        ← Real.sqrt_eq_rpow]
      exact ⟨Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖w.2‖]),
        Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖w.1‖])⟩
    have hnorm : ‖scale w‖ = (2 * Real.pi)⁻¹ * ‖WithLp.toLp 2 w‖ := by simp [scale, norm_smul]
    rw [pow_one, mul_add, mul_one]
    calc ‖w‖ ≤ ‖WithLp.toLp 2 w‖ := hle_lp
      _ = (2 * Real.pi) * ‖scale w‖ := by
          rw [hnorm, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
      _ ≤ 2 * Real.pi + 2 * Real.pi * ‖scale w‖ := by linarith⟩

lemma paperFourierTransformSchwartz_apply {d n : ℕ} (f : 𝓢(SpacetimeVec d n, ℂ))
    (w : SpacetimeVec d n) :
    paperFourierTransformSchwartz f w = paperFourierTransform f w := by
  let g : 𝓢(WithLp 2 (SpacetimeVec d n), ℂ) :=
    f.compCLMOfContinuousLinearEquiv ℝ (timeReflectEquiv d n)
  change (𝓕 (g : WithLp 2 (SpacetimeVec d n) → ℂ)) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 w) = _
  rw [paperFourierTransform_def, Real.fourier_eq',
    ← (measurePreserving_timeReflectEquiv d n).integral_comp
      (timeReflectEquiv d n).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
  have hinner : ⟪z, (2 * Real.pi)⁻¹ • WithLp.toLp 2 w⟫_ℝ =
      (2 * Real.pi)⁻¹ * (⟪(WithLp.ofLp z).1, w.1⟫_ℝ + ⟪(WithLp.ofLp z).2, w.2⟫_ℝ) := by
    rw [inner_smul_right, WithLp.prod_inner_apply]
  have hTinner : -⟪(timeReflectEquiv d n z).1, w.1⟫_ℝ + ⟪(timeReflectEquiv d n z).2, w.2⟫_ℝ =
      -(⟪(WithLp.ofLp z).1, w.1⟫_ℝ + ⟪(WithLp.ofLp z).2, w.2⟫_ℝ) := by simp; ring
  have hg_val : (g : WithLp 2 (SpacetimeVec d n) → ℂ) z = f (timeReflectEquiv d n z) := rfl
  rw [hTinner, hinner, hg_val, smul_eq_mul]; congr 1; congr 1; push_cast
  have hpi : 2 * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  field_simp [hpi]

/-- Spacetime Fourier inversion for the paper's Lorentzian phase convention:
$(2\pi)^{-d-n} \int_{\mathbb{R}^{d+n}} e^{i(\langle x,\xi\rangle - \langle t,\tau\rangle)}
\hat{f}(\xi,\tau)\,d\xi\,d\tau = f(x,t)$ for every
$f \in \mathcal{S}(\mathbb{R}^{d+n}, \mathbb{C})$. -/
theorem paperInvFourierTransform_paperFourierTransform {d n : ℕ}
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    paperInvFourierTransform (paperFourierTransform f) p = f p := by
  let g : 𝓢(WithLp 2 (SpacetimeVec d n), ℂ) :=
    f.compCLMOfContinuousLinearEquiv ℝ (timeReflectEquiv d n)
  let p' : WithLp 2 (SpacetimeVec d n) := (timeReflectEquiv d n).symm p
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : 2 * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi_pos.ne'
  have hfinrank : Module.finrank ℝ (WithLp 2 (SpacetimeVec d n)) = d + n := by
    rw [(WithLp.linearEquiv 2 ℝ (SpacetimeVec d n)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hrew : (fun w : SpacetimeVec d n ↦
      Complex.exp (Complex.I * ((⟪p.1, w.1⟫_ℝ - ⟪p.2, w.2⟫_ℝ : ℝ) : ℂ)) *
        paperFourierTransform f w) =
      fun w : SpacetimeVec d n ↦
        Complex.exp (((2 * Real.pi * ⟪p', (2 * Real.pi)⁻¹ • WithLp.toLp 2 w⟫_ℝ : ℝ) : ℂ) *
          Complex.I) *
          (𝓕 (g : WithLp 2 (SpacetimeVec d n) → ℂ)) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 w) := by
    ext w; rw [← paperFourierTransformSchwartz_apply, inner_smul_right, WithLp.prod_inner_apply]
    have hp'1 : (WithLp.ofLp p').1 = p.1 := rfl
    have hp'2 : (WithLp.ofLp p').2 = -p.2 := rfl
    rw [hp'1, hp'2, inner_neg_left]; congr 1; congr 1; push_cast; field_simp [hpi_ne]; ring
  let eLp : WithLp 2 (SpacetimeVec d n) ≃L[ℝ] SpacetimeVec d n :=
    (WithLp.linearEquiv 2 ℝ (SpacetimeVec d n)).toContinuousLinearEquiv
  have hmp_int := (WithLp.volume_preserving_ofLp (U := SpaceVec d) (V := TimeVec n)).integral_comp
    eLp.toHomeomorph.measurableEmbedding
    (fun w : SpacetimeVec d n ↦
      Complex.exp (((2 * Real.pi * ⟪p', (2 * Real.pi)⁻¹ • WithLp.toLp 2 w⟫_ℝ : ℝ) : ℂ) *
        Complex.I) *
        (𝓕 (g : WithLp 2 (SpacetimeVec d n) → ℂ)) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 w))
  have hscale_int := (volume : Measure (WithLp 2 (SpacetimeVec d n))).integral_comp_smul_of_nonneg
    (fun ξ : WithLp 2 (SpacetimeVec d n) ↦
      Complex.exp (((2 * Real.pi * ⟪p', ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (𝓕 (g : WithLp 2 (SpacetimeVec d n) → ℂ)) ξ)
    (2 * Real.pi)⁻¹ (hR := inv_nonneg.mpr hpi_pos.le)
  have hinv_eq : (∫ ξ : WithLp 2 (SpacetimeVec d n),
      Complex.exp (((2 * Real.pi * ⟪p', ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (𝓕 (g : WithLp 2 (SpacetimeVec d n) → ℂ)) ξ) =
      (𝓕⁻ (𝓕 (g : WithLp 2 (SpacetimeVec d n) → ℂ))) p' := by
    rw [Real.fourierInv_eq']; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [real_inner_comm p' ξ, smul_eq_mul]
  rw [paperInvFourierTransform_def, hrew, ← hmp_int]
  change ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
    (∫ z : WithLp 2 (SpacetimeVec d n),
      Complex.exp (((2 * Real.pi * ⟪p', (2 * Real.pi)⁻¹ • z⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (𝓕 (g : WithLp 2 (SpacetimeVec d n) → ℂ)) ((2 * Real.pi)⁻¹ • z)) = f p
  rw [hscale_int, hfinrank, Complex.real_smul, hinv_eq,
    g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable]
  have hg_p' : (g : WithLp 2 (SpacetimeVec d n) → ℂ) p' = f (timeReflectEquiv d n p') := rfl
  rw [hg_p', (timeReflectEquiv d n).apply_symm_apply p]
  push_cast; norm_cast; rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]; field_simp [hpi_ne]

end SpacetimeFourierInversion

section UltrahyperbolicOperatorRepresentation

private lemma iteratedFDeriv_two_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → ℂ} (hu : ContDiff ℝ 2 u) (L : F →L[ℝ] E) (x₀ : E) (y₀ w : F) :
    fderiv ℝ (fun y : F ↦ fderiv ℝ (fun z : F ↦ u (x₀ + L z)) y w) y₀ w =
      iteratedFDeriv ℝ 2 u (x₀ + L y₀) ![L w, L w] := by
  have harg : ∀ y : F, HasFDerivAt (fun z : F ↦ x₀ + L z) L y := fun y ↦ L.hasFDerivAt.const_add x₀
  have hfd1 : fderiv ℝ (fun z : F ↦ u (x₀ + L z)) = fun y : F ↦ (fderiv ℝ u (x₀ + L y)).comp L := by
    ext y v; exact DFunLike.congr_fun
      ((hu.differentiable (by decide) (x₀ + L y)).hasFDerivAt.comp y (harg y)).fderiv v
  have hfd_u : DifferentiableAt ℝ (fderiv ℝ u) (x₀ + L y₀) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero _
  have hslice : (fun y : F ↦ fderiv ℝ (fun z : F ↦ u (x₀ + L z)) y w) =
      ((ContinuousLinearMap.apply ℝ ℂ (L w)) ∘ (fderiv ℝ u)) ∘ (fun y : F ↦ x₀ + L y) := by
    ext y; rw [hfd1]; rfl
  have hcomp := ((ContinuousLinearMap.apply ℝ ℂ (L w)).hasFDerivAt.comp (x₀ + L y₀)
    hfd_u.hasFDerivAt).comp y₀ (harg y₀)
  rw [hslice, DFunLike.congr_fun hcomp.fderiv w]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Expansion of `ultrahyperbolicOp m u p` in terms of second iterated Fréchet derivatives along
the standard orthonormal bases of `TimeVec n` and `SpaceVec d`. -/
lemma ultrahyperbolicOp_eq_sum_iteratedFDeriv {d n : ℕ} (m : ℝ)
    {u : SpacetimeVec d n → ℂ} (hu : ContDiff ℝ 2 u) (p : SpacetimeVec d n) :
    ultrahyperbolicOp m u p =
      (∑ i : Fin (Module.finrank ℝ (TimeVec n)),
        iteratedFDeriv ℝ 2 u p
          ![(0, stdOrthonormalBasis ℝ (TimeVec n) i),
            (0, stdOrthonormalBasis ℝ (TimeVec n) i)]) -
      (∑ j : Fin (Module.finrank ℝ (SpaceVec d)),
        iteratedFDeriv ℝ 2 u p
          ![(stdOrthonormalBasis ℝ (SpaceVec d) j, 0),
            (stdOrthonormalBasis ℝ (SpaceVec d) j, 0)]) +
      ((m ^ 2 : ℝ) : ℂ) * u p := by
  let bt := stdOrthonormalBasis ℝ (TimeVec n)
  let bx := stdOrthonormalBasis ℝ (SpaceVec d)
  let inrL := ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)
  let inlL := ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)
  have hut_cd : ContDiff ℝ 2 (fun t : TimeVec n ↦ u ((p.1, 0) + inrL t)) :=
    hu.comp (contDiff_const.add inrL.contDiff)
  have hux_cd : ContDiff ℝ 2 (fun x : SpaceVec d ↦ u ((0, p.2) + inlL x)) :=
    hu.comp (contDiff_const.add inlL.contDiff)
  have ht_eq : (fun t : TimeVec n ↦ u (p.1, t)) = fun t : TimeVec n ↦ u ((p.1, 0) + inrL t) := by
    ext t; simp [inrL]
  have hx_eq : (fun x : SpaceVec d ↦ u (x, p.2)) = fun x : SpaceVec d ↦ u ((0, p.2) + inlL x) := by
    ext x; simp [inlL]
  rw [ultrahyperbolicOp_def, ht_eq, hx_eq,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply bt
      ((hut_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        one_ne_zero p.2),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply bx
      ((hux_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        one_ne_zero p.1)]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_comp_clm hu inrL (p.1, 0) p.2 (bt i)]; simp [inrL, bt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedFDeriv_two_comp_clm hu inlL (0, p.2) p.1 (bx j)]; simp [inlL, bx]

end UltrahyperbolicOperatorRepresentation

section ExponentialParametricIntegrals

private noncomputable abbrev cexpLin {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ) (q : Q) (y : Λ) : ℂ :=
  Complex.exp (Complex.I * ((L q y : ℝ) : ℂ)) * g q

private lemma norm_cexp_I_mul_ofReal (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma hasFDerivAt_cexp_I_linear {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (L : Λ →L[ℝ] ℝ) (y : Λ) :
    HasFDerivAt (fun z : Λ ↦ Complex.exp (Complex.I * ((L z : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp L))) y := by
  simpa [mul_comm] using
    ((Complex.ofRealCLM.hasFDerivAt.comp y L.hasFDerivAt).const_smul Complex.I).cexp

private lemma contDiff_cexp_I_linear {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (L : Λ →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun z : Λ ↦ Complex.exp (Complex.I * ((L z : ℝ) : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp L.contDiff))

private lemma iteratedFDeriv_cexp_I_linear {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (L : Λ →L[ℝ] ℝ) (c : ℂ) :
    ∀ (k : ℕ) (p : Λ) (v : Fin k → Λ),
      iteratedFDeriv ℝ k
        (fun y : Λ ↦ Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) * c) p v =
      (∏ i : Fin k, Complex.I * ((L (v i) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((L p : ℝ) : ℂ)) * c
  | 0, p, _ => by simp
  | k + 1, p, v => by
      have hcd : ContDiff ℝ ∞ (fun y : Λ ↦ Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) * c) :=
        (contDiff_cexp_I_linear L).mul contDiff_const
      have hdiff_k : DifferentiableAt ℝ
          (iteratedFDeriv ℝ k (fun y : Λ ↦ Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) * c)) p :=
        ((hcd.iteratedFDeriv_right (by simp : (1 : WithTop ℕ∞) + k ≤ ∞)).differentiable
          one_ne_zero p)
      rw [hdiff_k.iteratedFDeriv_succ_apply_left']
      have hslice : (fun y : Λ ↦
          iteratedFDeriv ℝ k (fun z : Λ ↦ Complex.exp (Complex.I * ((L z : ℝ) : ℂ)) * c)
            y (Fin.tail v)) =
          fun y : Λ ↦
            ((∏ i : Fin k, Complex.I * ((L (Fin.tail v i) : ℝ) : ℂ)) * c) *
              Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) := by
        ext y; rw [iteratedFDeriv_cexp_I_linear L c k y (Fin.tail v)]; ring
      rw [hslice, ((hasFDerivAt_cexp_I_linear L p).const_mul _).fderiv]
      simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul, Fin.prod_univ_succ, Fin.tail]; ring

private lemma clm_eq_sum_finBasis {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] (L : Λ →L[ℝ] ℂ) (w : Λ) :
    L w = ∑ j, (Module.finBasis ℝ Λ).coord j w • L (Module.finBasis ℝ Λ j) := by
  let b := Module.finBasis ℝ Λ
  conv_lhs => rw [← b.sum_repr w]
  simp only [map_sum, map_smul]; rfl

private lemma norm_iteratedFDeriv_cexp_I_linear_le {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (L : Λ →L[ℝ] ℝ) (c : ℂ) (k : ℕ) (p : Λ) (v : Fin k → Λ) :
    ‖iteratedFDeriv ℝ k
        (fun y : Λ ↦ Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) * c) p v‖ ≤
      (‖L‖ ^ k * ‖c‖) * ∏ i : Fin k, ‖v i‖ := by
  rw [iteratedFDeriv_cexp_I_linear L c k p v, norm_mul, norm_mul, norm_cexp_I_mul_ofReal,
    mul_one, norm_prod]
  have hprod : (∏ i : Fin k, ‖Complex.I * ((L (v i) : ℝ) : ℂ)‖) ≤
      ‖L‖ ^ k * ∏ i : Fin k, ‖v i‖ := by
    calc (∏ i : Fin k, ‖Complex.I * ((L (v i) : ℝ) : ℂ)‖)
        ≤ ∏ i : Fin k, ‖L‖ * ‖v i‖ := by
          gcongr with i _; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]; exact L.le_opNorm (v i)
      _ = ‖L‖ ^ k * ∏ i : Fin k, ‖v i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (∏ i : Fin k, ‖Complex.I * ((L (v i) : ℝ) : ℂ)‖) * ‖c‖
      ≤ (‖L‖ ^ k * ∏ i : Fin k, ‖v i‖) * ‖c‖ := by gcongr
    _ = (‖L‖ ^ k * ‖c‖) * ∏ i : Fin k, ‖v i‖ := by ring

private lemma aestronglyMeasurable_cexp_I_prod
    {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    {k : ℕ} (v : Fin k → Λ) (p : Λ) :
    AEStronglyMeasurable
      (fun q : Q ↦ (∏ i : Fin k, Complex.I * ((L q (v i) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((L q p : ℝ) : ℂ)) * g q) μ :=
  ((Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (ContinuousLinearMap.apply ℝ ℝ (v i)).continuous)).comp_aestronglyMeasurable hL_meas).mul
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (ContinuousLinearMap.apply ℝ ℝ p).continuous))).comp_aestronglyMeasurable
      hL_meas)).mul
    hg_meas

private lemma hasFDerivAt_iteratedFDeriv_integral_cexp_linear
    {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    (hint : ∀ k : ℕ, Integrable (fun q : Q ↦ ‖L q‖ ^ k * ‖g q‖) μ)
    (N : ℕ) (p₀ : Λ) (v : Fin N → Λ) :
    HasFDerivAt (fun p : Λ ↦ ∫ q : Q, iteratedFDeriv ℝ N (cexpLin L g q) p v ∂μ)
      (LinearMap.mkContinuous
        ({ toFun := fun w : Λ ↦
             ∫ q : Q, iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons w v) ∂μ
           map_add' := fun w₁ w₂ ↦ by
             have hint_cons : ∀ u : Λ, Integrable
                 (fun q : Q ↦ iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons u v)) μ :=
               fun u ↦ ((hint (N + 1)).mul_const (‖u‖ * ∏ i, ‖v i‖)).mono'
                 (by simp_rw [iteratedFDeriv_cexp_I_linear]
                     exact aestronglyMeasurable_cexp_I_prod μ L g hL_meas hg_meas (Fin.cons u v) p₀)
                 (ae_of_all _ fun q ↦ by
                   simpa [Fin.prod_univ_succ] using
                     norm_iteratedFDeriv_cexp_I_linear_le (L q) (g q) (N + 1) p₀ (Fin.cons u v))
             have hcongr : ∀ q : Q,
                 iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons (w₁ + w₂) v) =
                 iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons w₁ v) +
                 iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons w₂ v) := fun q ↦ by
               simp only [iteratedFDeriv_cexp_I_linear, Fin.prod_univ_succ, Fin.cons_zero,
                 Fin.cons_succ, map_add, Complex.ofReal_add]; ring
             simp_rw [hcongr]; exact integral_add (hint_cons w₁) (hint_cons w₂)
           map_smul' := fun c w ↦ by
             have hcongr : ∀ q : Q,
                 iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons (c • w) v) =
                 (c : ℂ) * iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons w v) := fun q ↦ by
               simp only [iteratedFDeriv_cexp_I_linear, Fin.prod_univ_succ, Fin.cons_zero,
                 Fin.cons_succ, map_smul, smul_eq_mul, Complex.ofReal_mul]; ring
             simp_rw [hcongr]; rw [integral_const_mul, RingHom.id_apply, Complex.real_smul] } :
          Λ →ₗ[ℝ] ℂ)
        ((∫ q : Q, ‖L q‖ ^ (N + 1) * ‖g q‖ ∂μ) * ∏ i, ‖v i‖)
        fun w ↦ by
          calc ‖∫ q : Q, iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons w v) ∂μ‖
              ≤ ∫ q : Q, ‖iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p₀ (Fin.cons w v)‖ ∂μ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ q : Q, (‖L q‖ ^ (N + 1) * ‖g q‖) * (‖w‖ * ∏ i, ‖v i‖) ∂μ := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  ((hint (N + 1)).mul_const _) (ae_of_all _ fun q ↦ ?_)
                simpa [Fin.prod_univ_succ] using
                  norm_iteratedFDeriv_cexp_I_linear_le (L q) (g q) (N + 1) p₀ (Fin.cons w v)
            _ = ((∫ q : Q, ‖L q‖ ^ (N + 1) * ‖g q‖ ∂μ) * ∏ i, ‖v i‖) * ‖w‖ := by
                rw [integral_mul_const]; ring) p₀ := by
  let F' : Λ → Q → (Λ →L[ℝ] ℂ) :=
    fun p q ↦ fderiv ℝ (fun y : Λ ↦ iteratedFDeriv ℝ N (cexpLin L g q) y v) p
  have hF_meas : ∀ᶠ p in 𝓝 p₀,
      AEStronglyMeasurable (fun q : Q ↦ iteratedFDeriv ℝ N (cexpLin L g q) p v) μ := by
    filter_upwards with p; simp_rw [iteratedFDeriv_cexp_I_linear]
    exact aestronglyMeasurable_cexp_I_prod μ L g hL_meas hg_meas v p
  have hF_int : Integrable (fun q : Q ↦ iteratedFDeriv ℝ N (cexpLin L g q) p₀ v) μ :=
    ((hint N).mul_const (∏ i, ‖v i‖)).mono' hF_meas.self_of_nhds
      (ae_of_all _ fun q ↦ norm_iteratedFDeriv_cexp_I_linear_le (L q) (g q) N p₀ v)
  have hdiff_k : ∀ (q : Q) (p : Λ), DifferentiableAt ℝ (iteratedFDeriv ℝ N (cexpLin L g q)) p :=
    fun q p ↦ (((contDiff_cexp_I_linear (L q)).mul contDiff_const).iteratedFDeriv_right
      (by simp : (1 : WithTop ℕ∞) + N ≤ ∞)).differentiable one_ne_zero p
  have hF'_apply : ∀ (p : Λ) (q : Q) (w : Λ),
      F' p q w = iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p (Fin.cons w v) := fun p q w ↦ by
    rw [show F' p q w = fderiv ℝ (fun y : Λ ↦ iteratedFDeriv ℝ N (cexpLin L g q) y v) p w from rfl,
      (hdiff_k q p).iteratedFDeriv_succ_apply_left']; rfl
  have hF'_meas : AEStronglyMeasurable (F' p₀) μ := by
    let b := Module.finBasis ℝ Λ
    have hrep : F' p₀ = fun q : Q ↦
        ∑ j, (b.coord j).toContinuousLinearMap.smulRight (F' p₀ q (b j)) := by
      ext q w; rw [FunLike.coe_sum, clm_eq_sum_finBasis (F' p₀ q) w]
      simp [Finset.sum_apply, ContinuousLinearMap.smulRight_apply, b]
    rw [hrep]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    refine (ContinuousLinearMap.smulRightL ℝ Λ ℂ
      (b.coord j).toContinuousLinearMap).continuous.comp_aestronglyMeasurable ?_
    simp_rw [hF'_apply p₀ _ (b j), iteratedFDeriv_cexp_I_linear]
    exact aestronglyMeasurable_cexp_I_prod μ L g hL_meas hg_meas (Fin.cons (b j) v) p₀
  have h_op_le : ∀ (q : Q) (p : Λ),
      ‖F' p q‖ ≤ (‖L q‖ ^ (N + 1) * ‖g q‖) * ∏ i, ‖v i‖ := fun q p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have := Finset.prod_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (v i)
      positivity) fun w ↦ ?_
    rw [hF'_apply p q w]
    calc ‖iteratedFDeriv ℝ (N + 1) (cexpLin L g q) p (Fin.cons w v)‖
        ≤ (‖L q‖ ^ (N + 1) * ‖g q‖) * ∏ i : Fin (N + 1), ‖(Fin.cons w v : Fin (N + 1) → Λ) i‖ :=
          norm_iteratedFDeriv_cexp_I_linear_le (L q) (g q) (N + 1) p (Fin.cons w v)
      _ = ((‖L q‖ ^ (N + 1) * ‖g q‖) * ∏ i, ‖v i‖) * ‖w‖ := by
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
  have h_diff : ∀ᵐ q ∂μ, ∀ p ∈ (univ : Set Λ),
      HasFDerivAt (fun y : Λ ↦ iteratedFDeriv ℝ N (cexpLin L g q) y v) (F' p q) p := by
    filter_upwards with q p _
    let evV : (Λ [×N]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (ι := Fin N) (fun _ : Fin N ↦ Λ) ℂ v
    exact (evV.hasFDerivAt.comp p (hdiff_k q p).hasFDerivAt).differentiableAt.hasFDerivAt
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem hF_meas hF_int hF'_meas
    (ae_of_all _ fun q p _ ↦ h_op_le q p) ((hint (N + 1)).mul_const _) h_diff).congr_fderiv ?_
  ext w; rw [ContinuousLinearMap.integral_apply, LinearMap.mkContinuous_apply]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, hF'_apply p₀ _ w]
  · exact ((hint (N + 1)).mul_const (∏ i, ‖v i‖)).mono' hF'_meas (ae_of_all _ fun q ↦ h_op_le q p₀)

private lemma continuous_integral_cexp_linear
    {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    (hint0 : Integrable (fun q : Q ↦ ‖L q‖ ^ 0 * ‖g q‖) μ) :
    Continuous (fun p : Λ ↦ ∫ q : Q, cexpLin L g q p ∂μ) := by
  refine continuous_of_dominated (bound := fun q : Q ↦ ‖L q‖ ^ 0 * ‖g q‖)
    (fun p ↦ ?_) (fun p ↦ ae_of_all _ fun q ↦ ?_) hint0 (ae_of_all _ fun q ↦ ?_)
  · have hm := aestronglyMeasurable_cexp_I_prod μ L g hL_meas hg_meas (Fin.elim0 : Fin 0 → Λ) p
    simp only [Fin.prod_univ_zero, one_mul] at hm; exact hm
  · rw [norm_mul, norm_cexp_I_mul_ofReal, pow_zero]
  · exact ((contDiff_cexp_I_linear (L q)).mul contDiff_const).continuous

private lemma integrable_dir_mul_cexp
    {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    (hint : ∀ k : ℕ, Integrable (fun q : Q ↦ ‖L q‖ ^ k * ‖g q‖) μ) (w : Λ) :
    AEStronglyMeasurable (fun q : Q ↦ Complex.I * ((L q w : ℝ) : ℂ) * g q) μ ∧
    ∀ k : ℕ, Integrable (fun q : Q ↦ ‖L q‖ ^ k * ‖Complex.I * ((L q w : ℝ) : ℂ) * g q‖) μ := by
  have hm : AEStronglyMeasurable (fun q : Q ↦ Complex.I * ((L q w : ℝ) : ℂ) * g q) μ :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (ContinuousLinearMap.apply ℝ ℝ w).continuous)).comp_aestronglyMeasurable hL_meas).mul hg_meas
  refine ⟨hm, fun k ↦ ((hint (k + 1)).mul_const ‖w‖).mono' ((hL_meas.norm.pow k).mul hm.norm)
    (ae_of_all _ fun q ↦ ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, pow_succ]
  have hLw : |L q w| ≤ ‖L q‖ * ‖w‖ := by simpa [Real.norm_eq_abs] using (L q).le_opNorm w
  have hnn1 : 0 ≤ ‖L q‖ ^ k := pow_nonneg (norm_nonneg _) k
  have hnn2 : 0 ≤ ‖g q‖ := norm_nonneg _
  calc ‖L q‖ ^ k * (|L q w| * ‖g q‖) ≤ ‖L q‖ ^ k * ((‖L q‖ * ‖w‖) * ‖g q‖) := by gcongr
    _ = (‖L q‖ ^ k * ‖L q‖ * ‖g q‖) * ‖w‖ := by ring

private lemma fderiv_integral_cexp_linear
    {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    (hint : ∀ k : ℕ, Integrable (fun q : Q ↦ ‖L q‖ ^ k * ‖g q‖) μ) :
    fderiv ℝ (fun p : Λ ↦ ∫ q : Q, cexpLin L g q p ∂μ) =
    fun p : Λ ↦
      let b := Module.finBasis ℝ Λ
      ∑ j, (b.coord j).toContinuousLinearMap.smulRight
        (∫ q : Q, cexpLin L (fun q ↦ Complex.I * ((L q (b j) : ℝ) : ℂ) * g q) q p ∂μ) := by
  ext p w; let b := Module.finBasis ℝ Λ
  rw [FunLike.coe_sum, clm_eq_sum_finBasis (fderiv ℝ (fun y : Λ ↦ ∫ q : Q, cexpLin L g q y ∂μ) p) w]
  simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap']
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hd0 := (hasFDerivAt_iteratedFDeriv_integral_cexp_linear μ L g hL_meas hg_meas
    hint 0 p Fin.elim0).fderiv
  have hcongr0 : (fun y : Λ ↦ ∫ q : Q, iteratedFDeriv ℝ 0 (cexpLin L g q) y Fin.elim0 ∂μ) =
      fun y : Λ ↦ ∫ q : Q, cexpLin L g q y ∂μ := by ext y; simp
  rw [hcongr0] at hd0; rw [hd0, LinearMap.mkContinuous_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only [cexpLin]; rw [iteratedFDeriv_cexp_I_linear]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, mul_one]; ring

private lemma contDiff_integral_cexp_linear_nat
    {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    (hint : ∀ k : ℕ, Integrable (fun q : Q ↦ ‖L q‖ ^ k * ‖g q‖) μ) :
    ∀ (N : ℕ), ContDiff ℝ N (fun p : Λ ↦ ∫ q : Q, cexpLin L g q p ∂μ)
  | 0 => by
      rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from Nat.cast_zero, contDiff_zero]
      exact continuous_integral_cexp_linear μ L g hL_meas hg_meas (hint 0)
  | N + 1 => by
      have hdiff1 : Differentiable ℝ (fun p : Λ ↦ ∫ q : Q, cexpLin L g q p ∂μ) := fun p ↦ by
        have h0 := hasFDerivAt_iteratedFDeriv_integral_cexp_linear μ L g hL_meas hg_meas
          hint 0 p Fin.elim0
        have hcongr0 : (fun y : Λ ↦ ∫ q : Q, iteratedFDeriv ℝ 0 (cexpLin L g q) y Fin.elim0 ∂μ) =
            fun y : Λ ↦ ∫ q : Q, cexpLin L g q y ∂μ := by ext y; simp
        rw [hcongr0] at h0; exact h0.differentiableAt
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨hdiff1, fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
      rw [fderiv_integral_cexp_linear μ L g hL_meas hg_meas hint]
      refine ContDiff.sum fun j _ ↦ ?_
      let b := Module.finBasis ℝ Λ
      refine (ContinuousLinearMap.smulRightL ℝ Λ ℂ
        (b.coord j).toContinuousLinearMap).contDiff.comp ?_
      have hd := integrable_dir_mul_cexp μ L g hL_meas hg_meas hint (b j)
      exact contDiff_integral_cexp_linear_nat μ L _ hL_meas hd.1 hd.2 N

private lemma iteratedFDeriv_integral_cexp_linear
    {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    (hint : ∀ k : ℕ, Integrable (fun q : Q ↦ ‖L q‖ ^ k * ‖g q‖) μ) :
    ∀ (N : ℕ) (p : Λ) (v : Fin N → Λ),
      iteratedFDeriv ℝ N (fun y : Λ ↦ ∫ q : Q, cexpLin L g q y ∂μ) p v =
      ∫ q : Q, iteratedFDeriv ℝ N (cexpLin L g q) p v ∂μ
  | 0, p, _ => by simp
  | N + 1, p, v => by
      have hcdN := contDiff_integral_cexp_linear_nat μ L g hL_meas hg_meas hint (N + 1)
      have hdiff_N : DifferentiableAt ℝ
          (iteratedFDeriv ℝ N (fun y : Λ ↦ ∫ q : Q, cexpLin L g q y ∂μ)) p :=
        ((hcdN.iteratedFDeriv_right
          (by norm_cast; omega : (1 : WithTop ℕ∞) + N ≤ (N + 1 : ℕ))).differentiable
          one_ne_zero p)
      rw [hdiff_N.iteratedFDeriv_succ_apply_left']
      have hcongr_slice : (fun y : Λ ↦
          iteratedFDeriv ℝ N (fun z : Λ ↦ ∫ q : Q, cexpLin L g q z ∂μ) y (Fin.tail v)) =
          fun y : Λ ↦ ∫ q : Q, iteratedFDeriv ℝ N (cexpLin L g q) y (Fin.tail v) ∂μ := by
        ext y; exact iteratedFDeriv_integral_cexp_linear μ L g hL_meas hg_meas hint N y (Fin.tail v)
      have hdN := (hasFDerivAt_iteratedFDeriv_integral_cexp_linear μ L g hL_meas hg_meas hint N p
        (Fin.tail v)).fderiv
      rw [hcongr_slice, hdN, LinearMap.mkContinuous_apply]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_self_tail]

/-- Infinite differentiability (`ContDiff ℝ ∞`) of linear-phase oscillatory parametric
integrals $\int_Q e^{i L(q)(p)} g(q)\,d\mu(q)$. -/
lemma contDiff_integral_cexp_linear
    {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (Λ →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    (hint : ∀ k : ℕ, Integrable (fun q : Q ↦ ‖L q‖ ^ k * ‖g q‖) μ) :
    ContDiff ℝ ∞ (fun p : Λ ↦ ∫ q : Q, Complex.exp (Complex.I * ((L q p : ℝ) : ℂ)) * g q ∂μ) := by
  rw [contDiff_infty]; exact contDiff_integral_cexp_linear_nat μ L g hL_meas hg_meas hint

private lemma integrable_sum_finset {Q ι : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (s : Finset ι) (f : ι → Q → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun q : Q ↦ ∑ i ∈ s, f i q) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun q : Q ↦ ∑ i ∈ insert a s, f i q) = fun q : Q ↦ f a q + ∑ i ∈ s, f i q := by
        ext q; exact Finset.sum_insert ha
      rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Q ι : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (s : Finset ι) (f : ι → Q → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ q : Q, ∑ i ∈ s, f i q ∂μ) = ∑ i ∈ s, ∫ q : Q, f i q ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Commutation of the ultrahyperbolic differential operator $(\Delta_t - \Delta_x + m^2)$
with linear-phase oscillatory parametric integrals. -/
lemma ultrahyperbolicOp_integral_cexp_linear
    {d n : ℕ} (m : ℝ)
    {Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (L : Q → (SpacetimeVec d n →L[ℝ] ℝ)) (g : Q → ℂ)
    (hL_meas : AEStronglyMeasurable L μ) (hg_meas : AEStronglyMeasurable g μ)
    (hint : ∀ k : ℕ, Integrable (fun q : Q ↦ ‖L q‖ ^ k * ‖g q‖) μ)
    (p : SpacetimeVec d n) :
    ultrahyperbolicOp m
      (fun y : SpacetimeVec d n ↦ ∫ q : Q, Complex.exp (Complex.I * ((L q y : ℝ) : ℂ)) * g q ∂μ) p =
    ∫ q : Q,
      ultrahyperbolicOp m
        (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((L q y : ℝ) : ℂ))) p *
        g q ∂μ := by
  have hu_cd := contDiff_integral_cexp_linear_nat μ L g hL_meas hg_meas hint 2
  have h2 := iteratedFDeriv_integral_cexp_linear μ L g hL_meas hg_meas hint 2
  let bt := stdOrthonormalBasis ℝ (TimeVec n)
  let bx := stdOrthonormalBasis ℝ (SpaceVec d)
  have hint_dir : ∀ w : SpacetimeVec d n,
      Integrable (fun q : Q ↦ iteratedFDeriv ℝ 2 (cexpLin L g q) p ![w, w]) μ := fun w ↦
    ((hint 2).mul_const (‖w‖ * ‖w‖)).mono'
      (by simp_rw [iteratedFDeriv_cexp_I_linear]
          exact aestronglyMeasurable_cexp_I_prod μ L g hL_meas hg_meas ![w, w] p)
      (ae_of_all _ fun q ↦ by
        simpa using norm_iteratedFDeriv_cexp_I_linear_le (L q) (g q) 2 p ![w, w])
  have hint_0 : Integrable (fun q : Q ↦ cexpLin L g q p) μ := by
    refine (hint 0).mono' ?_ (ae_of_all _ fun q ↦ ?_)
    · have hm := aestronglyMeasurable_cexp_I_prod μ L g hL_meas hg_meas (Fin.elim0 : Fin 0 → _) p
      simp only [Fin.prod_univ_zero, one_mul] at hm; exact hm
    · rw [norm_mul, norm_cexp_I_mul_ofReal, pow_zero]
  have hi_t := integrable_sum_finset Finset.univ _ fun i _ ↦ hint_dir (0, bt i)
  have hi_x := integrable_sum_finset Finset.univ _ fun j _ ↦ hint_dir (bx j, 0)
  have hsub : Integrable (fun q : Q ↦
      (∑ i, iteratedFDeriv ℝ 2 (cexpLin L g q) p ![(0, bt i), (0, bt i)]) -
      (∑ j, iteratedFDeriv ℝ 2 (cexpLin L g q) p ![(bx j, 0), (bx j, 0)])) μ := hi_t.sub hi_x
  rw [ultrahyperbolicOp_eq_sum_iteratedFDeriv m hu_cd p]; simp_rw [h2 p]
  rw [← integral_sum_finset _ _ (fun i _ ↦ hint_dir (0, bt i)),
    ← integral_sum_finset _ _ (fun j _ ↦ hint_dir (bx j, 0)), ← integral_const_mul,
    ← integral_sub hi_t hi_x, ← integral_add hsub (hint_0.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only
  have hq_cd : ContDiff ℝ 2
      (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((L q y : ℝ) : ℂ))) :=
    (contDiff_cexp_I_linear (L q)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  rw [ultrahyperbolicOp_eq_sum_iteratedFDeriv m hq_cd p]
  have hmul_2 : ∀ w : SpacetimeVec d n,
      iteratedFDeriv ℝ 2 (cexpLin L g q) p ![w, w] =
      iteratedFDeriv ℝ 2 (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((L q y : ℝ) : ℂ)))
        p ![w, w] * g q := fun w ↦ by
    rw [iteratedFDeriv_cexp_I_linear]
    have h1 := iteratedFDeriv_cexp_I_linear (L q) 1 2 p ![w, w]
    simp only [mul_one] at h1; rw [h1]
  simp_rw [hmul_2, ← Finset.sum_mul]; ring

end ExponentialParametricIntegrals

end Papers.arxiv_2210_17413

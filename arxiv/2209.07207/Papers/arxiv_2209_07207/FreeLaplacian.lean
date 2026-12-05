module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_07207.Potentials
public import PaperLib.Analysis.FrequencyEnvelope.BesselMultiplier
public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.PDE.Schrodinger.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.MeasureTheory.Function.Lp.Convolution

import PaperLib.Analysis.MagneticSchrodinger.HarmonicOscillator
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Free Negative Laplacian, `H²(ℝ³)` Domain Isomorphism, and Yukawa Green Kernel

Self-adjoint free negative Laplacian `-\Delta` on `L²(ℝ³)`, Kato Dirichlet-form identification on
`H¹(ℝ³)`, Stone unitary propagator equivalence, Bessel-potential `H²(ℝ³)` domain isomorphism,
continuous point evaluation at `0`, and three-dimensional Yukawa/Green resolvent kernel `G_λ` for
`arXiv:2209.07207` (`v1`) under standard Lean axioms.

## Main declarations

* Free Dirichlet form and self-adjoint negative Laplacian: `freeDirichletForm`, `freeNegLaplacian`,
  `isSelfAdjoint_freeNegLaplacian`, `isNonnegative_freeNegLaplacian`, `freeResolventSymbol`,
  `freeNegLaplacian_eq_formOperator`, `pvmUnitaryGroup_freeNegLaplacian_neg`.
* `H²(ℝ³)` domain isomorphism and point evaluation at `0`: `h2ToL2`, `h2EquivDomain`,
  `evalZeroH2`, `freeResolventH2CLM`, `freeShiftedLaplacianCLE`.
* Three-dimensional Yukawa/Green kernel:
  `greenKernel`, `greenKernelL2`, `norm_greenKernelL2_sq`, `fourier_greenKernelL2`,
  `neg_resolvent_freeNegLaplacian_eq_convolutionLp`, `coeFn_neg_resolvent_freeNegLaplacian`,
  `evalZeroH2_freeResolventH2CLM`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology FourierTransform
open scoped BesselPotentialSpace ComplexConjugate Convolution Distributions ENNReal Gradient
  InnerProductSpace Laplacian NNReal Real SchwartzMap ZeroAtInfty

/-! ### Section 3: Free negative Laplacian, `H²(ℝ³)` domain, and Green kernel `G_λ` -/

/-- Free Dirichlet sesquilinear form `q₀(u, v) = ∫ ⟪∇u, ∇v⟫_ℂ` on `H¹(ℝ³)`. -/
def freeDirichletForm : H1R3 →L⋆[ℂ] H1R3 →L[ℂ] ℂ :=
  ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℂ H1R3) -
    (ContinuousLinearMap.toSesqForm h1ToL2).comp h1ToL2

theorem freeDirichletForm_def :
    freeDirichletForm = ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℂ H1R3) -
      (ContinuousLinearMap.toSesqForm h1ToL2).comp h1ToL2 := by rfl

@[simp]
theorem freeDirichletForm_apply (u v : H1R3) :
    freeDirichletForm u v = MagneticSchrodinger.magneticForm 0 u v := by
  rw [freeDirichletForm_def, sub_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.toSesqForm_apply_coe,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    innerSL_apply_apply, inner_h1ToL2, MagneticSchrodinger.inner_complexW12_sub_toLp]

theorem freeDirichletForm_herm (u v : H1R3) :
    conj (freeDirichletForm u v) = freeDirichletForm v u := by
  have h : freeDirichletForm u v = ⟪u, v⟫_ℂ - ⟪h1ToL2 u, h1ToL2 v⟫_ℂ := by
    rw [freeDirichletForm_apply, ← MagneticSchrodinger.inner_complexW12_sub_toLp, inner_h1ToL2]
  have h' : freeDirichletForm v u = ⟪v, u⟫_ℂ - ⟪h1ToL2 v, h1ToL2 u⟫_ℂ := by
    rw [freeDirichletForm_apply, ← MagneticSchrodinger.inner_complexW12_sub_toLp, inner_h1ToL2]
  rw [h, h', map_sub, inner_conj_symm, inner_conj_symm]

theorem freeDirichletForm_re_nonneg (u : H1R3) : 0 ≤ (freeDirichletForm u u).re := by
  rw [freeDirichletForm_apply, MagneticSchrodinger.magneticForm_self, Complex.ofReal_re,
    MagneticSchrodinger.magneticEnergy_def]
  exact integral_nonneg (MagneticSchrodinger.magneticGradNormSq_nonneg 0 u)

theorem freeDirichletForm_shift_coercive :
    ∃ α > 0, ∀ u : H1R3, α * ‖u‖ ^ 2 ≤ (freeDirichletForm u u).re + ‖h1ToL2 u‖ ^ 2 := by
  refine ⟨1, one_pos, fun u ↦ ?_⟩
  rw [one_mul, freeDirichletForm_apply, MagneticSchrodinger.magneticForm_self, Complex.ofReal_re,
    norm_h1ToL2, MagneticSchrodinger.norm_complexW12_sq_eq_toLp_add_magneticEnergy_zero]
  linarith

/-- Self-adjoint free negative Laplacian `-\Delta` on `L²(ℝ³)`, realized via Plancherel conjugation
of multiplication by `4π² ‖ξ‖²` (`-TauCeti.laplacianSymbol`). -/
def freeNegLaplacian : L2R3 →ₗ.[ℂ] L2R3 :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).symm
    (MeasureTheory.mulRealLp MeasureTheory.volume (fun ξ : R3 ↦ -TauCeti.laplacianSymbol ξ))

theorem freeNegLaplacian_def :
    freeNegLaplacian = LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).symm
      (MeasureTheory.mulRealLp MeasureTheory.volume (fun ξ : R3 ↦ -TauCeti.laplacianSymbol ξ)) := by
  rfl

private theorem measurable_neg_laplacianSymbol :
    Measurable (fun ξ : R3 ↦ -TauCeti.laplacianSymbol ξ) :=
  TauCeti.laplacianSymbol.continuous.neg.measurable

theorem isSelfAdjoint_freeNegLaplacian : IsSelfAdjoint freeNegLaplacian := by
  rw [freeNegLaplacian_def]
  exact LinearPMap.isSelfAdjoint_unitaryConj (MeasureTheory.isSelfAdjoint_mulRealLp
    MeasureTheory.volume _ measurable_neg_laplacianSymbol.aemeasurable)

private theorem isNonnegative_of_eq {A B : L2R3 →ₗ.[ℂ] L2R3} (h : A = B)
    (hB : B.IsNonnegative) : A.IsNonnegative := by subst h; exact hB

theorem isNonnegative_freeNegLaplacian : freeNegLaplacian.IsNonnegative := by
  refine isNonnegative_of_eq freeNegLaplacian_def fun u ↦ ?_
  let U := (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).symm
  let M := MeasureTheory.mulRealLp MeasureTheory.volume (fun ξ : R3 ↦ -TauCeti.laplacianSymbol ξ)
  have hu : U.symm (u : L2R3) ∈ M.domain :=
    (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := M)).mp u.2
  have hinner : ⟪(u : L2R3), LinearPMap.unitaryConj U M u⟫_ℂ =
      ⟪U.symm (u : L2R3), M ⟨U.symm (u : L2R3), hu⟩⟫_ℂ := by
    calc ⟪(u : L2R3), LinearPMap.unitaryConj U M u⟫_ℂ
        = ⟪U (U.symm (u : L2R3)), U (M ⟨U.symm (u : L2R3), hu⟩)⟫_ℂ := by
          rw [LinearPMap.unitaryConj_apply, U.apply_symm_apply]
      _ = ⟪U.symm (u : L2R3), M ⟨U.symm (u : L2R3), hu⟩⟫_ℂ := U.inner_map_map _ _
  rw [zero_mul, RCLike.re_to_complex, hinner, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner (𝕜 := ℂ) (U.symm (u : L2R3)) (M ⟨U.symm (u : L2R3), hu⟩))]
  refine integral_nonneg_of_ae ?_
  filter_upwards [MeasureTheory.coeFn_mulRealLp_apply MeasureTheory.volume
    (fun ξ : R3 ↦ -TauCeti.laplacianSymbol ξ) ⟨U.symm (u : L2R3), hu⟩] with ξ hξ
  change 0 ≤ Complex.reCLM ⟪(U.symm (u : L2R3)) ξ, (M ⟨U.symm (u : L2R3), hu⟩) ξ⟫_ℂ
  rw [Complex.reCLM_apply, RCLike.inner_apply, hξ, TauCeti.laplacianSymbol_apply, neg_neg]
  have hmul : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (U.symm (u : L2R3) ξ)) *
      conj (U.symm (u : L2R3) ξ) =
      (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * Complex.normSq (U.symm (u : L2R3) ξ) : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj]; push_cast; ring
  rw [hmul, Complex.ofReal_re]
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

/-- Bounded Fourier symbol `(4π² ‖ξ‖² + λ)⁻¹` of `(-\Delta + λ I)⁻¹` for `λ > 0`. -/
def freeResolventSymbol (lam : ℝ) (ξ : R3) : ℂ :=
  ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam : ℝ) : ℂ)⁻¹

theorem freeResolventSymbol_def (lam : ℝ) :
    freeResolventSymbol lam = fun ξ ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam : ℝ) : ℂ)⁻¹ := by rfl

@[simp]
theorem freeResolventSymbol_apply (lam : ℝ) (ξ : R3) :
    freeResolventSymbol lam ξ = ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam : ℝ) : ℂ)⁻¹ := by rfl

theorem memLp_freeResolventSymbol {lam : ℝ} (hlam : 0 < lam) :
    MemLp (freeResolventSymbol lam) ∞ MeasureTheory.volume := by
  have hc : Continuous (freeResolventSymbol lam) :=
    Continuous.inv₀ (Complex.continuous_ofReal.comp (by fun_prop)) fun ξ ↦
      Complex.ofReal_ne_zero.mpr (by positivity)
  refine memLp_top_of_bound hc.aestronglyMeasurable lam⁻¹ (ae_of_all _ fun ξ ↦ ?_)
  rw [freeResolventSymbol_apply, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hlam (by linarith [sq_nonneg (2 * Real.pi * ‖ξ‖)])

private theorem ae_lower_bound_neg_laplacianSymbol {lam : ℝ} (hlam : 0 < lam) :
    ∃ c > 0, ∀ᵐ ξ : R3 ∂MeasureTheory.volume,
      c ≤ ‖-(lam : ℂ) - ((-TauCeti.laplacianSymbol ξ : ℝ) : ℂ)‖ :=
  ⟨lam, hlam, ae_of_all _ fun ξ ↦ by
    have heq : -(lam : ℂ) - ((-TauCeti.laplacianSymbol ξ : ℝ) : ℂ) =
        -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam : ℝ) : ℂ) := by
      rw [TauCeti.laplacianSymbol_apply, neg_neg]; push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [sq_nonneg (2 * Real.pi * ‖ξ‖)]⟩

theorem neg_ofReal_mem_resolventSet_freeNegLaplacian {lam : ℝ} (hlam : 0 < lam) :
    (-(lam : ℂ)) ∈ freeNegLaplacian.resolventSet := by
  rw [freeNegLaplacian_def, LinearPMap.mem_resolventSet_unitaryConj_iff]
  exact MeasureTheory.mem_resolventSet_mulRealLp_of_ae_lower_bound MeasureTheory.volume _
    measurable_neg_laplacianSymbol.aemeasurable (ae_lower_bound_neg_laplacianSymbol hlam)

theorem neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM {lam : ℝ} (hlam : 0 < lam) :
    -freeNegLaplacian.resolvent (-(lam : ℂ)) =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ
        ((memLp_freeResolventSymbol hlam).toLp (freeResolventSymbol lam)) := by
  rw [MeasureTheory.Lp.eq_fourierMultiplierCLM_iff]
  intro f
  have hlow := ae_lower_bound_neg_laplacianSymbol hlam
  have hres := LinearPMap.resolvent_unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).symm
    (A := MeasureTheory.mulRealLp MeasureTheory.volume (fun ξ : R3 ↦ -TauCeti.laplacianSymbol ξ))
    (MeasureTheory.mem_resolventSet_mulRealLp_of_ae_lower_bound MeasureTheory.volume _
      measurable_neg_laplacianSymbol.aemeasurable hlow)
  set w : L2R3 := ((MeasureTheory.mulRealLp MeasureTheory.volume
    (fun ξ : R3 ↦ -TauCeti.laplacianSymbol ξ)).resolvent (-(lam : ℂ))) (𝓕 f)
  have h1 : (-freeNegLaplacian.resolvent (-(lam : ℂ))) f =
      -(MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).symm w := by
    rw [neg_apply, freeNegLaplacian_def, hres]; rfl
  change MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ ((-freeNegLaplacian.resolvent (-(lam : ℂ))) f) = _
  rw [h1, map_neg, LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg w,
    MeasureTheory.resolvent_mulRealLp_apply_ae_of_ae_lower_bound MeasureTheory.volume _
      measurable_neg_laplacianSymbol.aemeasurable hlow (𝓕 f),
    Lp.coeFn_lpSMul (r := 2) ((memLp_freeResolventSymbol hlam).toLp (freeResolventSymbol lam))
      (𝓕 f), (memLp_freeResolventSymbol hlam).coeFn_toLp] with ξ hneg hr hsm hme
  change ((-w : L2R3) : R3 → ℂ) ξ = _
  rw [hneg, Pi.neg_apply, hr, hsm]
  change -((-(lam : ℂ) - ((-TauCeti.laplacianSymbol ξ : ℝ) : ℂ))⁻¹ * (𝓕 f : L2R3) ξ) =
    ((memLp_freeResolventSymbol hlam).toLp (freeResolventSymbol lam) ξ) • ((𝓕 f : L2R3) ξ)
  rw [hme, smul_eq_mul, freeResolventSymbol_apply, TauCeti.laplacianSymbol_apply, neg_neg]
  have hden : -(lam : ℂ) - ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) =
      -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam : ℝ) : ℂ) := by push_cast; ring
  rw [hden, inv_neg, neg_mul, neg_neg]

private theorem eq_of_isResolventAt_eq {A B : L2R3 →ₗ.[ℂ] L2R3} {z : ℂ} {R : L2R3 →L[ℂ] L2R3}
    (hRA : LinearPMap.IsResolventAt A z R) (hRB : LinearPMap.IsResolventAt B z R) : A = B := by
  have hdom : A.domain = B.domain := Submodule.ext fun u ↦
    ⟨fun hu ↦ by have h1 : R (z • u - A ⟨u, hu⟩) = u := hRA.apply_smul_sub ⟨u, hu⟩
                 rw [← h1]; exact hRB.mem_domain _,
     fun hu ↦ by have h1 : R (z • u - B ⟨u, hu⟩) = u := hRB.apply_smul_sub ⟨u, hu⟩
                 rw [← h1]; exact hRA.mem_domain _⟩
  refine LinearPMap.ext hdom fun u hu hv ↦ ?_
  have hy : R (z • u - A ⟨u, hu⟩) = u := hRA.apply_smul_sub ⟨u, hu⟩
  have hB := hRB.smul_sub_apply (z • u - A ⟨u, hu⟩)
  rw [(Subtype.ext hy : (⟨R (z • u - A ⟨u, hu⟩), hRB.mem_domain _⟩ : B.domain) = ⟨u, hv⟩), hy] at hB
  exact sub_right_injective hB.symm

private theorem schwartz_real_mem_w1p (g : 𝓢(R3, ℝ)) :
    ∃ w : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure R3) ⊤ 2,
      (TauCeti.W1p.value w : R3 → ℝ) =ᵐ[MeasureTheory.volume] g ∧
        (TauCeti.W1p.gradient w : R3 → R3) =ᵐ[MeasureTheory.volume] ∇ (g : R3 → ℝ) := by
  have hmem_v : MemLp (g : R3 → ℝ) 2
      ((MeasureTheory.volume : MeasureTheory.Measure R3).restrict
        (⊤ : TopologicalSpace.Opens R3)) := by rw [restrict_top_volume_r3]; exact g.memLp 2
  have hdf : MemLp (fderiv ℝ (g : R3 → ℝ)) 2 MeasureTheory.volume :=
    ((SchwartzMap.fderivCLM ℝ R3 ℝ g).memLp 2 (μ := MeasureTheory.volume)).ae_eq
      (ae_of_all _ fun _ ↦ rfl)
  have hmem_D : MemLp (fderiv ℝ (g : R3 → ℝ)) 2
      ((MeasureTheory.volume : MeasureTheory.Measure R3).restrict
        (⊤ : TopologicalSpace.Opens R3)) := by rwa [restrict_top_volume_r3]
  have hw_fderiv : TauCeti.HasWeakFDerivOn MeasureTheory.volume (⊤ : TopologicalSpace.Opens R3)
      (g : R3 → ℝ) (fderiv ℝ (g : R3 → ℝ)) :=
    ((g.smooth 1).locallyLipschitz.locallyLipschitzOn
      (s := ((⊤ : TopologicalSpace.Opens R3) : Set R3))).hasWeakFDerivOn_fderiv
        (μ := MeasureTheory.volume)
  obtain ⟨w, hw1, hw2⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hmem_v hmem_D hw_fderiv
  exact ⟨w, ae_of_ae_restrict_top hw1, (ae_of_ae_restrict_top hw2).mono fun x hx ↦ hx⟩

private theorem freeResolventSymbol_hasTemperateGrowth :
    (freeResolventSymbol 1).HasTemperateGrowth := by
  have hg := Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (H := R3) (2 * Real.pi) (-1)
  have heq : freeResolventSymbol 1 =
      fun ξ : R3 ↦ (((1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    ext ξ; rw [freeResolventSymbol_apply, Real.rpow_neg_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow, Complex.ofReal_inv]; congr 2; ring
  rw [heq]; exact Complex.ofRealCLM.hasTemperateGrowth.comp hg

private theorem ibp_real_schwartz_testFunction (q : 𝓢(R3, ℝ))
    (r : 𝓓((⊤ : TopologicalSpace.Opens R3), ℝ)) :
    Integrable (fun x : R3 ↦ ⟪∇ (q : R3 → ℝ) x, ∇ (r : R3 → ℝ) x⟫_ℝ +
      r x * Δ (q : R3 → ℝ) x) MeasureTheory.volume ∧
    ∫ x : R3, (⟪∇ (q : R3 → ℝ) x, ∇ (r : R3 → ℝ) x⟫_ℝ + r x * Δ (q : R3 → ℝ) x) = 0 := by
  have hcg : Continuous (fun x : R3 ↦ ⟪∇ (q : R3 → ℝ) x, ∇ (r : R3 → ℝ) x⟫_ℝ) := by
    have hq : Continuous (∇ (q : R3 → ℝ)) :=
      (InnerProductSpace.toDual ℝ R3).symm.continuous.comp
        ((q.smooth 1).continuous_fderiv one_ne_zero)
    have hr : Continuous (∇ (r : R3 → ℝ)) :=
      (InnerProductSpace.toDual ℝ R3).symm.continuous.comp
        ((r.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)
    exact continuous_inner.comp (hq.prodMk hr)
  have hsg : HasCompactSupport (fun x : R3 ↦ ⟪∇ (q : R3 → ℝ) x, ∇ (r : R3 → ℝ) x⟫_ℝ) :=
    r.hasCompactSupport.gradient.mono fun x hx ↦ mt (fun h0 ↦ by simp [h0]) hx
  have hint_g : Integrable (fun x : R3 ↦ ⟪∇ (q : R3 → ℝ) x, ∇ (r : R3 → ℝ) x⟫_ℝ)
      MeasureTheory.volume := hcg.integrable_of_hasCompactSupport hsg
  have hint_l : Integrable (fun x : R3 ↦ r x * Δ (q : R3 → ℝ) x) MeasureTheory.volume :=
    (r.continuous.mul (q.smooth 2).continuous_laplacian).integrable_of_hasCompactSupport
      r.hasCompactSupport.mul_right
  refine ⟨hint_g.add hint_l, ?_⟩
  rw [integral_add hint_g hint_l, TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := MeasureTheory.volume) (q.smooth 2) (r.contDiff.of_le (by simp)) r.hasCompactSupport,
    neg_add_cancel]

private theorem complex_ibp_pointwise (gr gi pr pi : R3) (vr vi lr li : ℝ) :
    Complex.mk (⟪pr, gr⟫_ℝ + ⟪pi, gi⟫_ℝ) (⟪pr, gi⟫_ℝ - ⟪pi, gr⟫_ℝ) +
      ⟪(vr : ℂ) + Complex.I * (vi : ℂ), (lr : ℂ) + Complex.I * (li : ℂ)⟫_ℂ =
    (((⟪gr, pr⟫_ℝ + vr * lr) + (⟪gi, pi⟫_ℝ + vi * li) : ℝ) : ℂ) +
      Complex.I * (((⟪gi, pr⟫_ℝ + vr * li) - (⟪gr, pi⟫_ℝ + vi * lr) : ℝ) : ℂ) := by
  rw [RCLike.inner_apply, real_inner_comm pr, real_inner_comm pi, real_inner_comm pr,
    real_inner_comm pi]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Complex.neg_re, Complex.neg_im, mul_zero, zero_add,
      sub_zero] <;> ring

private theorem ibp_complexW12_schwartz (ψ : 𝓢(R3, ℂ))
    {wre wim : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure R3) ⊤ 2}
    (hwre_grad : (TauCeti.W1p.gradient wre : R3 → R3) =ᵐ[MeasureTheory.volume]
      ∇ ((ψ.postcompCLM Complex.reCLM : 𝓢(R3, ℝ)) : R3 → ℝ))
    (hwim_grad : (TauCeti.W1p.gradient wim : R3 → R3) =ᵐ[MeasureTheory.volume]
      ∇ ((ψ.postcompCLM Complex.imCLM : 𝓢(R3, ℝ)) : R3 → ℝ))
    (p : 𝓓((⊤ : TopologicalSpace.Opens R3), ℝ) × 𝓓((⊤ : TopologicalSpace.Opens R3), ℝ)) :
    freeDirichletForm
        (MagneticSchrodinger.ComplexW12.ofComplexTestFunction MeasureTheory.volume ⊤ p)
        (MagneticSchrodinger.ComplexW12.ofPair wre wim) =
      -⟪h1ToL2 (MagneticSchrodinger.ComplexW12.ofComplexTestFunction MeasureTheory.volume ⊤ p),
        (Δ ψ).toLp 2 MeasureTheory.volume⟫_ℂ := by
  let v : H1R3 := MagneticSchrodinger.ComplexW12.ofComplexTestFunction MeasureTheory.volume ⊤ p
  let u_ψ : H1R3 := MagneticSchrodinger.ComplexW12.ofPair wre wim
  let ψ_re : 𝓢(R3, ℝ) := ψ.postcompCLM Complex.reCLM
  let ψ_im : 𝓢(R3, ℝ) := ψ.postcompCLM Complex.imCLM
  rw [freeDirichletForm_apply, MagneticSchrodinger.magneticForm_def, restrict_top_volume_r3,
    L2.inner_def]
  have hmag_int : Integrable (MagneticSchrodinger.magneticGradInner 0 v u_ψ)
      MeasureTheory.volume := by
    have h := MagneticSchrodinger.integrable_magneticGradInner (A := 0) (M := 0)
      aestronglyMeasurable_zero (fun _ ↦ by simp) v u_ψ
    rwa [restrict_top_volume_r3] at h
  refine add_eq_zero_iff_eq_neg.mp ((integral_add hmag_int
    (L2.integrable_inner (h1ToL2 v) ((Δ ψ).toLp 2 MeasureTheory.volume))).symm.trans ?_)
  have hv_re : (TauCeti.W1p.value v.re : R3 → ℝ) =ᵐ[MeasureTheory.volume] (p.1 : R3 → ℝ) := by
    rw [MagneticSchrodinger.ComplexW12.re_ofComplexTestFunction]
    exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := MeasureTheory.volume) (p := 2) p.1
  have hv_im : (TauCeti.W1p.value v.im : R3 → ℝ) =ᵐ[MeasureTheory.volume] (p.2 : R3 → ℝ) := by
    rw [MagneticSchrodinger.ComplexW12.im_ofComplexTestFunction]
    exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := MeasureTheory.volume) (p := 2) p.2
  have hgv_re : (MagneticSchrodinger.ComplexW12.reGrad v : R3 → R3) =ᵐ[MeasureTheory.volume]
      ∇ (p.1 : R3 → ℝ) := by
    rw [MagneticSchrodinger.ComplexW12.reGrad_apply,
      MagneticSchrodinger.ComplexW12.re_ofComplexTestFunction]
    exact TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := MeasureTheory.volume) (p := 2) p.1
  have hgv_im : (MagneticSchrodinger.ComplexW12.imGrad v : R3 → R3) =ᵐ[MeasureTheory.volume]
      ∇ (p.2 : R3 → ℝ) := by
    rw [MagneticSchrodinger.ComplexW12.imGrad_apply,
      MagneticSchrodinger.ComplexW12.im_ofComplexTestFunction]
    exact TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := MeasureTheory.volume) (p := 2) p.2
  have hgu_re : (MagneticSchrodinger.ComplexW12.reGrad u_ψ : R3 → R3) =ᵐ[MeasureTheory.volume]
      ∇ (ψ_re : R3 → ℝ) := by
    rwa [MagneticSchrodinger.ComplexW12.reGrad_apply, MagneticSchrodinger.ComplexW12.re_ofPair]
  have hgu_im : (MagneticSchrodinger.ComplexW12.imGrad u_ψ : R3 → R3) =ᵐ[MeasureTheory.volume]
      ∇ (ψ_im : R3 → ℝ) := by
    rwa [MagneticSchrodinger.ComplexW12.imGrad_apply, MagneticSchrodinger.ComplexW12.im_ofPair]
  obtain ⟨hi1, h01⟩ := ibp_real_schwartz_testFunction ψ_re p.1
  obtain ⟨hi2, h02⟩ := ibp_real_schwartz_testFunction ψ_im p.2
  obtain ⟨hi3, h03⟩ := ibp_real_schwartz_testFunction ψ_im p.1
  obtain ⟨hi4, h04⟩ := ibp_real_schwartz_testFunction ψ_re p.2
  let f1 := fun x : R3 ↦ ⟪∇ (ψ_re : R3 → ℝ) x, ∇ (p.1 : R3 → ℝ) x⟫_ℝ + p.1 x * Δ (ψ_re : R3 → ℝ) x
  let f2 := fun x : R3 ↦ ⟪∇ (ψ_im : R3 → ℝ) x, ∇ (p.2 : R3 → ℝ) x⟫_ℝ + p.2 x * Δ (ψ_im : R3 → ℝ) x
  let f3 := fun x : R3 ↦ ⟪∇ (ψ_im : R3 → ℝ) x, ∇ (p.1 : R3 → ℝ) x⟫_ℝ + p.1 x * Δ (ψ_im : R3 → ℝ) x
  let f4 := fun x : R3 ↦ ⟪∇ (ψ_re : R3 → ℝ) x, ∇ (p.2 : R3 → ℝ) x⟫_ℝ + p.2 x * Δ (ψ_re : R3 → ℝ) x
  have hae : (fun x : R3 ↦ MagneticSchrodinger.magneticGradInner 0 v u_ψ x +
      ⟪h1ToL2 v x, ((Δ ψ).toLp 2 MeasureTheory.volume) x⟫_ℂ) =ᵐ[MeasureTheory.volume]
      fun x : R3 ↦ ((f1 x + f2 x : ℝ) : ℂ) + Complex.I * ((f3 x - f4 x : ℝ) : ℂ) := by
    filter_upwards [coeFn_h1ToL2 v, (Δ ψ).coeFn_toLp 2 MeasureTheory.volume,
      hv_re, hv_im, hgv_re, hgv_im, hgu_re, hgu_im] with x hvl hΔl hvr hvi hgvr hgvi hgur hgui
    have hΔ : (Δ ψ x : ℂ) = (Δ (ψ_re : R3 → ℝ) x : ℂ) + Complex.I * (Δ (ψ_im : R3 → ℝ) x : ℂ) := by
      have h1 := congrFun (congrArg DFunLike.coe (TauCeti.laplacian_postcompCLM Complex.reCLM ψ)) x
      have h2 := congrFun (congrArg DFunLike.coe (TauCeti.laplacian_postcompCLM Complex.imCLM ψ)) x
      simp only [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
      rw [← Complex.re_add_im (Δ ψ x), h1.symm.trans (SchwartzMap.laplacian_apply ψ_re x),
        h2.symm.trans (SchwartzMap.laplacian_apply ψ_im x), mul_comm Complex.I]
    rw [MagneticSchrodinger.magneticGradInner_def, MagneticSchrodinger.magGradRe_def,
      MagneticSchrodinger.magGradIm_def, MagneticSchrodinger.magGradRe_def,
      MagneticSchrodinger.magGradIm_def]
    simp only [Pi.zero_apply, smul_zero, add_zero, sub_zero]
    rw [hgvr, hgvi, hgur, hgui, hvl, hvr, hvi, hΔl, hΔ]
    exact complex_ibp_pointwise _ _ _ _ _ _ _ _
  have hi1' : Integrable f1 MeasureTheory.volume := hi1
  have hi2' : Integrable f2 MeasureTheory.volume := hi2
  have hi3' : Integrable f3 MeasureTheory.volume := hi3
  have hi4' : Integrable f4 MeasureTheory.volume := hi4
  have h12 : Integrable (fun x : R3 ↦ f1 x + f2 x) MeasureTheory.volume := hi1'.add hi2'
  have h34 : Integrable (fun x : R3 ↦ f3 x - f4 x) MeasureTheory.volume := hi3'.sub hi4'
  have h12c : Integrable (fun x : R3 ↦ ((f1 x + f2 x : ℝ) : ℂ)) MeasureTheory.volume :=
    Complex.ofRealCLM.integrable_comp h12
  have h34c : Integrable (fun x : R3 ↦ Complex.I * ((f3 x - f4 x : ℝ) : ℂ)) MeasureTheory.volume :=
    (Complex.ofRealCLM.integrable_comp h34).const_mul Complex.I
  have hofr1 := Complex.ofRealCLM.integral_comp_comm h12
  have hofr2 := Complex.ofRealCLM.integral_comp_comm h34
  simp only [Complex.ofRealCLM_apply] at hofr1 hofr2
  rw [integral_congr_ae hae, integral_add h12c h34c,
    integral_const_mul, hofr1, hofr2, integral_add hi1' hi2', integral_sub hi3' hi4',
    h01, h02, h03, h04]; simp

/-- Equality of `freeNegLaplacian` with the Kato closed-form operator of `freeDirichletForm` on
`H¹(ℝ³)`. -/
theorem freeNegLaplacian_eq_formOperator :
    freeNegLaplacian =
      MagneticSchrodinger.formOperator h1ToL2 freeDirichletForm h1ToL2_injective
        denseRange_h1ToL2 := by
  set B := MagneticSchrodinger.formOperator h1ToL2 freeDirichletForm h1ToL2_injective
    denseRange_h1ToL2
  set R_form := -MagneticSchrodinger.formResolvent h1ToL2 freeDirichletForm
    freeDirichletForm_herm freeDirichletForm_re_nonneg freeDirichletForm_shift_coercive 1 one_pos
  set R_lap := freeNegLaplacian.resolvent (-(1 : ℂ))
  have hRB : LinearPMap.IsResolventAt B (-(1 : ℂ)) R_form :=
    MagneticSchrodinger.isResolventAt_neg_formResolvent freeDirichletForm_herm
      freeDirichletForm_re_nonneg freeDirichletForm_shift_coercive 1 one_pos h1ToL2_injective
      denseRange_h1ToL2
  have hRL : LinearPMap.IsResolventAt freeNegLaplacian (-(1 : ℂ)) R_lap :=
    LinearPMap.isResolventAt_resolvent (neg_ofReal_mem_resolventSet_freeNegLaplacian one_pos)
  suffices hReq : R_lap = R_form from eq_of_isResolventAt_eq hRL (hReq ▸ hRB)
  have hR_lap_eq := neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM one_pos
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine (SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (p := 2) (μ := MeasureTheory.volume)
    ENNReal.ofNat_ne_top).induction_on u (isClosed_eq R_lap.continuous R_form.continuous) fun φ ↦ ?_
  let ψ : 𝓢(R3, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ (freeResolventSymbol 1) φ
  have hR_lap_φ : R_lap (φ.toLp 2 MeasureTheory.volume) = -(ψ.toLp 2 MeasureTheory.volume) := by
    have h := congrFun (congrArg DFunLike.coe hR_lap_eq) (φ.toLp 2 MeasureTheory.volume)
    rw [neg_apply, SchwartzMap.toLp_fourierMultiplierCLM_eq freeResolventSymbol_hasTemperateGrowth
      (memLp_freeResolventSymbol one_pos) φ] at h
    exact neg_eq_iff_eq_neg.mp h
  have hψ_pde : (-Δ ψ) + ψ = φ := by
    apply (fourierEquiv ℂ 𝓢(R3, ℂ)).injective; ext ξ; simp only [fourierEquiv_apply]
    rw [FourierTransform.fourier_add, FourierTransform.fourier_neg, add_apply, neg_apply,
      SchwartzMap.fourier_laplacian_apply]
    dsimp only [ψ]
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply freeResolventSymbol_hasTemperateGrowth]
    simp only [freeResolventSymbol_apply, Complex.real_smul, smul_eq_mul]
    have hnz : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    calc -(((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
            (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ * 𝓕 φ ξ)) +
          ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ * 𝓕 φ ξ
        = (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) *
            ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹) * 𝓕 φ ξ := by push_cast; ring
      _ = 𝓕 φ ξ := by rw [mul_inv_cancel₀ hnz, one_mul]
  obtain ⟨wre, hwre_val, hwre_grad⟩ := schwartz_real_mem_w1p (ψ.postcompCLM Complex.reCLM)
  obtain ⟨wim, hwim_val, hwim_grad⟩ := schwartz_real_mem_w1p (ψ.postcompCLM Complex.imCLM)
  set u_ψ : H1R3 := MagneticSchrodinger.ComplexW12.ofPair wre wim
  have hu_ψ_lp : h1ToL2 u_ψ = ψ.toLp 2 MeasureTheory.volume := Lp.ext <| by
    filter_upwards [coeFn_h1ToL2 u_ψ, ψ.coeFn_toLp 2 MeasureTheory.volume, hwre_val, hwim_val]
      with x h1 h2 hr hi
    rw [h1, h2, MagneticSchrodinger.ComplexW12.re_ofPair, MagneticSchrodinger.ComplexW12.im_ofPair,
      hr, hi]
    simp only [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      mul_comm Complex.I]
    exact Complex.re_add_im (ψ x)
  have hvar : ∀ v : H1R3, freeDirichletForm v u_ψ + ⟪h1ToL2 v, h1ToL2 u_ψ⟫_ℂ =
      ⟪h1ToL2 v, φ.toLp 2 MeasureTheory.volume⟫_ℂ := by
    let T1 : H1R3 →L[ℝ] ℂ := LinearMap.mkContinuous
      { toFun := fun v ↦ ⟪v, u_ψ⟫_ℂ, map_add' := fun v₁ v₂ ↦ inner_add_left v₁ v₂ u_ψ,
        map_smul' := fun r v ↦ by
          change ⟪(r : ℂ) • v, u_ψ⟫_ℂ = r • ⟪v, u_ψ⟫_ℂ
          rw [inner_smul_left, Complex.conj_ofReal, Complex.real_smul] }
      ‖u_ψ‖ fun v ↦ by simpa [mul_comm] using norm_inner_le_norm v u_ψ
    let T2 : H1R3 →L[ℝ] ℂ := LinearMap.mkContinuous
      { toFun := fun v ↦ ⟪h1ToL2 v, φ.toLp 2 MeasureTheory.volume⟫_ℂ,
        map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_left],
        map_smul' := fun r v ↦ by
          change ⟪h1ToL2 ((r : ℂ) • v), _⟫_ℂ = r • ⟪h1ToL2 v, _⟫_ℂ
          rw [map_smul, inner_smul_left, Complex.conj_ofReal, Complex.real_smul] }
      (‖h1ToL2‖ * ‖φ.toLp 2 MeasureTheory.volume‖) fun v ↦ by
        calc ‖⟪h1ToL2 v, φ.toLp 2 MeasureTheory.volume⟫_ℂ‖
            ≤ ‖h1ToL2 v‖ * ‖φ.toLp 2 MeasureTheory.volume‖ := norm_inner_le_norm _ _
          _ ≤ (‖h1ToL2‖ * ‖v‖) * ‖φ.toLp 2 MeasureTheory.volume‖ :=
              mul_le_mul_of_nonneg_right (h1ToL2.le_opNorm v) (norm_nonneg _)
          _ = ‖h1ToL2‖ * ‖φ.toLp 2 MeasureTheory.volume‖ * ‖v‖ := by ring
    have hT1 (v : H1R3) : T1 v = freeDirichletForm v u_ψ + ⟪h1ToL2 v, h1ToL2 u_ψ⟫_ℂ := by
      change ⟪v, u_ψ⟫_ℂ = _
      rw [freeDirichletForm_apply, ← MagneticSchrodinger.inner_complexW12_sub_toLp,
        inner_h1ToL2, sub_add_cancel]
    suffices hT : T1 = T2 from fun v ↦ (hT1 v).symm.trans (DFunLike.congr_fun hT v)
    refine ContinuousLinearMap.ext fun p ↦ ?_
    refine MagneticSchrodinger.ComplexW12.denseRange_ofComplexTestFunction_top.induction_on p
      (isClosed_eq T1.continuous T2.continuous) fun p ↦ ?_
    rw [hT1]
    change _ = ⟪h1ToL2 _, (SchwartzMap.toLpCLM ℂ (E := R3) ℂ 2 MeasureTheory.volume) φ⟫_ℂ
    rw [hu_ψ_lp, ← hψ_pde, map_add, map_neg, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply,
      inner_add_right, inner_neg_right, ibp_complexW12_schwartz ψ hwre_grad hwim_grad p]
  have huniq : u_ψ = MagneticSchrodinger.formResolventV h1ToL2 freeDirichletForm
      freeDirichletForm_herm freeDirichletForm_re_nonneg freeDirichletForm_shift_coercive 1 one_pos
      (φ.toLp 2 MeasureTheory.volume) :=
    (MagneticSchrodinger.isSesqCoercive_shiftedForm freeDirichletForm_re_nonneg
      freeDirichletForm_shift_coercive one_pos).eq_solutionOfFunctional fun v ↦ by
        rw [MagneticSchrodinger.shiftedForm_apply, Complex.ofReal_one, one_mul]
        change freeDirichletForm u_ψ v + ⟪h1ToL2 u_ψ, h1ToL2 v⟫_ℂ =
          ⟪φ.toLp 2 MeasureTheory.volume, h1ToL2 v⟫_ℂ
        rw [← freeDirichletForm_herm, ← inner_conj_symm (h1ToL2 u_ψ) (h1ToL2 v),
          ← inner_conj_symm (φ.toLp 2 MeasureTheory.volume) (h1ToL2 v), ← map_add, hvar v]
  have hR_form_φ : R_form (φ.toLp 2 MeasureTheory.volume) = -(ψ.toLp 2 MeasureTheory.volume) := by
    change -(MagneticSchrodinger.formResolvent h1ToL2 freeDirichletForm freeDirichletForm_herm
      freeDirichletForm_re_nonneg freeDirichletForm_shift_coercive 1 one_pos
        (φ.toLp 2 MeasureTheory.volume)) = _
    rw [MagneticSchrodinger.formResolvent_def, ContinuousLinearMap.comp_apply, ← huniq, hu_ψ_lp]
  change R_lap (φ.toLp 2 MeasureTheory.volume) = R_form (φ.toLp 2 MeasureTheory.volume)
  rw [hR_lap_φ, hR_form_φ]

/-- Stone unitary propagator identity: `e^{-i t (-\Delta)} = e^{i t \Delta}`
(`TauCeti.schrodingerPropagator ℂ t`). -/
theorem pvmUnitaryGroup_freeNegLaplacian_neg (t : ℝ) (f : L2R3) :
    TauCeti.ProjValMeasure.pvmUnitaryGroup
      (freeNegLaplacian.realSpectralPVM isSelfAdjoint_freeNegLaplacian) (-t) f =
      TauCeti.schrodingerPropagator ℂ t f := by
  set U := (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).symm
  set ω : R3 → ℝ := fun ξ ↦ -TauCeti.laplacianSymbol ξ
  set M := MeasureTheory.mulRealLp MeasureTheory.volume ω
  have hM : IsSelfAdjoint M :=
    MeasureTheory.isSelfAdjoint_mulRealLp MeasureTheory.volume ω
      measurable_neg_laplacianSymbol.aemeasurable
  have hpvm_M : M.realSpectralPVM hM =
      MeasureTheory.mulRealLpPVM MeasureTheory.volume ω measurable_neg_laplacianSymbol :=
    (LinearPMap.eq_realSpectralPVM_of_integral_resolvent hM (hz := by simp)
      (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM MeasureTheory.volume ω
        measurable_neg_laplacianSymbol (by simp)).symm).symm
  have hconj : TauCeti.ProjValMeasure.pvmUnitaryGroup
      (freeNegLaplacian.realSpectralPVM isSelfAdjoint_freeNegLaplacian) (-t) f =
      U (TauCeti.ProjValMeasure.pvmUnitaryGroup (M.realSpectralPVM hM) (-t) (U.symm f)) := by
    have h := LinearPMap.pvmUnitaryGroup_realSpectralPVM_unitaryConj U hM (-t) f
    have h' : (LinearPMap.unitaryConj U M).realSpectralPVM
        (LinearPMap.isSelfAdjoint_unitaryConj hM) =
        freeNegLaplacian.realSpectralPVM isSelfAdjoint_freeNegLaplacian := by congr 1
    rwa [h'] at h
  rw [hconj, hpvm_M, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply,
    TauCeti.schrodingerPropagator_def]
  apply (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).injective
  have hU : MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ
      (U ((MeasureTheory.mulRealLpPVM MeasureTheory.volume ω
        measurable_neg_laplacianSymbol).integral
        (TauCeti.ProjValMeasure.expISymbol (-t)) (U.symm f))) =
      (MeasureTheory.mulRealLpPVM MeasureTheory.volume ω measurable_neg_laplacianSymbol).integral
        (TauCeti.ProjValMeasure.expISymbol (-t)) (𝓕 f) :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [hU]
  apply Lp.ext
  filter_upwards [MeasureTheory.coeFn_mulRealLpPVM_integral MeasureTheory.volume ω
      measurable_neg_laplacianSymbol (TauCeti.ProjValMeasure.expISymbol (-t)) (𝓕 f),
    TauCeti.coeFn_fourier_phasePropagator (ω := TauCeti.laplacianSymbol) t f] with ξ h1 h2
  change ((MeasureTheory.mulRealLpPVM MeasureTheory.volume ω
    measurable_neg_laplacianSymbol).integral (TauCeti.ProjValMeasure.expISymbol (-t)) (𝓕 f) :
    R3 → ℂ) ξ = ((𝓕 (TauCeti.phasePropagator ℂ TauCeti.laplacianSymbol t f) : L2R3) : R3 → ℂ) ξ
  rw [h1, h2, TauCeti.ProjValMeasure.expISymbol_apply, TauCeti.phaseSymbol_apply, smul_eq_mul]
  congr 1; simp only [ω, Complex.ofReal_neg, Complex.ofReal_mul]; congr 1; ring

/-- Domain characterization `u ∈ dom(-\Delta) ↔ u ∈ H²(ℝ³, ℂ)` via tempered distributions. -/
theorem mem_freeNegLaplacian_domain_iff_memSobolev (u : L2R3) :
    u ∈ freeNegLaplacian.domain ↔ TemperedDistribution.MemSobolev 2 2 (u : 𝓢'(R3, ℂ)) := by
  rw [freeNegLaplacian_def, LinearPMap.mem_unitaryConj_domain_iff,
    MeasureTheory.mem_mulRealLp_domain_iff, LinearIsometryEquiv.symm_symm,
    TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  have hsym : (fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
      fun ξ : R3 ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) := by ext ξ; norm_num
  simp_rw [hsym, Lp.fourier_toTemperedDistribution_eq u]
  set v : L2R3 := 𝓕 u
  change MemLp (fun ξ : R3 ↦ ((-TauCeti.laplacianSymbol ξ : ℝ) : ℂ) * v ξ) 2
    MeasureTheory.volume ↔ _
  constructor
  · intro hmem
    have hc : MemLp (fun ξ : R3 ↦ ((4 * Real.pi ^ 2)⁻¹ : ℂ) *
        ((-TauCeti.laplacianSymbol ξ : ℝ) : ℂ) * v ξ) 2 MeasureTheory.volume :=
      (hmem.const_mul ((4 * Real.pi ^ 2)⁻¹ : ℂ)).ae_eq (ae_of_all _ fun ξ ↦ by ring)
    have h1 : MemLp (fun ξ : R3 ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * v ξ) 2 MeasureTheory.volume := by
      refine ((Lp.memLp v).add hc).ae_eq (ae_of_all _ fun ξ ↦ ?_)
      simp only [Pi.add_apply, TauCeti.laplacianSymbol_apply, neg_neg]
      have hpi : (4 * Real.pi ^ 2 : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0)
      push_cast; field_simp [hpi]
    refine ⟨h1.toLp _, ?_⟩
    ext φ
    rw [MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop) v φ,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (h1.coeFn_toLp.mono fun ξ hξ ↦ by
      dsimp only; rw [hξ, smul_eq_mul, smul_eq_mul, smul_eq_mul])
  · rintro ⟨f', hf'⟩
    have hloc : LocallyIntegrable (fun ξ : R3 ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * v ξ)
        MeasureTheory.volume := by
      rw [← MeasureTheory.locallyIntegrableOn_univ]
      exact (((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn
        univ).continuousOn_smul_of_isOpen isOpen_univ
        (by fun_prop : Continuous fun ξ : R3 ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)).continuousOn
    have hae : (f' : R3 → ℂ) =ᵐ[MeasureTheory.volume]
        fun ξ : R3 ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * v ξ :=
      MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hloc fun φ ↦ by
        rw [← hf', MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop) v φ]
        rfl
    exact ((((Lp.memLp f').ae_eq hae).sub (Lp.memLp v)).const_mul (4 * Real.pi ^ 2 : ℂ)).ae_eq
      (ae_of_all _ fun ξ ↦ by
        simp only [Pi.sub_apply, TauCeti.laplacianSymbol_apply, neg_neg]; push_cast; ring)

/-- Canonical continuous linear embedding `H²(ℝ³, ℂ) →L[ℂ] L²(ℝ³)`. -/
def h2ToL2 : H2R3 →L[ℂ] L2R3 :=
  (BesselPotentialSpace.toLpₗᵢ R3 ℂ 0 2).toLinearIsometry.toContinuousLinearMap.comp
    (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2))

theorem h2ToL2_def :
    h2ToL2 = (BesselPotentialSpace.toLpₗᵢ R3 ℂ 0 2).toLinearIsometry.toContinuousLinearMap.comp
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2)) := by rfl

@[simp] theorem h2ToL2_apply (f : H2R3) :
    h2ToL2 f = (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) f).toLp :=
  BesselPotentialSpace.toLpₗᵢ_apply _

theorem toDistr_h2ToL2 (f : H2R3) : (h2ToL2 f : 𝓢'(R3, ℂ)) = f.toDistr := by
  rw [h2ToL2_apply]; exact BesselPotentialSpace.toDistr_toLp_inclusion (by norm_num : (0 : ℝ) ≤ 2) f

theorem h2ToL2_injective : Function.Injective h2ToL2 := fun f g h ↦ by
  ext; rw [← toDistr_h2ToL2 f, ← toDistr_h2ToL2 g, h]

theorem h2ToL2_mem_freeNegLaplacian_domain (f : H2R3) :
    h2ToL2 f ∈ freeNegLaplacian.domain :=
  (mem_freeNegLaplacian_domain_iff_memSobolev _).mpr
    ((toDistr_h2ToL2 f).symm ▸ f.memSobolev_toDistr)

private theorem eq_of_toDistr_eq {u v : L2R3}
    (h : (u : 𝓢'(R3, ℂ)) = (v : 𝓢'(R3, ℂ))) : u = v := by
  have hker : u - v ∈ LinearMap.ker
      (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
        (MeasureTheory.volume : MeasureTheory.Measure R3) 2).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero,
      MeasureTheory.Lp.toTemperedDistributionCLM_apply,
      MeasureTheory.Lp.toTemperedDistributionCLM_apply, h]
  rwa [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot, sub_eq_zero]
    at hker

theorem range_h2ToL2_eq_freeNegLaplacian_domain :
    Set.range h2ToL2 = (freeNegLaplacian.domain : Set L2R3) := by
  ext u
  refine ⟨by rintro ⟨f, rfl⟩; exact h2ToL2_mem_freeNegLaplacian_domain f, fun hu ↦ ?_⟩
  have hsob := (mem_freeNegLaplacian_domain_iff_memSobolev u).mp hu
  exact ⟨hsob.toBesselPotentialSpace, eq_of_toDistr_eq
    ((toDistr_h2ToL2 _).trans hsob.toBesselPotentialSpace_toDistr)⟩

/-- Linear isomorphism `H²(ℝ³, ℂ) ≃ₗ[ℂ] dom(-\Delta)` compatible with `h2ToL2`. -/
def h2EquivDomain : H2R3 ≃ₗ[ℂ] freeNegLaplacian.domain where
  toFun f := ⟨h2ToL2 f, h2ToL2_mem_freeNegLaplacian_domain f⟩
  invFun u := ((mem_freeNegLaplacian_domain_iff_memSobolev u.1).mp u.2).toBesselPotentialSpace
  map_add' f g := Subtype.ext (map_add h2ToL2 f g)
  map_smul' c f := Subtype.ext (map_smul h2ToL2 c f)
  left_inv f := BesselPotentialSpace.ext <|
    (TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _).trans (toDistr_h2ToL2 f)
  right_inv _ := Subtype.ext <| eq_of_toDistr_eq <|
    (toDistr_h2ToL2 _).trans (TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _)

@[simp] theorem coe_h2EquivDomain (f : H2R3) : (h2EquivDomain f : L2R3) = h2ToL2 f := by
  rw [h2EquivDomain]; rfl

/-- Continuous point-evaluation functional `f ↦ f(0)` on `H²(ℝ³, ℂ)` (`3 < 2 · 2`). -/
def evalZeroH2 : H2R3 →L[ℂ] ℂ :=
  (LinearMap.mkContinuous
    { toFun := fun g : C₀(R3, ℂ) ↦ g 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (BoundedContinuousFunction.norm_coe_le_norm (f := g.toBCF) 0).trans_eq
        ZeroAtInftyContinuousMap.norm_toBCF_eq_norm).comp
    (BesselPotentialSpace.toZeroAtInftyCLM finrank_r3_lt_four)

@[simp] theorem evalZeroH2_apply (f : H2R3) :
    evalZeroH2 f = BesselPotentialSpace.toZeroAtInftyCLM finrank_r3_lt_four f 0 := by rfl

theorem evalZeroH2_eq_of_continuous_ae_eq (f : H2R3) {g : R3 → ℂ} (hg : Continuous g)
    (hae : (h2ToL2 f : R3 → ℂ) =ᵐ[MeasureTheory.volume] g) :
    evalZeroH2 f = g 0 := by
  have h1 := BesselPotentialSpace.inclusion_toLp_ae_eq_toZeroAtInftyCLM finrank_r3_lt_four
    (by norm_num : (0 : ℝ) ≤ 2) f
  have h2 : (h2ToL2 f : R3 → ℂ) =
      ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) f).toLp : R3 → ℂ) := by
    rw [h2ToL2_apply]
  have heq : (BesselPotentialSpace.toZeroAtInftyCLM finrank_r3_lt_four f : R3 → ℂ) = g :=
    (Continuous.ae_eq_iff_eq MeasureTheory.volume
      (BesselPotentialSpace.toZeroAtInftyCLM finrank_r3_lt_four f).continuous hg).mp
        (h1.symm.trans (h2 ▸ hae))
  rw [evalZeroH2_apply, congrFun heq 0]

/-- Three-dimensional Yukawa/Green kernel `G_λ(x) = e^{-√λ ‖x‖} / (4π ‖x‖)`. -/
def greenKernel (lam : ℝ) (x : R3) : ℝ :=
  Real.exp (-Real.sqrt lam * ‖x‖) / (4 * Real.pi * ‖x‖)

theorem greenKernel_def (lam : ℝ) :
    greenKernel lam = fun x ↦ Real.exp (-Real.sqrt lam * ‖x‖) / (4 * Real.pi * ‖x‖) := by rfl
@[simp] theorem greenKernel_apply (lam : ℝ) (x : R3) :
    greenKernel lam x = Real.exp (-Real.sqrt lam * ‖x‖) / (4 * Real.pi * ‖x‖) := by rfl
theorem greenKernel_nonneg (lam : ℝ) (x : R3) : 0 ≤ greenKernel lam x := by
  rw [greenKernel_apply]; positivity
theorem greenKernel_neg (lam : ℝ) (x : R3) : greenKernel lam (-x) = greenKernel lam x := by
  simp [greenKernel_apply]

private theorem ae_ne_zero_r3 : ∀ᵐ x : R3 ∂MeasureTheory.volume, x ≠ 0 := by
  change ({0} : Set R3)ᶜ ∈ ae (MeasureTheory.volume : MeasureTheory.Measure R3)
  rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : R3)

theorem yukawaKernel_ae_eq_greenKernel {lam : ℝ} (hlam : 0 < lam) :
    (CoulombEigenfunction.yukawaKernel (Real.sqrt lam) : R3 → ℝ) =ᵐ[MeasureTheory.volume]
      greenKernel lam :=
  ae_ne_zero_r3.mono fun _ hx ↦ CoulombEigenfunction.yukawaKernel_three (Real.sqrt_pos.mpr hlam) hx

theorem integrable_greenKernel {lam : ℝ} (hlam : 0 < lam) :
    Integrable (greenKernel lam) MeasureTheory.volume :=
  (CoulombEigenfunction.integrable_yukawaKernel (Real.sqrt_pos.mpr hlam)).congr
    (yukawaKernel_ae_eq_greenKernel hlam)

private theorem integral_exp_neg_mul_Ioi_pos {a : ℝ} (ha : 0 < a) :
    (∫ r in Set.Ioi (0 : ℝ), Real.exp (-a * r)) = a⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -(a⁻¹ * Real.exp (-a * s)))
      (Real.exp (-a * t)) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).const_mul (-a)).exp.const_mul a⁻¹).neg.congr_deriv ?_
    simp only [id_eq]; field_simp [ha.ne']
  have hinf : Tendsto (fun s : ℝ ↦ -(a⁻¹ * Real.exp (-a * s))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul a⁻¹).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0) hinf

theorem memLp_greenKernel_two {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : R3 ↦ (greenKernel lam x : ℂ)) 2 MeasureTheory.volume := by
  have hm : Measurable (fun x : R3 ↦ (greenKernel lam x : ℂ)) := by
    simp only [greenKernel_apply]; fun_prop
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (greenKernel_nonneg lam _)]
  let g : ℝ → ℝ := fun r ↦ (Real.exp (-Real.sqrt lam * r) / (4 * Real.pi * r)) ^ 2
  have hg : Integrable (fun x : R3 ↦ g ‖x‖) MeasureTheory.volume := by
    rw [MeasureTheory.integrable_fun_norm_addHaar, finrank_r3]
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := -(2 * Real.sqrt lam))
      (by linarith [Real.sqrt_pos.mpr hlam]) 0).const_mul ((16 * Real.pi ^ 2)⁻¹))
      (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    dsimp only [g]; rw [smul_eq_mul, div_pow, ← Real.exp_nat_mul]; field_simp [hr.ne']; ring_nf
  exact hg

/-- Three-dimensional Yukawa/Green kernel `G_λ` (`λ > 0`) as an element of `L²(ℝ³, ℂ)`. -/
def greenKernelL2 (lam : ℝ) (hlam : 0 < lam) : L2R3 :=
  (memLp_greenKernel_two hlam).toLp (fun x ↦ (greenKernel lam x : ℂ))

theorem greenKernelL2_def (lam : ℝ) (hlam : 0 < lam) :
    greenKernelL2 lam hlam =
      (memLp_greenKernel_two hlam).toLp (fun x ↦ (greenKernel lam x : ℂ)) := by rfl

theorem coeFn_greenKernelL2 (lam : ℝ) (hlam : 0 < lam) :
    (greenKernelL2 lam hlam : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ (greenKernel lam x : ℂ) :=
  (memLp_greenKernel_two hlam).coeFn_toLp

theorem norm_greenKernelL2_sq {lam : ℝ} (hlam : 0 < lam) :
    ‖greenKernelL2 lam hlam‖ ^ 2 = 1 / (8 * Real.pi * Real.sqrt lam) := by
  have hn : ‖greenKernelL2 lam hlam‖ ^ 2 =
      (⟪greenKernelL2 lam hlam, greenKernelL2 lam hlam⟫_ℂ).re := by
    simpa only [RCLike.re_to_complex] using
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (greenKernelL2 lam hlam)
  rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) (greenKernelL2 lam hlam) (greenKernelL2 lam hlam))] at hn
  let g : ℝ → ℝ := fun r ↦ (Real.exp (-Real.sqrt lam * r) / (4 * Real.pi * r)) ^ 2
  have hae : (fun x : R3 ↦ Complex.reCLM ⟪greenKernelL2 lam hlam x, greenKernelL2 lam hlam x⟫_ℂ)
      =ᵐ[MeasureTheory.volume] fun x : R3 ↦ g ‖x‖ := by
    filter_upwards [coeFn_greenKernelL2 lam hlam] with x hx
    change (⟪greenKernelL2 lam hlam x, greenKernelL2 lam hlam x⟫_ℂ).re = g ‖x‖
    rw [hx, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← sq, greenKernel_apply]
  rw [hn, integral_congr_ae hae, MeasureTheory.integral_fun_norm_addHaar, finrank_r3]
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure R3).real (Metric.ball 0 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hrad : (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • g r) =
      (16 * Real.pi ^ 2)⁻¹ * (2 * Real.sqrt lam)⁻¹ := by
    calc (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • g r)
        = ∫ r in Set.Ioi (0 : ℝ), (16 * Real.pi ^ 2)⁻¹ * Real.exp (-(2 * Real.sqrt lam) * r) :=
          setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
            dsimp only [g]; rw [smul_eq_mul, div_pow, ← Real.exp_nat_mul]
            field_simp [hr.ne']; ring_nf
      _ = (16 * Real.pi ^ 2)⁻¹ * (2 * Real.sqrt lam)⁻¹ := by
          rw [integral_const_mul, integral_exp_neg_mul_Ioi_pos (by positivity)]
  rw [hvol, hrad, nsmul_eq_mul, smul_eq_mul]
  have hs0 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  field_simp [Real.pi_ne_zero, hs0]; ring

/-- Fourier transform of the Green kernel: `𝓕 G_λ = (4π² ‖·‖² + λ)⁻¹` a.e. on `ℝ³`. -/
theorem fourier_greenKernelL2 {lam : ℝ} (hlam : 0 < lam) :
    ((𝓕 (greenKernelL2 lam hlam) : L2R3) : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      freeResolventSymbol lam := by
  have hint_c : Integrable (fun x : R3 ↦ (greenKernel lam x : ℂ)) MeasureTheory.volume :=
    (integrable_greenKernel hlam).ofReal
  refine (hint_c.coeFn_fourier_toLp (memLp_greenKernel_two hlam)).trans
    (ae_of_all _ fun ξ ↦ ?_)
  have hc : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam := by positivity
  let cξ : R3 → ℂ := fun x ↦ (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ)
  let ψ : ℝ × R3 → ℂ := fun p ↦
    cξ p.2 * ((Real.exp (-lam * p.1) * TauCeti.heatKernel p.1 p.2 : ℝ) : ℂ)
  have hmeas_hk : Measurable (Function.uncurry fun (t : ℝ) (x : R3) ↦
      Real.exp (-lam * t) * TauCeti.heatKernel t x) := by
    simp only [TauCeti.heatKernel_apply]; fun_prop
  have hint_prod_r : Integrable (Function.uncurry fun (t : ℝ) (x : R3) ↦
      Real.exp (-lam * t) * TauCeti.heatKernel t x)
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod MeasureTheory.volume) := by
    refine (integrable_prod_iff hmeas_hk.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [Function.uncurry]
      exact (TauCeti.integrable_heatKernel (E := R3) ht).const_mul _
    · refine IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0)
        (fun t ht ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry]
      simp_rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (TauCeti.heatKernel_pos ht _).le)]
      rw [integral_const_mul, TauCeti.integral_heatKernel ht, mul_one]
  have hψ_meas : AEStronglyMeasurable ψ
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod MeasureTheory.volume) :=
    ((by fun_prop : Continuous fun p : ℝ × R3 ↦ cξ p.2).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hint_prod_r.aestronglyMeasurable)
  have hψ_int : Integrable ψ
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod MeasureTheory.volume) :=
    hint_prod_r.norm.mono' hψ_meas (ae_of_all _ fun p ↦ by
      dsimp only [ψ, cξ, Function.uncurry]
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real])
  have hf1 : 𝓕 (fun x : R3 ↦ (greenKernel lam x : ℂ)) ξ =
      ∫ x : R3, ∫ t in Set.Ioi (0 : ℝ), ψ (t, x) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae ((yukawaKernel_ae_eq_greenKernel hlam).mp
      (hint_prod_r.prod_left_ae.mono fun x htx hx ↦ ?_))
    dsimp only
    have hsm : 𝐞 (-⟪x, ξ⟫_ℝ) • (greenKernel lam x : ℂ) = cξ x * (greenKernel lam x : ℂ) := rfl
    have htx' : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * TauCeti.heatKernel t x)
        (Set.Ioi 0) MeasureTheory.volume := htx
    have hint_ofr := (Complex.ofRealCLM.integral_comp_comm htx').symm
    simp only [Complex.ofRealCLM_apply] at hint_ofr
    rw [hsm, ← hx, CoulombEigenfunction.yukawaKernel_def, Real.sq_sqrt hlam.le, hint_ofr,
      ← integral_const_mul]
  rw [hf1, ← MeasureTheory.integral_integral_swap hψ_int]
  have hf2 : (∫ t in Set.Ioi (0 : ℝ), ∫ x : R3, ψ (t, x)) =
      ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam) * t) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hrew : (fun x : R3 ↦ ψ (t, x)) = fun x : R3 ↦
        (Real.exp (-lam * t) : ℂ) * (cξ x * (TauCeti.heatKernel t x : ℂ)) := by
      ext x; dsimp only [ψ]; push_cast; ring
    have hfhk : (∫ x : R3, cξ x * (TauCeti.heatKernel t x : ℂ)) =
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
      rw [← TauCeti.fourier_heatKernel ht ξ, Real.fourier_eq]
      rfl
    rw [hrew, integral_const_mul, hfhk, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam) * t))
      (Set.Ioi 0) MeasureTheory.volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hofr := (Complex.ofRealCLM.integral_comp_comm hint_exp).symm
  simp only [Complex.ofRealCLM_apply] at hofr
  rw [hf2, ← hofr, integral_exp_neg_mul_Ioi_pos hc, freeResolventSymbol_apply, Complex.ofReal_inv]


/-! ### Section 4: Free resolvent `H²` isomorphism, Green convolution, and point evaluation -/

private def freeResolventH2Linear (lam : ℝ) (hlam : 0 < lam) : L2R3 →ₗ[ℂ] H2R3 where
  toFun f := h2EquivDomain.symm ⟨(-freeNegLaplacian.resolvent (-(lam : ℂ))) f, by
    rw [neg_apply]
    exact freeNegLaplacian.domain.neg_mem
      (LinearPMap.resolvent_mem_domain (neg_ofReal_mem_resolventSet_freeNegLaplacian hlam) f)⟩
  map_add' f g := by
    apply h2ToL2_injective
    rw [map_add h2ToL2, ← coe_h2EquivDomain, h2EquivDomain.apply_symm_apply, ← coe_h2EquivDomain,
      h2EquivDomain.apply_symm_apply, ← coe_h2EquivDomain, h2EquivDomain.apply_symm_apply]
    exact map_add (-freeNegLaplacian.resolvent (-(lam : ℂ))) f g
  map_smul' c f := by
    apply h2ToL2_injective
    rw [map_smul h2ToL2, RingHom.id_apply, ← coe_h2EquivDomain, h2EquivDomain.apply_symm_apply,
      ← coe_h2EquivDomain, h2EquivDomain.apply_symm_apply]
    exact map_smul (-freeNegLaplacian.resolvent (-(lam : ℂ))) c f

/-- Continuous linear lift `(-\Delta + \lambda I)⁻¹ : L²(ℝ³) →L[ℂ] H²(ℝ³)` for `\lambda > 0`. -/
def freeResolventH2CLM (lam : ℝ) (hlam : 0 < lam) : L2R3 →L[ℂ] H2R3 :=
  { freeResolventH2Linear lam hlam with
    cont := (freeResolventH2Linear lam hlam).continuous_of_isClosed_graph <| by
      have hgr : ((freeResolventH2Linear lam hlam).graph : Set (L2R3 × H2R3)) =
          {p : L2R3 × H2R3 | h2ToL2 p.2 = (-freeNegLaplacian.resolvent (-(lam : ℂ))) p.1} := by
        ext ⟨f, g⟩
        simp only [SetLike.mem_coe, LinearMap.mem_graph_iff]
        change (g = freeResolventH2Linear lam hlam f) ↔
          h2ToL2 g = (-freeNegLaplacian.resolvent (-(lam : ℂ))) f
        refine ⟨fun h ↦ ?_, fun h ↦ (h2ToL2_injective ?_).symm⟩
        · rw [h]; change (h2EquivDomain (h2EquivDomain.symm _) : L2R3) = _
          rw [h2EquivDomain.apply_symm_apply]
        · rw [h]; change (h2EquivDomain (h2EquivDomain.symm _) : L2R3) = _
          rw [h2EquivDomain.apply_symm_apply]
      rw [hgr]
      exact isClosed_eq (h2ToL2.continuous.comp continuous_snd)
        (((-freeNegLaplacian.resolvent (-(lam : ℂ))).continuous).comp continuous_fst) }

theorem h2ToL2_freeResolventH2CLM {lam : ℝ} (hlam : 0 < lam) (f : L2R3) :
    h2ToL2 (freeResolventH2CLM lam hlam f) = (-freeNegLaplacian.resolvent (-(lam : ℂ))) f := by
  change (h2EquivDomain (h2EquivDomain.symm _) : L2R3) = _
  rw [h2EquivDomain.apply_symm_apply]

theorem h2EquivDomain_freeResolventH2CLM {lam : ℝ} (hlam : 0 < lam) (f : L2R3) :
    (h2EquivDomain (freeResolventH2CLM lam hlam f) : L2R3) =
      (-freeNegLaplacian.resolvent (-(lam : ℂ))) f := by
  rw [coe_h2EquivDomain, h2ToL2_freeResolventH2CLM]

theorem freeNegLaplacian_freeResolventH2CLM_add {lam : ℝ} (hlam : 0 < lam) (f : L2R3) :
    freeNegLaplacian (h2EquivDomain (freeResolventH2CLM lam hlam f)) +
      (lam : ℂ) • (-freeNegLaplacian.resolvent (-(lam : ℂ))) f = f := by
  have hmem := LinearPMap.resolvent_mem_domain
    (neg_ofReal_mem_resolventSet_freeNegLaplacian hlam) f
  have hsub : h2EquivDomain (freeResolventH2CLM lam hlam f) =
      -⟨freeNegLaplacian.resolvent (-(lam : ℂ)) f, hmem⟩ := by
    ext; rw [h2EquivDomain_freeResolventH2CLM, neg_apply, Submodule.coe_neg]
  rw [hsub, LinearPMap.map_neg, neg_apply, smul_neg]
  have happ := LinearPMap.apply_resolvent (neg_ofReal_mem_resolventSet_freeNegLaplacian hlam) f
  rw [neg_smul] at happ
  rw [happ]; abel

private def freeShiftedLaplacianLinear (lam : ℝ) : H2R3 →ₗ[ℂ] L2R3 where
  toFun g := freeNegLaplacian (h2EquivDomain g) + (lam : ℂ) • h2ToL2 g
  map_add' g₁ g₂ := by
    rw [map_add h2EquivDomain, LinearPMap.map_add, map_add h2ToL2, smul_add]; abel
  map_smul' c g := by
    rw [map_smul h2EquivDomain, LinearPMap.map_smul, map_smul h2ToL2, RingHom.id_apply, smul_add,
      smul_comm c (lam : ℂ)]

private theorem freeResolventH2CLM_freeShiftedLaplacianLinear {lam : ℝ} (hlam : 0 < lam)
    (g : H2R3) :
    freeResolventH2CLM lam hlam (freeShiftedLaplacianLinear lam g) = g := by
  apply h2ToL2_injective
  rw [h2ToL2_freeResolventH2CLM, neg_apply]
  have hsmul : (-(lam : ℂ)) • (h2EquivDomain g : L2R3) - freeNegLaplacian (h2EquivDomain g) =
      -freeShiftedLaplacianLinear lam g := by
    dsimp [freeShiftedLaplacianLinear]
    rw [coe_h2EquivDomain, neg_smul, Complex.coe_smul, sub_eq_add_neg, neg_add, add_comm]
  have hres := LinearPMap.resolvent_smul_sub_apply
    (neg_ofReal_mem_resolventSet_freeNegLaplacian hlam) (h2EquivDomain g)
  rw [hsmul, map_neg] at hres
  have hres' : -(freeNegLaplacian.resolvent (-(lam : ℂ)) (freeShiftedLaplacianLinear lam g)) =
      (h2EquivDomain g : L2R3) := hres
  rw [hres', coe_h2EquivDomain]

private theorem freeShiftedLaplacianLinear_freeResolventH2CLM {lam : ℝ} (hlam : 0 < lam)
    (f : L2R3) :
    freeShiftedLaplacianLinear lam (freeResolventH2CLM lam hlam f) = f := by
  dsimp [freeShiftedLaplacianLinear]
  rw [h2ToL2_freeResolventH2CLM]
  exact freeNegLaplacian_freeResolventH2CLM_add hlam f

/-- Continuous linear isomorphism `-\Delta + \lambda I : H²(ℝ³) ≃L[ℂ] L²(ℝ³)` for `\lambda > 0`. -/
def freeShiftedLaplacianCLE (lam : ℝ) (hlam : 0 < lam) : H2R3 ≃L[ℂ] L2R3 where
  toLinearEquiv := LinearEquiv.ofLinearMap (freeShiftedLaplacianLinear lam)
    (freeResolventH2CLM lam hlam).toLinearMap
    (LinearMap.ext (freeShiftedLaplacianLinear_freeResolventH2CLM hlam))
    (LinearMap.ext (freeResolventH2CLM_freeShiftedLaplacianLinear hlam))
  continuous_toFun := (freeShiftedLaplacianLinear lam).continuous_of_isClosed_graph <| by
    have hgr : ((freeShiftedLaplacianLinear lam).graph : Set (H2R3 × L2R3)) =
        {p : H2R3 × L2R3 | p.1 = freeResolventH2CLM lam hlam p.2} := by
      ext ⟨g, f⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff]
      change (f = freeShiftedLaplacianLinear lam g) ↔ g = freeResolventH2CLM lam hlam f
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [h, freeResolventH2CLM_freeShiftedLaplacianLinear hlam]
      · rw [h, freeShiftedLaplacianLinear_freeResolventH2CLM hlam]
    rw [hgr]
    exact isClosed_eq continuous_fst ((freeResolventH2CLM lam hlam).continuous.comp continuous_snd)
  continuous_invFun := (freeResolventH2CLM lam hlam).continuous

@[simp] theorem freeShiftedLaplacianCLE_apply {lam : ℝ} (hlam : 0 < lam) (g : H2R3) :
    freeShiftedLaplacianCLE lam hlam g =
      freeNegLaplacian (h2EquivDomain g) + (lam : ℂ) • h2ToL2 g := by
  rw [freeShiftedLaplacianCLE]; rfl

@[simp] theorem freeShiftedLaplacianCLE_symm_apply {lam : ℝ} (hlam : 0 < lam) (f : L2R3) :
    (freeShiftedLaplacianCLE lam hlam).symm f = freeResolventH2CLM lam hlam f := by
  rw [freeShiftedLaplacianCLE]; rfl

/-- Representation of the free resolvent `(-\Delta + \lambda I)⁻¹` (`\lambda > 0`) on `L²(ℝ³)` as
convolution with `greenKernel lam`. -/
theorem neg_resolvent_freeNegLaplacian_eq_convolutionLp {lam : ℝ} (hlam : 0 < lam) (f : L2R3) :
    (-freeNegLaplacian.resolvent (-(lam : ℂ))) f =
      TauCeti.convolutionLp ENNReal.ofNat_ne_top (greenKernel lam) MeasureTheory.volume f := by
  let L₁ : L2R3 →L[ℝ] L2R3 := (-freeNegLaplacian.resolvent (-(lam : ℂ))).restrictScalars ℝ
  let L₂ : L2R3 →L[ℝ] L2R3 :=
    TauCeti.convolutionLp (F := ℂ) ENNReal.ofNat_ne_top (greenKernel lam) MeasureTheory.volume
  change L₁ f = L₂ f
  refine (SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (p := 2) (μ := MeasureTheory.volume)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
  apply (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).injective
  have hg_int : Integrable (fun x : R3 ↦ (greenKernel lam x : ℂ)) MeasureTheory.volume :=
    (integrable_greenKernel hlam).ofReal
  have hto_φ : φ.toLp 2 MeasureTheory.volume = (φ.memLp (2 : ℝ≥0∞)).toLp (φ : R3 → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 MeasureTheory.volume).trans (φ.memLp (2 : ℝ≥0∞)).coeFn_toLp.symm)
  have hconv_eq : ((greenKernel lam) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume]
      (φ : R3 → ℂ)) =
      ((fun x : R3 ↦ (greenKernel lam x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, MeasureTheory.volume]
        (φ : R3 → ℂ)) := by
    ext x; simp [MeasureTheory.convolution_def, Complex.real_smul]
  have hae_L2 : (L₂ (φ.toLp 2 MeasureTheory.volume) : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      ((fun x : R3 ↦ (greenKernel lam x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, MeasureTheory.volume]
        (φ : R3 → ℂ)) := by
    dsimp only [L₂, SchwartzMap.toLpCLM_apply]
    rw [hto_φ, ← hconv_eq]
    exact TauCeti.convolutionLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top
      (integrable_greenKernel hlam) (φ.memLp (2 : ℝ≥0∞))
  have hconv_int : Integrable
      (((fun x : R3 ↦ (greenKernel lam x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, MeasureTheory.volume]
        (φ : R3 → ℂ))) MeasureTheory.volume :=
    hg_int.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) φ.integrable
  have hconv_memLp : MemLp
      (((fun x : R3 ↦ (greenKernel lam x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, MeasureTheory.volume]
        (φ : R3 → ℂ))) 2 MeasureTheory.volume :=
    (Lp.memLp (L₂ (φ.toLp 2 MeasureTheory.volume))).ae_eq hae_L2
  have hL2_toLp : L₂ (φ.toLp 2 MeasureTheory.volume) = hconv_memLp.toLp _ :=
    Lp.ext (hae_L2.trans hconv_memLp.coeFn_toLp.symm)
  have hf_rhs : ((𝓕 (L₂ (φ.toLp 2 MeasureTheory.volume)) : L2R3) : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun ξ ↦ freeResolventSymbol lam ξ * 𝓕 (φ : R3 → ℂ) ξ := by
    rw [hL2_toLp]
    filter_upwards [hconv_int.coeFn_fourier_toLp hconv_memLp,
      (hg_int.coeFn_fourier_toLp (memLp_greenKernel_two hlam)).symm.trans
        (fourier_greenKernelL2 hlam)] with ξ h1 h2
    rw [h1, Real.fourier_mul_convolution_eq hg_int φ.integrable ξ, h2]
  have hf_lhs : ((𝓕 (L₁ (φ.toLp 2 MeasureTheory.volume)) : L2R3) : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun ξ ↦ freeResolventSymbol lam ξ * 𝓕 (φ : R3 → ℂ) ξ := by
    have hmul := congrArg (fun T : L2R3 →L[ℂ] L2R3 ↦
        (𝓕 (T ((φ.memLp (2 : ℝ≥0∞)).toLp (φ : R3 → ℂ))) : L2R3))
      (neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM hlam)
    change ((𝓕 ((-freeNegLaplacian.resolvent (-(lam : ℂ))) (φ.toLp 2 MeasureTheory.volume)) :
      L2R3) : R3 → ℂ) =ᵐ[MeasureTheory.volume] _
    rw [hto_φ, hmul, MeasureTheory.Lp.fourier_fourierMultiplierCLM]
    set mSym := (memLp_freeResolventSymbol hlam).toLp (freeResolventSymbol lam)
    set gFour : L2R3 := 𝓕 ((φ.memLp (2 : ℝ≥0∞)).toLp (φ : R3 → ℂ))
    filter_upwards [Lp.coeFn_lpSMul (r := 2) mSym gFour,
      (memLp_freeResolventSymbol hlam).coeFn_toLp,
      φ.integrable.coeFn_fourier_toLp (φ.memLp (2 : ℝ≥0∞))] with ξ hsm hsym hfφ
    change ((mSym • gFour : L2R3) : R3 → ℂ) ξ = _
    rw [hsm]
    change mSym ξ • gFour ξ = _
    rw [hsym, hfφ, smul_eq_mul]
  exact Lp.ext (hf_lhs.trans hf_rhs.symm)

/-- Almost-everywhere integral kernel formula for `(-\Delta + \lambda I)⁻¹ f` (`\lambda > 0`). -/
theorem coeFn_neg_resolvent_freeNegLaplacian {lam : ℝ} (hlam : 0 < lam) (f : L2R3) :
    ((-freeNegLaplacian.resolvent (-(lam : ℂ))) f : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ ∫ y : R3, (greenKernel lam (x - y) : ℂ) * f y := by
  rw [neg_resolvent_freeNegLaplacian_eq_convolutionLp hlam f]
  have hto : (Lp.memLp f).toLp f = f := Lp.ext (Lp.memLp f).coeFn_toLp
  have hae := TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top
    (integrable_greenKernel hlam) (Lp.memLp f)
  rw [hto] at hae
  refine hae.mono fun x hx ↦ hx.trans ?_
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun y : R3 ↦ (greenKernel lam y : ℂ) * f (x - y)) MeasureTheory.volume x
  simp only [sub_sub_cancel] at hsub
  exact hsub.symm

/-- Point evaluation at `0` of `(-\Delta + \lambda I)⁻¹ f ∈ H²(ℝ³)` equals `⟪G_λ, f⟫_{L²}`. -/
theorem evalZeroH2_freeResolventH2CLM {lam : ℝ} (hlam : 0 < lam) (f : L2R3) :
    evalZeroH2 (freeResolventH2CLM lam hlam f) = ⟪greenKernelL2 lam hlam, f⟫_ℂ := by
  let L₁ : L2R3 →L[ℂ] ℂ := evalZeroH2.comp (freeResolventH2CLM lam hlam)
  let L₂ : L2R3 →L[ℂ] ℂ := innerSL ℂ (greenKernelL2 lam hlam)
  change L₁ f = L₂ f
  refine (SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (p := 2) (μ := MeasureTheory.volume)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
  dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply,
    innerSL_apply_apply]
  let g_cont : R3 → ℂ :=
    (greenKernel lam) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] (φ : R3 → ℂ)
  have hbdd : BddAbove (Set.range fun x : R3 ↦ ‖(φ : R3 → ℂ) x‖) :=
    ⟨(SchwartzMap.seminorm ℝ 0 0) φ,
      by rintro _ ⟨x, rfl⟩; exact SchwartzMap.norm_le_seminorm ℝ φ x⟩
  have hg_c : Continuous g_cont :=
    hbdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_greenKernel hlam) φ.continuous
  have hto_φ : φ.toLp 2 MeasureTheory.volume = (φ.memLp (2 : ℝ≥0∞)).toLp (φ : R3 → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 MeasureTheory.volume).trans (φ.memLp (2 : ℝ≥0∞)).coeFn_toLp.symm)
  have hae : (h2ToL2 (freeResolventH2CLM lam hlam (φ.toLp 2 MeasureTheory.volume)) : R3 → ℂ)
      =ᵐ[MeasureTheory.volume] g_cont := by
    rw [h2ToL2_freeResolventH2CLM, neg_resolvent_freeNegLaplacian_eq_convolutionLp hlam, hto_φ]
    exact TauCeti.convolutionLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top
      (integrable_greenKernel hlam) (φ.memLp (2 : ℝ≥0∞))
  rw [evalZeroH2_eq_of_continuous_ae_eq _ hg_c hae]
  dsimp only [g_cont]
  rw [MeasureTheory.convolution_def, L2.inner_def]
  simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, zero_sub]
  have hsub := MeasureTheory.integral_neg_eq_self
    (fun y : R3 ↦ (greenKernel lam (-y) : ℂ) * φ y) MeasureTheory.volume
  simp only [neg_neg] at hsub
  rw [hsub]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_greenKernelL2 lam hlam, φ.coeFn_toLp 2 MeasureTheory.volume] with y hy hφy
  rw [greenKernel_neg, hy, hφy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

end Papers.arxiv_2209_07207

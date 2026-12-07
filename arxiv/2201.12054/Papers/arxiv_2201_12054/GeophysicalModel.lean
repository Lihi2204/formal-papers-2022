module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Díaz de Alba, Luisa Fermo,
   Federica Pes, Giuseppe Rodriguez, "Regularized minimal-norm solution of an overdetermined
   system of first kind integral equations", arXiv:2201.12054, https://arxiv.org/abs/2201.12054,
   DOI: https://doi.org/10.1007/s11075-022-01282-2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2201_12054.MinimalNormMethod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Geophysical Case Study: Frequency Domain Electromagnetic (FDEM) Induction System

Formalization of Section 6 (`sec:case study`) of *Regularized minimal-norm solution of an
overdetermined system of first kind integral equations* (P. Díaz de Alba, L. Fermo, F. Pes,
G. Rodriguez, `arXiv:2201.12054v2`).

## Main declarations

* FDEM kernels, auxiliary radical $\theta$, primitives, improper tail integrals, and truncation:
  `fdemKernelV`, `fdemKernelH`, `fdemSystemKernel`, `fdemTheta`, `fdemKernelV_eq_mul_sqrt`,
  `fdemKernelH_eq_rpow`, `hasDerivAt_neg_inv_fdemTheta`, `hasDerivAt_two_mul_sub_fdemTheta`,
  `integral_Ioi_fdemSystemKernel_zero`, `integral_Ioi_fdemSystemKernel_one`,
  `integral_Ioi_fdemSystemKernel_zero_eq_iff`, `integral_Ioi_fdemSystemKernel_one_eq_iff`.
* Homogenized right-hand sides $\psi_1, \psi_2$, closed forms, and line-1553 printed discrepancy:
  `homogenizer_zero_eq`, `fdemPsi1`, `fdemPsi2`, `fdem_collocated_system_iff_homogenized`,
  `fdemPsi1_eq_closedForm`, `fdemPsi2_eq_closedForm`, `fdemPsi2Printed`,
  `fdemPsi2_ne_fdemPsi2Printed`.
* Closed-form Riesz second derivatives and representers: `fdemEta1Deriv2`, `fdemEta2Deriv2`,
  `fdemEta1`, `fdemEta2`, `fdem_blockRiesz_zero_deriv2_and_apply`,
  `fdem_blockRiesz_one_deriv2_and_apply`.
* Test conductivity profiles $\sigma_1, \sigma_2, \sigma_3$: `fdemProfile1`,
  `contDiff_fdemProfile1`, `hasDirichletCurvature_fdemProfile1_sub_homogenizer`, `fdemProfile2`,
  `continuous_fdemProfile2`, `fdemProfile2_isMaxOn_and_eq_iff`,
  `not_differentiableAt_fdemProfile2_one`, `not_hasCurvatureSobolev_fdemProfile2`,
  `not_hasDirichletCurvature_fdemProfile2_sub_homogenizer`,
  `not_exists_mem_ker_orthogonal_eq_fdemProfile2`, `fdemProfile3`,
  `not_continuousAt_fdemProfile3_half`, `not_continuousAt_fdemProfile3_three_halves`,
  `not_hasCurvatureSobolev_fdemProfile3`, `not_hasDirichletCurvature_fdemProfile3_sub_homogenizer`,
  `not_exists_mem_ker_orthogonal_eq_fdemProfile3`.

## Source correspondence

From `paperarxiv2.tex` (`arXiv:2201.12054v2`,
):
* `\eqref{linmodel}`–`\eqref{theta}` (lines 1447–1514): FDEM kernels, primitives, tail integrals,
  and half-line truncation.
* Lines 1515–1555: `homogenizer_zero_eq`, `fdemPsi1`, `fdemPsi2`, closed forms, and line-1553
  discrepancy.
* Lines 1557–1618: analytical Riesz second derivatives and representers.
* Lines 1677–1820: test profiles `\sigma_1, \sigma_2, \sigma_3` and regularity/non-membership.

## Formalization Notes

In the closed-form display for $\psi_2(h_i)$ (`paperarxiv2.tex`, line 1553, `arXiv:2201.12054v2`),
the coefficient multiplying $\mathrm{arsinh}(2 h_i) - \mathrm{arsinh}(2(z_0 + h_i))$ is printed as
$\frac{a - b}{4 z_0}$ in place of $\frac{\alpha - \beta}{4 z_0}$. On $[a, b] = [0, 4]$ with
$z_0 = 4, \alpha = \beta = 1/5, h_1 = 1/10$, `fdemPsi2_ne_fdemPsi2Printed` shows that the printed
formula disagrees with `fdemPsi2`, while `fdemPsi2_eq_closedForm` proves the repaired formula. On
line 1613, the unclosed `\arcsinh(2(y+h_i)` is formalized as `Real.arsinh (2 * (y + h))` in
`fdemEta2`.
-/

public noncomputable section

open MeasureTheory Set Filter DirichletCurvature Real
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2201_12054

/-! ### FDEM coil kernels, auxiliary function $\theta$, primitives, and improper tail integrals -/

section KernelsAndTailIntegrals

/-- Vertical-coil FDEM sensitivity kernel `k^V(z) = 4 z / (4 z² + 1)^(3/2)` (`\eqref{kernels}`). -/
def fdemKernelV (z : ℝ) : ℝ := 4 * z / (4 * z ^ 2 + 1) ^ ((3 : ℝ) / 2)

/-- Horizontal-coil FDEM sensitivity kernel `k^H(z) = 2 - 4 z / √(4 z² + 1)` (`\eqref{kernels}`). -/
def fdemKernelH (z : ℝ) : ℝ := 2 - 4 * z / Real.sqrt (4 * z ^ 2 + 1)

/-- Equivalence of `fdemKernelH` with `2 - 4 z / (4 z² + 1)^(1 / 2)` (`\eqref{kernels}`). -/
theorem fdemKernelH_eq_rpow (z : ℝ) :
    fdemKernelH z = 2 - 4 * z / (4 * z ^ 2 + 1) ^ ((1 : ℝ) / 2) := by
  unfold fdemKernelH; rw [Real.sqrt_eq_rpow]

/-- Radical form `k^V(z) = 4 z / ((4 z² + 1) √(4 z² + 1))` avoiding fractional exponents. -/
theorem fdemKernelV_eq_mul_sqrt (z : ℝ) :
    fdemKernelV z = 4 * z / ((4 * z ^ 2 + 1) * Real.sqrt (4 * z ^ 2 + 1)) := by
  unfold fdemKernelV; rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by ring,
    Real.rpow_add (by positivity : 0 < 4 * z ^ 2 + 1), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Two-equation FDEM kernel family `k_1(h, z) = k^V(h + z)` and `k_2(h, z) = k^H(h + z)` indexed
by `Fin 2` (`\eqref{linmodel}`, `\eqref{linmodel1}`). -/
def fdemSystemKernel (ℓ : Fin 2) (h z : ℝ) : ℝ :=
  match ℓ with | ⟨0, _⟩ => fdemKernelV (h + z) | ⟨1, _⟩ => fdemKernelH (h + z)

@[simp] theorem fdemSystemKernel_zero (h z : ℝ) : fdemSystemKernel 0 h z = fdemKernelV (h + z) := by
  rfl
@[simp] theorem fdemSystemKernel_one (h z : ℝ) : fdemSystemKernel 1 h z = fdemKernelH (h + z) := by
  rfl

/-- Auxiliary radical `θ(z, h) = √(4 (z + h)² + 1)` (`\eqref{theta}`). -/
def fdemTheta (z h : ℝ) : ℝ := Real.sqrt (4 * (z + h) ^ 2 + 1)

private lemma fdemTheta_pos (z h : ℝ) : 0 < fdemTheta z h := Real.sqrt_pos_of_pos (by positivity)
private lemma fdemTheta_ne_zero (z h : ℝ) : fdemTheta z h ≠ 0 := (fdemTheta_pos z h).ne'
private lemma sq_fdemTheta (z h : ℝ) : fdemTheta z h ^ 2 = 4 * (z + h) ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)
private lemma fdemSystemKernel_zero_eq_fdemTheta (h z : ℝ) :
    fdemSystemKernel 0 h z = 4 * (z + h) / fdemTheta z h ^ 3 := by
  rw [fdemSystemKernel_zero, fdemKernelV_eq_mul_sqrt, add_comm h z]
  change 4 * (z + h) / ((4 * (z + h) ^ 2 + 1) * fdemTheta z h) = _; rw [← sq_fdemTheta z h]; ring
private lemma fdemSystemKernel_one_eq_fdemTheta (h z : ℝ) :
    fdemSystemKernel 1 h z = 2 - 4 * (z + h) / fdemTheta z h := by
  rw [fdemSystemKernel_one]; unfold fdemKernelH fdemTheta; rw [add_comm h z]
private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ t : ℝ, g t = f t) (hd : f' = g') : HasDerivAt g g' x :=
  HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hf (Eventually.of_forall hfg)) hd
private lemma hasDerivAt_fdemTheta (z h : ℝ) :
    HasDerivAt (fun x ↦ fdemTheta x h) (4 * (z + h) / fdemTheta z h) z := by
  have hu : HasDerivAt (fun x ↦ x + h) 1 z := (hasDerivAt_id' z).add_const h
  have hquad : HasDerivAt (fun x ↦ 4 * (x + h) ^ 2 + 1) (8 * (z + h)) z :=
    hasDerivAt_congr (((hu.mul hu).const_mul 4).add_const 1)
      (fun _ ↦ by dsimp only [Pi.mul_apply]; ring) (by ring)
  exact hasDerivAt_congr (HasDerivAt.sqrt hquad (by positivity)) (fun _ ↦ rfl)
    (by change 8 * (z + h) / (2 * fdemTheta z h) = _; ring)
private lemma hasDerivAt_arsinh_two_mul_add (z h : ℝ) :
    HasDerivAt (fun x ↦ Real.arsinh (2 * (x + h))) (2 / fdemTheta z h) z := by
  have hlin : HasDerivAt (fun x ↦ 2 * (x + h)) 2 z :=
    hasDerivAt_congr (((hasDerivAt_id' z).add_const h).const_mul 2) (fun _ ↦ rfl) (by ring)
  refine hasDerivAt_congr hlin.arsinh (fun _ ↦ rfl) ?_
  rw [show Real.sqrt (1 + (2 * (z + h)) ^ 2) = fdemTheta z h by unfold fdemTheta; congr 1; ring,
    smul_eq_mul]; ring

/-- Primitive identity `∂_z (-θ(z, h)⁻¹) = k_1(h, z)` (`\eqref{theta}`). -/
theorem hasDerivAt_neg_inv_fdemTheta (z h : ℝ) :
    HasDerivAt (fun x ↦ -(fdemTheta x h)⁻¹) (fdemSystemKernel 0 h z) z := by
  refine hasDerivAt_congr (((hasDerivAt_fdemTheta z h).inv (fdemTheta_ne_zero z h)).neg)
    (fun _ ↦ rfl) ?_
  rw [fdemSystemKernel_zero_eq_fdemTheta]; field_simp [fdemTheta_ne_zero z h]

/-- Primitive identity `∂_z (2 z - θ(z, h)) = k_2(h, z)` (`\eqref{theta}`). -/
theorem hasDerivAt_two_mul_sub_fdemTheta (z h : ℝ) :
    HasDerivAt (fun x ↦ 2 * x - fdemTheta x h) (fdemSystemKernel 1 h z) z :=
  hasDerivAt_congr ((hasDerivAt_congr ((hasDerivAt_id' z).const_mul 2) (fun _ ↦ rfl) (by ring)).sub
    (hasDerivAt_fdemTheta z h)) (fun _ ↦ rfl) (fdemSystemKernel_one_eq_fdemTheta h z).symm

private lemma continuous_fdemSystemKernel (ℓ : Fin 2) (h : ℝ) :
    Continuous (fdemSystemKernel ℓ h) := by
  have hθ : Continuous (fun z ↦ fdemTheta z h) := by unfold fdemTheta; fun_prop
  rcases ℓ with ⟨_ | _ | n, hn⟩
  · rw [show fdemSystemKernel ⟨0, hn⟩ h = fun z ↦ 4 * (z + h) / fdemTheta z h ^ 3 from
      funext (fdemSystemKernel_zero_eq_fdemTheta h)]
    exact (continuous_const.mul (continuous_id.add continuous_const)).div
      (hθ.pow 3) (fun z ↦ pow_ne_zero 3 (fdemTheta_ne_zero z h))
  · rw [show fdemSystemKernel ⟨1, hn⟩ h = fun z ↦ 2 - 4 * (z + h) / fdemTheta z h from
      funext (fdemSystemKernel_one_eq_fdemTheta h)]
    exact continuous_const.sub ((continuous_const.mul (continuous_id.add continuous_const)).div
      hθ (fun z ↦ fdemTheta_ne_zero z h))
  · omega

/-- Integrability of `fdemSystemKernel ℓ h` on any compact depth interval `[0, z₀]`. -/
theorem integrableOn_fdemSystemKernel (z₀ : ℝ) (ℓ : Fin 2) (h : ℝ) :
    IntegrableOn (fdemSystemKernel ℓ h) (Icc 0 z₀) :=
  (continuous_fdemSystemKernel ℓ h).continuousOn.integrableOn_Icc

private lemma tendsto_neg_inv_fdemTheta_atTop (h : ℝ) :
    Tendsto (fun z ↦ -(fdemTheta z h)⁻¹) atTop (𝓝 0) := by
  have hlin : Tendsto (fun z : ℝ ↦ -(z + h)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop h tendsto_id)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlin tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (-h)] with z hz
    exact neg_le_neg (inv_anti₀ (by linarith) (Real.le_sqrt_of_sq_le (by nlinarith)))
  · filter_upwards with z using neg_nonpos.mpr (inv_nonneg.mpr (fdemTheta_pos z h).le)
private lemma tendsto_two_mul_sub_fdemTheta_atTop (h : ℝ) :
    Tendsto (fun z ↦ 2 * z - fdemTheta z h) atTop (𝓝 (-2 * h)) := by
  have hlow : Tendsto (fun z : ℝ ↦ -2 * h - (z + h)⁻¹) atTop (𝓝 (-2 * h)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop h tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (-h)] with z hz
    have hu : 0 < z + h := by linarith
    have hup : fdemTheta z h ≤ 2 * (z + h) + (z + h)⁻¹ := Real.sqrt_le_iff.mpr
      ⟨by positivity, by have := mul_inv_cancel₀ hu.ne'; nlinarith [sq_nonneg (z + h)⁻¹]⟩
    linarith
  · filter_upwards [eventually_gt_atTop (-h)] with z _
    have hlo : 2 * (z + h) ≤ fdemTheta z h := Real.le_sqrt_of_sq_le (by nlinarith); linarith
private lemma integrableOn_Ioi_fdemSystemKernel (z₀ : ℝ) (ℓ : Fin 2) (h : ℝ) :
    IntegrableOn (fdemSystemKernel ℓ h) (Ioi z₀) := by
  rcases ℓ with ⟨_ | _ | n, hn⟩
  · let M := max z₀ (-h)
    have htail : IntegrableOn (fdemSystemKernel 0 h) (Ioi M) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦ hasDerivAt_neg_inv_fdemTheta z h)
        (fun z hz ↦ by
          rw [fdemSystemKernel_zero_eq_fdemTheta]
          have : -h < z := lt_of_le_of_lt (le_max_right z₀ (-h)) hz
          exact div_nonneg (by linarith) (pow_nonneg (fdemTheta_pos z h).le 3))
        (tendsto_neg_inv_fdemTheta_atTop h)
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left z₀ (-h))]
    exact (((continuous_fdemSystemKernel 0 h).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self).union htail
  · exact integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦ hasDerivAt_two_mul_sub_fdemTheta z h)
      (fun z _ ↦ by
        change 0 ≤ fdemSystemKernel 1 h z; rw [fdemSystemKernel_one_eq_fdemTheta]
        have hle : 2 * (z + h) ≤ fdemTheta z h := Real.le_sqrt_of_sq_le (by nlinarith)
        have : 4 * (z + h) / fdemTheta z h ≤ 2 :=
          (div_le_iff₀ (fdemTheta_pos z h)).mpr (by linarith)
        linarith)
      (tendsto_two_mul_sub_fdemTheta_atTop h)
  · omega

/-- Improper tail integral `∫_{z₀}^∞ k_1(h, z) dz = 1 / θ(z₀, h)` (`\eqref{linmodel1}`). -/
theorem integral_Ioi_fdemSystemKernel_zero (z₀ h : ℝ) :
    (∫ z in Ioi z₀, fdemSystemKernel 0 h z) = 1 / fdemTheta z₀ h := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ ↦ hasDerivAt_neg_inv_fdemTheta z h)
    (integrableOn_Ioi_fdemSystemKernel z₀ 0 h) (tendsto_neg_inv_fdemTheta_atTop h)]; ring

/-- Improper tail integral `∫_{z₀}^∞ k_2(h, z) dz = θ(z₀, h) - 2 (h + z₀)` (`\eqref{linmodel1}`). -/
theorem integral_Ioi_fdemSystemKernel_one (z₀ h : ℝ) :
    (∫ z in Ioi z₀, fdemSystemKernel 1 h z) = fdemTheta z₀ h - 2 * (h + z₀) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ ↦ hasDerivAt_two_mul_sub_fdemTheta z h)
    (integrableOn_Ioi_fdemSystemKernel z₀ 1 h) (tendsto_two_mul_sub_fdemTheta_atTop h)]; ring

private lemma integral_Ioi_fdemSystemKernel_split {z₀ : ℝ} (hz₀ : 0 < z₀) (ℓ : Fin 2) (h : ℝ)
    {σ : ℝ → ℝ} (hσ : IntegrableOn (fun z ↦ fdemSystemKernel ℓ h z * σ z) (Ioi 0)) :
    (∫ z in Ioi (0 : ℝ), fdemSystemKernel ℓ h z * σ z) =
      (∫ z in (0 : ℝ)..z₀, fdemSystemKernel ℓ h z * σ z) +
        ∫ z in Ioi z₀, fdemSystemKernel ℓ h z * σ z := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 z₀ ∪ Ioi z₀ := (Set.Ioc_union_Ioi_eq_Ioi hz₀.le).symm
  have hdisj : Disjoint (Ioc 0 z₀) (Ioi z₀) :=
    Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi (hσ.mono_set (hunion ▸ subset_union_left))
    (hσ.mono_set (hunion ▸ subset_union_right)), intervalIntegral.integral_of_le hz₀.le]

/-- Reduction of the vertical-coil half-line equation `\eqref{linmodel}` to `\eqref{linmodel1}`
when `σ z = β` for all `z > z₀`. -/
theorem integral_Ioi_fdemSystemKernel_zero_eq_iff {z₀ : ℝ} (hz₀ : 0 < z₀) {h β : ℝ}
    {σ g₁ : ℝ → ℝ} (hσ : IntegrableOn (fun z ↦ fdemSystemKernel 0 h z * σ z) (Ioi 0))
    (htail : ∀ z > z₀, σ z = β) :
    (∫ z in Ioi (0 : ℝ), fdemSystemKernel 0 h z * σ z) = g₁ h ↔
      (∫ z in (0 : ℝ)..z₀, fdemSystemKernel 0 h z * σ z) = g₁ h - β / fdemTheta z₀ h := by
  rw [integral_Ioi_fdemSystemKernel_split hz₀ 0 h hσ, setIntegral_congr_fun measurableSet_Ioi
    (g := fun z ↦ β * fdemSystemKernel 0 h z) (fun z hz ↦ by rw [htail z hz, mul_comm]),
    integral_const_mul, integral_Ioi_fdemSystemKernel_zero, mul_one_div]
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- Reduction of the horizontal-coil half-line equation `\eqref{linmodel}` to `\eqref{linmodel1}`
when `σ z = β` for all `z > z₀`. -/
theorem integral_Ioi_fdemSystemKernel_one_eq_iff {z₀ : ℝ} (hz₀ : 0 < z₀) {h β : ℝ}
    {σ g₂ : ℝ → ℝ} (hσ : IntegrableOn (fun z ↦ fdemSystemKernel 1 h z * σ z) (Ioi 0))
    (htail : ∀ z > z₀, σ z = β) :
    (∫ z in Ioi (0 : ℝ), fdemSystemKernel 1 h z * σ z) = g₂ h ↔
      (∫ z in (0 : ℝ)..z₀, fdemSystemKernel 1 h z * σ z) =
        g₂ h - β * (fdemTheta z₀ h - 2 * (h + z₀)) := by
  rw [integral_Ioi_fdemSystemKernel_split hz₀ 1 h hσ, setIntegral_congr_fun measurableSet_Ioi
    (g := fun z ↦ β * fdemSystemKernel 1 h z) (fun z hz ↦ by rw [htail z hz, mul_comm]),
    integral_const_mul, integral_Ioi_fdemSystemKernel_one]
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

end KernelsAndTailIntegrals

/-! ### Homogenized FDEM right-hand sides $\psi_1, \psi_2$ and line-1553 counterexample -/

section HomogenizedRhs

/-- Specialization of `homogenizer 0 z₀ α β z` to `(1 - z / z₀) * α + (z / z₀) * β` (`0 < z₀`). -/
theorem homogenizer_zero_eq {z₀ : ℝ} (hz₀ : 0 < z₀) (α β z : ℝ) :
    homogenizer 0 z₀ α β z = (1 - z / z₀) * α + z / z₀ * β := by
  rw [homogenizer_def]; field_simp [hz₀.ne']; ring

/-- Homogenized vertical-coil RHS `ψ₁(h) = g₁(h) - β / θ(z₀, h) - ∫_0^{z₀} k_1(h, z) γ(z) dz`. -/
def fdemPsi1 (z₀ α β : ℝ) (g₁ : ℝ → ℝ) (h : ℝ) : ℝ :=
  g₁ h - β / fdemTheta z₀ h - ∫ z in (0 : ℝ)..z₀, fdemSystemKernel 0 h z * homogenizer 0 z₀ α β z

/-- Homogenized horizontal-coil RHS
`ψ₂(h) = g₂(h) - β (θ(z₀, h) - 2 (h + z₀)) - ∫_0^{z₀} k_2(h, z) γ(z) dz`. -/
def fdemPsi2 (z₀ α β : ℝ) (g₂ : ℝ → ℝ) (h : ℝ) : ℝ :=
  g₂ h - β * (fdemTheta z₀ h - 2 * (h + z₀)) -
    ∫ z in (0 : ℝ)..z₀, fdemSystemKernel 1 h z * homogenizer 0 z₀ α β z

private lemma cont_homogenizer (z₀ α β : ℝ) : Continuous (homogenizer 0 z₀ α β) := by
  rw [show homogenizer 0 z₀ α β = fun z ↦ (α * (z₀ - z) + β * (z - 0)) / (z₀ - 0) from
    funext (homogenizer_def 0 z₀ α β)]; fun_prop

/-- Equivalence between the collocated truncated FDEM system `\eqref{linmodel1}` on `[0, z₀]` with
boundary values `σ(0) = α, σ(z₀) = β` and the homogenized system for `φ = σ - γ`. -/
theorem fdem_collocated_system_iff_homogenized {n : ℕ} {z₀ : ℝ} (hz₀ : 0 < z₀) (α β : ℝ)
    (h : Fin n → ℝ) (g₁ g₂ σ : ℝ → ℝ)
    (hσ : ∀ (ℓ : Fin 2) (i : Fin n),
      IntervalIntegrable (fun z ↦ fdemSystemKernel ℓ (h i) z * σ z) volume 0 z₀) :
    IsDiscreteSystemSolution 0 z₀ α β fdemSystemKernel (fun _ ↦ h)
        ![fun x ↦ g₁ x - β / fdemTheta z₀ x,
          fun x ↦ g₂ x - β * (fdemTheta z₀ x - 2 * (x + z₀))] σ ↔
      IsDiscreteSystemSolution 0 z₀ 0 0 fdemSystemKernel (fun _ ↦ h)
        ![fdemPsi1 z₀ α β g₁, fdemPsi2 z₀ α β g₂] (σ - homogenizer 0 z₀ α β) := by
  rw [isDiscreteSystemSolution_iff_homogenized hz₀ α β hσ fun ℓ i ↦
    ((continuous_fdemSystemKernel ℓ (h i)).mul (cont_homogenizer z₀ α β)).intervalIntegrable 0 z₀]
  have hrhs : (fun ℓ : Fin 2 ↦ homogenizedRhs 0 z₀ α β (fdemSystemKernel ℓ)
      (![fun x ↦ g₁ x - β / fdemTheta z₀ x,
        fun x ↦ g₂ x - β * (fdemTheta z₀ x - 2 * (x + z₀))] ℓ)) =
      ![fdemPsi1 z₀ α β g₁, fdemPsi2 z₀ α β g₂] := by
    ext ℓ x; fin_cases ℓ <;> simp [fdemPsi1, fdemPsi2, homogenizedRhs_def]
  rw [hrhs]

/-- Closed-form analytical evaluation of `fdemPsi1` for `0 < z₀`. -/
theorem fdemPsi1_eq_closedForm {z₀ : ℝ} (hz₀ : 0 < z₀) (α β : ℝ) (g₁ : ℝ → ℝ) (h : ℝ) :
    fdemPsi1 z₀ α β g₁ h = g₁ h - α / fdemTheta 0 h -
      ((α - β) / (2 * z₀)) * (Real.arsinh (2 * h) - Real.arsinh (2 * (z₀ + h))) := by
  let P : ℝ → ℝ := fun z ↦ homogenizer 0 z₀ α β z * (-(fdemTheta z h)⁻¹) +
    ((β - α) / (2 * z₀)) * Real.arsinh (2 * (z + h))
  have hP : ∀ z : ℝ, HasDerivAt P (fdemSystemKernel 0 h z * homogenizer 0 z₀ α β z) z := fun z ↦
    hasDerivAt_congr (((hasDerivAt_homogenizer 0 z₀ α β z).mul
      (hasDerivAt_neg_inv_fdemTheta z h)).add
      ((hasDerivAt_arsinh_two_mul_add z h).const_mul ((β - α) / (2 * z₀))))
      (fun _ ↦ by dsimp only [Pi.add_apply, Pi.mul_apply])
      (by field_simp [hz₀.ne', fdemTheta_ne_zero z h]; ring)
  unfold fdemPsi1; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hP z)
    (((continuous_fdemSystemKernel 0 h).mul (cont_homogenizer z₀ α β)).intervalIntegrable 0 z₀)]
  simp only [P, homogenizer_left hz₀.ne, homogenizer_right hz₀.ne, zero_add]
  field_simp [hz₀.ne', fdemTheta_ne_zero 0 h, fdemTheta_ne_zero z₀ h]; ring
private lemma hasDerivAt_fdemTheta_primitive (z h : ℝ) :
    HasDerivAt (fun x ↦ (x + h) * fdemTheta x h / 2 + Real.arsinh (2 * (x + h)) / 4)
      (fdemTheta z h) z := by
  refine hasDerivAt_congr
    (((((hasDerivAt_id' z).add_const h).mul (hasDerivAt_fdemTheta z h)).div_const (2 : ℝ)).add
      ((hasDerivAt_arsinh_two_mul_add z h).div_const (4 : ℝ)))
    (fun _ ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]) ?_
  field_simp [fdemTheta_ne_zero z h]; ring_nf; simp only [sq_fdemTheta]; ring

/-- Repaired closed-form analytical evaluation of `fdemPsi2` for `0 < z₀` (`α - β` coefficient). -/
theorem fdemPsi2_eq_closedForm {z₀ : ℝ} (hz₀ : 0 < z₀) (α β : ℝ) (g₂ : ℝ → ℝ) (h : ℝ) :
    fdemPsi2 z₀ α β g₂ h =
      g₂ h - ((α - β) * h / (2 * z₀) + α) * fdemTheta 0 h +
        ((α - β) / 2) * (h / z₀ + 1) * fdemTheta z₀ h + 2 * β * h - z₀ * (α - β) -
        ((α - β) / (4 * z₀)) * (Real.arsinh (2 * h) - Real.arsinh (2 * (z₀ + h))) := by
  let P : ℝ → ℝ := fun z ↦ homogenizer 0 z₀ α β z * (2 * z - fdemTheta z h) -
    ((β - α) / z₀) * (z ^ 2 - ((z + h) * fdemTheta z h / 2 + Real.arsinh (2 * (z + h)) / 4))
  have hP : ∀ z : ℝ, HasDerivAt P (fdemSystemKernel 1 h z * homogenizer 0 z₀ α β z) z := fun z ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z :=
      hasDerivAt_congr ((hasDerivAt_id' z).mul (hasDerivAt_id' z))
        (fun _ ↦ by dsimp only [Pi.mul_apply]; ring) (by ring)
    exact hasDerivAt_congr (((hasDerivAt_homogenizer 0 z₀ α β z).mul
      (hasDerivAt_two_mul_sub_fdemTheta z h)).sub
      ((hsq.sub (hasDerivAt_fdemTheta_primitive z h)).const_mul ((β - α) / z₀)))
      (fun _ ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply]) (by field_simp [hz₀.ne']; ring)
  unfold fdemPsi2; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hP z)
    (((continuous_fdemSystemKernel 1 h).mul (cont_homogenizer z₀ α β)).intervalIntegrable 0 z₀)]
  simp only [P, homogenizer_left hz₀.ne, homogenizer_right hz₀.ne, zero_add]
  field_simp [hz₀.ne']; ring

/-- Verbatim printed right-hand side formula from `paperarxiv2.tex` line 1553 carrying the factor
`(a - b) / (4 * z₀)` in place of `(α - β) / (4 * z₀)`. -/
def fdemPsi2Printed (a b z₀ α β : ℝ) (g₂ : ℝ → ℝ) (h : ℝ) : ℝ :=
  g₂ h - ((α - β) * h / (2 * z₀) + α) * fdemTheta 0 h +
    ((α - β) / 2) * (h / z₀ + 1) * fdemTheta z₀ h + 2 * β * h - z₀ * (α - β) -
    ((a - b) / (4 * z₀)) * (Real.arsinh (2 * h) - Real.arsinh (2 * (z₀ + h)))

/-- Counterexample on `[a, b] = [0, 4]` with parameters `z₀ = 4, α = 1 / 5, β = 1 / 5, h = 1 / 10`:
`fdemPsi2` strictly disagrees with the printed `(a - b) / (4 * z₀)` formula `fdemPsi2Printed`. -/
theorem fdemPsi2_ne_fdemPsi2Printed (g₂ : ℝ → ℝ) :
    fdemPsi2 4 (1 / 5) (1 / 5) g₂ (1 / 10) ≠
      fdemPsi2Printed 0 4 4 (1 / 5) (1 / 5) g₂ (1 / 10) := by
  rw [fdemPsi2_eq_closedForm (by norm_num : (0 : ℝ) < 4)]; unfold fdemPsi2Printed; intro heq
  have hdiff : Real.arsinh (1 / 5) = Real.arsinh (41 / 5) := by
    rw [show (2 : ℝ) * (1 / 10) = 1 / 5 by norm_num,
      show (2 : ℝ) * (4 + 1 / 10) = 41 / 5 by norm_num] at heq; linarith
  exact (Real.arsinh_lt_arsinh.mpr (by norm_num : (1 : ℝ) / 5 < 41 / 5)).ne hdiff

end HomogenizedRhs

/-! ### Closed-form FDEM Riesz second derivatives and Riesz representers -/

section ClosedFormRiesz

/-- Closed-form second derivative `η_{1, i}''(x)` of the vertical-coil Riesz representer. -/
def fdemEta1Deriv2 (z₀ h x : ℝ) : ℝ :=
  (1 / 2) * ((1 - x / z₀) * Real.arsinh (2 * h) - Real.arsinh (2 * (x + h)) +
    (x / z₀) * Real.arsinh (2 * (z₀ + h)))

/-- Closed-form second derivative `η_{2, i}''(x)` of the horizontal-coil Riesz representer. -/
def fdemEta2Deriv2 (z₀ h x : ℝ) : ℝ :=
  (1 / 2) * (2 * x * (x - z₀) + x * (1 + h / z₀) * fdemTheta z₀ h -
    (x + h) * fdemTheta x h + h * (1 - x / z₀) * fdemTheta 0 h + fdemEta1Deriv2 z₀ h x)

/-- Closed-form vertical-coil Riesz representer `η_{1, i}(y)` on `[0, z₀]`. -/
def fdemEta1 (z₀ h y : ℝ) : ℝ :=
  (3 / 16) * ((y + h) * fdemTheta y h - y * (1 + h / z₀) * fdemTheta z₀ h +
      h * (y / z₀ - 1) * fdemTheta 0 h) +
    (1 / 2) * (((1 / 2) * (y / z₀ - 1) * (1 / 8 - h ^ 2 - y ^ 2 / 3) +
        (y / 3) * (y - z₀)) * Real.arsinh (2 * h) +
      (-(y / (2 * z₀)) * (1 / 8 - h ^ 2 - y ^ 2 / 3) +
        y * (h + z₀ / 3)) * Real.arsinh (2 * (z₀ + h)) +
      (1 / 2) * (1 / 8 - (y + h) ^ 2) * Real.arsinh (2 * (y + h)))

/-- Closed-form horizontal-coil Riesz representer `η_{2, i}(y)` on `[0, z₀]`. -/
def fdemEta2 (z₀ h y : ℝ) : ℝ :=
  (1 / (192 * z₀)) * (z₀ * (h * (13 - 8 * (3 * h * y + h ^ 2 + 3 * y ^ 2)) +
        y * (13 - 8 * y ^ 2)) * fdemTheta y h +
      y * (h * (8 * (3 * h * z₀ + h ^ 2 + 2 * y ^ 2 + z₀ ^ 2) - 13) +
        z₀ * (8 * (2 * y ^ 2 - z₀ ^ 2) - 13)) * fdemTheta z₀ h +
      h * (z₀ * (8 * (h ^ 2 + 6 * y ^ 2 - 4 * y * z₀) - 13) +
        y * (13 - 8 * (h ^ 2 + 2 * y ^ 2))) * fdemTheta 0 h +
      16 * y * z₀ * (y ^ 3 - 2 * y ^ 2 * z₀ + z₀ ^ 3)) +
    (1 / (128 * z₀)) * ((y - z₀) * (1 - 16 * (h ^ 2 + y ^ 2 / 3 - 2 * y * z₀ / 3)) *
        Real.arsinh (2 * h) +
      z₀ * (1 - 16 * (y + h) ^ 2) * Real.arsinh (2 * (y + h)) -
      y * (1 - 16 * (h ^ 2 + y ^ 2 / 3 + 2 * h * z₀ + 2 * z₀ ^ 2 / 3)) *
        Real.arsinh (2 * (z₀ + h)))

private lemma hasDerivAt_quartic (a₄ a₃ a₂ a₁ a₀ x : ℝ) :
    HasDerivAt (fun t ↦ a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀)
      (4 * a₄ * x ^ 3 + 3 * a₃ * x ^ 2 + 2 * a₂ * x + a₁) x := by
  have hx := hasDerivAt_id' x; have hx2 := hx.mul hx
  exact hasDerivAt_congr
    (((((((hx2.mul hx2).const_mul a₄).add ((hx2.mul hx).const_mul a₃)).add
      (hx2.const_mul a₂)).add (hx.const_mul a₁)).add (hasDerivAt_const x a₀)))
    (fun _ ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; ring) (by dsimp only [Pi.mul_apply]; ring)
private lemma hasDerivAt_poly_rad_arsinh (a₃ a₂ a₁ a₀ b₂ b₁ b₀ R h y : ℝ)
    (hR : (4 * 0 * y ^ 3 + 3 * a₃ * y ^ 2 + 2 * a₂ * y + a₁) * fdemTheta y h +
      (0 * y ^ 4 + a₃ * y ^ 3 + a₂ * y ^ 2 + a₁ * y + a₀) * (4 * (y + h) / fdemTheta y h) +
      ((4 * 0 * y ^ 3 + 3 * 0 * y ^ 2 + 2 * b₂ * y + b₁) * Real.arsinh (2 * (y + h)) +
        (0 * y ^ 4 + 0 * y ^ 3 + b₂ * y ^ 2 + b₁ * y + b₀) * (2 / fdemTheta y h)) = R) :
    HasDerivAt (fun t ↦ (a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) * fdemTheta t h +
      (b₂ * t ^ 2 + b₁ * t + b₀) * Real.arsinh (2 * (t + h))) R y :=
  hasDerivAt_congr (((hasDerivAt_quartic 0 a₃ a₂ a₁ a₀ y).mul (hasDerivAt_fdemTheta y h)).add
    ((hasDerivAt_quartic 0 0 b₂ b₁ b₀ y).mul (hasDerivAt_arsinh_two_mul_add y h)))
    (fun _ ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; ring) hR
private def fdemEta1Deriv2Prime (z₀ h x : ℝ) : ℝ :=
  (Real.arsinh (2 * (z₀ + h)) - Real.arsinh (2 * h)) / (2 * z₀) - (fdemTheta x h)⁻¹
private lemma hasDerivAt_fdemEta1Deriv2 {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (h x : ℝ) :
    HasDerivAt (fdemEta1Deriv2 z₀ h) (fdemEta1Deriv2Prime z₀ h x) x := by
  have hlin := hasDerivAt_quartic 0 0 0
    ((Real.arsinh (2 * (z₀ + h)) - Real.arsinh (2 * h)) / (2 * z₀)) (Real.arsinh (2 * h) / 2) x
  refine hasDerivAt_congr (hlin.add ((hasDerivAt_arsinh_two_mul_add x h).const_mul (-(1 / 2 : ℝ))))
    (fun _ ↦ by dsimp only [Pi.add_apply]; unfold fdemEta1Deriv2; field_simp [hz₀]; ring)
    (by unfold fdemEta1Deriv2Prime; ring)
private lemma hasDerivAt_fdemEta1Deriv2Prime (z₀ h x : ℝ) :
    HasDerivAt (fdemEta1Deriv2Prime z₀ h) (fdemSystemKernel 0 h x) x :=
  hasDerivAt_congr ((hasDerivAt_const x
    ((Real.arsinh (2 * (z₀ + h)) - Real.arsinh (2 * h)) / (2 * z₀))).add
    (hasDerivAt_neg_inv_fdemTheta x h))
    (fun _ ↦ by dsimp only [Pi.add_apply]; unfold fdemEta1Deriv2Prime; ring) (by ring)
private def eta1C3 (z₀ h : ℝ) : ℝ :=
  (Real.arsinh (2 * (z₀ + h)) - Real.arsinh (2 * h)) / (12 * z₀)
private def eta1C2 (h : ℝ) : ℝ := Real.arsinh (2 * h) / 4
private def eta1C1 (z₀ h : ℝ) : ℝ :=
  -(3 / 16) * (1 + h / z₀) * fdemTheta z₀ h + (3 / 16) * (h / z₀) * fdemTheta 0 h +
    ((1 / 8 - h ^ 2) / (4 * z₀) - z₀ / 6) * Real.arsinh (2 * h) +
    (-(1 / 8 - h ^ 2) / (4 * z₀) + (h + z₀ / 3) / 2) * Real.arsinh (2 * (z₀ + h))
private def fdemEta1Prime (z₀ h y : ℝ) : ℝ :=
  (1 / 4) * fdemTheta y h - (1 / 2) * (y + h) * Real.arsinh (2 * (y + h)) +
    (3 * eta1C3 z₀ h * y ^ 2 + 2 * eta1C2 h * y + eta1C1 z₀ h)
private lemma hasDerivAt_fdemEta1 {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (h y : ℝ) :
    HasDerivAt (fdemEta1 z₀ h) (fdemEta1Prime z₀ h y) y := by
  have hcore := hasDerivAt_poly_rad_arsinh 0 0 (3 / 16) (3 * h / 16) (-1 / 4) (-h / 2)
    ((1 / 8 - h ^ 2) / 4) ((1 / 4) * fdemTheta y h - (1 / 2) * (y + h) * Real.arsinh (2 * (y + h)))
    h y (by field_simp [fdemTheta_ne_zero y h]; ring_nf; simp only [sq_fdemTheta]; ring)
  refine hasDerivAt_congr (hcore.add (hasDerivAt_quartic 0 (eta1C3 z₀ h) (eta1C2 h) (eta1C1 z₀ h)
    (-(3 / 16) * h * fdemTheta 0 h - ((1 / 8 - h ^ 2) / 4) * Real.arsinh (2 * h)) y))
    (fun _ ↦ ?_) (by unfold fdemEta1Prime; ring)
  dsimp only [Pi.add_apply]; unfold fdemEta1 eta1C3 eta1C2 eta1C1; field_simp [hz₀]; ring
private lemma hasDerivAt_fdemEta1Prime {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (h y : ℝ) :
    HasDerivAt (fdemEta1Prime z₀ h) (fdemEta1Deriv2 z₀ h y) y := by
  have hcore := hasDerivAt_poly_rad_arsinh 0 0 0 (1 / 4) 0 (-1 / 2) (-h / 2)
    (-(1 / 2) * Real.arsinh (2 * (y + h))) h y (by field_simp [fdemTheta_ne_zero y h]; ring)
  refine hasDerivAt_congr (hcore.add
    (hasDerivAt_quartic 0 0 (3 * eta1C3 z₀ h) (2 * eta1C2 h) (eta1C1 z₀ h) y))
    (fun _ ↦ by dsimp only [Pi.add_apply]; unfold fdemEta1Prime; ring) ?_
  unfold fdemEta1Deriv2 eta1C3 eta1C2; field_simp [hz₀]; ring
private def fdemEta2Deriv2Prime (z₀ h x : ℝ) : ℝ :=
  (1 / 2) * (4 * x - 2 * z₀ + (1 + h / z₀) * fdemTheta z₀ h - 2 * fdemTheta x h -
    (h / z₀) * fdemTheta 0 h + (Real.arsinh (2 * (z₀ + h)) - Real.arsinh (2 * h)) / (2 * z₀))
private lemma hasDerivAt_fdemEta2Deriv2 {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (h x : ℝ) :
    HasDerivAt (fdemEta2Deriv2 z₀ h) (fdemEta2Deriv2Prime z₀ h x) x := by
  have hpoly := hasDerivAt_quartic 0 0 1
    (-z₀ + ((1 + h / z₀) * fdemTheta z₀ h - (h / z₀) * fdemTheta 0 h) / 2) (h * fdemTheta 0 h / 2) x
  have hrad := (((hasDerivAt_id' x).add_const h).mul (hasDerivAt_fdemTheta x h)).const_mul
    (-(1 / 2 : ℝ))
  refine hasDerivAt_congr ((hpoly.add hrad).add
    ((hasDerivAt_fdemEta1Deriv2 hz₀ h x).const_mul (1 / 2 : ℝ)))
    (fun _ ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; unfold fdemEta2Deriv2; ring) ?_
  unfold fdemEta2Deriv2Prime fdemEta1Deriv2Prime
  field_simp [fdemTheta_ne_zero x h]; ring_nf; simp only [sq_fdemTheta]; ring
private lemma hasDerivAt_fdemEta2Deriv2Prime (z₀ h x : ℝ) :
    HasDerivAt (fdemEta2Deriv2Prime z₀ h) (fdemSystemKernel 1 h x) x := by
  have hpoly := hasDerivAt_quartic 0 0 0 2
    ((-2 * z₀ + (1 + h / z₀) * fdemTheta z₀ h - (h / z₀) * fdemTheta 0 h +
      (Real.arsinh (2 * (z₀ + h)) - Real.arsinh (2 * h)) / (2 * z₀)) / 2) x
  exact hasDerivAt_congr (hpoly.sub (hasDerivAt_fdemTheta x h))
    (fun _ ↦ by dsimp only [Pi.sub_apply]; unfold fdemEta2Deriv2Prime; ring)
    (by rw [fdemSystemKernel_one_eq_fdemTheta]; ring)
private def eta2C3 (z₀ h : ℝ) : ℝ :=
  ((1 + h / z₀) / 12) * fdemTheta z₀ h - (h / (12 * z₀)) * fdemTheta 0 h - z₀ / 6 +
    (Real.arsinh (2 * (z₀ + h)) - Real.arsinh (2 * h)) / (24 * z₀)
private def eta2C2 (h : ℝ) : ℝ := (h / 4) * fdemTheta 0 h + Real.arsinh (2 * h) / 8
private def eta2C1 (z₀ h : ℝ) : ℝ :=
  ((h * (8 * (3 * h * z₀ + h ^ 2 + z₀ ^ 2) - 13) + z₀ * (-8 * z₀ ^ 2 - 13)) / (192 * z₀)) *
      fdemTheta z₀ h +
    (h * (-32 * z₀ ^ 2 + 13 - 8 * h ^ 2) / (192 * z₀)) * fdemTheta 0 h + z₀ ^ 3 / 12 +
    ((1 - 16 * h ^ 2 - 32 * z₀ ^ 2 / 3) / (128 * z₀)) * Real.arsinh (2 * h) -
    ((1 - 16 * (h ^ 2 + 2 * h * z₀ + 2 * z₀ ^ 2 / 3)) / (128 * z₀)) * Real.arsinh (2 * (z₀ + h))
private def fdemEta2Prime (z₀ h y : ℝ) : ℝ :=
  ((1 - 2 * (y + h) ^ 2) / 12) * fdemTheta y h - ((y + h) / 4) * Real.arsinh (2 * (y + h)) +
    (y ^ 3 / 3 + 3 * eta2C3 z₀ h * y ^ 2 + 2 * eta2C2 h * y + eta2C1 z₀ h)
private lemma hasDerivAt_fdemEta2 {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (h y : ℝ) :
    HasDerivAt (fdemEta2 z₀ h) (fdemEta2Prime z₀ h y) y := by
  have hcore := hasDerivAt_poly_rad_arsinh (-8 / 192) (-24 * h / 192) ((13 - 24 * h ^ 2) / 192)
    ((13 * h - 8 * h ^ 3) / 192) (-1 / 8) (-h / 4) ((1 - 16 * h ^ 2) / 128)
    (((1 - 2 * (y + h) ^ 2) / 12) * fdemTheta y h - ((y + h) / 4) * Real.arsinh (2 * (y + h)))
    h y (by field_simp [fdemTheta_ne_zero y h]; ring_nf; simp only [sq_fdemTheta]; ring)
  refine hasDerivAt_congr (hcore.add (hasDerivAt_quartic (1 / 12) (eta2C3 z₀ h) (eta2C2 h)
    (eta2C1 z₀ h) (-(h * (13 - 8 * h ^ 2) / 192) * fdemTheta 0 h -
      ((1 - 16 * h ^ 2) / 128) * Real.arsinh (2 * h)) y))
    (fun _ ↦ ?_) (by unfold fdemEta2Prime; ring)
  dsimp only [Pi.add_apply]; unfold fdemEta2 eta2C3 eta2C2 eta2C1; field_simp [hz₀]; ring
private lemma hasDerivAt_fdemEta2Prime {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (h y : ℝ) :
    HasDerivAt (fdemEta2Prime z₀ h) (fdemEta2Deriv2 z₀ h y) y := by
  have hcore := hasDerivAt_poly_rad_arsinh 0 (-1 / 6) (-h / 3) ((1 - 2 * h ^ 2) / 12)
    0 (-1 / 4) (-h / 4) (-(1 / 2) * (y + h) * fdemTheta y h - (1 / 4) * Real.arsinh (2 * (y + h)))
    h y (by field_simp [fdemTheta_ne_zero y h]; ring_nf; simp only [sq_fdemTheta]; ring)
  refine hasDerivAt_congr (hcore.add
    (hasDerivAt_quartic 0 (1 / 3) (3 * eta2C3 z₀ h) (2 * eta2C2 h) (eta2C1 z₀ h) y))
    (fun _ ↦ by dsimp only [Pi.add_apply]; unfold fdemEta2Prime; ring) ?_
  unfold fdemEta2Deriv2 fdemEta1Deriv2 eta2C3 eta2C2; field_simp [hz₀]; ring

/-- Closed-form identification of the vertical-coil Riesz second derivative `η_{1, i}''` and Riesz
representer `η_{1, i}` on `[0, z₀]` for any collocation height vector `h : Fin n → ℝ`. -/
theorem fdem_blockRiesz_zero_deriv2_and_apply {n : ℕ} {z₀ : ℝ} (hz₀ : 0 < z₀)
    (h : Fin n → ℝ) (i : Fin n) :
    let hk := fun (ℓ : Fin 2) (j : Fin n) ↦ integrableOn_fdemSystemKernel z₀ ℓ (h j)
    (∀ x ∈ Icc 0 z₀, (blockRiesz 0 z₀ hz₀ fdemSystemKernel (fun _ ↦ h) hk 0 i).deriv2 x =
      fdemEta1Deriv2 z₀ (h i) x) ∧ ∀ y : Icc 0 z₀,
        blockRiesz 0 z₀ hz₀ fdemSystemKernel (fun _ ↦ h) hk 0 i y = fdemEta1 z₀ (h i) y := by
  have hne : z₀ ≠ 0 := hz₀.ne'
  exact blockRiesz_deriv2_and_apply_eq_of_bvp hz₀ fdemSystemKernel (fun _ ↦ h)
    (fun ℓ j ↦ integrableOn_fdemSystemKernel z₀ ℓ (h j)) 0 i (H := fdemEta1Deriv2 z₀ (h i))
    (H' := fdemEta1Deriv2Prime z₀ (h i)) (E := fdemEta1 z₀ (h i)) (E' := fdemEta1Prime z₀ (h i))
    (by unfold fdemEta1Deriv2; simp) (by unfold fdemEta1Deriv2; field_simp [hne]; ring)
    (fun x _ ↦ (hasDerivAt_fdemEta1Deriv2 hne (h i) x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_fdemEta1Deriv2Prime z₀ (h i) x).hasDerivWithinAt)
    (continuous_fdemSystemKernel 0 (h i)).continuousOn (by unfold fdemEta1; field_simp [hne]; ring)
    (by unfold fdemEta1; field_simp [hne]; ring)
    (fun y _ ↦ (hasDerivAt_fdemEta1 hne (h i) y).hasDerivWithinAt)
    (fun y _ ↦ (hasDerivAt_fdemEta1Prime hne (h i) y).hasDerivWithinAt)

/-- Closed-form identification of the horizontal-coil Riesz second derivative `η_{2, i}''` and
Riesz representer `η_{2, i}` on `[0, z₀]` for any collocation height vector `h : Fin n → ℝ`. -/
theorem fdem_blockRiesz_one_deriv2_and_apply {n : ℕ} {z₀ : ℝ} (hz₀ : 0 < z₀)
    (h : Fin n → ℝ) (i : Fin n) :
    let hk := fun (ℓ : Fin 2) (j : Fin n) ↦ integrableOn_fdemSystemKernel z₀ ℓ (h j)
    (∀ x ∈ Icc 0 z₀, (blockRiesz 0 z₀ hz₀ fdemSystemKernel (fun _ ↦ h) hk 1 i).deriv2 x =
      fdemEta2Deriv2 z₀ (h i) x) ∧ ∀ y : Icc 0 z₀,
        blockRiesz 0 z₀ hz₀ fdemSystemKernel (fun _ ↦ h) hk 1 i y = fdemEta2 z₀ (h i) y := by
  have hne : z₀ ≠ 0 := hz₀.ne'
  exact blockRiesz_deriv2_and_apply_eq_of_bvp hz₀ fdemSystemKernel (fun _ ↦ h)
    (fun ℓ j ↦ integrableOn_fdemSystemKernel z₀ ℓ (h j)) 1 i (H := fdemEta2Deriv2 z₀ (h i))
    (H' := fdemEta2Deriv2Prime z₀ (h i)) (E := fdemEta2 z₀ (h i)) (E' := fdemEta2Prime z₀ (h i))
    (by unfold fdemEta2Deriv2 fdemEta1Deriv2; simp)
    (by unfold fdemEta2Deriv2 fdemEta1Deriv2; field_simp [hne]; ring)
    (fun x _ ↦ (hasDerivAt_fdemEta2Deriv2 hne (h i) x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_fdemEta2Deriv2Prime z₀ (h i) x).hasDerivWithinAt)
    (continuous_fdemSystemKernel 1 (h i)).continuousOn (by unfold fdemEta2; field_simp [hne]; ring)
    (by unfold fdemEta2; field_simp [hne]; ring)
    (fun y _ ↦ (hasDerivAt_fdemEta2 hne (h i) y).hasDerivWithinAt)
    (fun y _ ↦ (hasDerivAt_fdemEta2Prime hne (h i) y).hasDerivWithinAt)

end ClosedFormRiesz

/-! ### Geophysical test conductivity profiles $\sigma_1, \sigma_2, \sigma_3$ -/

section TestProfiles

private lemma differentiableAt_of_hasCurvatureSobolev {a b x : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : HasCurvatureSobolev a b F) (hx : x ∈ Ioo a b) : DifferentiableAt ℝ F x := by
  rw [hasCurvatureSobolev_iff] at hF
  exact ((hasDerivWithinAt_derivWithin_of_ac hab hF.1 hF.2.1
    (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
private lemma not_hasDirichletCurvature_sub_homogenizer {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hnot : ¬ HasCurvatureSobolev a b F) :
    ¬ HasDirichletCurvature a b (F - homogenizer a b (F a) (F b)) := by
  rw [hasDirichletCurvature_iff]; rintro ⟨_, _, hsub⟩
  have hadd := hasCurvatureSobolev_add hab hsub (hasCurvatureSobolev_homogenizer hab (F a) (F b))
  rw [sub_add_cancel] at hadd; exact hnot hadd
private lemma not_dirichletCurvatureSpace_eq_sub_homogenizer {a b x : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hx : x ∈ Ioo a b) (hnd : ¬ DifferentiableAt ℝ F x) (u : DirichletCurvatureSpace a b hab) :
    ¬ ∀ z : Icc a b, u z = (F - homogenizer a b (F a) (F b)) z := by
  intro heq; apply hnd
  refine ((differentiableAt_of_hasCurvatureSobolev hab u.hasCurvatureSobolev hx).add
    (hasDerivAt_homogenizer a b (F a) (F b) x).differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
  simp only [Pi.add_apply, zeroExtend_of_mem _ hz, heq ⟨z, hz⟩, Pi.sub_apply, sub_add_cancel]

/-- First test electrical conductivity profile `σ₁(z) = exp(-(z - 1)²) + 1`. -/
def fdemProfile1 (z : ℝ) : ℝ := Real.exp (-(z - 1) ^ 2) + 1

/-- Boundary values `σ₁(0) = e⁻¹ + 1` and `σ₁(4) = e⁻⁹ + 1`. -/
theorem fdemProfile1_endpoints :
    fdemProfile1 0 = Real.exp (-1) + 1 ∧ fdemProfile1 4 = Real.exp (-9) + 1 := by
  unfold fdemProfile1; constructor <;> congr 2 <;> norm_num

/-- Peak conductivity `σ₁(1) = 2` and global upper bound `σ₁(z) ≤ σ₁(1)`. -/
theorem fdemProfile1_le_max : fdemProfile1 1 = 2 ∧ ∀ z : ℝ, fdemProfile1 z ≤ fdemProfile1 1 := by
  have h1 : fdemProfile1 1 = 2 := by unfold fdemProfile1; norm_num
  refine ⟨h1, fun z ↦ ?_⟩; rw [h1]; unfold fdemProfile1
  have hexp : Real.exp (-(z - 1) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith); linarith

/-- Smoothness (`C^∞`) of the first geophysical conductivity profile `fdemProfile1`. -/
theorem contDiff_fdemProfile1 : ContDiff ℝ ⊤ fdemProfile1 := by unfold fdemProfile1; fun_prop

/-- Homogenized smooth profile `φ₁ = σ₁ - γ₁` satisfies `HasDirichletCurvature 0 z₀` (`0 < z₀`). -/
theorem hasDirichletCurvature_fdemProfile1_sub_homogenizer {z₀ : ℝ} (hz₀ : 0 < z₀) :
    HasDirichletCurvature 0 z₀
      (fdemProfile1 - homogenizer 0 z₀ (fdemProfile1 0) (fdemProfile1 z₀)) := by
  rw [homogenizer_eq_affineBoundaryInterp_of_eq 0 z₀ rfl rfl]
  exact (hasDirichletCurvature_sub_affineBoundaryInterp hz₀
    (hasCurvatureSobolev_of_contDiffOn hz₀ (contDiff_fdemProfile1.of_le le_top).contDiffOn)).1

/-- Second test conductivity profile `σ₂(z) = (4/5) z + 1/5` on `(-∞, 1]` else
`(4/5) exp(-(z - 1)) + 1/5`. -/
def fdemProfile2 (z : ℝ) : ℝ :=
  if z ≤ 1 then (4 / 5) * z + 1 / 5 else (4 / 5) * Real.exp (-(z - 1)) + 1 / 5

/-- Boundary values `σ₂(0) = 1 / 5` and `σ₂(4) = (4 / 5) e⁻³ + 1 / 5`. -/
theorem fdemProfile2_endpoints :
    fdemProfile2 0 = 1 / 5 ∧ fdemProfile2 4 = (4 / 5) * Real.exp (-3) + 1 / 5 := by
  unfold fdemProfile2; exact ⟨by norm_num, by rw [ite_eq_right (by norm_num)]; congr 2; norm_num⟩

/-- Global continuity of `fdemProfile2` on `ℝ`. -/
theorem continuous_fdemProfile2 : Continuous fdemProfile2 := by
  unfold fdemProfile2; refine continuous_if_le continuous_id continuous_const (by fun_prop)
    (by fun_prop) (fun z hz ↦ ?_); subst hz; norm_num

/-- `fdemProfile2` attains its unique global maximum `1` on `[0, ∞)` at depth `z = 1`. -/
theorem fdemProfile2_isMaxOn_and_eq_iff :
    fdemProfile2 1 = 1 ∧ IsMaxOn fdemProfile2 (Ici 0) 1 ∧ ∀ z : ℝ, fdemProfile2 z = 1 ↔ z = 1 := by
  have h1 : fdemProfile2 1 = 1 := by unfold fdemProfile2; norm_num
  have hle : ∀ z : ℝ, fdemProfile2 z ≤ 1 := fun z ↦ by
    unfold fdemProfile2; split_ifs with hz; · linarith
    · have hexp : Real.exp (-(z - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); linarith
  refine ⟨h1, fun z _ ↦ by rw [h1]; exact hle z, fun z ↦ ⟨fun heq ↦ ?_, fun hz ↦ hz ▸ h1⟩⟩
  unfold fdemProfile2 at heq; split_ifs at heq with hz; · linarith
  · have hexp : Real.exp (-(z - 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith

/-- Non-differentiability of `fdemProfile2` at `z = 1` (slopes `4 / 5` and `-4 / 5`). -/
theorem not_differentiableAt_fdemProfile2_one : ¬ DifferentiableAt ℝ fdemProfile2 1 := by
  intro hd
  have hleft : HasDerivWithinAt fdemProfile2 (4 / 5) (Iic 1) 1 :=
    (hasDerivAt_congr (((hasDerivAt_id' (1 : ℝ)).const_mul (4 / 5 : ℝ)).add_const (1 / 5 : ℝ))
      (fun _ ↦ rfl) (by ring)).hasDerivWithinAt.congr
      (fun z (hz : z ≤ 1) ↦ by unfold fdemProfile2; exact ite_eq_left hz)
      (by unfold fdemProfile2; norm_num)
  have hright : HasDerivWithinAt fdemProfile2 (-(4 / 5)) (Ici 1) 1 := by
    refine (hasDerivAt_congr
      ((((((hasDerivAt_id' (1 : ℝ)).sub_const 1).neg).exp).const_mul (4 / 5 : ℝ)).add_const
        (1 / 5 : ℝ)) (fun _ ↦ rfl) (by norm_num)).hasDerivWithinAt.congr
      (fun z (hz : 1 ≤ z) ↦ ?_) (by unfold fdemProfile2; norm_num)
    unfold fdemProfile2; rcases eq_or_lt_of_le hz with rfl | hgt
    · norm_num
    · exact ite_eq_right hgt.not_ge
  have eq1 := UniqueDiffWithinAt.eq_deriv (Iic 1) (uniqueDiffWithinAt_Iic 1)
    hd.hasDerivAt.hasDerivWithinAt hleft
  have eq2 := UniqueDiffWithinAt.eq_deriv (Ici 1) (uniqueDiffWithinAt_Ici 1)
    hd.hasDerivAt.hasDerivWithinAt hright
  linarith

/-- `fdemProfile2` does not belong to `HasCurvatureSobolev 0 4`. -/
theorem not_hasCurvatureSobolev_fdemProfile2 : ¬ HasCurvatureSobolev 0 4 fdemProfile2 :=
  fun hsob ↦ not_differentiableAt_fdemProfile2_one
    (differentiableAt_of_hasCurvatureSobolev (by norm_num) hsob (by norm_num))

/-- The homogenized profile `fdemProfile2 - γ₂` does not belong to `HasDirichletCurvature 0 4`. -/
theorem not_hasDirichletCurvature_fdemProfile2_sub_homogenizer :
    ¬ HasDirichletCurvature 0 4
      (fdemProfile2 - homogenizer 0 4 (fdemProfile2 0) (fdemProfile2 4)) :=
  not_hasDirichletCurvature_sub_homogenizer (by norm_num) not_hasCurvatureSobolev_fdemProfile2

/-- No element of `ker(K)ᗮ` in `W([0, 4])` represents `fdemProfile2 - γ₂`. -/
theorem not_exists_mem_ker_orthogonal_eq_fdemProfile2 {n : ℕ} (h : Fin n → ℝ) :
    let hz₀ : (0 : ℝ) < 4 := by norm_num
    let hk := fun (ℓ : Fin 2) (i : Fin n) ↦ integrableOn_fdemSystemKernel 4 ℓ (h i)
    ¬ ∃ u ∈ (LinearMap.ker (blockIntegralOp 0 4 hz₀ fdemSystemKernel (fun _ ↦ h) hk).toLinearMap)ᗮ,
      ∀ z : Icc (0 : ℝ) 4,
        u z = (fdemProfile2 - homogenizer 0 4 (fdemProfile2 0) (fdemProfile2 4)) z :=
  fun ⟨u, _, hu⟩ ↦ not_dirichletCurvatureSpace_eq_sub_homogenizer (by norm_num) (by norm_num)
    not_differentiableAt_fdemProfile2_one u hu

/-- Third test conductivity profile (step function) `σ₃(z) = 2` on `[1/2, 3/2]` else `1/5`. -/
def fdemProfile3 (z : ℝ) : ℝ := if z ∈ Icc (1 / 2 : ℝ) (3 / 2) then 2 else 1 / 5

/-- Boundary values `σ₃(0) = σ₃(4) = 1 / 5` and constant tail `σ₃(z) = 1 / 5` for `z > 4`. -/
theorem fdemProfile3_endpoints_and_tail :
    fdemProfile3 0 = 1 / 5 ∧ fdemProfile3 4 = 1 / 5 ∧ ∀ z > 4, fdemProfile3 z = 1 / 5 := by
  unfold fdemProfile3; exact ⟨ite_eq_right fun ⟨h, _⟩ ↦ by norm_num at h,
    ite_eq_right fun ⟨_, h⟩ ↦ by norm_num at h, fun _ hz ↦ ite_eq_right fun ⟨_, hle⟩ ↦ by linarith⟩

/-- Discontinuity of `fdemProfile3` at `z = 1 / 2`. -/
theorem not_continuousAt_fdemProfile3_half : ¬ ContinuousAt fdemProfile3 (1 / 2) := by
  intro hcont; obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  have hlt := hball (x := 1 / 2 - δ / 2) (by
    rw [Real.dist_eq, show (1 / 2 - δ / 2) - (1 / 2 : ℝ) = -(δ / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]; linarith)
  rw [show fdemProfile3 (1 / 2 - δ / 2) = 1 / 5 from ite_eq_right fun ⟨hle, _⟩ ↦ by linarith,
    show fdemProfile3 (1 / 2) = 2 from ite_eq_left ⟨le_rfl, by norm_num⟩, Real.dist_eq] at hlt
  norm_num at hlt

/-- Discontinuity of `fdemProfile3` at `z = 3 / 2`. -/
theorem not_continuousAt_fdemProfile3_three_halves : ¬ ContinuousAt fdemProfile3 (3 / 2) := by
  intro hcont; obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  have hlt := hball (x := 3 / 2 + δ / 2) (by
    rw [Real.dist_eq, show (3 / 2 + δ / 2) - (3 / 2 : ℝ) = δ / 2 by ring,
      abs_of_pos (by linarith)]; linarith)
  rw [show fdemProfile3 (3 / 2 + δ / 2) = 1 / 5 from ite_eq_right fun ⟨_, hle⟩ ↦ by linarith,
    show fdemProfile3 (3 / 2) = 2 from ite_eq_left ⟨by norm_num, le_rfl⟩, Real.dist_eq] at hlt
  norm_num at hlt

/-- `fdemProfile3` does not belong to `HasCurvatureSobolev 0 4`. -/
theorem not_hasCurvatureSobolev_fdemProfile3 : ¬ HasCurvatureSobolev 0 4 fdemProfile3 :=
  fun hsob ↦ not_continuousAt_fdemProfile3_half
    (differentiableAt_of_hasCurvatureSobolev (by norm_num) hsob (by norm_num)).continuousAt

/-- Homogenized step profile `fdemProfile3 - γ₃` does not belong to `HasDirichletCurvature 0 4`. -/
theorem not_hasDirichletCurvature_fdemProfile3_sub_homogenizer :
    ¬ HasDirichletCurvature 0 4
      (fdemProfile3 - homogenizer 0 4 (fdemProfile3 0) (fdemProfile3 4)) :=
  not_hasDirichletCurvature_sub_homogenizer (by norm_num) not_hasCurvatureSobolev_fdemProfile3

/-- No element of `ker(K)ᗮ` in `W([0, 4])` represents `fdemProfile3 - γ₃`. -/
theorem not_exists_mem_ker_orthogonal_eq_fdemProfile3 {n : ℕ} (h : Fin n → ℝ) :
    let hz₀ : (0 : ℝ) < 4 := by norm_num
    let hk := fun (ℓ : Fin 2) (i : Fin n) ↦ integrableOn_fdemSystemKernel 4 ℓ (h i)
    ¬ ∃ u ∈ (LinearMap.ker (blockIntegralOp 0 4 hz₀ fdemSystemKernel (fun _ ↦ h) hk).toLinearMap)ᗮ,
      ∀ z : Icc (0 : ℝ) 4,
        u z = (fdemProfile3 - homogenizer 0 4 (fdemProfile3 0) (fdemProfile3 4)) z :=
  fun ⟨u, _, hu⟩ ↦ not_dirichletCurvatureSpace_eq_sub_homogenizer (by norm_num)
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 4)
    (fun hd ↦ not_continuousAt_fdemProfile3_half hd.continuousAt) u hu

end TestProfiles

end Papers.arxiv_2201_12054

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2203_14264.SystemModel

/-!
# Analytical Properties of the Free-Space Dyadic Green Tensor

This module connects the spatial Hessian operator `spatialHessian` and the free-space dyadic
Green function `freeSpaceGreen` from Section II-A of Zijian Zhang and Linglong Dai,
"Pattern-Division Multiplexing for Continuous-Aperture MIMO" (`arXiv:2203.14264v1`), to
canonical Fréchet differentiability (`iteratedFDeriv ℝ 2`), derives the explicit dyadic Green
formula on $\{(\mathbf{r}, \mathbf{s}) \mid \mathbf{r} \neq \mathbf{s}\}$, and establishes
continuity, compact `IntegrableOn`, and `MemLp 2` regularity away from the singularity
$\mathbf{r} = \mathbf{s}$.

## Main declarations

- `secondDirDeriv_eq_fderiv`, `secondDirDeriv_eq_iteratedFDeriv`: Identification of
  `secondDirDeriv` with `fderiv ℝ (fderiv ℝ φ)` and `iteratedFDeriv ℝ 2 φ` for $C^2$ fields.
- `spatialHessian_eq_fderiv`, `spatialHessian_eq_iteratedFDeriv`: Identification of
  `spatialHessian` with Mathlib's second Fréchet derivative `iteratedFDeriv ℝ 2 φ` via Schwarz
  symmetry (`ContDiffAt.isSymmSndFDerivAt`).
- `contDiffAt_helmholtzWave`: Smoothness (`ContDiffAt ℝ 2`) of the spherical Helmholtz wave
  kernel $g_{\kappa}(\cdot, \mathbf{s})$ at every $\mathbf{r} \neq \mathbf{s}$.
- `spatialHessian_helmholtzWave_eq`, `freeSpaceGreen_eq_dyadicFormula`: Explicit closed-form
  near/far-field dyadic formula for $\nabla_{\mathbf{r}}\nabla_{\mathbf{r}}^{\mathrm{T}}
  g_{\kappa}(\mathbf{r}, \mathbf{s})$ and $\mathbf{G}(\mathbf{r}, \mathbf{s})$ at
  $\mathbf{r} \neq \mathbf{s}$.
- `continuousOn_freeSpaceGreen`, `continuousOn_freeSpaceGreen_prod`: Continuity of the free-space
  dyadic Green function away from $\mathbf{r} = \mathbf{s}$.
- `integrableOn_freeSpaceGreen_of_isCompact`, `memLp_two_freeSpaceGreen_of_isCompact`:
  Integrability and $L^2$ regularity of $\mathbf{G}(\mathbf{r}, \cdot)$ on any compact aperture
  $\mathcal{S}_{\mathrm{T}}$ with finite measure and $\mathbf{r} \notin \mathcal{S}_{\mathrm{T}}$.

## Source correspondence

- Section II-A, Eq. (3): analytic characterization of
  `spatialHessian` and `freeSpaceGreen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Papers.arxiv_2203_14264

/-! ### Identification of `secondDirDeriv` and `spatialHessian` with `iteratedFDeriv ℝ 2` -/

/-- For any $C^2$ scalar field $\varphi : \mathbb{R}^3 \to \mathbb{C}$ at $\mathbf{r}$, the
directional second derivative `secondDirDeriv φ r v` equals the second Fréchet derivative
`(fderiv ℝ (fderiv ℝ φ) r) v v`. -/
theorem secondDirDeriv_eq_fderiv {φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {r : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ r)
    (v : EuclideanSpace ℝ (Fin 3)) :
    secondDirDeriv φ r v = fderiv ℝ (fderiv ℝ φ) r v v := by
  have hev : ∀ᶠ x in nhds r, ContDiffAt ℝ 2 φ x := hφ.eventually (by simp)
  have hcont : Continuous fun t : ℝ ↦ r + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : r + (0 : ℝ) • v = r := by simp
  have hev_t : ∀ᶠ t in nhds (0 : ℝ), ContDiffAt ℝ 2 φ (r + t • v) :=
    (hcont.continuousAt.tendsto (x := 0)).eventually (by simpa [h0] using hev)
  have hev_deriv :
      ∀ᶠ t in nhds (0 : ℝ),
        deriv (fun u : ℝ ↦ φ (r + u • v)) t = fderiv ℝ φ (r + t • v) v := by
    filter_upwards [hev_t] with t ht
    have hdiff : DifferentiableAt ℝ φ (r + t • v) := ht.differentiableAt (by simp)
    have hline : HasDerivAt (fun u : ℝ ↦ r + u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add r
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hderiv_eq :
      secondDirDeriv φ r v = deriv (fun t : ℝ ↦ fderiv ℝ φ (r + t • v) v) 0 := by
    rw [secondDirDeriv_def]
    exact Filter.EventuallyEq.deriv_eq hev_deriv
  have hfderiv_cont : ContDiffAt ℝ 1 (fderiv ℝ φ) r :=
    hφ.fderiv_right (m := 1) le_rfl
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ φ) r :=
    hfderiv_cont.differentiableAt (by simp)
  have hline0 : HasDerivAt (fun t : ℝ ↦ r + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add r
  have hfderiv_at0 :
      HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) r) (r + (0 : ℝ) • v) := by
    simpa [h0] using hfderiv_diff.hasFDerivAt
  have hcomp1 :
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (r + t • v)) (fderiv ℝ (fderiv ℝ φ) r v) 0 :=
    hfderiv_at0.comp_hasDerivAt 0 hline0
  let evalV : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ v
  have hcomp2 :
      deriv (fun t : ℝ ↦ fderiv ℝ φ (r + t • v) v) 0 = fderiv ℝ (fderiv ℝ φ) r v v :=
    (evalV.hasFDerivAt.comp_hasDerivAt 0 hcomp1).deriv
  exact hderiv_eq.trans hcomp2

/-- For any $C^2$ scalar field $\varphi : \mathbb{R}^3 \to \mathbb{C}$ at $\mathbf{r}$,
`secondDirDeriv φ r v` equals `iteratedFDeriv ℝ 2 φ r ![v, v]`. -/
theorem secondDirDeriv_eq_iteratedFDeriv {φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {r : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ r)
    (v : EuclideanSpace ℝ (Fin 3)) :
    secondDirDeriv φ r v = iteratedFDeriv ℝ 2 φ r ![v, v] := by
  rw [secondDirDeriv_eq_fderiv hφ v, iteratedFDeriv_two_apply]
  rfl

/-- For any $C^2$ scalar field $\varphi : \mathbb{R}^3 \to \mathbb{C}$ at $\mathbf{r}$, the
spatial Hessian entry `spatialHessian φ r i j` equals the second Fréchet derivative evaluated on the
standard basis vectors $\mathbf{e}_i, \mathbf{e}_j$. -/
theorem spatialHessian_eq_fderiv {φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {r : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ r) (i j : Fin 3) :
    spatialHessian φ r i j =
      fderiv ℝ (fderiv ℝ φ) r (spatialBasisVec i) (spatialBasisVec j) := by
  have hsymm : IsSymmSndFDerivAt ℝ φ r := hφ.isSymmSndFDerivAt (by simp)
  let B := fderiv ℝ (fderiv ℝ φ) r
  let ei := spatialBasisVec i
  let ej := spatialBasisVec j
  have hB_symm : B ej ei = B ei ej := hsymm.eq ej ei
  rw [spatialHessian_apply, secondDirDeriv_eq_fderiv hφ (ei + ej),
    secondDirDeriv_eq_fderiv hφ (ei - ej)]
  change (4 : ℂ)⁻¹ * (B (ei + ej) (ei + ej) - B (ei - ej) (ei - ej)) = B ei ej
  simp only [map_add, map_sub, add_apply, sub_apply, hB_symm]
  ring

/-- For any $C^2$ scalar field $\varphi : \mathbb{R}^3 \to \mathbb{C}$ at $\mathbf{r}$,
`spatialHessian φ r i j` equals `iteratedFDeriv ℝ 2 φ r ![spatialBasisVec i, spatialBasisVec j]`.
-/
theorem spatialHessian_eq_iteratedFDeriv {φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {r : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ r) (i j : Fin 3) :
    spatialHessian φ r i j =
      iteratedFDeriv ℝ 2 φ r ![spatialBasisVec i, spatialBasisVec j] := by
  rw [spatialHessian_eq_fderiv hφ i j, iteratedFDeriv_two_apply]
  rfl

/-! ### Smoothness and Explicit Dyadic Formula for `helmholtzWave` and `freeSpaceGreen` -/

/-- Away from the singularity $\mathbf{r} = \mathbf{s}$, the spherical Helmholtz wave kernel
$g_{\kappa}(\cdot, \mathbf{s})$ is $C^2$ at $\mathbf{r}$. -/
theorem contDiffAt_helmholtzWave (κ : ℝ) {r s : EuclideanSpace ℝ (Fin 3)} (hrs : r ≠ s) :
    ContDiffAt ℝ 2 (fun x ↦ helmholtzWave κ x s) r := by
  let coordL (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    { toFun := fun x ↦ x i
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl
      cont := PiLp.continuous_apply 2 _ i }
  have hnormSq : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - s‖ ^ 2) r := by
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - s‖ ^ 2) =
          fun x ↦ ∑ i : Fin 3, (coordL i x - s i) ^ 2 := by
      ext x
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    rw [hfun]
    refine ContDiffAt.sum fun i _ ↦ ?_
    exact ((coordL i).contDiff.contDiffAt.sub contDiffAt_const).pow 2
  have hd_nz : ‖r - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrs)
  have hnz : ‖r - s‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_nz
  have hnorm : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - s‖) r := by
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - s‖) =
          fun x ↦ √(‖x - s‖ ^ 2) := by
      ext x
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hfun]
    exact hnormSq.sqrt hnz
  have hnormC : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x - s‖ : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r hnorm
  have hexp :
      ContDiffAt ℝ 2
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (Complex.I * (κ : ℂ) * (‖x - s‖ : ℂ))) r :=
    (Complex.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id))).contDiffAt.comp r hnormC
  have hnormC_nz : (‖r - s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_nz
  have hfun :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ helmholtzWave κ x s) =
        fun x ↦ Complex.exp (Complex.I * (κ : ℂ) * (‖x - s‖ : ℂ)) * (‖x - s‖ : ℂ)⁻¹ := by
    ext x
    simp [helmholtzWave_def, div_eq_mul_inv]
  rw [hfun]
  exact hexp.mul (hnormC.inv hnormC_nz)

private theorem norm_add_smul_sub_eq_sqrt (r s v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ‖r + t • v - s‖ =
      √(‖r - s‖ ^ 2 + 2 * t * ⟪r - s, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) := by
  have h1 : r + t • v - s = (r - s) + t • v := by abel
  rw [h1, ← Real.sqrt_sq (norm_nonneg ((r - s) + t • v)), norm_add_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  ring

private theorem hasDerivAt_helmholtzScalar (κ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)) / (y : ℂ))
      (((Complex.I * (κ : ℂ) * (z : ℂ) - 1) / (z : ℂ) ^ 2) *
        Complex.exp (Complex.I * (κ : ℂ) * (z : ℂ))) z := by
  have hy : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) z :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have harg :
      HasDerivAt (fun y : ℝ ↦ Complex.I * (κ : ℂ) * (y : ℂ)) (Complex.I * (κ : ℂ)) z := by
    simpa using hy.const_mul (Complex.I * (κ : ℂ))
  have hexp :
      HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)))
        (Complex.exp (Complex.I * (κ : ℂ) * (z : ℂ)) * (Complex.I * (κ : ℂ))) z := by
    simpa using harg.cexp
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  convert hexp.div hy hzc using 1
  field_simp [hzc]

private theorem hasDerivAt_helmholtzScalar_deriv (κ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt
      (fun y : ℝ ↦
        ((Complex.I * (κ : ℂ) * (y : ℂ) - 1) / (y : ℂ) ^ 2) *
          Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)))
      (((-(κ : ℂ) ^ 2 * (z : ℂ) ^ 2 - 2 * Complex.I * (κ : ℂ) * (z : ℂ) + 2) / (z : ℂ) ^ 3) *
        Complex.exp (Complex.I * (κ : ℂ) * (z : ℂ))) z := by
  have hy : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) z :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hnum :
      HasDerivAt (fun y : ℝ ↦ Complex.I * (κ : ℂ) * (y : ℂ) - 1) (Complex.I * (κ : ℂ)) z := by
    simpa using (hy.const_mul (Complex.I * (κ : ℂ))).sub_const 1
  have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (z : ℂ)) z := by
    convert hy.mul hy using 1
    · ext y; simp [sq]
    · ring
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hsq_nz : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hzc
  have hfrac :
      HasDerivAt (fun y : ℝ ↦ (Complex.I * (κ : ℂ) * (y : ℂ) - 1) / (y : ℂ) ^ 2)
        ((Complex.I * (κ : ℂ) * (z : ℂ) ^ 2 -
          (Complex.I * (κ : ℂ) * (z : ℂ) - 1) * (2 * (z : ℂ))) / ((z : ℂ) ^ 2) ^ 2) z :=
    hnum.div hsq hsq_nz
  have hexp :
      HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)))
        (Complex.exp (Complex.I * (κ : ℂ) * (z : ℂ)) * (Complex.I * (κ : ℂ))) z := by
    simpa using (hy.const_mul (Complex.I * (κ : ℂ))).cexp
  convert hfrac.mul hexp using 1
  field_simp [hzc]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem secondDirDeriv_helmholtzWave_eq (κ : ℝ) {r s : EuclideanSpace ℝ (Fin 3)}
    (hrs : r ≠ s) (v : EuclideanSpace ℝ (Fin 3)) :
    let u := r - s
    let d := ‖u‖
    let E := Complex.exp (Complex.I * (κ : ℂ) * (d : ℂ))
    secondDirDeriv (fun x ↦ helmholtzWave κ x s) r v =
      ((Complex.I * (κ : ℂ) * (d : ℂ) - 1) * E / (d : ℂ) ^ 3) * ((‖v‖ ^ 2 : ℝ) : ℂ) +
        ((-(κ : ℂ) ^ 2 * (d : ℂ) ^ 2 - 3 * Complex.I * (κ : ℂ) * (d : ℂ) + 3) * E /
          (d : ℂ) ^ 5) * ((⟪u, v⟫_ℝ : ℂ) ^ 2) := by
  dsimp only
  let u := r - s
  let d := ‖u‖
  let E := Complex.exp (Complex.I * (κ : ℂ) * (d : ℂ))
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hrs)
  have hd_ne : d ≠ 0 := hd_pos.ne'
  let q : ℝ → ℝ := fun t ↦ d ^ 2 + 2 * t * ⟪u, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2
  have hq_cont : Continuous q := by fun_prop
  have hq0 : q 0 = d ^ 2 := by simp [q]
  have hq_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < q t :=
    continuousAt_const.eventually_lt hq_cont.continuousAt
      (by rw [hq0]; exact sq_pos_of_ne_zero hd_ne)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * ⟪u, v⟫_ℝ + 2 * t * ‖v‖ ^ 2) t := by
    intro t
    have ht1 : HasDerivAt (fun x : ℝ ↦ d ^ 2 + 2 * x * ⟪u, v⟫_ℝ) (2 * ⟪u, v⟫_ℝ) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (2 * ⟪u, v⟫_ℝ) * x) (2 * ⟪u, v⟫_ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * ⟪u, v⟫_ℝ)
      have hadd := hlin.const_add (d ^ 2)
      refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ring)
    have ht2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * ‖v‖ ^ 2) (2 * t * ‖v‖ ^ 2) t := by
      have hsq := (hasDerivAt_id t).pow 2
      simpa [mul_assoc] using hsq.mul_const (‖v‖ ^ 2)
    convert ht1.add ht2 using 1
  let ρ : ℝ → ℝ := fun t ↦ √(q t)
  let ρ' : ℝ → ℝ := fun t ↦ (⟪u, v⟫_ℝ + t * ‖v‖ ^ 2) / ρ t
  have hρ_deriv_ev : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt ρ (ρ' t) t := by
    filter_upwards [hq_pos] with t ht
    have hsq := (hq_deriv t).sqrt ht.ne'
    have hval : (2 * ⟪u, v⟫_ℝ + 2 * t * ‖v‖ ^ 2) / (2 * √(q t)) = ρ' t := by
      simp only [ρ', ρ]
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      field_simp [h2]
    rwa [hval] at hsq
  let w₁ : ℝ → ℂ := fun z ↦
    ((Complex.I * (κ : ℂ) * (z : ℂ) - 1) / (z : ℂ) ^ 2) *
      Complex.exp (Complex.I * (κ : ℂ) * (z : ℂ))
  have hw_fun :
      (fun t : ℝ ↦ helmholtzWave κ (r + t • v) s) =
        fun t ↦ Complex.exp (Complex.I * (κ : ℂ) * (ρ t : ℂ)) / (ρ t : ℂ) := by
    ext t
    simp [helmholtzWave_def, ρ, q, norm_add_smul_sub_eq_sqrt, u, d]
  have hderiv_ev :
      ∀ᶠ t in nhds (0 : ℝ),
        deriv (fun τ : ℝ ↦ helmholtzWave κ (r + τ • v) s) t = (ρ' t : ℂ) * w₁ (ρ t) := by
    filter_upwards [hq_pos, hρ_deriv_ev] with t ht hρt
    have hρ_nz : ρ t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have houter := hasDerivAt_helmholtzScalar κ hρ_nz
    have hcomp := houter.scomp t hρt
    have hderiv := hcomp.deriv
    have hrew : ρ' t • (w₁ (ρ t)) = (ρ' t : ℂ) * w₁ (ρ t) := Complex.real_smul
    rw [hw_fun]
    exact hderiv.trans hrew
  have hρ0 : ρ 0 = d := by
    simp [ρ, hq0, Real.sqrt_sq hd_pos.le]
  have hρ'0 : ρ' 0 = ⟪u, v⟫_ℝ / d := by
    simp [ρ', hρ0]
  have hρ0_deriv : HasDerivAt ρ (ρ' 0) 0 := hρ_deriv_ev.self_of_nhds
  have hρ'0_deriv :
      HasDerivAt ρ' (‖v‖ ^ 2 / d - ⟪u, v⟫_ℝ ^ 2 / d ^ 3) 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ ⟪u, v⟫_ℝ + t * ‖v‖ ^ 2) (‖v‖ ^ 2) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (‖v‖ ^ 2)).const_add ⟪u, v⟫_ℝ
    have hdiv := hnum.div hρ0_deriv (by rw [hρ0]; exact hd_ne)
    convert hdiv using 1
    rw [hρ0, hρ'0]
    simp only [zero_mul, add_zero]
    field_simp [hd_ne]
  have hρ'0_c :
      HasDerivAt (fun t : ℝ ↦ (ρ' t : ℂ)) ((‖v‖ ^ 2 / d - ⟪u, v⟫_ℝ ^ 2 / d ^ 3 : ℝ) : ℂ) 0 := by
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hρ'0_deriv using 1 <;> rfl
  have hw₁_deriv :
      HasDerivAt (fun t : ℝ ↦ w₁ (ρ t))
        ((ρ' 0 : ℂ) *
          (((-(κ : ℂ) ^ 2 * (d : ℂ) ^ 2 - 2 * Complex.I * (κ : ℂ) * (d : ℂ) + 2) /
            (d : ℂ) ^ 3) * E)) 0 := by
    have hout := hasDerivAt_helmholtzScalar_deriv κ hd_ne
    have hout' :
        HasDerivAt w₁
          (((-(κ : ℂ) ^ 2 * (d : ℂ) ^ 2 - 2 * Complex.I * (κ : ℂ) * (d : ℂ) + 2) /
            (d : ℂ) ^ 3) * E) (ρ 0) := by
      rw [hρ0]
      exact hout
    have hcomp := hout'.scomp (0 : ℝ) hρ0_deriv
    rw [Complex.real_smul] at hcomp
    convert hcomp using 1
    rfl
  have hprod := hρ'0_c.mul hw₁_deriv
  have hsec :
      secondDirDeriv (fun x ↦ helmholtzWave κ x s) r v =
        (ρ' 0 : ℂ) *
          ((ρ' 0 : ℂ) *
            (((-(κ : ℂ) ^ 2 * (d : ℂ) ^ 2 - 2 * Complex.I * (κ : ℂ) * (d : ℂ) + 2) /
              (d : ℂ) ^ 3) * E)) +
          ((‖v‖ ^ 2 / d - ⟪u, v⟫_ℝ ^ 2 / d ^ 3 : ℝ) : ℂ) * w₁ (ρ 0) := by
    rw [secondDirDeriv_def]
    rw [Filter.EventuallyEq.deriv_eq hderiv_ev]
    convert hprod.deriv using 1
    ring
  rw [hsec, hρ0, hρ'0]
  have hdc : (‖r - s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
  dsimp only [w₁, E, d, u]
  push_cast
  field_simp [hdc]
  ring

private theorem norm_sq_add_sub_spatialBasisVec (i j : Fin 3) :
    ‖spatialBasisVec i + spatialBasisVec j‖ ^ 2 -
      ‖spatialBasisVec i - spatialBasisVec j‖ ^ 2 =
      if i = j then (4 : ℝ) else 0 := by
  have he (a : Fin 3) : ‖spatialBasisVec a‖ ^ 2 = 1 := by
    simp [spatialBasisVec_def, PiLp.norm_single]
  have hin (a b : Fin 3) : ⟪spatialBasisVec a, spatialBasisVec b⟫_ℝ = if a = b then 1 else 0 := by
    simp [spatialBasisVec_def, EuclideanSpace.inner_single_left]
  rw [norm_add_sq_real, norm_sub_sq_real, hin i j]
  split_ifs <;> ring

private theorem inner_add_sub_sq_spatialBasisVec (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    ⟪u, spatialBasisVec i + spatialBasisVec j⟫_ℝ ^ 2 -
      ⟪u, spatialBasisVec i - spatialBasisVec j⟫_ℝ ^ 2 =
      4 * (u i * u j) := by
  have hu (a : Fin 3) : ⟪u, spatialBasisVec a⟫_ℝ = u a := by
    simp [spatialBasisVec_def, EuclideanSpace.inner_single_right]
  rw [inner_add_right, inner_sub_right, hu i, hu j]
  ring

/-- Explicit closed-form spatial Hessian
$\nabla_{\mathbf{r}}\nabla_{\mathbf{r}}^{\mathrm{T}} g_{\kappa}(\mathbf{r}, \mathbf{s})$
away from $\mathbf{r} = \mathbf{s}$, valid for all wavenumbers $\kappa \in \mathbb{R}$. -/
theorem spatialHessian_helmholtzWave_eq (κ : ℝ) {r s : EuclideanSpace ℝ (Fin 3)}
    (hrs : r ≠ s) (i j : Fin 3) :
    let u := r - s
    let d := ‖u‖
    let E := Complex.exp (Complex.I * (κ : ℂ) * (d : ℂ))
    spatialHessian (fun x ↦ helmholtzWave κ x s) r i j =
      E * ((if i = j then (Complex.I * (κ : ℂ) * (d : ℂ) - 1) / (d : ℂ) ^ 3 else 0) +
        ((-(κ : ℂ) ^ 2 * (d : ℂ) ^ 2 - 3 * Complex.I * (κ : ℂ) * (d : ℂ) + 3) /
          (d : ℂ) ^ 5) * ((u i * u j : ℝ) : ℂ)) := by
  dsimp only
  rw [spatialHessian_apply, secondDirDeriv_helmholtzWave_eq κ hrs,
    secondDirDeriv_helmholtzWave_eq κ hrs]
  let u := r - s
  let d := ‖u‖
  let E := Complex.exp (Complex.I * (κ : ℂ) * (d : ℂ))
  have hnorm_diff :
      ((‖spatialBasisVec i + spatialBasisVec j‖ ^ 2 : ℝ) : ℂ) -
        ((‖spatialBasisVec i - spatialBasisVec j‖ ^ 2 : ℝ) : ℂ) =
        if i = j then (4 : ℂ) else 0 := by
    rw [← Complex.ofReal_sub, norm_sq_add_sub_spatialBasisVec i j]
    split_ifs <;> simp
  have hinner_diff :
      ((⟪u, spatialBasisVec i + spatialBasisVec j⟫_ℝ : ℂ) ^ 2) -
        ((⟪u, spatialBasisVec i - spatialBasisVec j⟫_ℝ : ℂ) ^ 2) =
        (4 : ℂ) * ((u i * u j : ℝ) : ℂ) := by
    have hsub := congrArg (fun x : ℝ ↦ (x : ℂ)) (inner_add_sub_sq_spatialBasisVec u i j)
    push_cast at hsub ⊢
    exact hsub
  change
    (4 : ℂ)⁻¹ *
      (((Complex.I * (κ : ℂ) * (d : ℂ) - 1) * E / (d : ℂ) ^ 3 *
          ((‖spatialBasisVec i + spatialBasisVec j‖ ^ 2 : ℝ) : ℂ) +
        (-(κ : ℂ) ^ 2 * (d : ℂ) ^ 2 - 3 * Complex.I * (κ : ℂ) * (d : ℂ) + 3) * E / (d : ℂ) ^ 5 *
          ((⟪u, spatialBasisVec i + spatialBasisVec j⟫_ℝ : ℂ) ^ 2)) -
       ((Complex.I * (κ : ℂ) * (d : ℂ) - 1) * E / (d : ℂ) ^ 3 *
          ((‖spatialBasisVec i - spatialBasisVec j‖ ^ 2 : ℝ) : ℂ) +
        (-(κ : ℂ) ^ 2 * (d : ℂ) ^ 2 - 3 * Complex.I * (κ : ℂ) * (d : ℂ) + 3) * E / (d : ℂ) ^ 5 *
          ((⟪u, spatialBasisVec i - spatialBasisVec j⟫_ℝ : ℂ) ^ 2))) = _
  have hrearrange :
      ∀ (A B x₁ x₂ y₁ y₂ : ℂ),
        (4 : ℂ)⁻¹ * ((A * x₁ + B * y₁) - (A * x₂ + B * y₂)) =
          (4 : ℂ)⁻¹ * (A * (x₁ - x₂) + B * (y₁ - y₂)) := fun _ _ _ _ _ _ ↦ by ring
  rw [hrearrange, hnorm_diff, hinner_diff]
  split_ifs <;> ring

/-- Explicit closed-form dyadic representation of `freeSpaceGreen` away from the singularity
$\mathbf{r} = \mathbf{s}$ for any nonzero wavenumber $\kappa \neq 0$:
$$\mathbf{G}(\mathbf{r}, \mathbf{s}) = \frac{\mathrm{j}\kappa Z_0}{4\pi}
\frac{e^{\mathrm{j}\kappa d}}{d}
\left[\left(1 + \frac{\mathrm{j}}{\kappa d} - \frac{1}{\kappa^2 d^2}\right)\mathbf{I}_3 +
\left(\frac{3}{\kappa^2 d^2} - \frac{3\mathrm{j}}{\kappa d} - 1\right)
\frac{(\mathbf{r}-\mathbf{s})(\mathbf{r}-\mathbf{s})^{\mathrm{T}}}{d^2}\right].$$ -/
theorem freeSpaceGreen_eq_dyadicFormula {κ : ℝ} (hκ : κ ≠ 0) (Z₀ : ℝ)
    {r s : EuclideanSpace ℝ (Fin 3)} (hrs : r ≠ s) (i j : Fin 3) :
    let u := r - s
    let d := ‖u‖
    let E := Complex.exp (Complex.I * (κ : ℂ) * (d : ℂ))
    freeSpaceGreen κ Z₀ r s i j =
      ((Complex.I * (κ : ℂ) * (Z₀ : ℂ)) / (4 * (Real.pi : ℂ))) * (E / (d : ℂ)) *
        ((if i = j then
            1 + Complex.I / ((κ : ℂ) * (d : ℂ)) - 1 / ((κ : ℂ) ^ 2 * (d : ℂ) ^ 2)
          else 0) +
          (-1 - 3 * Complex.I / ((κ : ℂ) * (d : ℂ)) + 3 / ((κ : ℂ) ^ 2 * (d : ℂ) ^ 2)) *
            ((u i * u j / d ^ 2 : ℝ) : ℂ)) := by
  dsimp only
  have hd_ne : ‖r - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrs)
  have hdc : (‖r - s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [freeSpaceGreen_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  rw [helmholtzWave_def, spatialHessian_helmholtzWave_eq κ hrs i j]
  push_cast
  split_ifs with hij
  · subst hij
    field_simp [hdc, hκc]
    ring
  · field_simp [hdc, hκc]
    ring

/-! ### Continuity, `IntegrableOn`, and `MemLp 2` away from $\mathbf{r} = \mathbf{s}$ -/

/-- Each entry $(\mathbf{r}, \mathbf{s}) \mapsto \mathbf{G}(\mathbf{r}, \mathbf{s})_{i,j}$ of
the free-space dyadic Green function is jointly continuous on the off-diagonal set
$\{(\mathbf{r}, \mathbf{s}) \mid \mathbf{r} \neq \mathbf{s}\}$. -/
theorem continuousOn_freeSpaceGreen_prod_apply (κ Z₀ : ℝ) (i j : Fin 3) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        freeSpaceGreen κ Z₀ p.1 p.2 i j)
      {p | p.1 ≠ p.2} := by
  let g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦
    let u := p.1 - p.2
    let d := ‖u‖
    let E := Complex.exp (Complex.I * (κ : ℂ) * (d : ℂ))
    ((Complex.I * (κ : ℂ) * (Z₀ : ℂ)) / (4 * (Real.pi : ℂ))) *
      ((E / (d : ℂ)) * (if i = j then 1 else 0) +
        ((κ : ℂ) ^ 2)⁻¹ * (E *
          ((if i = j then (Complex.I * (κ : ℂ) * (d : ℂ) - 1) / (d : ℂ) ^ 3 else 0) +
            ((-(κ : ℂ) ^ 2 * (d : ℂ) ^ 2 - 3 * Complex.I * (κ : ℂ) * (d : ℂ) + 3) /
              (d : ℂ) ^ 5) * ((u i * u j : ℝ) : ℂ))))
  have hg_cont : ContinuousOn g {p | p.1 ≠ p.2} := by
    have hd_cont :
        Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          (‖p.1 - p.2‖ : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm)
    have hE_cont :
        Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (Complex.I * (κ : ℂ) * (‖p.1 - p.2‖ : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul hd_cont)
    have hdnz :
        ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | p.1 ≠ p.2},
          (‖p.1 - p.2‖ : ℂ) ≠ 0 := by
      intro p hp
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))
    have hu_cont :
        Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          (((p.1 - p.2) i * (p.1 - p.2) j : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ i |>.comp (continuous_fst.sub continuous_snd)).mul
          (PiLp.continuous_apply 2 _ j |>.comp (continuous_fst.sub continuous_snd)))
    refine continuousOn_const.mul ?_
    refine ContinuousOn.add ?_ ?_
    · exact (hE_cont.continuousOn.div hd_cont.continuousOn hdnz).mul continuousOn_const
    · refine continuousOn_const.mul (hE_cont.continuousOn.mul (ContinuousOn.add ?_ ?_))
      · by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          exact ((continuousOn_const.mul hd_cont.continuousOn).sub continuousOn_const).div
            ((hd_cont.pow 3).continuousOn) fun p hp ↦ pow_ne_zero 3 (hdnz p hp)
        · simp only [hij, ↓reduceIte]
          exact continuousOn_const
      · refine ContinuousOn.mul ?_ hu_cont.continuousOn
        refine ContinuousOn.div ?_ ((hd_cont.pow 5).continuousOn)
          fun p hp ↦ pow_ne_zero 5 (hdnz p hp)
        exact (((continuousOn_const.mul (hd_cont.pow 2).continuousOn).sub
          (continuousOn_const.mul hd_cont.continuousOn)).add continuousOn_const)
  refine hg_cont.congr fun p hp ↦ ?_
  rw [freeSpaceGreen_def]
  simp only [g, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  rw [helmholtzWave_def, spatialHessian_helmholtzWave_eq κ hp i j]

/-- The free-space dyadic Green tensor $(\mathbf{r}, \mathbf{s}) \mapsto \mathbf{G}(\mathbf{r},
\mathbf{s})$ is jointly continuous on $\{(\mathbf{r}, \mathbf{s}) \mid \mathbf{r} \neq
\mathbf{s}\}$. -/
theorem continuousOn_freeSpaceGreen_prod (κ Z₀ : ℝ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        freeSpaceGreen κ Z₀ p.1 p.2)
      {p | p.1 ≠ p.2} := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  exact continuousOn_freeSpaceGreen_prod_apply κ Z₀ i j

/-- For any fixed receiver position $\mathbf{r} \in \mathbb{R}^3$, the free-space dyadic Green
tensor $\mathbf{s} \mapsto \mathbf{G}(\mathbf{r}, \mathbf{s})$ is continuous on $\{\mathbf{s}
\mid \mathbf{s} \neq \mathbf{r}\}$. -/
theorem continuousOn_freeSpaceGreen (κ Z₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (fun s ↦ freeSpaceGreen κ Z₀ r s) {s | s ≠ r} := by
  have hcomp :
      (fun s : EuclideanSpace ℝ (Fin 3) ↦ freeSpaceGreen κ Z₀ r s) =
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          freeSpaceGreen κ Z₀ p.1 p.2) ∘ (fun s ↦ (r, s)) :=
    rfl
  rw [hcomp]
  refine (continuousOn_freeSpaceGreen_prod κ Z₀).comp
    (continuous_const.prodMk continuous_id).continuousOn ?_
  intro s hs
  exact Ne.symm hs

/-- For any compact transmit aperture $\mathcal{S}_{\mathrm{T}}$ disjoint from receiver position
$\mathbf{r}$, the free-space dyadic Green tensor $\mathbf{s} \mapsto \mathbf{G}(\mathbf{r},
\mathbf{s})$ is continuous on $\mathcal{S}_{\mathrm{T}}$. -/
theorem continuousOn_freeSpaceGreen_of_notMem (κ Z₀ : ℝ) {r : EuclideanSpace ℝ (Fin 3)}
    {S_T : Set (EuclideanSpace ℝ (Fin 3))} (hr : r ∉ S_T) :
    ContinuousOn (fun s ↦ freeSpaceGreen κ Z₀ r s) S_T :=
  (continuousOn_freeSpaceGreen κ Z₀ r).mono fun _ hs hEq ↦ hr (hEq ▸ hs)

/-- Each entry of $\mathbf{G}(\mathbf{r}, \cdot)$ is `IntegrableOn` any compact aperture
$\mathcal{S}_{\mathrm{T}}$ disjoint from $\mathbf{r}$ under any locally finite measure $\mu$. -/
theorem integrableOn_freeSpaceGreen_entrywise_of_isCompact (κ Z₀ : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsLocallyFiniteMeasure μ]
    {r : EuclideanSpace ℝ (Fin 3)} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact S_T) (hr : r ∉ S_T) (i j : Fin 3) :
    IntegrableOn (fun s ↦ freeSpaceGreen κ Z₀ r s i j) S_T μ :=
  ((continuousOn_pi.mp ((continuousOn_pi.mp (continuousOn_freeSpaceGreen_of_notMem κ Z₀ hr)) i))
    j).integrableOn_compact hK

/-- The free-space dyadic Green tensor $\mathbf{G}(\mathbf{r}, \cdot)$ belongs to
$L^2(\mathcal{S}_{\mathrm{T}}, \mu)$ on any compact aperture $\mathcal{S}_{\mathrm{T}}$ of
finite measure disjoint from $\mathbf{r}$. -/
theorem memLp_two_freeSpaceGreen_of_isCompact (κ Z₀ : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {r : EuclideanSpace ℝ (Fin 3)}
    {S_T : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact S_T) (hμ : μ S_T ≠ ⊤)
    (hr : r ∉ S_T) :
    MemLp (fun s ↦ freeSpaceGreen κ Z₀ r s) 2 (μ.restrict S_T) :=
  memLp_two_of_isCompact_continuousOn hK hμ (continuousOn_freeSpaceGreen_of_notMem κ Z₀ hr)

/-- The free-space dyadic Green tensor $\mathbf{G}(\mathbf{r}, \cdot)$ is `IntegrableOn` any
compact aperture $\mathcal{S}_{\mathrm{T}}$ disjoint from $\mathbf{r}$ under any locally finite
measure $\mu$. -/
theorem integrableOn_freeSpaceGreen_of_isCompact (κ Z₀ : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsLocallyFiniteMeasure μ]
    {r : EuclideanSpace ℝ (Fin 3)} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact S_T) (hr : r ∉ S_T) :
    IntegrableOn (fun s ↦ freeSpaceGreen κ Z₀ r s) S_T μ := by
  have : IsFiniteMeasure (μ.restrict S_T) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  exact (memLp_two_freeSpaceGreen_of_isCompact κ Z₀ hK hK.measure_lt_top.ne hr).integrable
    (by norm_num)

/-- On a compact finite-measure aperture $\mathcal{S}_{\mathrm{T}}$ disjoint from every receiver
$\mathbf{r}_k$, the effective channel $\mathbf{G}_k(\mathbf{s}) \bm{\theta}_j(\mathbf{s})$ is
`IntegrableOn` $\mathcal{S}_{\mathrm{T}}$ for any $L^2(\mathcal{S}_{\mathrm{T}}, \mu)$ pattern
$\bm{\theta}_j$. -/
theorem integrableOn_freeSpaceGreen_matVecMul_of_isCompact (κ Z₀ : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {r : EuclideanSpace ℝ (Fin 3)}
    {S_T : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact S_T) (hμ : μ S_T ≠ ⊤)
    (hr : r ∉ S_T) {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_j 2 (μ.restrict S_T)) :
    IntegrableOn (fun s ↦ matVecMul (freeSpaceGreen κ Z₀ r s) (θ_j s)) S_T μ :=
  integrableOn_matVecMul_of_memLp_two (memLp_two_freeSpaceGreen_of_isCompact κ Z₀ hK hμ hr) hθ

end Papers.arxiv_2203_14264

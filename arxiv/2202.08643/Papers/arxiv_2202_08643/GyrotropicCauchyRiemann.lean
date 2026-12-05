module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
public import PaperLib.Geometry.Symplectic.LinearCauchyRiemann
public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.GyrotropicMaxwell
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2202_08643.CoordCalculus
import Papers.arxiv_2202_08643.GyrotropicElasticity
import Papers.arxiv_2202_08643.PlanarWinding

/-!
# Gyrotropic Cauchy--Riemann Reduction, One-Way Circulation, and Appendix B Finite Differences

Formalization of Section VII (lines 801--854, `One-way propagation and the refractive index`)
and Appendix B (lines 1304--1409, `Finite difference calculation of interface states`) of
S. A. R. Horsley, *Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`),
under standard Lean axioms.

## Main declarations

* Critical point at $k = 0$ ($\theta = \pi$): `gyrotropicStereographicK_pi`,
  `tendsto_gyrotropicStereographicK_pi`, `gyrotropicMaxwellSymbol_zero_charpoly`,
  `gyrotropicMaxwellSymbol_zero_eigenvectors`, `gyrotropicCriticalPoint_connection_chern`.
* Gyrotropic TM Maxwell projection and Cauchy--Riemann bridge: `gyrotropicHGradEq`,
  `gyrotropicHGradEq_of_maxwellTM`, `cross_eZ3_ePlus3`, `cross_eZ3_eMinus3`,
  `dotProduct_ePlus3_cross_eZ3`, `dotProduct_eMinus3_cross_eZ3`,
  `gyrotropicHGradEq_dot_ePlus3`, `gyrotropicHGradEq_dot_eMinus3`,
  `gyrotropicHGradEq_cauchyRiemann`, `wirtingerDz_eq_zero_iff_antiholomorphicAt`,
  `dbarAt_conj_eq_zero_iff_wirtingerDz`, `gyrotropicHGradEq_holomorphic_at_pos`,
  `gyrotropicHGradEq_antiholomorphic_at_neg`,
  `gyrotropic_cauchyRiemann_variable_swap_counterexample`.
* Angular-momentum series and winding circulation: `taylor_polar_term_eq`,
  `hasSum_taylor_polar_iff`, `tsum_taylor_polar_eq`, `angular_momentum_phase_velocity`,
  `windingNumber_monomial_circle`, `bivariate_monomial_polar_eq`, `tsum_bivariate_polar_eq`,
  `windingNumber_conj_unitCircle`.
* Appendix B PDE and finite-difference discretization: `gyrotropicPermittivity2D`,
  `gyrotropicPermittivity2DInv`, `gyrotropicPermittivity2D_mul_inv`,
  `gyrotropicPermittivity2DInv_mul`, `grad2DC`, `div2DC`, `curl2DC`,
  `gyrotropic_helmholtz_div_curl_eq`, `curl2DC_gyrotropic_grad_eq`, `fdDiffFwd1D`, `fdDiffBwd1D`,
  `fdDxf`, `fdDxb`, `fdDyf`, `fdDyb`, `fdHelmholtzH1`, `fdHelmholtzH2`, `fdHelmholtzH3`,
  `fdGyrotropicHelmholtz`, `fdGyrotropicHelmholtz_flux_eq`,
  `fdGyrotropicHelmholtz_interior_stencil`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`):
* Section VII (, lines 801--854): ,
  , , ,
  , and bivariate power series at line 850.
* Appendix B (lines 1304--1409): Eqs. (1308), (1312),  (line 1316), and the
  Kronecker finite-difference Helmholtz operator (lines 1384--1400).

## Formalization Notes

At line 834, the source text swaps $\mathcal{Z} = x + i y$ and $\mathcal{Z}^\star = x - i y$,
claiming that  is satisfied by analytic functions of
$\mathcal{Z}^\star$ when $\lambda = \alpha$ and of $\mathcal{Z}$ when $\lambda = -\alpha$.
In fact `wirtingerDbar` ($\lambda = \alpha$) holds for functions holomorphic in $\mathcal{Z}$,
whereas `wirtingerDz` ($\lambda = -\alpha$) holds for functions holomorphic in $\mathcal{Z}^\star$;
`gyrotropic_cauchyRiemann_variable_swap_counterexample` exhibits explicit counterexamples.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Electromagnetism Filter Matrix MeasureTheory Topology
open scoped ContDiff Matrix Kronecker

/-! ### 1. Gyrotropic Berry Critical Point at `k = 0` (`θ = π`) and `λ = ±α` -/

/-- At the South pole $\theta = \pi$ of the stereographic sphere, the wavevector
`gyrotropicStereographicK Real.pi φ` vanishes ($k = 0$). -/
theorem gyrotropicStereographicK_pi (φ : ℝ) : gyrotropicStereographicK Real.pi φ = 0 := by
  rw [gyrotropicStereographicK_def, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  refine funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)

/-- Stereographic projection converges to $k = 0$ as $\theta \to \pi$. -/
theorem tendsto_gyrotropicStereographicK_pi (φ : ℝ) :
    Tendsto (fun θ ↦ gyrotropicStereographicK θ φ) (𝓝 Real.pi) (𝓝 0) := by
  have hcot : Tendsto (fun θ : ℝ ↦ Real.cot (θ / 2)) (𝓝 Real.pi) (𝓝 0) := by
    have hcont : ContinuousAt (fun θ : ℝ ↦ Real.cos (θ / 2) / Real.sin (θ / 2)) Real.pi :=
      (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt.div
        (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt
        (by simp)
    have hlim : Tendsto (fun θ : ℝ ↦ Real.cos (θ / 2) / Real.sin (θ / 2)) (𝓝 Real.pi)
        (𝓝 (Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2))) := hcont.tendsto
    simp only [Real.cos_pi_div_two, zero_div] at hlim
    refine hlim.congr (fun θ ↦ (Real.cot_eq_cos_div_sin (θ / 2)).symm)
  have h0 : Tendsto (fun θ : ℝ ↦ Real.cot (θ / 2) * Real.cos φ) (𝓝 Real.pi) (𝓝 0) := by
    simpa using hcot.mul_const (Real.cos φ)
  have h1 : Tendsto (fun θ : ℝ ↦ Real.cot (θ / 2) * Real.sin φ) (𝓝 Real.pi) (𝓝 0) := by
    simpa using hcot.mul_const (Real.sin φ)
  rw [show (0 : Vec2R) = ![0, 0] from funext fun i ↦ by fin_cases i <;> rfl]
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  fin_cases i
  · simpa [gyrotropicStereographicK_def] using h0
  · simpa [gyrotropicStereographicK_def] using h1

/-- At the Berry critical point $k = 0$, `gyrotropicMaxwellSymbol α 0 0` has characteristic
polynomial $\lambda(\lambda^2 - \alpha^2)$, with roots $\lambda \in \{0, \alpha, -\alpha\}$. -/
theorem gyrotropicMaxwellSymbol_zero_charpoly (α : ℝ) (lam : ℂ) :
    (lam • (1 : Mat3C) - gyrotropicMaxwellSymbol α 0 0).det =
      lam * (lam ^ 2 - (α : ℂ) ^ 2) := by
  simpa using gyrotropicMaxwellSymbol_charpoly α 0 0 lam

/-- At $k = 0$, the circular basis vectors $e_\mp$ and $e_z$ are exact eigenvectors of
`gyrotropicMaxwellSymbol α 0 0` with eigenvalues $\pm\alpha$ and $0$. -/
theorem gyrotropicMaxwellSymbol_zero_eigenvectors (α : ℝ) :
    gyrotropicMaxwellSymbol α 0 0 *ᵥ eMinus3 = (α : ℂ) • eMinus3 ∧
      gyrotropicMaxwellSymbol α 0 0 *ᵥ ePlus3 = -(α : ℂ) • ePlus3 ∧
      gyrotropicMaxwellSymbol α 0 0 *ᵥ eZ3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [gyrotropicMaxwellSymbol_def, eMinus3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf; simp [Complex.I_sq]
    · simp [gyrotropicMaxwellSymbol_def, eMinus3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf
    · simp [gyrotropicMaxwellSymbol_def, eMinus3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i
    · simp [gyrotropicMaxwellSymbol_def, ePlus3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf; simp [Complex.I_sq]
    · simp [gyrotropicMaxwellSymbol_def, ePlus3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf
    · simp [gyrotropicMaxwellSymbol_def, ePlus3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      simp [gyrotropicMaxwellSymbol_def, eZ3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Critical-point connection and Chern number link (`eq:connection_gyrotropic`,
`eq:chern_gyrotropy`): as $\theta \to \pi^-$ ($k \to 0$), the repaired azimuthal Berry connection
`gyrotropicAzimuthalConnection_repaired` approaches $-\mathrm{sign}(\alpha)$, and integrating its
value at $\theta = \pi$ gives the Chern number `gyrotropicLowerBand_chern_integral`. -/
theorem gyrotropicCriticalPoint_connection_chern {α : ℝ} (hα : α ≠ 0) (φ : ℝ) :
    Tendsto
        (fun θ : ℝ ↦
          abelianBerryConnection (fun p : Vec2R ↦ gyrotropicStateMinusSphere α (p 0) (p 1))
            1 ![θ, φ])
        (𝓝[<] Real.pi) (𝓝 (-(realSign α : ℂ))) ∧
      -(2 * Real.pi)⁻¹ *
          (∫ _φ in (0 : ℝ)..(2 * Real.pi),
            -(α / Real.sqrt (Real.cot (Real.pi / 2) ^ 2 + α ^ 2))) =
        (2 * Real.pi)⁻¹ *
          (∫ _φ in (0 : ℝ)..(2 * Real.pi),
            ∫ k in Set.Ioi (0 : ℝ), α * k / (k ^ 2 + α ^ 2) ^ (3 / 2 : ℝ)) ∧
      (2 * Real.pi)⁻¹ *
          (∫ _φ in (0 : ℝ)..(2 * Real.pi),
            ∫ k in Set.Ioi (0 : ℝ), α * k / (k ^ 2 + α ^ 2) ^ (3 / 2 : ℝ)) =
        realSign α := by
  have hsqrt_abs : Real.sqrt (Real.cot (Real.pi / 2) ^ 2 + α ^ 2) = |α| := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq_eq_abs]
  have hdiv_sign : α / |α| = realSign α := by
    rcases lt_or_gt_of_ne hα with h | h
    · rw [abs_of_neg h, div_neg_eq_neg_div, div_self h.ne, realSign_of_neg h]
    · rw [abs_of_pos h, div_self h.ne', realSign_of_pos h]
  have hlim_fn :
      Tendsto (fun θ : ℝ ↦ -((α / Real.sqrt (Real.cot (θ / 2) ^ 2 + α ^ 2) : ℝ) : ℂ))
        (𝓝 Real.pi) (𝓝 (-(realSign α : ℂ))) := by
    have hcot_cont : ContinuousAt (fun θ : ℝ ↦ Real.cot (θ / 2)) Real.pi := by
      have h : ContinuousAt (fun θ : ℝ ↦ Real.cos (θ / 2) / Real.sin (θ / 2)) Real.pi :=
        (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt.div
          (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt
          (by simp)
      exact h.congr (Eventually.of_forall fun θ ↦ (Real.cot_eq_cos_div_sin (θ / 2)).symm)
    have hrad_cont : ContinuousAt
        (fun θ : ℝ ↦ -((α / Real.sqrt (Real.cot (θ / 2) ^ 2 + α ^ 2) : ℝ) : ℂ)) Real.pi := by
      have hden_ne : Real.sqrt (Real.cot (Real.pi / 2) ^ 2 + α ^ 2) ≠ 0 := by
        rw [hsqrt_abs]; exact abs_ne_zero.mpr hα
      exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div ((hcot_cont.pow 2).add continuousAt_const).sqrt hden_ne) |>.neg
    simpa only [hsqrt_abs, hdiv_sign] using hrad_cont.tendsto
  have hev : (fun θ : ℝ ↦
        abelianBerryConnection (fun p : Vec2R ↦ gyrotropicStateMinusSphere α (p 0) (p 1))
          1 ![θ, φ]) =ᶠ[𝓝[<] Real.pi]
      fun θ : ℝ ↦ -((α / Real.sqrt (Real.cot (θ / 2) ^ 2 + α ^ 2) : ℝ) : ℂ) := by
    have hmem : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[<] Real.pi := Ioo_mem_nhdsLT Real.pi_pos
    filter_upwards [hmem] with θ hθ
    exact gyrotropicAzimuthalConnection_repaired α hθ.1 hθ.2 φ
  have hint :
      -(2 * Real.pi)⁻¹ *
          (∫ _φ in (0 : ℝ)..(2 * Real.pi),
            -(α / Real.sqrt (Real.cot (Real.pi / 2) ^ 2 + α ^ 2))) =
        realSign α := by
    rw [hsqrt_abs, hdiv_sign, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  refine ⟨(hlim_fn.mono_left nhdsWithin_le_nhds).congr' hev.symm, ?_,
    gyrotropicLowerBand_chern_integral hα⟩
  rw [hint, gyrotropicLowerBand_chern_integral hα]

/-! ### 2. Gyrotropic TM Maxwell Gradient Equation and `e_±` Projections -/

/-- Gyrotropic TM Maxwell magnetic-field gradient equation (`eq:Hfield_Maxwell`, line 820):
$\nabla h(x) = -i k_0 (\lambda e_z \times E(x) - i \alpha E(x))$. -/
def gyrotropicHGradEq (k₀ lam α : ℂ) (h : Vec2R → ℂ) (E : Vec2R → Vec3C) (x : Vec2R) : Prop :=
  ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
    (-Complex.I * k₀) • (lam • (eZ3 ⨯₃ E x) - (Complex.I * α) • E x)

lemma gyrotropicHGradEq_def (k₀ lam α : ℂ) (h : Vec2R → ℂ) (E : Vec2R → Vec3C) (x : Vec2R) :
    gyrotropicHGradEq k₀ lam α h E x ↔
      ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
        (-Complex.I * k₀) • (lam • (eZ3 ⨯₃ E x) - (Complex.I * α) • E x) := by rfl

@[simp, grind =]
lemma gyrotropicHGradEq_iff (k₀ lam α : ℂ) (h : Vec2R → ℂ) (E : Vec2R → Vec3C) (x : Vec2R) :
    gyrotropicHGradEq k₀ lam α h E x ↔
      ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
        (-Complex.I * k₀) • (lam • (eZ3 ⨯₃ E x) - (Complex.I * α) • E x) := by rfl

private lemma fin3_funext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext fun i ↦ by fin_cases i <;> assumption

/-- Derivation of `gyrotropicHGradEq` from the TM Maxwell curl equation (`eq:maxwell-tm`)
$i \nabla h \times e_z = k_0 (\lambda E + i \alpha e_z \times E)$ when $E_z = 0$. -/
theorem gyrotropicHGradEq_of_maxwellTM {k₀ lam α : ℂ} {h : Vec2R → ℂ} {E : Vec2R → Vec3C}
    {x : Vec2R} (hEz : E x 2 = 0)
    (hTM : Complex.I • (![coordDeriv 0 h x, coordDeriv 1 h x, 0] ⨯₃ eZ3) =
      k₀ • (lam • E x + (Complex.I * α) • (eZ3 ⨯₃ E x))) :
    gyrotropicHGradEq k₀ lam α h E x := by
  rw [gyrotropicHGradEq_iff]
  have hcross := congrArg ((-Complex.I) • (eZ3 ⨯₃ ·)) hTM
  refine fin3_funext ?_ ?_ ?_
  · have hc := congrFun hcross 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cross_apply, eZ3_zero,
      eZ3_one, eZ3_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc ⊢
    ring_nf at hc ⊢
    simp only [Complex.I_sq] at hc ⊢
    linear_combination hc
  · have hc := congrFun hcross 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cross_apply, eZ3_zero,
      eZ3_one, eZ3_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc ⊢
    ring_nf at hc ⊢
    simp only [Complex.I_sq] at hc ⊢
    linear_combination hc
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cross_apply, eZ3_zero, eZ3_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hEz]
    ring

/-- Circular basis cross-product identity $e_z \times e_+ = -i e_+$ (line 822). -/
theorem cross_eZ3_ePlus3 : eZ3 ⨯₃ ePlus3 = -Complex.I • ePlus3 := by
  refine fin3_funext ?_ ?_ ?_ <;> simp [cross_apply, eZ3_def, ePlus3_def]
  ring_nf; rw [Complex.I_sq]; ring

/-- Circular basis cross-product identity $e_z \times e_- = +i e_-$ (line 822). -/
theorem cross_eZ3_eMinus3 : eZ3 ⨯₃ eMinus3 = Complex.I • eMinus3 := by
  refine fin3_funext ?_ ?_ ?_ <;> simp [cross_apply, eZ3_def, eMinus3_def]
  ring_nf; rw [Complex.I_sq]; ring

/-- Triple-product identity $e_+ \cdot (e_z \times v) = i (e_+ \cdot v)$ for the bilinear dot
product on $\mathbb{C}^3$. -/
theorem dotProduct_ePlus3_cross_eZ3 (v : Vec3C) :
    ePlus3 ⬝ᵥ (eZ3 ⨯₃ v) = Complex.I * (ePlus3 ⬝ᵥ v) := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, eZ3_def, ePlus3_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring_nf; simp [Complex.I_sq]

/-- Triple-product identity $e_- \cdot (e_z \times v) = -i (e_- \cdot v)$ for the bilinear dot
product on $\mathbb{C}^3$. -/
theorem dotProduct_eMinus3_cross_eZ3 (v : Vec3C) :
    eMinus3 ⬝ᵥ (eZ3 ⨯₃ v) = -Complex.I * (eMinus3 ⬝ᵥ v) := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, eZ3_def, eMinus3_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring_nf; simp [Complex.I_sq]

/-- Inner product of $e_+$ with the planar gradient $\nabla h$ equals
$\frac{1}{\sqrt{2}}(\partial_x h + i\partial_y h)$ (`eq:h1`). -/
theorem dotProduct_ePlus3_gradH (h : Vec2R → ℂ) (x : Vec2R) :
    ePlus3 ⬝ᵥ ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * wirtingerDbar h x := by
  simp only [dotProduct, Fin.sum_univ_three, ePlus3_def, wirtingerDbar_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Inner product of $e_-$ with the planar gradient $\nabla h$ equals
$\frac{1}{\sqrt{2}}(\partial_x h - i\partial_y h)$ (`eq:h2`). -/
theorem dotProduct_eMinus3_gradH (h : Vec2R → ℂ) (x : Vec2R) :
    eMinus3 ⬝ᵥ ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * wirtingerDz h x := by
  simp only [dotProduct, Fin.sum_univ_three, eMinus3_def, wirtingerDz_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Projection of `gyrotropicHGradEq` onto $e_+$ (`eq:h1`, line 824):
$\frac{1}{\sqrt{2}}(\partial_x h + i\partial_y h) = k_0 (\lambda - \alpha) (e_+ \cdot E)$. -/
theorem gyrotropicHGradEq_dot_ePlus3 {k₀ lam α : ℂ} {h : Vec2R → ℂ} {E : Vec2R → Vec3C}
    {x : Vec2R} (hEq : gyrotropicHGradEq k₀ lam α h E x) :
    ePlus3 ⬝ᵥ ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * wirtingerDbar h x ∧
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * wirtingerDbar h x = k₀ * (lam - α) * (ePlus3 ⬝ᵥ E x) := by
  refine ⟨dotProduct_ePlus3_gradH h x, ?_⟩
  rw [← dotProduct_ePlus3_gradH h x, (gyrotropicHGradEq_iff ..).mp hEq, dotProduct_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_ePlus3_cross_eZ3, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]; ring

/-- Projection of `gyrotropicHGradEq` onto $e_-$ (`eq:h2`, line 828):
$\frac{1}{\sqrt{2}}(\partial_x h - i\partial_y h) = -k_0 (\lambda + \alpha) (e_- \cdot E)$. -/
theorem gyrotropicHGradEq_dot_eMinus3 {k₀ lam α : ℂ} {h : Vec2R → ℂ} {E : Vec2R → Vec3C}
    {x : Vec2R} (hEq : gyrotropicHGradEq k₀ lam α h E x) :
    eMinus3 ⬝ᵥ ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * wirtingerDz h x ∧
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * wirtingerDz h x = -k₀ * (lam + α) * (eMinus3 ⬝ᵥ E x) := by
  refine ⟨dotProduct_eMinus3_gradH h x, ?_⟩
  rw [← dotProduct_eMinus3_gradH h x, (gyrotropicHGradEq_iff ..).mp hEq, dotProduct_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_eMinus3_cross_eZ3, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]; ring

/-- Cauchy--Riemann equations at the critical parameter points (`eq:cauchy-riemann`, line 832):
$\lambda = \alpha \implies \partial_x h + i\partial_y h = 0$ and
$\lambda = -\alpha \implies \partial_x h - i\partial_y h = 0$. -/
theorem gyrotropicHGradEq_cauchyRiemann {k₀ α : ℂ} {h : Vec2R → ℂ} {E : Vec2R → Vec3C}
    {x : Vec2R} :
    (gyrotropicHGradEq k₀ α α h E x → wirtingerDbar h x = 0) ∧
      (gyrotropicHGradEq k₀ (-α) α h E x → wirtingerDz h x = 0) := by
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · have hproj := (gyrotropicHGradEq_dot_ePlus3 hEq).2
    rw [sub_self, mul_zero, zero_mul] at hproj
    exact (mul_eq_zero.mp hproj).resolve_left hrt2
  · have hproj := (gyrotropicHGradEq_dot_eMinus3 hEq).2
    rw [neg_add_cancel, mul_zero, zero_mul] at hproj
    exact (mul_eq_zero.mp hproj).resolve_left hrt2

/-! ### 3. Holomorphy Bridge (`TauCeti.dbarAt`) and Line-834 Swap Erratum -/

private def conjPlanarCLM : Vec2R →L[ℝ] Vec2R :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight (stdBasis 0) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (stdBasis 1)

private lemma conjPlanarCLM_apply (p : Vec2R) : conjPlanarCLM p = ![p 0, -(p 1)] := by
  ext i; fin_cases i <;> simp [conjPlanarCLM, stdBasis_apply]

private lemma planarComplexEquiv_conjPlanarCLM (p : Vec2R) :
    planarComplexEquiv (conjPlanarCLM p) = starRingEnd ℂ (planarComplexEquiv p) := by
  rw [conjPlanarCLM_apply, planarComplexEquiv_apply, planarComplexEquiv_apply]
  simp

private lemma wirtingerDbar_comp_conjPlanarCLM {h : Vec2R → ℂ} {x : Vec2R}
    (hh : DifferentiableAt ℝ h x) :
    wirtingerDbar (fun p ↦ h (conjPlanarCLM p)) (conjPlanarCLM x) = wirtingerDz h x ∧
      DifferentiableAt ℝ (fun p ↦ h (conjPlanarCLM p)) (conjPlanarCLM x) := by
  have hcc : conjPlanarCLM (conjPlanarCLM x) = x := by
    ext i; fin_cases i <;> simp [conjPlanarCLM_apply]
  have hh' : DifferentiableAt ℝ h (conjPlanarCLM (conjPlanarCLM x)) := by rwa [hcc]
  have hcomp := hh'.hasFDerivAt.comp (conjPlanarCLM x) conjPlanarCLM.hasFDerivAt
  have hb0 : conjPlanarCLM (stdBasis (0 : Fin 2)) = stdBasis (0 : Fin 2) := by
    ext i; fin_cases i <;> simp [conjPlanarCLM_apply, stdBasis_apply]
  have hb1 : conjPlanarCLM (stdBasis (1 : Fin 2)) = -stdBasis (1 : Fin 2) := by
    ext i; fin_cases i <;> simp [conjPlanarCLM_apply, stdBasis_apply]
  have hfun : (fun p ↦ h (conjPlanarCLM p)) = h ∘ conjPlanarCLM := rfl
  have hd0 : coordDeriv 0 (fun p ↦ h (conjPlanarCLM p)) (conjPlanarCLM x) = coordDeriv 0 h x := by
    rw [hfun, coordDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, hb0, hcc,
      coordDeriv_apply]
  have hd1 : coordDeriv 1 (fun p ↦ h (conjPlanarCLM p)) (conjPlanarCLM x) = -coordDeriv 1 h x := by
    rw [hfun, coordDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, hb1, hcc, map_neg,
      coordDeriv_apply]
  refine ⟨?_, hcomp.differentiableAt⟩
  rw [wirtingerDbar_apply, hd0, hd1, wirtingerDz_apply]; ring

/-- Conjugate Cauchy--Riemann bridge: for a real-differentiable field $h : \mathbb{R}^2 \to
\mathbb{C}$, `wirtingerDz h x = 0` iff $h$ is complex-differentiable in $\mathcal{Z}^\star =
x - i y$ at `starRingEnd ℂ (planarComplexEquiv x)`. -/
theorem wirtingerDz_eq_zero_iff_antiholomorphicAt {h : Vec2R → ℂ} {x : Vec2R}
    (hh : DifferentiableAt ℝ h x) :
    wirtingerDz h x = 0 ↔
      DifferentiableAt ℂ (fun w ↦ h (planarComplexEquiv.symm (starRingEnd ℂ w)))
        (starRingEnd ℂ (planarComplexEquiv x)) := by
  obtain ⟨hdz, hdiff⟩ := wirtingerDbar_comp_conjPlanarCLM hh
  have hfun : (fun w : ℂ ↦ h (conjPlanarCLM (planarComplexEquiv.symm w))) =
      fun w ↦ h (planarComplexEquiv.symm (starRingEnd ℂ w)) := by
    funext w; congr 1
    apply planarComplexEquiv.injective
    rw [planarComplexEquiv_conjPlanarCLM, planarComplexEquiv.apply_symm_apply,
      planarComplexEquiv.apply_symm_apply]
  rw [← hdz, wirtingerDbar_eq_zero_iff_differentiableAt_complex hdiff,
    planarComplexEquiv_conjPlanarCLM, hfun]

/-- `TauCeti.dbarAt` equivalence for `wirtingerDz`: vanishing of `TauCeti.dbarAt` in the
conjugate coordinate $\mathcal{Z}^\star = x - i y$ is equivalent to `wirtingerDz h x = 0`. -/
theorem dbarAt_conj_eq_zero_iff_wirtingerDz {h : Vec2R → ℂ} {x : Vec2R}
    (hh : DifferentiableAt ℝ h x) :
    TauCeti.dbarAt (fun w ↦ h (planarComplexEquiv.symm (starRingEnd ℂ w)))
        (starRingEnd ℂ (planarComplexEquiv x)) = 0 ↔
      wirtingerDz h x = 0 := by
  obtain ⟨hdz, hdiff⟩ := wirtingerDbar_comp_conjPlanarCLM hh
  have hfun : (fun w : ℂ ↦ h (conjPlanarCLM (planarComplexEquiv.symm w))) =
      fun w ↦ h (planarComplexEquiv.symm (starRingEnd ℂ w)) := by
    funext w; congr 1
    apply planarComplexEquiv.injective
    rw [planarComplexEquiv_conjPlanarCLM, planarComplexEquiv.apply_symm_apply,
      planarComplexEquiv.apply_symm_apply]
  rw [← hdz, ← dbarAt_comp_planarComplexEquiv_symm_eq_zero_iff hdiff,
    planarComplexEquiv_conjPlanarCLM, hfun]

/-- At $\lambda = +\alpha$, `gyrotropicHGradEq` forces `TauCeti.dbarAt = 0` and complex
differentiability in $\mathcal{Z} = x + i y$. -/
theorem gyrotropicHGradEq_holomorphic_at_pos {k₀ α : ℂ} {h : Vec2R → ℂ} {E : Vec2R → Vec3C}
    {x : Vec2R} (hh : DifferentiableAt ℝ h x) (hEq : gyrotropicHGradEq k₀ α α h E x) :
    TauCeti.dbarAt (fun z ↦ h (planarComplexEquiv.symm z)) (planarComplexEquiv x) = 0 ∧
      DifferentiableAt ℂ (fun z ↦ h (planarComplexEquiv.symm z)) (planarComplexEquiv x) := by
  have hd := gyrotropicHGradEq_cauchyRiemann.1 hEq
  exact ⟨(dbarAt_comp_planarComplexEquiv_symm_eq_zero_iff hh).mpr hd,
    (wirtingerDbar_eq_zero_iff_differentiableAt_complex hh).mp hd⟩

/-- At $\lambda = -\alpha$, `gyrotropicHGradEq` forces `TauCeti.dbarAt = 0` and complex
differentiability in $\mathcal{Z}^\star = x - i y$. -/
theorem gyrotropicHGradEq_antiholomorphic_at_neg {k₀ α : ℂ} {h : Vec2R → ℂ} {E : Vec2R → Vec3C}
    {x : Vec2R} (hh : DifferentiableAt ℝ h x) (hEq : gyrotropicHGradEq k₀ (-α) α h E x) :
    TauCeti.dbarAt (fun w ↦ h (planarComplexEquiv.symm (starRingEnd ℂ w)))
        (starRingEnd ℂ (planarComplexEquiv x)) = 0 ∧
      DifferentiableAt ℂ (fun w ↦ h (planarComplexEquiv.symm (starRingEnd ℂ w)))
        (starRingEnd ℂ (planarComplexEquiv x)) := by
  have hdz := gyrotropicHGradEq_cauchyRiemann.2 hEq
  exact ⟨(dbarAt_conj_eq_zero_iff_wirtingerDz hh).mpr hdz,
    (wirtingerDz_eq_zero_iff_antiholomorphicAt hh).mp hdz⟩

/-- Counterexample for the line-834 $\mathcal{Z} / \mathcal{Z}^\star$ swap erratum:
$h_{\bar z}(p) = p_0 - i p_1$ satisfies `wirtingerDbar h_{\bar z} x = 2 ≠ 0` (violating
`eq:cauchy-riemann` at $\lambda = \alpha$) and `wirtingerDz h_{\bar z} x = 0`, while
$h_z(p) = p_0 + i p_1$ satisfies `wirtingerDz h_z x = 2 ≠ 0` (violating `eq:cauchy-riemann` at
$\lambda = -\alpha$) and `wirtingerDbar h_z x = 0`. -/
theorem gyrotropic_cauchyRiemann_variable_swap_counterexample (x : Vec2R) :
    let hZ : Vec2R → ℂ := fun p ↦ planarComplexEquiv p
    let hZbar : Vec2R → ℂ := fun p ↦ starRingEnd ℂ (planarComplexEquiv p)
    wirtingerDbar hZbar x = 2 ∧ wirtingerDbar hZbar x ≠ 0 ∧
      wirtingerDz hZ x = 2 ∧ wirtingerDz hZ x ≠ 0 ∧
      wirtingerDbar hZ x = 0 ∧ wirtingerDz hZbar x = 0 := by
  let p0 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let clmZ : Vec2R →L[ℝ] ℂ := p0.smulRight (1 : ℂ) + p1.smulRight Complex.I
  let clmZbar : Vec2R →L[ℝ] ℂ := p0.smulRight (1 : ℂ) - p1.smulRight Complex.I
  have hZ_eq : (fun p : Vec2R ↦ planarComplexEquiv p) = clmZ := by
    ext p; simp [clmZ, p0, p1, Complex.real_smul]
  have hZbar_eq : (fun p : Vec2R ↦ starRingEnd ℂ (planarComplexEquiv p)) = clmZbar := by
    ext p; simp [clmZbar, p0, p1, Complex.real_smul]; ring
  have hd0_Z : coordDeriv 0 (fun p ↦ planarComplexEquiv p) x = 1 := by
    rw [coordDeriv_apply, hZ_eq, clmZ.fderiv]
    simp [clmZ, p0, p1, stdBasis_apply]
  have hd1_Z : coordDeriv 1 (fun p ↦ planarComplexEquiv p) x = Complex.I := by
    rw [coordDeriv_apply, hZ_eq, clmZ.fderiv]
    simp [clmZ, p0, p1, stdBasis_apply]
  have hd0_Zbar : coordDeriv 0 (fun p ↦ starRingEnd ℂ (planarComplexEquiv p)) x = 1 := by
    rw [coordDeriv_apply, hZbar_eq, clmZbar.fderiv]
    simp [clmZbar, p0, p1, stdBasis_apply]
  have hd1_Zbar : coordDeriv 1 (fun p ↦ starRingEnd ℂ (planarComplexEquiv p)) x = -Complex.I := by
    rw [coordDeriv_apply, hZbar_eq, clmZbar.fderiv]
    simp [clmZbar, p0, p1, stdBasis_apply]
  have hdb_Zbar : wirtingerDbar (fun p ↦ starRingEnd ℂ (planarComplexEquiv p)) x = 2 := by
    rw [wirtingerDbar_apply, hd0_Zbar, hd1_Zbar]; ring_nf; rw [Complex.I_sq]; norm_num
  have hdz_Z : wirtingerDz (fun p ↦ planarComplexEquiv p) x = 2 := by
    rw [wirtingerDz_apply, hd0_Z, hd1_Z]; ring_nf; rw [Complex.I_sq]; norm_num
  have hdb_Z : wirtingerDbar (fun p ↦ planarComplexEquiv p) x = 0 := by
    rw [wirtingerDbar_apply, hd0_Z, hd1_Z]; ring_nf; rw [Complex.I_sq]; norm_num
  have hdz_Zbar : wirtingerDz (fun p ↦ starRingEnd ℂ (planarComplexEquiv p)) x = 0 := by
    rw [wirtingerDz_apply, hd0_Zbar, hd1_Zbar]; ring_nf; rw [Complex.I_sq]; norm_num
  refine ⟨hdb_Zbar, ?_, hdz_Z, ?_, hdb_Z, hdz_Zbar⟩
  · rw [hdb_Zbar]; norm_num
  · rw [hdz_Z]; norm_num

/-! ### 4. Angular-Momentum Power Series and One-Way Circulation -/

/-- Polar expansion of each Taylor term (`eq:analytic-expansion`, line 844): when
$\mathcal{Z} - \mathcal{Z}_0 = r e^{i\theta}$, $h_n (\mathcal{Z} - \mathcal{Z}_0)^n =
h_n r^n e^{i n \theta}$. -/
theorem taylor_polar_term_eq (h : ℕ → ℂ) (z z₀ : ℂ) (r θ : ℝ)
    (hz : z - z₀ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (n : ℕ) :
    h n * (z - z₀) ^ n = h n * (r : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [hz, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc]
  congr 2; ring

/-- `HasSum` equivalence for the polar angular-momentum series (`eq:analytic-expansion`). -/
theorem hasSum_taylor_polar_iff (h : ℕ → ℂ) (z z₀ S : ℂ) (r θ : ℝ)
    (hz : z - z₀ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    HasSum (fun n ↦ h n * (z - z₀) ^ n) S ↔
      HasSum (fun n ↦ h n * (r : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) S := by
  have heq : (fun n ↦ h n * (z - z₀) ^ n) =
      fun n ↦ h n * (r : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) :=
    funext (taylor_polar_term_eq h z z₀ r θ hz)
  rw [heq]

/-- `tsum` equality for the polar angular-momentum expansion (`eq:analytic-expansion`, line 844). -/
theorem tsum_taylor_polar_eq (h : ℕ → ℂ) (z z₀ : ℂ) (r θ : ℝ)
    (hz : z - z₀ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    (∑' n : ℕ, h n * (z - z₀) ^ n) =
      ∑' n : ℕ, h n * (r : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  congr 1; exact funext (taylor_polar_term_eq h z z₀ r θ hz)

/-- Angular velocity of a constant-phase trajectory $n\theta(t) - \omega t = c$ (line 846):
for $n \ge 1$ and $\omega > 0$, $\dot\theta(t) = \omega / n > 0$. -/
theorem angular_momentum_phase_velocity {n : ℕ} (hn : 1 ≤ n) {omega : ℝ} (hω : 0 < omega)
    {θ : ℝ → ℝ} {θ' c t : ℝ} (hderiv : HasDerivAt θ θ' t)
    (hphase : ∀ s : ℝ, (n : ℝ) * θ s - omega * s = c) :
    θ' = omega / (n : ℝ) ∧ 0 < θ' := by
  have hd_phase : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * θ s - omega * s)
      ((n : ℝ) * θ' - omega) t := by
    simpa using (hderiv.const_mul (n : ℝ)).fun_sub ((hasDerivAt_id t).const_mul omega)
  have hd_const : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * θ s - omega * s) 0 t :=
    (hasDerivAt_const t c).congr_of_eventuallyEq (Eventually.of_forall hphase)
  have hzero : (n : ℝ) * θ' - omega = 0 := hd_phase.unique hd_const
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hθ' : θ' = omega / (n : ℝ) := eq_div_of_mul_eq hn_pos.ne' (by linarith)
  exact ⟨hθ', hθ' ▸ div_pos hω hn_pos⟩

private lemma hasDerivAt_const_mul_cexp (B a : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ B * Complex.exp (a * (t : ℂ)))
      (a * (B * Complex.exp (a * (θ : ℂ)))) θ := by
  have hreal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id θ)).congr_deriv (by simp)
  have hlin : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a θ := by
    simpa using hreal.const_mul a
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)))
      (Complex.exp (a * (θ : ℂ)) * a) θ := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      ((Complex.hasDerivAt_exp (a * (θ : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ
        hlin
  refine (hexp.const_mul B).congr_deriv ?_
  ring

private lemma windingNumber_const_mul_cexp (B a : ℂ) (hB : B ≠ 0) :
    TauCeti.Contour.windingNumber (fun θ : ℝ ↦ B * Complex.exp (a * (θ : ℂ)))
        0 (2 * Real.pi) 0 =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * a)) := by
  let γ : ℝ → ℂ := fun θ ↦ B * Complex.exp (a * (θ : ℂ))
  have hγ_has : ∀ θ : ℝ, HasDerivAt γ (a * γ θ) θ := hasDerivAt_const_mul_cexp B a
  have hγ_cont : ContinuousOn γ (Set.uIcc 0 (2 * Real.pi)) :=
    continuous_iff_continuousAt.mpr (fun θ ↦ (hγ_has θ).continuousAt) |>.continuousOn
  have hγ_avoid : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), γ θ ≠ 0 := fun θ _ ↦
    mul_ne_zero hB (Complex.exp_ne_zero _)
  have hderiv_eq : ∀ θ : ℝ, deriv γ θ = a * γ θ := fun θ ↦ (hγ_has θ).deriv
  have hderiv_int : IntervalIntegrable (fun θ ↦ deriv γ θ) volume 0 (2 * Real.pi) := by
    simp_rw [hderiv_eq]
    exact ((continuous_iff_continuousAt.mpr
      fun θ ↦ (hγ_has θ).continuousAt).const_mul a).intervalIntegrable 0 (2 * Real.pi)
  have hf_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ_cont hγ_avoid hderiv_int
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_cont hγ_avoid hf_int]
  have hcongr : Set.EqOn (fun θ ↦ (γ θ - 0)⁻¹ * deriv γ θ) (fun _ ↦ a)
      (Set.uIcc 0 (2 * Real.pi)) := fun θ ht ↦ by
    dsimp only
    rw [sub_zero, hderiv_eq θ]
    have hne : γ θ ≠ 0 := hγ_avoid θ ht
    field_simp [hne]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Winding number of $z \mapsto c (z - z_0)^n$ around a circle centered at $z_0$ ($c \neq 0$,
$r \neq 0$): `TauCeti.Contour.windingNumber` equals $+n$ (positive anti-clockwise circulation for
$n \ge 1$). -/
theorem windingNumber_monomial_circle {c z₀ : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    TauCeti.Contour.windingNumber (fun θ ↦ c * (circleMap z₀ r θ - z₀) ^ n) 0 (2 * Real.pi) 0 =
      (n : ℂ) ∧
      (1 ≤ n →
        0 < (TauCeti.Contour.windingNumber
          (fun θ ↦ c * (circleMap z₀ r θ - z₀) ^ n) 0 (2 * Real.pi) 0).re) := by
  have hγ_eq : (fun θ : ℝ ↦ c * (circleMap z₀ r θ - z₀) ^ n) =
      fun θ : ℝ ↦ (c * (r : ℂ) ^ n) * Complex.exp ((Complex.I * (n : ℂ)) * (θ : ℂ)) := by
    ext θ
    simp only [circleMap, add_sub_cancel_left, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc]
    congr 2; ring
  have hB : c * (r : ℂ) ^ n ≠ 0 :=
    mul_ne_zero hc (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr))
  have hw : TauCeti.Contour.windingNumber
      (fun θ ↦ c * (circleMap z₀ r θ - z₀) ^ n) 0 (2 * Real.pi) 0 = (n : ℂ) := by
    rw [hγ_eq, windingNumber_const_mul_cexp _ _ hB]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, Complex.I_ne_zero]
  refine ⟨hw, fun hn ↦ ?_⟩
  rw [hw, Complex.natCast_re]
  exact_mod_cast hn

private lemma ofReal_cos_eq_exp (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) / 2 := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]; ring

private lemma ofReal_sin_eq_exp (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
        (2 * Complex.I) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]
  field_simp [Complex.I_ne_zero]
  ring

/-- Polar monomial expansion for generic bivariate series (line 850): for $x = r\cos\theta$ and
$y = r\sin\theta$, $x^n y^m = r^{n+m} ((e^{i\theta} + e^{-i\theta})/2)^n
((e^{i\theta} - e^{-i\theta})/(2i))^m$. -/
theorem bivariate_monomial_polar_eq (r θ : ℝ) (n m : ℕ) :
    ((r * Real.cos θ : ℝ) : ℂ) ^ n * ((r * Real.sin θ : ℝ) : ℂ) ^ m =
      (r : ℂ) ^ (n + m) *
        ((Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) / 2) ^ n *
        ((Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
          (2 * Complex.I)) ^ m := by
  simp only [Complex.ofReal_mul]
  rw [mul_pow, mul_pow, pow_add, ← ofReal_cos_eq_exp θ, ← ofReal_sin_eq_exp θ]
  ring

/-- Double `tsum` equality for the generic bivariate power series (line 850) in polar
coordinates $x = r\cos\theta$, $y = r\sin\theta$. -/
theorem tsum_bivariate_polar_eq (h : ℕ → ℕ → ℂ) (r θ : ℝ) :
    (∑' n : ℕ, ∑' m : ℕ, h n m * ((r * Real.cos θ : ℝ) : ℂ) ^ n * ((r * Real.sin θ : ℝ) : ℂ) ^ m) =
      ∑' n : ℕ, ∑' m : ℕ, h n m * (r : ℂ) ^ (n + m) *
        ((Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) / 2) ^ n *
        ((Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
          (2 * Complex.I)) ^ m := by
  refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
  rw [mul_assoc (h n m), bivariate_monomial_polar_eq r θ n m]
  ring

/-- Contrast example for non-holomorphic circulation: $z \mapsto \overline{z}$ on the unit
circle has winding number $-1$ (clockwise circulation). -/
theorem windingNumber_conj_unitCircle :
    TauCeti.Contour.windingNumber (fun θ ↦ starRingEnd ℂ (circleMap 0 1 θ)) 0 (2 * Real.pi) 0 =
      -1 := by
  have hγ_eq : (fun θ : ℝ ↦ starRingEnd ℂ (circleMap 0 1 θ)) =
      fun θ : ℝ ↦ (1 : ℂ) * Complex.exp ((-Complex.I) * (θ : ℂ)) := by
    ext θ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_conj]
    congr 1; simp; ring
  rw [hγ_eq, windingNumber_const_mul_cexp 1 (-Complex.I) one_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]

/-! ### 5. Appendix B: Spatially Varying Gyrotropic Helmholtz PDE and Finite-Difference Stencil -/

/-- Complex 2D gyrotropic permittivity tensor
$\begin{pmatrix} \lambda & -i\alpha \\ i\alpha & \lambda \end{pmatrix}$ (Eq. (1312)). -/
def gyrotropicPermittivity2D (lam α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![lam, -Complex.I * α], ![Complex.I * α, lam]]

lemma gyrotropicPermittivity2D_def (lam α : ℂ) :
    gyrotropicPermittivity2D lam α = Matrix.of ![![lam, -Complex.I * α], ![Complex.I * α, lam]] :=
  by rfl

@[simp, grind =]
lemma gyrotropicPermittivity2D_apply (lam α : ℂ) (i j : Fin 2) :
    gyrotropicPermittivity2D lam α i j =
      (![![lam, -Complex.I * α], ![Complex.I * α, lam]] : Fin 2 → Fin 2 → ℂ) i j := by rfl

/-- Complex 2D inverse gyrotropic permittivity tensor
$\frac{1}{\lambda^2 - \alpha^2} \begin{pmatrix} \lambda & i\alpha \\ -i\alpha & \lambda
\end{pmatrix}$ (Eq. (1312)). -/
noncomputable def gyrotropicPermittivity2DInv (lam α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (lam ^ 2 - α ^ 2)⁻¹ • Matrix.of ![![lam, Complex.I * α], ![-Complex.I * α, lam]]

lemma gyrotropicPermittivity2DInv_def (lam α : ℂ) :
    gyrotropicPermittivity2DInv lam α =
      (lam ^ 2 - α ^ 2)⁻¹ • Matrix.of ![![lam, Complex.I * α], ![-Complex.I * α, lam]] := by rfl

@[simp, grind =]
lemma gyrotropicPermittivity2DInv_apply (lam α : ℂ) (i j : Fin 2) :
    gyrotropicPermittivity2DInv lam α i j =
      (lam ^ 2 - α ^ 2)⁻¹ *
        (![![lam, Complex.I * α], ![-Complex.I * α, lam]] : Fin 2 → Fin 2 → ℂ) i j := by rfl

/-- Determinant $\det(\varepsilon_{\mathrm{2D}}(\lambda, \alpha)) = \lambda^2 - \alpha^2$. -/
theorem gyrotropicPermittivity2D_det (lam α : ℂ) :
    (gyrotropicPermittivity2D lam α).det = lam ^ 2 - α ^ 2 := by
  rw [gyrotropicPermittivity2D_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf; rw [Complex.I_sq]; ring

/-- Right-inverse identity $\varepsilon \varepsilon^{-1} = I_2$ for $\lambda^2 - \alpha^2 \neq 0$
(Eq. (1312)). -/
theorem gyrotropicPermittivity2D_mul_inv {lam α : ℂ} (hne : lam ^ 2 - α ^ 2 ≠ 0) :
    gyrotropicPermittivity2D lam α * gyrotropicPermittivity2DInv lam α = 1 := by
  rw [gyrotropicPermittivity2D_def, gyrotropicPermittivity2DInv_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring

/-- Left-inverse identity $\varepsilon^{-1} \varepsilon = I_2$ for $\lambda^2 - \alpha^2 \neq 0$
(Eq. (1312)). -/
theorem gyrotropicPermittivity2DInv_mul {lam α : ℂ} (hne : lam ^ 2 - α ^ 2 ≠ 0) :
    gyrotropicPermittivity2DInv lam α * gyrotropicPermittivity2D lam α = 1 := by
  rw [gyrotropicPermittivity2D_def, gyrotropicPermittivity2DInv_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring

/-- Planar gradient vector $(\partial_0 h(x), \partial_1 h(x)) \in \mathbb{C}^2$. -/
noncomputable def grad2DC (h : Vec2R → ℂ) (x : Vec2R) : Vec2C :=
  ![coordDeriv 0 h x, coordDeriv 1 h x]

lemma grad2DC_def (h : Vec2R → ℂ) :
    grad2DC h = fun x ↦ ![coordDeriv 0 h x, coordDeriv 1 h x] := by rfl

@[simp, grind =]
lemma grad2DC_apply (h : Vec2R → ℂ) (x : Vec2R) (i : Fin 2) :
    grad2DC h x i = (![coordDeriv 0 h x, coordDeriv 1 h x] : Vec2C) i := by rfl

/-- Two-dimensional complex divergence $\nabla \cdot F(x) = \partial_0 F_0(x) + \partial_1 F_1(x)$.
-/
noncomputable def div2DC (F : Vec2R → Vec2C) (x : Vec2R) : ℂ :=
  coordDeriv 0 (fun y ↦ F y 0) x + coordDeriv 1 (fun y ↦ F y 1) x

lemma div2DC_def (F : Vec2R → Vec2C) :
    div2DC F = fun x ↦ coordDeriv 0 (fun y ↦ F y 0) x + coordDeriv 1 (fun y ↦ F y 1) x := by rfl

@[simp, grind =]
lemma div2DC_apply (F : Vec2R → Vec2C) (x : Vec2R) :
    div2DC F x = coordDeriv 0 (fun y ↦ F y 0) x + coordDeriv 1 (fun y ↦ F y 1) x := by rfl

/-- Two-dimensional scalar curl $e_z \cdot (\nabla \times F(x)) =
\partial_0 F_1(x) - \partial_1 F_0(x)$. -/
noncomputable def curl2DC (F : Vec2R → Vec2C) (x : Vec2R) : ℂ :=
  coordDeriv 0 (fun y ↦ F y 1) x - coordDeriv 1 (fun y ↦ F y 0) x

lemma curl2DC_def (F : Vec2R → Vec2C) :
    curl2DC F = fun x ↦ coordDeriv 0 (fun y ↦ F y 1) x - coordDeriv 1 (fun y ↦ F y 0) x := by rfl

@[simp, grind =]
lemma curl2DC_apply (F : Vec2R → Vec2C) (x : Vec2R) :
    curl2DC F x = coordDeriv 0 (fun y ↦ F y 1) x - coordDeriv 1 (fun y ↦ F y 0) x := by rfl

/-- Spatially varying gyrotropic Helmholtz identity (`eq:to_solve`, line 1316):
$\nabla \cdot (\varepsilon^{-1} \nabla h) + k_0^2 h =
\nabla \cdot \left(\frac{\lambda}{\lambda^2 - \alpha^2}\nabla h\right) +
i\,\mathrm{curl}_{2D}\left(\frac{\alpha}{\lambda^2 - \alpha^2}\nabla h\right) + k_0^2 h$. -/
theorem gyrotropic_helmholtz_div_curl_eq {lam α : Vec2R → ℂ} {h : Vec2R → ℂ} {x : Vec2R}
    (k₀ : ℂ) (hlam : DifferentiableAt ℝ lam x) (hα : DifferentiableAt ℝ α x)
    (hne : lam x ^ 2 - α x ^ 2 ≠ 0) (hh : ContDiffAt ℝ 2 h x) :
    div2DC (fun y ↦ gyrotropicPermittivity2DInv (lam y) (α y) *ᵥ grad2DC h y) x + k₀ ^ 2 * h x =
      div2DC (fun y ↦ (lam y / (lam y ^ 2 - α y ^ 2)) • grad2DC h y) x +
        Complex.I * curl2DC (fun y ↦ (α y / (lam y ^ 2 - α y ^ 2)) • grad2DC h y) x +
        k₀ ^ 2 * h x := by
  have hinv : DifferentiableAt ℝ (fun y ↦ (lam y ^ 2 - α y ^ 2)⁻¹) x :=
    (((hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ).comp x
      ((hlam.fun_pow 2).fun_sub (hα.fun_pow 2)).hasFDerivAt).differentiableAt
  have ha : DifferentiableAt ℝ (fun y ↦ lam y / (lam y ^ 2 - α y ^ 2)) x := by
    simpa only [div_eq_mul_inv] using hlam.fun_mul hinv
  have hb : DifferentiableAt ℝ (fun y ↦ α y / (lam y ^ 2 - α y ^ 2)) x := by
    simpa only [div_eq_mul_inv] using hα.fun_mul hinv
  have hd0 : DifferentiableAt ℝ (coordDeriv 0 h) x := differentiableAt_coordDeriv_of_contDiffAt 0 hh
  have hd1 : DifferentiableAt ℝ (coordDeriv 1 h) x := differentiableAt_coordDeriv_of_contDiffAt 1 hh
  have hc0 : (fun y ↦ (gyrotropicPermittivity2DInv (lam y) (α y) *ᵥ grad2DC h y) 0) =
      fun y ↦ (lam y / (lam y ^ 2 - α y ^ 2)) * coordDeriv 0 h y +
        Complex.I * ((α y / (lam y ^ 2 - α y ^ 2)) * coordDeriv 1 h y) := by
    ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]; ring
  have hc1 : (fun y ↦ (gyrotropicPermittivity2DInv (lam y) (α y) *ᵥ grad2DC h y) 1) =
      fun y ↦ (lam y / (lam y ^ 2 - α y ^ 2)) * coordDeriv 1 h y -
        Complex.I * ((α y / (lam y ^ 2 - α y ^ 2)) * coordDeriv 0 h y) := by
    ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]; ring
  have hd_a0 : DifferentiableAt ℝ (fun y ↦ (lam y / (lam y ^ 2 - α y ^ 2)) * coordDeriv 0 h y) x :=
    ha.fun_mul hd0
  have hd_a1 : DifferentiableAt ℝ (fun y ↦ (lam y / (lam y ^ 2 - α y ^ 2)) * coordDeriv 1 h y) x :=
    ha.fun_mul hd1
  have hd_b0 : DifferentiableAt ℝ (fun y ↦ (α y / (lam y ^ 2 - α y ^ 2)) * coordDeriv 0 h y) x :=
    hb.fun_mul hd0
  have hd_b1 : DifferentiableAt ℝ (fun y ↦ (α y / (lam y ^ 2 - α y ^ 2)) * coordDeriv 1 h y) x :=
    hb.fun_mul hd1
  rw [div2DC_apply, hc0, hc1,
    coordDeriv_add 0 hd_a0 (hd_b1.const_mul Complex.I),
    coordDeriv_const_mul 0 Complex.I hd_b1,
    coordDeriv_sub 1 hd_a1 (hd_b0.const_mul Complex.I),
    coordDeriv_const_mul 1 Complex.I hd_b0]
  simp only [div2DC_apply, curl2DC_apply, Pi.smul_apply, smul_eq_mul, grad2DC_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Cancellation of mixed second partials in the curl term of `eq:to_solve` for $C^2$ $h$:
$\mathrm{curl}_{2D}(b \nabla h) = (\partial_0 b)(\partial_1 h) - (\partial_1 b)(\partial_0 h)$. -/
theorem curl2DC_gyrotropic_grad_eq {b h : Vec2R → ℂ} {x : Vec2R}
    (hb : DifferentiableAt ℝ b x) (hh : ContDiffAt ℝ 2 h x) :
    curl2DC (fun y ↦ b y • grad2DC h y) x =
      coordDeriv 0 b x * coordDeriv 1 h x - coordDeriv 1 b x * coordDeriv 0 h x := by
  have hd0 := differentiableAt_coordDeriv_of_contDiffAt 0 hh
  have hd1 := differentiableAt_coordDeriv_of_contDiffAt 1 hh
  simp only [curl2DC_apply, Pi.smul_apply, smul_eq_mul, grad2DC_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [coordDeriv_mul_complex 0 hb hd1, coordDeriv_mul_complex 1 hb hd0, coordDeriv_comm 0 1 hh]
  ring

/-- One-dimensional forward finite-difference matrix `(eye(N, k=1) - eye(N, k=0)) / δ`
(lines 1385, 1387). -/
noncomputable def fdDiffFwd1D (N : ℕ) (δ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ δ⁻¹ * ((if j.val = i.val + 1 then (1 : ℂ) else 0) - if j = i then 1 else 0)

lemma fdDiffFwd1D_def (N : ℕ) (δ : ℂ) :
    fdDiffFwd1D N δ =
      Matrix.of fun i j ↦
        δ⁻¹ * ((if j.val = i.val + 1 then (1 : ℂ) else 0) - if j = i then 1 else 0) := by rfl

@[simp, grind =]
lemma fdDiffFwd1D_apply (N : ℕ) (δ : ℂ) (i j : Fin N) :
    fdDiffFwd1D N δ i j =
      δ⁻¹ * ((if j.val = i.val + 1 then (1 : ℂ) else 0) - if j = i then 1 else 0) := by rfl

/-- One-dimensional backward finite-difference matrix `(eye(N, k=0) - eye(N, k=-1)) / δ`
(lines 1386, 1388). -/
noncomputable def fdDiffBwd1D (N : ℕ) (δ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ δ⁻¹ * ((if i = j then (1 : ℂ) else 0) - if i.val = j.val + 1 then 1 else 0)

lemma fdDiffBwd1D_def (N : ℕ) (δ : ℂ) :
    fdDiffBwd1D N δ =
      Matrix.of fun i j ↦
        δ⁻¹ * ((if i = j then (1 : ℂ) else 0) - if i.val = j.val + 1 then 1 else 0) := by rfl

@[simp, grind =]
lemma fdDiffBwd1D_apply (N : ℕ) (δ : ℂ) (i j : Fin N) :
    fdDiffBwd1D N δ i j =
      δ⁻¹ * ((if i = j then (1 : ℂ) else 0) - if i.val = j.val + 1 then 1 else 0) := by rfl

/-- Two-dimensional forward $x$-difference Kronecker matrix `kron(I_N, dxf)` (line 1391). -/
noncomputable def fdDxf (N : ℕ) (dx : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ fdDiffFwd1D N dx

lemma fdDxf_def (N : ℕ) (dx : ℂ) :
    fdDxf N dx = (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ fdDiffFwd1D N dx := by rfl

/-- Two-dimensional backward $x$-difference Kronecker matrix `kron(I_N, dxb)` (line 1392). -/
noncomputable def fdDxb (N : ℕ) (dx : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ fdDiffBwd1D N dx

lemma fdDxb_def (N : ℕ) (dx : ℂ) :
    fdDxb N dx = (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ fdDiffBwd1D N dx := by rfl

/-- Two-dimensional forward $y$-difference Kronecker matrix `kron(dyf, I_N)` (line 1393). -/
noncomputable def fdDyf (N : ℕ) (dy : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fdDiffFwd1D N dy ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)

lemma fdDyf_def (N : ℕ) (dy : ℂ) :
    fdDyf N dy = fdDiffFwd1D N dy ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- Two-dimensional backward $y$-difference Kronecker matrix `kron(dyb, I_N)` (line 1394). -/
noncomputable def fdDyb (N : ℕ) (dy : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fdDiffBwd1D N dy ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)

lemma fdDyb_def (N : ℕ) (dy : ℂ) :
    fdDyb N dy = fdDiffBwd1D N dy ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- Symmetric divergence block `H1 = Dxf @ aop @ Dxb + Dyf @ aop @ Dyb` (line 1397). -/
noncomputable def fdHelmholtzH1 (N : ℕ) (dx dy : ℂ) (a : Fin N × Fin N → ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fdDxf N dx * (Matrix.diagonal a * fdDxb N dx) + fdDyf N dy * (Matrix.diagonal a * fdDyb N dy)

lemma fdHelmholtzH1_def (N : ℕ) (dx dy : ℂ) (a : Fin N × Fin N → ℂ) :
    fdHelmholtzH1 N dx dy a =
      fdDxf N dx * (Matrix.diagonal a * fdDxb N dx) +
        fdDyf N dy * (Matrix.diagonal a * fdDyb N dy) := by rfl

/-- Gyrotropic curl block `H2 = i * (Dxf @ bop @ Dyb - Dyf @ bop @ Dxb)` (line 1398). -/
noncomputable def fdHelmholtzH2 (N : ℕ) (dx dy : ℂ) (b : Fin N × Fin N → ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Complex.I •
    (fdDxf N dx * Matrix.diagonal b * fdDyb N dy - fdDyf N dy * Matrix.diagonal b * fdDxb N dx)

lemma fdHelmholtzH2_def (N : ℕ) (dx dy : ℂ) (b : Fin N × Fin N → ℂ) :
    fdHelmholtzH2 N dx dy b =
      Complex.I •
        (fdDxf N dx * Matrix.diagonal b * fdDyb N dy -
          fdDyf N dy * Matrix.diagonal b * fdDxb N dx) := by rfl

/-- Mass block `H3 = k0^2 * I_{N^2}` (line 1399). -/
def fdHelmholtzH3 (N : ℕ) (k₀ : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (k₀ ^ 2) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)

lemma fdHelmholtzH3_def (N : ℕ) (k₀ : ℂ) :
    fdHelmholtzH3 N k₀ = (k₀ ^ 2) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) := by rfl

/-- Full finite-difference gyrotropic Helmholtz matrix `Hop = H1 + H2 + H3` (line 1400). -/
noncomputable def fdGyrotropicHelmholtz (N : ℕ) (dx dy k₀ : ℂ) (lam α : Fin N × Fin N → ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fdHelmholtzH1 N dx dy (fun p ↦ lam p / (lam p ^ 2 - α p ^ 2)) +
    fdHelmholtzH2 N dx dy (fun p ↦ α p / (lam p ^ 2 - α p ^ 2)) +
    fdHelmholtzH3 N k₀

lemma fdGyrotropicHelmholtz_def (N : ℕ) (dx dy k₀ : ℂ) (lam α : Fin N × Fin N → ℂ) :
    fdGyrotropicHelmholtz N dx dy k₀ lam α =
      fdHelmholtzH1 N dx dy (fun p ↦ lam p / (lam p ^ 2 - α p ^ 2)) +
        fdHelmholtzH2 N dx dy (fun p ↦ α p / (lam p ^ 2 - α p ^ 2)) +
        fdHelmholtzH3 N k₀ := by rfl

private lemma sum_fin_ite_val_succ {N : ℕ} {i : Fin N} (hi : i.val + 1 < N) (f : Fin N → ℂ) :
    (∑ j : Fin N, if j.val = i.val + 1 then f j else 0) = f ⟨i.val + 1, hi⟩ := by
  have heq : (fun j : Fin N ↦ if j.val = i.val + 1 then f j else 0) =
      fun j : Fin N ↦ if j = ⟨i.val + 1, hi⟩ then f j else 0 := by
    ext j; simp [Fin.ext_iff]
  rw [heq, Finset.sum_ite_eq']
  simp

private lemma sum_fin_ite_succ_val {N : ℕ} {i : Fin N} (hi : 0 < i.val) (f : Fin N → ℂ) :
    (∑ j : Fin N, if i.val = j.val + 1 then f j else 0) = f ⟨i.val - 1, by omega⟩ := by
  have heq : (fun j : Fin N ↦ if i.val = j.val + 1 then f j else 0) =
      fun j : Fin N ↦ if j = ⟨i.val - 1, by omega⟩ then f j else 0 := by
    ext j; simp only [Fin.ext_iff]; split_ifs with h1 h2 <;> try rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
  rw [heq, Finset.sum_ite_eq']
  simp

theorem fdDxf_mulVec_interior {N : ℕ} (dx : ℂ) (u : Fin N × Fin N → ℂ) {iy ix : Fin N}
    (hix : ix.val + 1 < N) :
    (fdDxf N dx *ᵥ u) (iy, ix) = (u (iy, ⟨ix.val + 1, hix⟩) - u (iy, ix)) / dx := by
  rw [fdDxf_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, fdDiffFwd1D_apply]
  have hsplit : (∑ jx : Fin N, dx⁻¹ * ((if jx.val = ix.val + 1 then (1 : ℂ) else 0) -
        if jx = ix then 1 else 0) * u (iy, jx)) =
      dx⁻¹ * ((∑ jx : Fin N, if jx.val = ix.val + 1 then u (iy, jx) else 0) -
        ∑ jx : Fin N, if jx = ix then u (iy, jx) else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jx _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, sum_fin_ite_val_succ hix, Finset.sum_ite_eq', div_eq_inv_mul]
  simp only [Finset.mem_univ, ↓reduceIte]

theorem fdDxb_mulVec_interior {N : ℕ} (dx : ℂ) (u : Fin N × Fin N → ℂ) {iy ix : Fin N}
    (hix : 0 < ix.val) :
    (fdDxb N dx *ᵥ u) (iy, ix) = (u (iy, ix) - u (iy, ⟨ix.val - 1, by omega⟩)) / dx := by
  rw [fdDxb_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, fdDiffBwd1D_apply]
  have hsplit : (∑ jx : Fin N, dx⁻¹ * ((if ix = jx then (1 : ℂ) else 0) -
        if ix.val = jx.val + 1 then 1 else 0) * u (iy, jx)) =
      dx⁻¹ * ((∑ jx : Fin N, if ix = jx then u (iy, jx) else 0) -
        ∑ jx : Fin N, if ix.val = jx.val + 1 then u (iy, jx) else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jx _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, Finset.sum_ite_eq, sum_fin_ite_succ_val hix, div_eq_inv_mul]
  simp only [Finset.mem_univ, ↓reduceIte]

theorem fdDyf_mulVec_interior {N : ℕ} (dy : ℂ) (u : Fin N × Fin N → ℂ) {iy ix : Fin N}
    (hiy : iy.val + 1 < N) :
    (fdDyf N dy *ᵥ u) (iy, ix) = (u (⟨iy.val + 1, hiy⟩, ix) - u (iy, ix)) / dy := by
  rw [fdDyf_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, fdDiffFwd1D_apply]
  have hsplit : (∑ jy : Fin N, dy⁻¹ * ((if jy.val = iy.val + 1 then (1 : ℂ) else 0) -
        if jy = iy then 1 else 0) * u (jy, ix)) =
      dy⁻¹ * ((∑ jy : Fin N, if jy.val = iy.val + 1 then u (jy, ix) else 0) -
        ∑ jy : Fin N, if jy = iy then u (jy, ix) else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jy _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, sum_fin_ite_val_succ hiy, Finset.sum_ite_eq', div_eq_inv_mul]
  simp only [Finset.mem_univ, ↓reduceIte]

theorem fdDyb_mulVec_interior {N : ℕ} (dy : ℂ) (u : Fin N × Fin N → ℂ) {iy ix : Fin N}
    (hiy : 0 < iy.val) :
    (fdDyb N dy *ᵥ u) (iy, ix) = (u (iy, ix) - u (⟨iy.val - 1, by omega⟩, ix)) / dy := by
  rw [fdDyb_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, fdDiffBwd1D_apply]
  have hsplit : (∑ jy : Fin N, dy⁻¹ * ((if iy = jy then (1 : ℂ) else 0) -
        if iy.val = jy.val + 1 then 1 else 0) * u (jy, ix)) =
      dy⁻¹ * ((∑ jy : Fin N, if iy = jy then u (jy, ix) else 0) -
        ∑ jy : Fin N, if iy.val = jy.val + 1 then u (jy, ix) else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jy _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, Finset.sum_ite_eq, sum_fin_ite_succ_val hiy, div_eq_inv_mul]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Global discrete flux and divergence-curl decomposition of `fdGyrotropicHelmholtz`: on the
entire grid, `(H1 + H2) *ᵥ h` equals the discrete divergence of the inverse-permittivity flux
`gyrotropicPermittivity2DInv (lam p) (α p) *ᵥ ![(fdDxb *ᵥ h) p, (fdDyb *ᵥ h) p]`, and splits into
discrete divergence (`H1`) and $i$ times discrete curl (`H2`). -/
theorem fdGyrotropicHelmholtz_flux_eq {N : ℕ} (dx dy k₀ : ℂ) (lam α h : Fin N × Fin N → ℂ) :
    let a : Fin N × Fin N → ℂ := fun p ↦ lam p / (lam p ^ 2 - α p ^ 2)
    let b : Fin N × Fin N → ℂ := fun p ↦ α p / (lam p ^ 2 - α p ^ 2)
    let flux : Fin N × Fin N → Vec2C := fun p ↦
      gyrotropicPermittivity2DInv (lam p) (α p) *ᵥ ![(fdDxb N dx *ᵥ h) p, (fdDyb N dy *ᵥ h) p]
    fdGyrotropicHelmholtz N dx dy k₀ lam α *ᵥ h =
      fdDxf N dx *ᵥ (fun p ↦ flux p 0) + fdDyf N dy *ᵥ (fun p ↦ flux p 1) + (k₀ ^ 2) • h ∧
      fdHelmholtzH1 N dx dy a *ᵥ h =
        fdDxf N dx *ᵥ (fun p ↦ a p * (fdDxb N dx *ᵥ h) p) +
          fdDyf N dy *ᵥ (fun p ↦ a p * (fdDyb N dy *ᵥ h) p) ∧
      fdHelmholtzH2 N dx dy b *ᵥ h =
        Complex.I •
          (fdDxf N dx *ᵥ (fun p ↦ b p * (fdDyb N dy *ᵥ h) p) -
            fdDyf N dy *ᵥ (fun p ↦ b p * (fdDxb N dx *ᵥ h) p)) := by
  dsimp only
  set a : Fin N × Fin N → ℂ := fun p ↦ lam p / (lam p ^ 2 - α p ^ 2)
  set b : Fin N × Fin N → ℂ := fun p ↦ α p / (lam p ^ 2 - α p ^ 2)
  have hdiag : ∀ d v : Fin N × Fin N → ℂ,
      Matrix.diagonal d *ᵥ v = fun p ↦ d p * v p := fun d v ↦
    funext (Matrix.mulVec_diagonal d v)
  have h1 : fdHelmholtzH1 N dx dy a *ᵥ h =
      fdDxf N dx *ᵥ (fun p ↦ a p * (fdDxb N dx *ᵥ h) p) +
        fdDyf N dy *ᵥ (fun p ↦ a p * (fdDyb N dy *ᵥ h) p) := by
    rw [fdHelmholtzH1_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, hdiag]
  have h2 : fdHelmholtzH2 N dx dy b *ᵥ h =
      Complex.I •
        (fdDxf N dx *ᵥ (fun p ↦ b p * (fdDyb N dy *ᵥ h) p) -
          fdDyf N dy *ᵥ (fun p ↦ b p * (fdDxb N dx *ᵥ h) p)) := by
    rw [fdHelmholtzH2_def, Matrix.smul_mulVec, Matrix.sub_mulVec, mul_assoc (fdDxf N dx),
      mul_assoc (fdDyf N dy), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, hdiag]
  have hflux0 : (fun p ↦
      (gyrotropicPermittivity2DInv (lam p) (α p) *ᵥ
        ![(fdDxb N dx *ᵥ h) p, (fdDyb N dy *ᵥ h) p]) 0) =
      (fun p ↦ a p * (fdDxb N dx *ᵥ h) p) +
        Complex.I • (fun p ↦ b p * (fdDyb N dy *ᵥ h) p) := by
    ext p; simp [a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]; ring
  have hflux1 : (fun p ↦
      (gyrotropicPermittivity2DInv (lam p) (α p) *ᵥ
        ![(fdDxb N dx *ᵥ h) p, (fdDyb N dy *ᵥ h) p]) 1) =
      (fun p ↦ a p * (fdDyb N dy *ᵥ h) p) -
        Complex.I • (fun p ↦ b p * (fdDxb N dx *ᵥ h) p) := by
    ext p; simp [a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]; ring
  refine ⟨?_, h1, h2⟩
  rw [fdGyrotropicHelmholtz_def, Matrix.add_mulVec, Matrix.add_mulVec, fdHelmholtzH3_def,
    Matrix.smul_mulVec, Matrix.one_mulVec, h1, h2, hflux0, hflux1, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
  ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact interior finite-difference stencil of `fdGyrotropicHelmholtz`: at any interior grid
point `(iy, ix)` ($0 < i_x < N - 1$, $0 < i_y < N - 1$), `(Hop *ᵥ h) (iy, ix)` evaluates to the
discrete divergence-curl stencil of Eq. (1316). -/
theorem fdGyrotropicHelmholtz_interior_stencil {N : ℕ} (dx dy k₀ : ℂ) (lam α h : Fin N × Fin N → ℂ)
    {iy ix : Fin N} (hix0 : 0 < ix.val) (hix1 : ix.val + 1 < N)
    (hiy0 : 0 < iy.val) (hiy1 : iy.val + 1 < N) :
    let a : Fin N × Fin N → ℂ := fun p ↦ lam p / (lam p ^ 2 - α p ^ 2)
    let b : Fin N × Fin N → ℂ := fun p ↦ α p / (lam p ^ 2 - α p ^ 2)
    let xp : Fin N := ⟨ix.val + 1, hix1⟩
    let xm : Fin N := ⟨ix.val - 1, by omega⟩
    let yp : Fin N := ⟨iy.val + 1, hiy1⟩
    let ym : Fin N := ⟨iy.val - 1, by omega⟩
    (fdGyrotropicHelmholtz N dx dy k₀ lam α *ᵥ h) (iy, ix) =
      (a (iy, xp) * ((h (iy, xp) - h (iy, ix)) / dx) -
          a (iy, ix) * ((h (iy, ix) - h (iy, xm)) / dx)) / dx +
        (a (yp, ix) * ((h (yp, ix) - h (iy, ix)) / dy) -
          a (iy, ix) * ((h (iy, ix) - h (ym, ix)) / dy)) / dy +
        Complex.I *
          ((b (iy, xp) * ((h (iy, xp) - h (ym, xp)) / dy) -
              b (iy, ix) * ((h (iy, ix) - h (ym, ix)) / dy)) / dx -
            (b (yp, ix) * ((h (yp, ix) - h (yp, xm)) / dx) -
              b (iy, ix) * ((h (iy, ix) - h (iy, xm)) / dx)) / dy) +
        k₀ ^ 2 * h (iy, ix) := by
  dsimp only
  set a : Fin N × Fin N → ℂ := fun p ↦ lam p / (lam p ^ 2 - α p ^ 2)
  set b : Fin N × Fin N → ℂ := fun p ↦ α p / (lam p ^ 2 - α p ^ 2)
  set xp : Fin N := ⟨ix.val + 1, hix1⟩
  set xm : Fin N := ⟨ix.val - 1, by omega⟩
  set yp : Fin N := ⟨iy.val + 1, hiy1⟩
  set ym : Fin N := ⟨iy.val - 1, by omega⟩
  obtain ⟨_, h1, h2⟩ := fdGyrotropicHelmholtz_flux_eq dx dy k₀ lam α h
  have hsum : (fdGyrotropicHelmholtz N dx dy k₀ lam α *ᵥ h) (iy, ix) =
      (fdHelmholtzH1 N dx dy a *ᵥ h) (iy, ix) + (fdHelmholtzH2 N dx dy b *ᵥ h) (iy, ix) +
        k₀ ^ 2 * h (iy, ix) := by
    rw [fdGyrotropicHelmholtz_def, Matrix.add_mulVec, Matrix.add_mulVec, fdHelmholtzH3_def,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [hsum, h1, h2]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [fdDxf_mulVec_interior dx _ hix1, fdDyf_mulVec_interior dy _ hiy1,
    fdDxf_mulVec_interior dx _ hix1, fdDyf_mulVec_interior dy _ hiy1]
  have hxp_pos : 0 < xp.val := Nat.succ_pos _
  have hyp_pos : 0 < yp.val := Nat.succ_pos _
  have hxp_sub : (⟨xp.val - 1, by omega⟩ : Fin N) = ix := Fin.ext (by simp [xp])
  have hyp_sub : (⟨yp.val - 1, by omega⟩ : Fin N) = iy := Fin.ext (by simp [yp])
  rw [fdDxb_mulVec_interior dx h hxp_pos, fdDxb_mulVec_interior dx h hix0,
    fdDyb_mulVec_interior dy h hyp_pos, fdDyb_mulVec_interior dy h hiy0,
    fdDyb_mulVec_interior dy h hiy0, fdDxb_mulVec_interior dx h hix0, hxp_sub, hyp_sub]

end Papers.arxiv_2202_08643


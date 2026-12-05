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

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2202_08643.CoordCalculus
import Papers.arxiv_2202_08643.GyrotropicElasticity
import Papers.arxiv_2202_08643.PeriodicDiracSymmetry

/-!
# Uniform 2D Dirac Dispersion, Parity Reduction, and Jackiw--Rebbi Interface State

Formalization of the uniform 2D Dirac dispersion, parity mass reduction, and Jackiw--Rebbi
domain-wall interface state in Section VIII.C (`Periodic media`) of S. A. R. Horsley,
*Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean
axioms.

## Main declarations

* `dirac2DSymbol_isHermitian`, `dirac2DSymbol_trace`, `dirac2DSymbol_charpoly`,
  `dirac2DSymbol_eigenvalue_sq`, `dirac2D_planeWave_iff`: uniform 2D Dirac symbol properties,
  relativistic dispersion, and plane-wave equivalence.
* `parity_mass_reduction`, `parity_linearEquiv_abs_det`: parity/inversion mass simplification.
* `jackiwRebbiMode`, `SolvesDirac2D`, `jackiwRebbiMode_solves_dirac`: Jackiw--Rebbi domain-wall
  ansatz and general continuous-mass Dirac solution theorem.
* `jackiwRebbiMode_step_decay_and_holomorphy`, `jackiwRebbiMode_step_sign_remark`,
  `jackiwRebbiMode_smooth_soliton_exists`: step-mass exponential decay and half-plane
  Cauchy--Riemann holomorphy, sign-convention remark, and smooth soliton non-vacuity.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VIII.C (`\subsection{Periodic media}`, lines 1197--1215):
, lines 1202--1206, and .

## Formalization Notes

In  (lines 1206--1214), when $m$ transitions from $-\lambda$ to
$+\lambda$ ($\lambda = -v k_y$), the decaying solution requires $k_y < 0$ (for $v > 0$,
$\lambda > 0$) and has exponent $-|k_y|(|x| + i y)$ (`+i y`, holomorphic in $\mathcal{Z}$ for
$x > 0$ and $\mathcal{Z}^\star$ for $x < 0$) rather than $-|k_y|(|x| - i y)$ as printed in
line 1212 (`jackiwRebbiMode_step_decay_and_holomorphy`, `jackiwRebbiMode_step_sign_remark`).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Filter Matrix MeasureTheory Topology
open scoped Matrix

/-! ### 3. Uniform Dirac Dispersion, Parity Reduction, and Jackiw--Rebbi State -/

/-- Hermiticity of `dirac2DSymbol m v kx ky`. -/
theorem dirac2DSymbol_isHermitian (m v kx ky : ℝ) : (dirac2DSymbol m v kx ky).IsHermitian := by
  rw [dirac2DSymbol_def, Matrix.IsHermitian]
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]
  · simp

/-- Tracelessness of `dirac2DSymbol m v kx ky`. -/
theorem dirac2DSymbol_trace (m v kx ky : ℝ) : (dirac2DSymbol m v kx ky).trace = 0 := by
  rw [dirac2DSymbol_def, Matrix.trace, Fin.sum_univ_two]; simp

/-- Characteristic polynomial $\det(\lambda I - D(m, v, k_x, k_y)) =
\lambda^2 - (v^2(k_x^2 + k_y^2) + m^2)$. -/
theorem dirac2DSymbol_charpoly (m v kx ky : ℝ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dirac2DSymbol m v kx ky).det =
      lam ^ 2 - ((v ^ 2 * (kx ^ 2 + ky ^ 2) + m ^ 2 : ℝ) : ℂ) := by
  rw [dirac2DSymbol_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ite_true, zero_ne_one, one_ne_zero,
    ite_false, mul_one, mul_zero]
  ring_nf; rw [Complex.I_sq]; push_cast; ring

/-- Relativistic dispersion relation $\lambda^2 = v^2 (k_x^2 + k_y^2) + m^2$ for any nonzero
eigenvector of `dirac2DSymbol m v kx ky` (`eq:uniform_dirac_equation`). -/
theorem dirac2DSymbol_eigenvalue_sq {m v kx ky lam : ℝ} {u : Vec2C} (hu : u ≠ 0)
    (heig : dirac2DSymbol m v kx ky *ᵥ u = (lam : ℂ) • u) :
    lam ^ 2 = v ^ 2 * (kx ^ 2 + ky ^ 2) + m ^ 2 := by
  have h0 : ((lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dirac2DSymbol m v kx ky) *ᵥ u = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hdet0 : ((lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dirac2DSymbol m v kx ky).det = 0 := by
    by_contra hne
    have hu0 : u = 0 := by
      have hm := congrArg (((lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        dirac2DSymbol m v kx ky)⁻¹ *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hm
    exact hu hu0
  rw [dirac2DSymbol_charpoly] at hdet0
  have hC : ((lam ^ 2 : ℝ) : ℂ) = ((v ^ 2 * (kx ^ 2 + ky ^ 2) + m ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using sub_eq_zero.mp hdet0
  exact Complex.ofReal_injective hC

/-- Plane-wave equivalence for the uniform 2D Dirac operator (`eq:uniform_dirac_equation`). -/
theorem dirac2D_planeWave_iff (m v kx ky lam : ℝ) (c : Vec2C) (p : Vec2R) :
    let a : Fin 2 → Vec2R → ℂ := fun j q ↦
      c j * Complex.exp (Complex.I * ((kx * q 0 + ky * q 1 : ℝ) : ℂ))
    ![(m : ℂ) * a 0 p - Complex.I * (v : ℂ) * wirtingerDbar (a 1) p,
        -Complex.I * (v : ℂ) * wirtingerDz (a 0) p - (m : ℂ) * a 1 p] =
        (lam : ℂ) • ![a 0 p, a 1 p] ↔
      dirac2DSymbol m v kx ky *ᵥ c = (lam : ℂ) • c := by
  intro a
  let L : Vec2R →L[ℝ] ℂ :=
    (Complex.I * (kx : ℂ)) • Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
      (Complex.I * (ky : ℂ)) • Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  have hL : ∀ q : Vec2R, L q = Complex.I * ((kx * q 0 + ky * q 1 : ℝ) : ℂ) := fun q ↦ by
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast; ring
  have ha_fderiv : ∀ j : Fin 2, HasFDerivAt (a j)
      ((c j * Complex.exp (Complex.I * ((kx * p 0 + ky * p 1 : ℝ) : ℂ))) • L) p := fun j ↦ by
    have hfun : a j = fun q ↦ c j * Complex.exp (L q) := funext fun q ↦ by simp only [a, hL]
    have hcexp : HasFDerivAt (fun q ↦ Complex.exp (L q))
        ((Complex.exp (L p)) • L) p := by
      have hd := ((Complex.hasDerivAt_exp (L p)).hasFDerivAt.restrictScalars ℝ).comp
        p L.hasFDerivAt
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [smul_eq_mul, mul_comm]
    rw [hfun]
    have hmul := hcexp.const_mul (c j)
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [hL, smul_eq_mul, mul_assoc]
  have hd0 : ∀ j : Fin 2, coordDeriv 0 (a j) p = Complex.I * (kx : ℂ) * a j p := fun j ↦ by
    rw [coordDeriv_apply, (ha_fderiv j).fderiv]
    simp [L, stdBasis_apply, smul_eq_mul, a]
    ring
  have hd1 : ∀ j : Fin 2, coordDeriv 1 (a j) p = Complex.I * (ky : ℂ) * a j p := fun j ↦ by
    rw [coordDeriv_apply, (ha_fderiv j).fderiv]
    simp [L, stdBasis_apply, smul_eq_mul, a]
    ring
  set E : ℂ := Complex.exp (Complex.I * ((kx * p 0 + ky * p 1 : ℝ) : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have ha0 : a 0 p = c 0 * E := rfl
  have ha1 : a 1 p = c 1 * E := rfl
  have hrow0 : (m : ℂ) * a 0 p - Complex.I * (v : ℂ) * wirtingerDbar (a 1) p =
      ((m : ℂ) * c 0 + (v : ℂ) * ((kx : ℂ) + Complex.I * (ky : ℂ)) * c 1) * E := by
    rw [wirtingerDbar_apply, hd0 1, hd1 1, ha0, ha1]
    ring_nf; simp [Complex.I_pow_three]; ring
  have hrow1 : -Complex.I * (v : ℂ) * wirtingerDz (a 0) p - (m : ℂ) * a 1 p =
      ((v : ℂ) * ((kx : ℂ) - Complex.I * (ky : ℂ)) * c 0 - (m : ℂ) * c 1) * E := by
    rw [wirtingerDz_apply, hd0 0, hd1 0, ha0, ha1]
    ring_nf; simp [Complex.I_pow_three]; ring
  have hcomp : ∀ (u w : Vec2C), u = w ↔ u 0 = w 0 ∧ u 1 = w 1 := fun u w ↦
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  rw [hcomp, hcomp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hrow0, hrow1,
    dirac2DSymbol_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  rw [ha0, ha1]
  have hcancel : ∀ x y : ℂ, x * E = (lam : ℂ) * (y * E) ↔ x = (lam : ℂ) * y := fun x y ↦ by
    rw [← mul_assoc ((lam : ℂ)) y E]
    exact mul_left_inj' hE
  rw [hcancel, hcancel]
  refine and_congr ?_ ?_ <;> constructor <;> intro h <;> linear_combination h

/-- Parity mass reduction (lines 1202--1206): under a measure-preserving inversion or
reflection $P$ with $|\det P| = 1$ inverting $\delta\varepsilon \mapsto -\delta\varepsilon$ and
exchanging $\phi_0 \mapsto u \phi_1$ ($|u|^2 = 1$), $\int_\Omega \phi_0^\star \delta\varepsilon
\phi_0 = -\int_\Omega \phi_1^\star \delta\varepsilon \phi_1$, reducing `dirac_mass` to
$\frac{1}{2} \int_\Omega \phi_1^\star \delta\varepsilon \phi_1$ and `dirac_eigenvalue` to
$\delta k_0 / k_0$. -/
theorem parity_mass_reduction {P : Vec2R ≃L[ℝ] Vec2R}
    (hdet : |LinearMap.det (P : Vec2R →ₗ[ℝ] Vec2R)| = 1)
    {δε : Vec2R → ℂ} {φ : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R}
    (hΩ : (P : Vec2R → Vec2R) '' Ω = Ω)
    (hδε : ∀ x : Vec2R, δε (P x) = -δε x)
    {u : ℂ} (hu : starRingEnd ℂ u * u = 1)
    (hφ : ∀ x : Vec2R, φ 0 (P x) = u * φ 1 x) (k₀ δk₀ : ℂ) :
    let M00 : ℂ := ∫ x in Ω, starRingEnd ℂ (φ 0 x) * δε x * φ 0 x
    let M11 : ℂ := ∫ x in Ω, starRingEnd ℂ (φ 1 x) * δε x * φ 1 x
    M00 = -M11 ∧
      (4⁻¹ : ℂ) * (M11 - M00) = (2⁻¹ : ℂ) * M11 ∧
      δk₀ / k₀ + (4⁻¹ : ℂ) * (M00 + M11) = δk₀ / k₀ := by
  intro M00 M11
  have hM : M00 = -M11 := by
    dsimp only [M00, M11]
    rw [setIntegral_equiv_eq P hdet hΩ]
    have hcongr : ∫ x in Ω, starRingEnd ℂ (φ 0 (P x)) * δε (P x) * φ 0 (P x) =
        ∫ x in Ω, -(starRingEnd ℂ (φ 1 x) * δε x * φ 1 x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hφ x, hδε x, map_mul]
      calc starRingEnd ℂ u * starRingEnd ℂ (φ 1 x) * (-δε x) * (u * φ 1 x)
          = -(starRingEnd ℂ u * u) * (starRingEnd ℂ (φ 1 x) * δε x * φ 1 x) := by ring
        _ = -(starRingEnd ℂ (φ 1 x) * δε x * φ 1 x) := by rw [hu, neg_one_mul]
    rw [hcongr, integral_neg]
  refine ⟨hM, ?_, ?_⟩ <;> rw [hM] <;> ring

/-- Explicit unit-determinant linear equivalences for 2D inversion $x \mapsto -x$ and spatial
reflection $(x_0, x_1) \mapsto (-x_0, x_1)$ (supporting `parity_mass_reduction`). -/
theorem parity_linearEquiv_abs_det :
    let inv2D : Vec2R ≃L[ℝ] Vec2R :=
      { toLinearEquiv :=
          { toFun := fun x ↦ -x
            invFun := fun x ↦ -x
            left_inv := neg_neg
            right_inv := neg_neg
            map_add' := neg_add
            map_smul' := fun c x ↦ (smul_neg c x).symm }
        continuous_toFun := continuous_neg
        continuous_invFun := continuous_neg }
    let reflX2D : Vec2R ≃L[ℝ] Vec2R :=
      { toLinearEquiv :=
          { toFun := fun x ↦ ![-(x 0), x 1]
            invFun := fun x ↦ ![-(x 0), x 1]
            left_inv := fun x ↦ by ext i; fin_cases i <;> simp
            right_inv := fun x ↦ by ext i; fin_cases i <;> simp
            map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
            map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
        continuous_toFun := continuous_pi fun i ↦ by
          fin_cases i
          · exact (continuous_apply 0).neg
          · exact continuous_apply 1
        continuous_invFun := continuous_pi fun i ↦ by
          fin_cases i
          · exact (continuous_apply 0).neg
          · exact continuous_apply 1 }
    |LinearMap.det (inv2D : Vec2R →ₗ[ℝ] Vec2R)| = 1 ∧
      |LinearMap.det (reflX2D : Vec2R →ₗ[ℝ] Vec2R)| = 1 := by
  intro inv2D reflX2D
  have h1 : (inv2D : Vec2R →ₗ[ℝ] Vec2R) =
      Matrix.toLin' (Matrix.of ![![(-1 : ℝ), 0], ![0, -1]]) := by
    ext x i; fin_cases i <;> simp [inv2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (reflX2D : Vec2R →ₗ[ℝ] Vec2R) =
      Matrix.toLin' (Matrix.of ![![(-1 : ℝ), 0], ![0, 1]]) := by
    ext x i; fin_cases i <;> simp [reflX2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h1, h2, LinearMap.det_toLin', LinearMap.det_toLin', Matrix.det_fin_two, Matrix.det_fin_two]
  norm_num

/-- Two-dimensional Jackiw--Rebbi domain-wall interface mode (`eq:jackiw-rebbi`):
$\psi(x, y) = \exp\!\left(-\frac{1}{v} \int_0^x m(t)\,dt + i k_y y\right)
\frac{1}{\sqrt{2}} \begin{pmatrix} 1 \\ i \end{pmatrix}$. -/
noncomputable def jackiwRebbiMode (m : ℝ → ℝ) (v ky : ℝ) (p : Vec2R) : Vec2C :=
  Complex.exp (((-(v⁻¹) * ∫ t in (0 : ℝ)..p 0, m t : ℝ) : ℂ) +
    Complex.I * ((ky * p 1 : ℝ) : ℂ)) • jackiwRebbiSpinor

lemma jackiwRebbiMode_def (m : ℝ → ℝ) (v ky : ℝ) :
    jackiwRebbiMode m v ky = fun p : Vec2R ↦
      Complex.exp (((-(v⁻¹) * ∫ t in (0 : ℝ)..p 0, m t : ℝ) : ℂ) +
        Complex.I * ((ky * p 1 : ℝ) : ℂ)) • jackiwRebbiSpinor := by rfl

@[simp, grind =]
lemma jackiwRebbiMode_apply (m : ℝ → ℝ) (v ky : ℝ) (p : Vec2R) :
    jackiwRebbiMode m v ky p =
      Complex.exp (((-(v⁻¹) * ∫ t in (0 : ℝ)..p 0, m t : ℝ) : ℂ) +
        Complex.I * ((ky * p 1 : ℝ) : ℂ)) • jackiwRebbiSpinor := by rfl

/-- Pointwise 2D massive Dirac eigenvalue equation at $p \in \mathbb{R}^2$ for spatially varying
mass $m : \mathbb{R} \to \mathbb{R}$, velocity $v$, and eigenvalue $\lambda$ (`eq:jackiw-rebbi`). -/
noncomputable def SolvesDirac2D (m : ℝ → ℝ) (v lam : ℝ) (ψ : Vec2R → Vec2C) (p : Vec2R) : Prop :=
  (∀ j : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q j) p) ∧
    ![(m (p 0) : ℂ) * ψ p 0 - Complex.I * (v : ℂ) * wirtingerDbar (fun q ↦ ψ q 1) p,
        -Complex.I * (v : ℂ) * wirtingerDz (fun q ↦ ψ q 0) p - (m (p 0) : ℂ) * ψ p 1] =
      (lam : ℂ) • ψ p

lemma SolvesDirac2D_def (m : ℝ → ℝ) (v lam : ℝ) (ψ : Vec2R → Vec2C) (p : Vec2R) :
    SolvesDirac2D m v lam ψ p ↔
      (∀ j : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q j) p) ∧
        ![(m (p 0) : ℂ) * ψ p 0 - Complex.I * (v : ℂ) * wirtingerDbar (fun q ↦ ψ q 1) p,
            -Complex.I * (v : ℂ) * wirtingerDz (fun q ↦ ψ q 0) p - (m (p 0) : ℂ) * ψ p 1] =
          (lam : ℂ) • ψ p := by rfl

@[simp, grind =]
lemma SolvesDirac2D_iff {m : ℝ → ℝ} {v lam : ℝ} {ψ : Vec2R → Vec2C} {p : Vec2R} :
    SolvesDirac2D m v lam ψ p ↔
      (∀ j : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q j) p) ∧
        ![(m (p 0) : ℂ) * ψ p 0 - Complex.I * (v : ℂ) *
              (coordDeriv 0 (fun q ↦ ψ q 1) p + Complex.I * coordDeriv 1 (fun q ↦ ψ q 1) p),
            -Complex.I * (v : ℂ) *
              (coordDeriv 0 (fun q ↦ ψ q 0) p - Complex.I * coordDeriv 1 (fun q ↦ ψ q 0) p) -
              (m (p 0) : ℂ) * ψ p 1] =
          (lam : ℂ) • ψ p := by
  rw [SolvesDirac2D_def, wirtingerDbar_apply, wirtingerDz_apply]

/-- The Jackiw--Rebbi ansatz `jackiwRebbiMode m v ky` solves the $x$-dependent 2D Dirac equation
for any continuous mass profile $m : \mathbb{R} \to \mathbb{R}$ and $v \neq 0$, with exact
eigenvalue $\lambda = -v k_y$ (`eq:jackiw-rebbi`). -/
theorem jackiwRebbiMode_solves_dirac {m : ℝ → ℝ} (hm : Continuous m) {v : ℝ} (hv : v ≠ 0)
    (ky : ℝ) (p : Vec2R) :
    SolvesDirac2D m v (-(v * ky)) (jackiwRebbiMode m v ky) p := by
  let ψ := jackiwRebbiMode m v ky
  change SolvesDirac2D m v (-(v * ky)) ψ p
  rw [SolvesDirac2D_iff]
  let P₀ : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let P₁ : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let θfun : Vec2R → ℂ := fun q ↦
    (((-(v⁻¹) * ∫ t in (0 : ℝ)..q 0, m t : ℝ) : ℂ) + Complex.I * ((ky * q 1 : ℝ) : ℂ))
  let Dθ : Vec2R →L[ℝ] ℂ :=
    (-(v⁻¹ * m (p 0))) • Complex.ofRealCLM.comp P₀ +
      (Complex.I * (ky : ℂ)) • Complex.ofRealCLM.comp P₁
  have hF0 : HasFDerivAt (fun q : Vec2R ↦ ∫ t in (0 : ℝ)..q 0, m t) ((m (p 0)) • P₀) p := by
    have hderiv := (hm.integral_hasStrictDerivAt 0 (p 0)).hasDerivAt
    refine (hderiv.hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [P₀, smul_eq_mul, mul_comm]
  have hθ : HasFDerivAt θfun Dθ p := by
    have h1 : HasFDerivAt (fun q : Vec2R ↦ ((-(v⁻¹) * ∫ t in (0 : ℝ)..q 0, m t : ℝ) : ℂ))
        ((-(v⁻¹ * m (p 0))) • Complex.ofRealCLM.comp P₀) p := by
      have hsc := Complex.ofRealCLM.hasFDerivAt.comp p (hF0.const_mul (-(v⁻¹)))
      refine hsc.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [P₀]; ring
    have h2 : HasFDerivAt (fun q : Vec2R ↦ Complex.I * ((ky * q 1 : ℝ) : ℂ))
        ((Complex.I * (ky : ℂ)) • Complex.ofRealCLM.comp P₁) p := by
      have hp1 : HasFDerivAt (fun q : Vec2R ↦ ((q 1 : ℝ) : ℂ)) (Complex.ofRealCLM.comp P₁) p :=
        Complex.ofRealCLM.hasFDerivAt.comp p P₁.hasFDerivAt
      have hm := hp1.const_mul (Complex.I * (ky : ℂ))
      have hfun : (fun q : Vec2R ↦ Complex.I * (ky : ℂ) * ((q 1 : ℝ) : ℂ)) =
          fun q : Vec2R ↦ Complex.I * ((ky * q 1 : ℝ) : ℂ) := funext fun q ↦ by push_cast; ring
      rwa [hfun] at hm
    exact h1.add h2
  have hexp : HasFDerivAt (fun q : Vec2R ↦ Complex.exp (θfun q))
      ((Complex.exp (θfun p)) • Dθ) p := by
    have hd := ((Complex.hasDerivAt_exp (θfun p)).hasFDerivAt.restrictScalars ℝ).comp p hθ
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hdiff_j : ∀ j : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q j) p := fun j ↦ by
    have hfun : (fun q ↦ ψ q j) = fun q ↦ Complex.exp (θfun q) * jackiwRebbiSpinor j := rfl
    rw [hfun]; exact hexp.differentiableAt.mul_const _
  have hd_j : ∀ j i : Fin 2, coordDeriv i (fun q ↦ ψ q j) p =
      Dθ (stdBasis i) * ψ p j := fun j i ↦ by
    have hmul : HasFDerivAt (fun q ↦ ψ q j)
        ((jackiwRebbiSpinor j * Complex.exp (θfun p)) • Dθ) p := by
      have hm := hexp.mul_const (jackiwRebbiSpinor j)
      refine hm.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [smul_eq_mul]; ring
    rw [coordDeriv_apply, hmul.fderiv]
    simp only [smul_apply, smul_eq_mul]
    change (jackiwRebbiSpinor j * Complex.exp (θfun p)) * Dθ (stdBasis i) =
      Dθ (stdBasis i) * (Complex.exp (θfun p) * jackiwRebbiSpinor j)
    ring
  have hD0 : Dθ (stdBasis 0) = ((-(v⁻¹ * m (p 0)) : ℝ) : ℂ) := by
    simp [Dθ, P₀, P₁, stdBasis_apply, Complex.real_smul]
  have hD1 : Dθ (stdBasis 1) = Complex.I * (ky : ℂ) := by
    simp [Dθ, P₀, P₁, stdBasis_apply]
  have hspin : ψ p 1 = Complex.I * ψ p 0 := by
    simp [ψ, jackiwRebbiMode_apply, jackiwRebbiSpinor_zero, jackiwRebbiSpinor_one]; ring
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  refine ⟨hdiff_j, ?_⟩
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, hd_j, hD0, hD1, hspin]
    push_cast
    field_simp [hvC]
    ring_nf; simp [Complex.I_sq]
  · simp only [Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hd_j, hD0, hD1, hspin]
    push_cast
    field_simp [hvC]
    ring_nf; simp [Complex.I_sq]

private lemma intervalIntegral_realSign (x : ℝ) : ∫ t in (0 : ℝ)..x, realSign t = |x| := by
  rcases le_or_gt 0 x with hx | hx
  · have hcon : ∫ t in (0 : ℝ)..x, realSign t = ∫ t in (0 : ℝ)..x, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le hx] at ht
      exact realSign_of_pos ht.1
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, abs_of_nonneg hx]
  · rw [intervalIntegral.integral_symm]
    have hcon : ∫ t in x..(0 : ℝ), realSign t = ∫ t in x..(0 : ℝ), (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hae] with t ht0 ht
      rw [Set.uIoc_of_le hx.le] at ht
      have htn : t < 0 := lt_of_le_of_ne ht.2 ht0
      exact realSign_of_neg htn
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, zero_sub, mul_neg_one, neg_neg,
      abs_of_neg hx]

private lemma norm_jackiwRebbiSpinor :
    ‖jackiwRebbiSpinor‖ = (Real.sqrt 2)⁻¹ ∧
      Real.sqrt (∑ j : Fin 2, ‖jackiwRebbiSpinor j‖ ^ 2) = 1 := by
  have hr : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h0 : ‖jackiwRebbiSpinor 0‖ = (Real.sqrt 2)⁻¹ := by
    rw [jackiwRebbiSpinor_zero, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr]
  have h1 : ‖jackiwRebbiSpinor 1‖ = (Real.sqrt 2)⁻¹ := by
    rw [jackiwRebbiSpinor_one, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr]
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ (h0 ▸ norm_le_pi_norm jackiwRebbiSpinor 0)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · exact h0.le
    · exact h1.le
  · rw [Fin.sum_univ_two, h0, h1]
    have hsq : ((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, Real.sqrt_one]

/-- Step-mass Jackiw--Rebbi decay and half-plane Cauchy--Riemann holomorphy (`eq:jackiw-rebbi`):
for $v > 0$, $k_y < 0$ ($\lambda = -v k_y > 0$), and $m(x) = \lambda\,\mathrm{sign}(x)$,
`jackiwRebbiMode m v ky` equals $\exp(-|k_y||x| + i k_y y)\frac{1}{\sqrt{2}}(1, i)^T$, decays
exponentially as $|x| \to \infty$, solves the 2D Dirac equation for all $x \neq 0$, is holomorphic
in $\mathcal{Z} = x + i y$ on $x > 0$ (`wirtingerDbar = 0`), and is anti-holomorphic (holomorphic
in $\mathcal{Z}^\star = x - i y$) on $x < 0$ (`wirtingerDz = 0`). -/
theorem jackiwRebbiMode_step_decay_and_holomorphy {v ky : ℝ} (hv : 0 < v) (hky : ky < 0) :
    let lam : ℝ := -(v * ky)
    let m : ℝ → ℝ := fun t ↦ lam * realSign t
    let ψ := jackiwRebbiMode m v ky
    (∀ p : Vec2R, ψ p = Complex.exp (((-|ky| * |p 0| : ℝ) : ℂ) +
        Complex.I * ((ky * p 1 : ℝ) : ℂ)) • jackiwRebbiSpinor) ∧
      (∀ p : Vec2R, ‖ψ p‖ = (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * |p 0|)) ∧
      (∀ p : Vec2R, Real.sqrt (∑ j : Fin 2, ‖ψ p j‖ ^ 2) = Real.exp (-|ky| * |p 0|)) ∧
      Tendsto (fun p : Vec2R ↦ ‖ψ p‖)
        (Filter.comap (fun p : Vec2R ↦ |p 0|) Filter.atTop) (𝓝 0) ∧
      (∀ p : Vec2R, p 0 ≠ 0 → SolvesDirac2D m v lam ψ p) ∧
      (∀ p : Vec2R, 0 < p 0 → ∀ j : Fin 2,
        wirtingerDbar (fun q ↦ ψ q j) p = 0 ∧
        DifferentiableAt ℂ (fun z ↦ ψ (planarComplexEquiv.symm z) j) (planarComplexEquiv p)) ∧
      (∀ p : Vec2R, p 0 < 0 → ∀ j : Fin 2,
        wirtingerDz (fun q ↦ ψ q j) p = 0 ∧
        DifferentiableAt ℂ (fun z ↦ ψ (planarComplexEquiv.symm (starRingEnd ℂ z)) j)
          (starRingEnd ℂ (planarComplexEquiv p))) := by
  intro lam m ψ
  have hformula : ∀ p : Vec2R, ψ p = Complex.exp (((-|ky| * |p 0| : ℝ) : ℂ) +
      Complex.I * ((ky * p 1 : ℝ) : ℂ)) • jackiwRebbiSpinor := fun p ↦ by
    simp only [ψ, jackiwRebbiMode_apply, m]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_realSign]
    have hcoeff : -(v⁻¹) * (lam * |p 0|) = -|ky| * |p 0| := by
      dsimp only [lam]; rw [abs_of_neg hky]; field_simp [hv.ne']
    rw [hcoeff]
  have hnorm_phase : ∀ p : Vec2R, ‖Complex.exp (((-|ky| * |p 0| : ℝ) : ℂ) +
      Complex.I * ((ky * p 1 : ℝ) : ℂ))‖ = Real.exp (-|ky| * |p 0|) := fun p ↦ by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hnorm : ∀ p : Vec2R, ‖ψ p‖ = (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * |p 0|) := fun p ↦ by
    rw [hformula p, norm_smul, hnorm_phase p, norm_jackiwRebbiSpinor.1, mul_comm]
  have hl2 : ∀ p : Vec2R, Real.sqrt (∑ j : Fin 2, ‖ψ p j‖ ^ 2) = Real.exp (-|ky| * |p 0|) :=
    fun p ↦ by
    have hsm : ∀ j : Fin 2, ‖ψ p j‖ ^ 2 =
        (Real.exp (-|ky| * |p 0|)) ^ 2 * ‖jackiwRebbiSpinor j‖ ^ 2 := fun j ↦ by
      rw [hformula p, Pi.smul_apply, smul_eq_mul, norm_mul, hnorm_phase p, mul_pow]
    simp only [hsm, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, norm_jackiwRebbiSpinor.2,
      mul_one]
  have htend : Tendsto (fun p : Vec2R ↦ ‖ψ p‖)
      (Filter.comap (fun p : Vec2R ↦ |p 0|) Filter.atTop) (𝓝 0) := by
    have hfn : (fun p : Vec2R ↦ ‖ψ p‖) =
        fun p ↦ (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * |p 0|) := funext hnorm
    rw [hfn]
    have hk_pos : 0 < |ky| := abs_pos.mpr hky.ne
    have hlin : Tendsto (fun r : ℝ ↦ |ky| * r) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hk_pos Filter.tendsto_id
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(|ky| * r))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hsc : Tendsto (fun r : ℝ ↦ (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * r)) Filter.atTop (𝓝 0) := by
      simpa [neg_mul] using hexp.const_mul (Real.sqrt 2)⁻¹
    exact hsc.comp Filter.tendsto_comap
  let posMode : Vec2R → Vec2C := fun q ↦
    Complex.exp (-(((|ky| : ℝ) : ℂ) * planarComplexEquiv q)) • jackiwRebbiSpinor
  let negMode : Vec2R → Vec2C := fun q ↦
    Complex.exp (((|ky| : ℝ) : ℂ) * starRingEnd ℂ (planarComplexEquiv q)) • jackiwRebbiSpinor
  have hpos_eq : ∀ q : Vec2R, 0 < q 0 → ψ q = posMode q := fun q hq ↦ by
    rw [hformula q]
    congr 2
    rw [abs_of_pos hq, abs_of_neg hky, planarComplexEquiv_apply]
    push_cast; ring
  have hneg_eq : ∀ q : Vec2R, q 0 < 0 → ψ q = negMode q := fun q hq ↦ by
    rw [hformula q]
    congr 2
    rw [abs_of_neg hq, abs_of_neg hky, planarComplexEquiv_apply, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  have hpos_fderiv : ∀ q : Vec2R, HasFDerivAt (fun r ↦ posMode r)
      (((-(((|ky| : ℝ) : ℂ)) * Complex.exp (-(((|ky| : ℝ) : ℂ) * planarComplexEquiv q))) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
          Complex.I • Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)))
        |> fun L ↦ L.smulRight jackiwRebbiSpinor) q := by
    intro q
    let L0 : Vec2R →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
        Complex.I • Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    have hL0 : ∀ r : Vec2R, L0 r = planarComplexEquiv r := fun r ↦ by
      simp [L0, mul_comm, planarComplexEquiv_apply]
    have harg : HasFDerivAt (fun r ↦ -(((|ky| : ℝ) : ℂ) * planarComplexEquiv r))
        ((-(((|ky| : ℝ) : ℂ))) • L0) q := by
      have h0 : HasFDerivAt L0 L0 q := L0.hasFDerivAt
      have hfun : (fun r ↦ -((|ky| : ℝ) : ℂ) * L0 r) =
          fun r ↦ -(((|ky| : ℝ) : ℂ) * planarComplexEquiv r) :=
        funext fun r ↦ by rw [hL0 r]; ring
      rw [← hfun]; exact h0.const_mul (-(((|ky| : ℝ) : ℂ)))
    have hce :=
      ((Complex.hasDerivAt_exp (-(((|ky| : ℝ) : ℂ) *
        planarComplexEquiv q))).hasFDerivAt.restrictScalars ℝ).comp q harg
    have hce' : HasFDerivAt (fun r ↦ Complex.exp (-(((|ky| : ℝ) : ℂ) * planarComplexEquiv r)))
        ((-(((|ky| : ℝ) : ℂ)) * Complex.exp (-(((|ky| : ℝ) : ℂ) * planarComplexEquiv q))) • L0)
        q := by
      refine hce.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [smul_eq_mul]; ring
    exact hce'.smul_const jackiwRebbiSpinor
  have hneg_fderiv : ∀ q : Vec2R, HasFDerivAt (fun r ↦ negMode r)
      (((((|ky| : ℝ) : ℂ) * Complex.exp (((|ky| : ℝ) : ℂ) * starRingEnd ℂ (planarComplexEquiv q))) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) -
          Complex.I • Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)))
        |> fun L ↦ L.smulRight jackiwRebbiSpinor) q := by
    intro q
    let L1 : Vec2R →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) -
        Complex.I • Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    have hL1 : ∀ r : Vec2R, L1 r = starRingEnd ℂ (planarComplexEquiv r) := fun r ↦ by
      simp [L1, planarComplexEquiv_apply, map_add, map_mul, Complex.conj_I,
        Complex.conj_ofReal, sub_eq_add_neg, mul_comm]
    have harg : HasFDerivAt (fun r ↦ ((|ky| : ℝ) : ℂ) * starRingEnd ℂ (planarComplexEquiv r))
        ((((|ky| : ℝ) : ℂ)) • L1) q := by
      have h0 : HasFDerivAt L1 L1 q := L1.hasFDerivAt
      have hfun : (fun r ↦ ((|ky| : ℝ) : ℂ) * L1 r) =
          fun r ↦ ((|ky| : ℝ) : ℂ) * starRingEnd ℂ (planarComplexEquiv r) :=
        funext fun r ↦ by rw [hL1 r]
      rw [← hfun]; exact h0.const_mul (((|ky| : ℝ) : ℂ))
    have hce := ((Complex.hasDerivAt_exp (((|ky| : ℝ) : ℂ) *
      starRingEnd ℂ (planarComplexEquiv q))).hasFDerivAt.restrictScalars ℝ).comp q harg
    have hce' : HasFDerivAt (fun r ↦ Complex.exp (((|ky| : ℝ) : ℂ) *
        starRingEnd ℂ (planarComplexEquiv r)))
        (((((|ky| : ℝ) : ℂ) *
          Complex.exp (((|ky| : ℝ) : ℂ) * starRingEnd ℂ (planarComplexEquiv q))) • L1))
        q := by
      refine hce.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [smul_eq_mul]; ring
    exact hce'.smul_const jackiwRebbiSpinor
  have hopen_pos : IsOpen {q : Vec2R | 0 < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hopen_neg : IsOpen {q : Vec2R | q 0 < 0} := isOpen_lt (continuous_apply 0) continuous_const
  have hpos_sol : ∀ p : Vec2R, 0 < p 0 →
      (∀ j : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q j) p) ∧
      (∀ j : Fin 2, coordDeriv 0 (fun q ↦ ψ q j) p = -((|ky| : ℝ) : ℂ) * ψ p j ∧
        coordDeriv 1 (fun q ↦ ψ q j) p = -Complex.I * ((|ky| : ℝ) : ℂ) * ψ p j) := by
    intro p hp
    have hev : ψ =ᶠ[𝓝 p] posMode :=
      Filter.eventually_of_mem (hopen_pos.mem_nhds hp) hpos_eq
    have hψ_fderiv := (hpos_fderiv p).congr_of_eventuallyEq hev
    have hdiff : ∀ j : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q j) p := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).differentiableAt.comp p
        hψ_fderiv.differentiableAt
    refine ⟨hdiff, fun j ↦ ?_⟩
    have hj_eq : (fun q ↦ ψ q j) =ᶠ[𝓝 p] fun q ↦ posMode q j := hev.mono fun q hq ↦ congrFun hq j
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).hasFDerivAt.comp
      p (hpos_fderiv p)).congr_of_eventuallyEq hj_eq
    constructor <;> rw [coordDeriv_apply, hcomp.fderiv] <;>
      simp [stdBasis_apply, hpos_eq p hp, posMode] <;> ring
  have hneg_sol : ∀ p : Vec2R, p 0 < 0 →
      (∀ j : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q j) p) ∧
      (∀ j : Fin 2, coordDeriv 0 (fun q ↦ ψ q j) p = ((|ky| : ℝ) : ℂ) * ψ p j ∧
        coordDeriv 1 (fun q ↦ ψ q j) p = -Complex.I * ((|ky| : ℝ) : ℂ) * ψ p j) := by
    intro p hp
    have hev : ψ =ᶠ[𝓝 p] negMode :=
      Filter.eventually_of_mem (hopen_neg.mem_nhds hp) hneg_eq
    have hψ_fderiv := (hneg_fderiv p).congr_of_eventuallyEq hev
    have hdiff : ∀ j : Fin 2, DifferentiableAt ℝ (fun q ↦ ψ q j) p := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).differentiableAt.comp p
        hψ_fderiv.differentiableAt
    refine ⟨hdiff, fun j ↦ ?_⟩
    have hj_eq : (fun q ↦ ψ q j) =ᶠ[𝓝 p] fun q ↦ negMode q j := hev.mono fun q hq ↦ congrFun hq j
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).hasFDerivAt.comp
      p (hneg_fderiv p)).congr_of_eventuallyEq hj_eq
    constructor <;> rw [coordDeriv_apply, hcomp.fderiv] <;>
      simp [stdBasis_apply, hneg_eq p hp, negMode] <;> ring
  refine ⟨hformula, hnorm, hl2, htend, ?_, ?_, ?_⟩
  · intro p hp0
    rw [SolvesDirac2D_iff]
    have hspin : ψ p 1 = Complex.I * ψ p 0 := by
      simp [hformula p, jackiwRebbiSpinor_zero, jackiwRebbiSpinor_one]; ring
    rcases lt_or_gt_of_ne hp0 with hn | hp
    · obtain ⟨hdiff, hd⟩ := hneg_sol p hn
      refine ⟨hdiff, ?_⟩
      have hm_eq : m (p 0) = -lam := by simp [m, realSign_of_neg hn]
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, (hd 1).1, (hd 1).2, hm_eq,
          hspin]
        dsimp only [lam]; rw [abs_of_neg hky]; push_cast
        ring_nf; simp [Complex.I_sq]
      · simp only [Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, (hd 0).1, (hd 0).2, hm_eq,
          hspin]
        dsimp only [lam]; rw [abs_of_neg hky]; push_cast
        ring_nf; simp
    · obtain ⟨hdiff, hd⟩ := hpos_sol p hp
      refine ⟨hdiff, ?_⟩
      have hm_eq : m (p 0) = lam := by simp [m, realSign_of_pos hp]
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, (hd 1).1, (hd 1).2, hm_eq,
          hspin]
        dsimp only [lam]; rw [abs_of_neg hky]; push_cast
        ring_nf; simp [Complex.I_sq]
      · simp only [Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, (hd 0).1, (hd 0).2, hm_eq,
          hspin]
        dsimp only [lam]; rw [abs_of_neg hky]; push_cast
        ring_nf; simp [Complex.I_pow_three]
  · intro p hp j
    obtain ⟨hdiff, hd⟩ := hpos_sol p hp
    have hw : wirtingerDbar (fun q ↦ ψ q j) p = 0 := by
      rw [wirtingerDbar_apply, (hd j).1, (hd j).2]
      ring_nf; rw [Complex.I_sq]; ring
    exact ⟨hw, (wirtingerDbar_eq_zero_iff_differentiableAt_complex (hdiff j)).mp hw⟩
  · intro p hp j
    obtain ⟨_, hd⟩ := hneg_sol p hp
    have hwz : wirtingerDz (fun q ↦ ψ q j) p = 0 := by
      rw [wirtingerDz_apply, (hd j).1, (hd j).2]
      ring_nf; rw [Complex.I_sq]; ring
    have hev_z : (fun z ↦ ψ (planarComplexEquiv.symm (starRingEnd ℂ z)) j) =ᶠ[𝓝
        (starRingEnd ℂ (planarComplexEquiv p))]
        fun z ↦ Complex.exp (((|ky| : ℝ) : ℂ) * z) * jackiwRebbiSpinor j := by
      have hopenC : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
      have hmem : (starRingEnd ℂ (planarComplexEquiv p)).re < 0 := by
        simpa [planarComplexEquiv_apply] using hp
      refine Filter.eventually_of_mem (hopenC.mem_nhds hmem) fun z hz ↦ ?_
      have hre : (planarComplexEquiv.symm (starRingEnd ℂ z)) 0 < 0 := by simpa using hz
      dsimp only
      rw [hneg_eq _ hre]
      simp [negMode]
    have hdiff_exp : DifferentiableAt ℂ
        (fun z ↦ Complex.exp (((|ky| : ℝ) : ℂ) * z) * jackiwRebbiSpinor j)
        (starRingEnd ℂ (planarComplexEquiv p)) :=
      ((differentiableAt_id.const_mul (((|ky| : ℝ) : ℂ))).cexp.mul_const _)
    exact ⟨hwz, hdiff_exp.congr_of_eventuallyEq hev_z⟩

/-- Sign remark for  (lines 1206--1214):
1. When $m(x) = \lambda\,\mathrm{sign}(x)$ goes from $-\lambda$ to $+\lambda$ ($\lambda = -v k_y$)
   and $v > 0$, $k_y > 0$ ($\lambda < 0$), `jackiwRebbiMode` grows as
   $\frac{1}{\sqrt{2}} e^{+|k_y||x|}$ rather than decaying.
2. When $v > 0$, $k_y > 0$, and $m(x) = v k_y\,\mathrm{sign}(x)$ instead goes from $+\lambda$ to
   $-\lambda$, `jackiwRebbiMode` matches line 1212's literal expression
   $e^{-|k_y|(|x| - i y)}\frac{1}{\sqrt{2}}(1, i)^T$. -/
theorem jackiwRebbiMode_step_sign_remark {v ky : ℝ} (hv : 0 < v) (hky : 0 < ky) (p : Vec2R) :
    let lam : ℝ := -(v * ky)
    let mPlus : ℝ → ℝ := fun t ↦ lam * realSign t
    let mFlip : ℝ → ℝ := fun t ↦ (v * ky) * realSign t
    ‖jackiwRebbiMode mPlus v ky p‖ = (Real.sqrt 2)⁻¹ * Real.exp (|ky| * |p 0|) ∧
      jackiwRebbiMode mFlip v ky p =
        Complex.exp (-(((|ky| : ℝ) : ℂ) * (((|p 0| : ℝ) : ℂ) - Complex.I * (p 1 : ℂ)))) •
          jackiwRebbiSpinor := by
  intro lam mPlus mFlip
  refine ⟨?_, ?_⟩
  · have hm : jackiwRebbiMode mPlus v ky p =
        Complex.exp (((|ky| * |p 0| : ℝ) : ℂ) + Complex.I * ((ky * p 1 : ℝ) : ℂ)) •
          jackiwRebbiSpinor := by
      simp only [jackiwRebbiMode_apply, mPlus]
      rw [intervalIntegral.integral_const_mul, intervalIntegral_realSign]
      have hc : -(v⁻¹) * (lam * |p 0|) = |ky| * |p 0| := by
        dsimp only [lam]; rw [abs_of_pos hky]; field_simp [hv.ne']
      rw [hc]
    rw [hm, norm_smul, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, Complex.ofReal_im, sub_self, add_zero, norm_jackiwRebbiSpinor.1]
    ring
  · simp only [jackiwRebbiMode_apply, mFlip]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_realSign]
    congr 2
    have hc : -(v⁻¹) * (v * ky * |p 0|) = -(|ky| * |p 0|) := by
      rw [abs_of_pos hky]; field_simp [hv.ne']
    rw [hc, abs_of_pos hky]
    push_cast; ring

/-- Non-vacuity smooth Jackiw--Rebbi domain-wall soliton: for $v > 0$, $k_y < 0$
($\Lambda = -v k_y > 0$), the globally continuous profile
$m(x) = \Lambda \frac{x}{\sqrt{x^2 + 1}}$ solves the 2D Dirac equation at every $p \in \mathbb{R}^2$
(including the interface $p_0 = 0$) and decays exponentially as $|p_0| \to \infty$. -/
theorem jackiwRebbiMode_smooth_soliton_exists {v ky : ℝ} (hv : 0 < v) (hky : ky < 0) :
    let lam : ℝ := -(v * ky)
    let m : ℝ → ℝ := fun t ↦ lam * (t / Real.sqrt (t ^ 2 + 1))
    let ψ := jackiwRebbiMode m v ky
    Continuous m ∧
      (∀ p : Vec2R, SolvesDirac2D m v lam ψ p) ∧
      (∀ p : Vec2R, ‖ψ p‖ ≤ (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * (|p 0| - 1))) ∧
      Tendsto (fun p : Vec2R ↦ ‖ψ p‖)
        (Filter.comap (fun p : Vec2R ↦ |p 0|) Filter.atTop) (𝓝 0) := by
  intro lam m ψ
  have hpos_sq : ∀ t : ℝ, 0 < t ^ 2 + 1 := fun t ↦ by positivity
  have hm_cont : Continuous m := by
    refine continuous_const.mul (continuous_id.div ?_ fun t ↦ (Real.sqrt_pos.mpr (hpos_sq t)).ne')
    exact (continuous_pow 2 |>.add continuous_const).sqrt
  have hint_eq : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, m t = lam * (Real.sqrt (x ^ 2 + 1) - 1) := fun x ↦ by
    let F : ℝ → ℝ := fun t ↦ lam * (Real.sqrt (t ^ 2 + 1) - 1)
    have hF : ∀ t : ℝ, HasDerivAt F (m t) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const 1
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1))
          ((2 * t) / (2 * Real.sqrt (t ^ 2 + 1))) t :=
        h1.sqrt (hpos_sq t).ne'
      have h3 : HasDerivAt F (lam * ((2 * t) / (2 * Real.sqrt (t ^ 2 + 1)))) t :=
        (h2.sub_const 1).const_mul lam
      convert h3 using 1
      dsimp only [m]
      field_simp [(Real.sqrt_pos.mpr (hpos_sq t)).ne']
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun t _ ↦ hF t) (hm_cont.intervalIntegrable 0 x)
    have hF0 : F 0 = 0 := by simp [F]
    rw [heq, hF0, sub_zero]
  have hbound : ∀ p : Vec2R, ‖ψ p‖ ≤ (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * (|p 0| - 1)) := fun p ↦ by
    have hn : ‖ψ p‖ = (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * (Real.sqrt (p 0 ^ 2 + 1) - 1)) := by
      simp only [ψ, jackiwRebbiMode_apply, hint_eq, norm_smul, Complex.norm_exp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, Complex.ofReal_im, sub_self, add_zero, norm_jackiwRebbiSpinor.1]
      have hc : -(v⁻¹) * (lam * (Real.sqrt (p 0 ^ 2 + 1) - 1)) =
          -|ky| * (Real.sqrt (p 0 ^ 2 + 1) - 1) := by
        dsimp only [lam]; rw [abs_of_neg hky]; field_simp [hv.ne']
      rw [hc, mul_comm]
    rw [hn]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsqrt_ge : |p 0| ≤ Real.sqrt (p 0 ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [abs_nonneg ky]
  have htend : Tendsto (fun p : Vec2R ↦ ‖ψ p‖)
      (Filter.comap (fun p : Vec2R ↦ |p 0|) Filter.atTop) (𝓝 0) := by
    have hk_pos : 0 < |ky| := abs_pos.mpr hky.ne
    have hupper : Tendsto (fun p : Vec2R ↦ (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * (|p 0| - 1)))
        (Filter.comap (fun p : Vec2R ↦ |p 0|) Filter.atTop) (𝓝 0) := by
      have hlin : Tendsto (fun r : ℝ ↦ |ky| * (r - 1)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hk_pos (tendsto_id.atTop_add (tendsto_const_nhds))
      have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(|ky| * (r - 1)))) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      have hsc : Tendsto (fun r : ℝ ↦ (Real.sqrt 2)⁻¹ * Real.exp (-|ky| * (r - 1)))
          Filter.atTop (𝓝 0) := by
        simpa [neg_mul] using hexp.const_mul (Real.sqrt 2)⁻¹
      exact hsc.comp Filter.tendsto_comap
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun p ↦ norm_nonneg _) hbound
  exact ⟨hm_cont, fun p ↦ jackiwRebbiMode_solves_dirac hm_cont hv.ne' ky p, hbound, htend⟩

end Papers.arxiv_2202_08643

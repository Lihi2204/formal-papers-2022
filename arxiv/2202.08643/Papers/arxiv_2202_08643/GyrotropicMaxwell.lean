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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2202_08643.VolovikModeCounting

/-!
# Gyrotropic Electromagnetic Eigenstates, Berry Curvature, and Chern Number

Formalization of the continuous gyrotropic TM Maxwell eigensystem, Berry connection, cartesian
Berry curvature, first Chern number, and interface mode jump from Section VI of S. A. R.
Horsley, *Tutorial: Topology, waves, and the
refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `gyrotropicMaxwellSymbol_isHermitian`, `gyrotropicMaxwellSymbol_trace`,
  `gyrotropicMaxwellSymbol_charpoly`, `gyrotropicStatePMOrig_not_eigenvector_counterexample`,
  `gyrotropic_eigenvector_zero`, `gyrotropic_eigenvector_pm`, `gyrotropic_eigenstates_orthonormal`.
* `gyrotropicStereographicK`, `gyrotropicStateMinusSphere`, `gyrotropicStateMinus_stereographic`,
  `gyrotropicAzimuthalConnection_repaired`, `gyrotropicAzimuthalConnection_orig`,
  `gyrotropicLowerBandCurvature`, `gyrotropicLowerBand_chern_integral`,
  `gyrotropic_interface_mode_jump`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI (, lines 729–796):
* , , ,
  , , ,
  .

## Formalization Notes

In  and –,
$-i\alpha k_1, -i\alpha k_2$ solves $L(-\alpha, k_1, k_2)$ rather than $L(\alpha, k_1, k_2)$
(`gyrotropicStatePMOrig_not_eigenvector_counterexample`). With $+i\alpha k_1, +i\alpha k_2$,
$A_\phi = -\alpha / \sqrt{\cot^2(\theta/2) + \alpha^2}$, the cartesian Berry curvature is
$\alpha / (k_1^2 + k_2^2 + \alpha^2)^{3/2}$, and the Chern number is $\mathrm{sign}(\alpha)$
(jump $2$ across a sign change of $\alpha$).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter Electromagnetism
open scoped Matrix Topology

private lemma rpow_three_halves_eq_gyro {y : ℝ} (hy : 0 < y) :
    y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
    Real.rpow_add hy, Real.rpow_one]

/-- Hermiticity of the homogeneous planar gyrotropic TM Maxwell Fourier symbol. -/
theorem gyrotropicMaxwellSymbol_isHermitian (α k₁ k₂ : ℝ) :
    (gyrotropicMaxwellSymbol α k₁ k₂).IsHermitian := by
  rw [gyrotropicMaxwellSymbol_def, Matrix.IsHermitian]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Vanishing trace of the homogeneous gyrotropic TM Maxwell Fourier symbol. -/
theorem gyrotropicMaxwellSymbol_trace (α k₁ k₂ : ℝ) :
    (gyrotropicMaxwellSymbol α k₁ k₂).trace = 0 := by
  rw [gyrotropicMaxwellSymbol_def, Matrix.trace, Fin.sum_univ_three]; simp

/-- Characteristic polynomial $\det(\lambda I - L(\alpha, k_1, k_2)) = \lambda (\lambda^2 -
(k_1^2 + k_2^2 + \alpha^2))$. -/
theorem gyrotropicMaxwellSymbol_charpoly (α k₁ k₂ : ℝ) (lam : ℂ) :
    (lam • (1 : Mat3C) - gyrotropicMaxwellSymbol α k₁ k₂).det =
      lam * (lam ^ 2 - ((k₁ ^ 2 + k₂ ^ 2 + α ^ 2 : ℝ) : ℂ)) := by
  rw [gyrotropicMaxwellSymbol_def, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul, ↓reduceIte,
    Fin.isValue, zero_ne_one, one_ne_zero]
  norm_num; ring_nf; simp [Complex.I_sq]; ring

/-- Counterexample showing `gyrotropicStatePMOrig` fails the eigenvalue equation at
$\alpha = 1, k_1 = 1, k_2 = 0$ for both $\lambda = +\sqrt{2}$ and $\lambda = -\sqrt{2}$. -/
theorem gyrotropicStatePMOrig_not_eigenvector_counterexample :
    gyrotropicMaxwellSymbol 1 1 0 *ᵥ gyrotropicStatePMOrig 1 1 1 0 ≠
        ((Real.sqrt 2 : ℝ) : ℂ) • gyrotropicStatePMOrig 1 1 1 0 ∧
      gyrotropicMaxwellSymbol 1 1 0 *ᵥ gyrotropicStatePMOrig (-1) 1 1 0 ≠
        ((-(Real.sqrt 2) : ℝ) : ℂ) • gyrotropicStatePMOrig (-1) 1 1 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have h0 := congrFun h 0
    rw [gyrotropicMaxwellSymbol_def, gyrotropicStatePMOrig_def, gyrotropicStatePM_def] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.smul_apply,
      smul_eq_mul] at h0
    have him := congrArg Complex.im h0
    norm_num at him; nlinarith

/-- Longitudinal zero-eigenvalue eigenmode verification $L |\psi_0\rangle = 0$. -/
theorem gyrotropic_eigenvector_zero (α k₁ k₂ : ℝ) :
    gyrotropicMaxwellSymbol α k₁ k₂ *ᵥ gyrotropicStateZero α k₁ k₂ = 0 := by
  rw [gyrotropicMaxwellSymbol_def, gyrotropicStateZero_def]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Repaired nonzero-eigenvalue eigenmode verification
$L |\psi_\pm\rangle = (s \sqrt{k_1^2 + k_2^2 + \alpha^2}) |\psi_\pm\rangle$ for $s^2 = 1$. -/
theorem gyrotropic_eigenvector_pm {s : ℝ} (hs : s ^ 2 = 1) (α k₁ k₂ : ℝ) :
    gyrotropicMaxwellSymbol α k₁ k₂ *ᵥ gyrotropicStatePM s α k₁ k₂ =
      ((s * Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ) • gyrotropicStatePM s α k₁ k₂ := by
  rw [gyrotropicMaxwellSymbol_def, gyrotropicStatePM_def]
  have hSsq : ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ) ^ 2 =
      ((k₁ ^ 2 + k₂ ^ 2 + α ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ k₁ ^ 2 + k₂ ^ 2 + α ^ 2)
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hlam : ((s : ℂ) * ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ)) ^ 2 =
      ((k₁ ^ 2 + k₂ ^ 2 + α ^ 2 : ℝ) : ℂ) := by
    calc _ = (s : ℂ) ^ 2 * ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ) ^ 2 := by ring
      _ = _ := by rw [hsC, one_mul, hSsq]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hmul_inv : ((Real.sqrt 2 * Real.sqrt (k₁ ^ 2 + k₂ ^ 2) *
        Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ)⁻¹ := by
    push_cast; ring
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, hmul_inv]
    push_cast; ring_nf; simp only [hI2, hSsq, hsC]; push_cast; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, hmul_inv]
    push_cast; ring_nf; simp only [hI2, hSsq, hsC]; push_cast; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, hmul_inv]
    push_cast; ring

/-- Full orthonormality of the three repaired gyrotropic Maxwell eigenstates whenever
$(k_1, k_2) \neq (0, 0)$. -/
theorem gyrotropic_eigenstates_orthonormal (α k₁ k₂ : ℝ) (hk : (k₁, k₂) ≠ (0, 0)) :
    let v : Fin 3 → Vec3C :=
      ![gyrotropicStateZero α k₁ k₂, gyrotropicStatePM 1 α k₁ k₂, gyrotropicStatePM (-1) α k₁ k₂]
    ∀ m n : Fin 3, hermitianInner (v m) (v n) = if m = n then 1 else 0 := by
  have hksq_pos : 0 < k₁ ^ 2 + k₂ ^ 2 := by
    by_contra h; push Not at h; exact hk (Prod.ext (by nlinarith) (by nlinarith))
  have hSsq_pos : 0 < k₁ ^ 2 + k₂ ^ 2 + α ^ 2 := by positivity
  have hk_ne : ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hksq_pos).ne'
  have hS_ne : ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hSsq_pos).ne'
  have hrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hksqC : ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2) : ℝ) : ℂ) ^ 2 = ((k₁ ^ 2 + k₂ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hksq_pos.le
  have hSsqC : ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ) ^ 2 =
      ((k₁ ^ 2 + k₂ ^ 2 + α ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hSsq_pos.le
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  dsimp only
  intro m n
  fin_cases m <;> fin_cases n <;>
    simp [hermitianInner_apply, Fin.sum_univ_three, gyrotropicStateZero_def,
      gyrotropicStatePM_def] <;>
    field_simp [hk_ne, hS_ne, hrt2_ne] <;>
    ring_nf <;>
    simp only [Complex.I_sq, h2C, hksqC, hSsqC] <;>
    push_cast <;>
    ring

/-- Stereographic wavevector $(k_1, k_2) = (\cot(\theta/2)\cos\phi, \cot(\theta/2)\sin\phi)$. -/
noncomputable def gyrotropicStereographicK (θ φ : ℝ) : Vec2R :=
  ![Real.cot (θ / 2) * Real.cos φ, Real.cot (θ / 2) * Real.sin φ]

lemma gyrotropicStereographicK_def (θ φ : ℝ) :
    gyrotropicStereographicK θ φ =
      ![Real.cot (θ / 2) * Real.cos φ, Real.cot (θ / 2) * Real.sin φ] := by rfl

/-- Repaired lower-band gyrotropic eigenstate on the stereographic sphere carrying $+i\alpha
\cos\phi, +i\alpha\sin\phi$. -/
noncomputable def gyrotropicStateMinusSphere (α θ φ : ℝ) : Vec3C :=
  let c := Real.cot (θ / 2)
  let S := Real.sqrt (c ^ 2 + α ^ 2)
  ((Real.sqrt 2 * S : ℝ) : ℂ)⁻¹ •
    ![(S : ℂ) * (Real.sin φ : ℂ) + Complex.I * (α : ℂ) * (Real.cos φ : ℂ),
      -(S : ℂ) * (Real.cos φ : ℂ) + Complex.I * (α : ℂ) * (Real.sin φ : ℂ),
      (c : ℂ)]

lemma gyrotropicStateMinusSphere_def (α θ φ : ℝ) :
    gyrotropicStateMinusSphere α θ φ =
      let c := Real.cot (θ / 2)
      let S := Real.sqrt (c ^ 2 + α ^ 2)
      ((Real.sqrt 2 * S : ℝ) : ℂ)⁻¹ •
        ![(S : ℂ) * (Real.sin φ : ℂ) + Complex.I * (α : ℂ) * (Real.cos φ : ℂ),
          -(S : ℂ) * (Real.cos φ : ℂ) + Complex.I * (α : ℂ) * (Real.sin φ : ℂ),
          (c : ℂ)] := by rfl

private lemma cot_half_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < Real.cot (θ / 2) := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- Stereographic pullback identity for the repaired lower-band gyrotropic eigenmode. -/
theorem gyrotropicStateMinus_stereographic (α : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (φ : ℝ) :
    gyrotropicStatePM (-1) α (gyrotropicStereographicK θ φ 0) (gyrotropicStereographicK θ φ 1) =
      gyrotropicStateMinusSphere α θ φ := by
  have hcot_pos := cot_half_pos hθ0 hθpi
  have hksq : (Real.cot (θ / 2) * Real.cos φ) ^ 2 + (Real.cot (θ / 2) * Real.sin φ) ^ 2 =
      Real.cot (θ / 2) ^ 2 := by
    calc _ = Real.cot (θ / 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = Real.cot (θ / 2) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [gyrotropicStereographicK_def, gyrotropicStatePM_def, gyrotropicStateMinusSphere_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hksq, Real.sqrt_sq hcot_pos.le]
  generalize Real.cot (θ / 2) = cR at hcot_pos ⊢
  have hc_ne : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcot_pos.ne'
  ext i; fin_cases i <;>
  · simp [Pi.smul_apply]
    field_simp [hc_ne]

/-- Azimuthal Berry connection $A_\phi = -\alpha / \sqrt{\cot^2(\theta/2) + \alpha^2}$ of the
repaired lower-band gyrotropic eigenmode on the stereographic sphere. -/
theorem gyrotropicAzimuthalConnection_repaired (α : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (φ : ℝ) :
    abelianBerryConnection (fun p : Vec2R ↦ gyrotropicStateMinusSphere α (p 0) (p 1)) 1 ![θ, φ] =
      -((α / Real.sqrt (Real.cot (θ / 2) ^ 2 + α ^ 2) : ℝ) : ℂ) := by
  have hcot_pos := cot_half_pos hθ0 hθpi
  have hSpos : 0 < Real.sqrt (Real.cot (θ / 2) ^ 2 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set c := Real.cot (θ / 2)
  set S := Real.sqrt (c ^ 2 + α ^ 2)
  set N : ℂ := ((Real.sqrt 2 * S : ℝ) : ℂ)⁻¹
  have hd_phi : HasDerivAt (fun t : ℝ ↦ gyrotropicStateMinusSphere α θ t)
      (N • ![(S : ℂ) * (Real.cos φ : ℂ) - Complex.I * (α : ℂ) * (Real.sin φ : ℂ),
        (S : ℂ) * (Real.sin φ : ℂ) + Complex.I * (α : ℂ) * (Real.cos φ : ℂ), 0]) φ := by
    have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos φ : ℂ) φ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (Real.hasDerivAt_sin φ)).congr_deriv
        (by simp)
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin φ : ℂ)) φ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (Real.hasDerivAt_cos φ)).congr_deriv
        (by simp)
    have hc_fn : ∀ i : Fin 3, HasDerivAt (fun t : ℝ ↦ gyrotropicStateMinusSphere α θ t i)
        ((N • ![(S : ℂ) * (Real.cos φ : ℂ) - Complex.I * (α : ℂ) * (Real.sin φ : ℂ),
          (S : ℂ) * (Real.sin φ : ℂ) + Complex.I * (α : ℂ) * (Real.cos φ : ℂ), 0]) i) φ := by
      intro i; fin_cases i
      · refine (((hsin.const_mul (S : ℂ)).add (hcos.const_mul (Complex.I * (α : ℂ)))).const_mul N)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
            simp [gyrotropicStateMinusSphere_def, N, S, c])
          |>.congr_deriv (by simp [sub_eq_add_neg])
      · refine (((hcos.const_mul (-(S : ℂ))).add
            (hsin.const_mul (Complex.I * (α : ℂ)))).const_mul N)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
            simp [gyrotropicStateMinusSphere_def, N, S, c]) |>.congr_deriv (by simp)
      · exact (hasDerivAt_const φ (N * (c : ℂ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [gyrotropicStateMinusSphere_def, N, S, c])
          |>.congr_deriv (by simp)
    have hfd := (hasFDerivAt_pi.mpr fun i ↦ (hc_fn i).hasFDerivAt).hasDerivAt
    have hfun : (fun x : ℝ ↦ fun i : Fin 3 ↦ gyrotropicStateMinusSphere α θ x i) =
        fun x ↦ gyrotropicStateMinusSphere α θ x := rfl
    rw [hfun] at hfd
    exact hfd.congr_deriv (by ext i; fin_cases i <;> simp)
  have hdiff : DifferentiableAt ℝ (fun p : Vec2R ↦ gyrotropicStateMinusSphere α (p 0) (p 1))
      ![θ, φ] := by
    rw [differentiableAt_pi]; intro i
    have hp0 : DifferentiableAt ℝ (fun p : Vec2R ↦ p 0) ![θ, φ] :=
      (differentiableAt_pi.mp differentiableAt_id) 0
    have hp1 : DifferentiableAt ℝ (fun p : Vec2R ↦ p 1) ![θ, φ] :=
      (differentiableAt_pi.mp differentiableAt_id) 1
    have hcot_diff : DifferentiableAt ℝ (fun p : Vec2R ↦ Real.cot (p 0 / 2)) ![θ, φ] := by
      have hsin_ne : Real.sin (θ / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      have hdiv : DifferentiableAt ℝ (fun p : Vec2R ↦ p 0 / (2 : ℝ)) ![θ, φ] :=
        (hp0.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p ↦ by ring)
      have hcot' : DifferentiableAt ℝ Real.cot ((fun p : Vec2R ↦ p 0 / (2 : ℝ)) ![θ, φ]) := by
        have h : Real.cot = fun x ↦ Real.cos x / Real.sin x := by
          ext x; exact Real.cot_eq_cos_div_sin x
        rw [h]; exact Real.differentiableAt_cos.div Real.differentiableAt_sin hsin_ne
      exact hcot'.comp (g := Real.cot) ![θ, φ] hdiv
    have hS_diff : DifferentiableAt ℝ (fun p : Vec2R ↦
        Real.sqrt (Real.cot (p 0 / 2) ^ 2 + α ^ 2)) ![θ, φ] := by
      refine ((hcot_diff.pow 2).add_const (α ^ 2)).sqrt ?_
      change Real.cot (θ / 2) ^ 2 + α ^ 2 ≠ 0
      exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hcot_pos) (sq_nonneg α)).ne'
    have hN_diff : DifferentiableAt ℝ (fun p : Vec2R ↦
        ((Real.sqrt 2 * Real.sqrt (Real.cot (p 0 / 2) ^ 2 + α ^ 2) : ℝ) : ℂ)⁻¹) ![θ, φ] :=
      (Complex.ofRealCLM.differentiableAt.comp ![θ, φ] (hS_diff.const_mul (Real.sqrt 2))).inv
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hSpos.ne'))
    have hsin_d : DifferentiableAt ℝ (fun p : Vec2R ↦ (Real.sin (p 1) : ℂ)) ![θ, φ] :=
      Complex.ofRealCLM.differentiableAt.comp ![θ, φ] (Real.differentiableAt_sin.comp ![θ, φ] hp1)
    have hcos_d : DifferentiableAt ℝ (fun p : Vec2R ↦ (Real.cos (p 1) : ℂ)) ![θ, φ] :=
      Complex.ofRealCLM.differentiableAt.comp ![θ, φ] (Real.differentiableAt_cos.comp ![θ, φ] hp1)
    have hSC_d : DifferentiableAt ℝ (fun p : Vec2R ↦
        (Real.sqrt (Real.cot (p 0 / 2) ^ 2 + α ^ 2) : ℂ)) ![θ, φ] :=
      Complex.ofRealCLM.differentiableAt.comp ![θ, φ] hS_diff
    have hcC_d : DifferentiableAt ℝ (fun p : Vec2R ↦ (Real.cot (p 0 / 2) : ℂ)) ![θ, φ] :=
      Complex.ofRealCLM.differentiableAt.comp ![θ, φ] hcot_diff
    fin_cases i
    · exact (hN_diff.mul ((hSC_d.mul hsin_d).add (hcos_d.const_mul (Complex.I * (α : ℂ)))))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
          simp [gyrotropicStateMinusSphere_def])
    · exact (hN_diff.mul ((hSC_d.neg.mul hcos_d).add (hsin_d.const_mul (Complex.I * (α : ℂ)))))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
          simp [gyrotropicStateMinusSphere_def])
    · exact (hN_diff.mul hcC_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp [gyrotropicStateMinusSphere_def])
  have hcd : coordDeriv 1 (fun p : Vec2R ↦ gyrotropicStateMinusSphere α (p 0) (p 1)) ![θ, φ] =
      N • ![(S : ℂ) * (Real.cos φ : ℂ) - Complex.I * (α : ℂ) * (Real.sin φ : ℂ),
        (S : ℂ) * (Real.sin φ : ℂ) + Complex.I * (α : ℂ) * (Real.cos φ : ℂ), 0] := by
    rw [coordDeriv_apply]
    have hup : Function.update (![θ, φ] : Vec2R) 1 φ = ![θ, φ] := by
      ext j; fin_cases j <;> simp
    have hline : HasDerivAt (fun t : ℝ ↦ Function.update (![θ, φ] : Vec2R) 1 t)
        (stdBasis (1 : Fin 2)) φ := by
      simpa [stdBasis_def] using hasDerivAt_update (![θ, φ] : Vec2R) 1 φ
    have hcomp := (hup ▸ hdiff.hasFDerivAt).comp_hasDerivAt φ hline
    have heq : (fun p : Vec2R ↦ gyrotropicStateMinusSphere α (p 0) (p 1)) ∘
        Function.update (![θ, φ] : Vec2R) 1 = fun t : ℝ ↦ gyrotropicStateMinusSphere α θ t := by
      ext t i; simp
    rw [heq, hup] at hcomp
    exact hcomp.unique hd_phi
  rw [abelianBerryConnection_apply, hcd]
  simp only [hermitianInner_apply, Fin.sum_univ_three, gyrotropicStateMinusSphere_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, map_mul, map_add, map_neg, map_inv₀,
    Complex.conj_ofReal, Complex.conj_I]
  dsimp only [N, S, c]
  have hS_ne : ((Real.sqrt (Real.cot (θ / 2) ^ 2 + α ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hSpos.ne'
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have htrig : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  generalize ((Real.sqrt (Real.cot (θ / 2) ^ 2 + α ^ 2) : ℝ) : ℂ) = SC at hS_ne ⊢
  field_simp [hS_ne, hrt2_ne]
  ring_nf
  rw [hI2, h2C]
  linear_combination -(2 * (α : ℂ) * SC) * htrig

/-- Azimuthal Berry connection of the literal source vector (`-α` sign convention). -/
theorem gyrotropicAzimuthalConnection_orig (α : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (φ : ℝ) :
    abelianBerryConnection (fun p : Vec2R ↦ gyrotropicStateMinusSphere (-α) (p 0) (p 1)) 1 ![θ, φ] =
      ((α / Real.sqrt (Real.cot (θ / 2) ^ 2 + α ^ 2) : ℝ) : ℂ) := by
  rw [gyrotropicAzimuthalConnection_repaired (-α) hθ0 hθpi φ]; simp [neg_div]

private lemma gyrotropic_d1_matrix_elems (α k₁ k₂ : ℝ) :
    let d1L : Mat3C := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    let ksq := k₁ ^ 2 + k₂ ^ 2
    let k := Real.sqrt ksq
    let S := Real.sqrt (ksq + α ^ 2)
    hermitianInner (gyrotropicStatePM (-1) α k₁ k₂) (d1L *ᵥ gyrotropicStateZero α k₁ k₂) =
        ((Real.sqrt 2 * k * S ^ 2 : ℝ) : ℂ)⁻¹ *
          ((-(S : ℂ) * (k₁ : ℂ) - Complex.I * (α : ℂ) * (k₂ : ℂ)) * (Complex.I * (α : ℂ)) +
            (ksq : ℂ) * (k₂ : ℂ)) ∧
      hermitianInner (gyrotropicStateZero α k₁ k₂) (d1L *ᵥ gyrotropicStatePM (-1) α k₁ k₂) =
        ((Real.sqrt 2 * k * S ^ 2 : ℝ) : ℂ)⁻¹ *
          ((k₂ : ℂ) * (ksq : ℂ) -
            Complex.I * (α : ℂ) * (-(S : ℂ) * (k₁ : ℂ) + Complex.I * (α : ℂ) * (k₂ : ℂ))) := by
  dsimp only
  constructor <;>
  · simp [hermitianInner_apply, Fin.sum_univ_three, gyrotropicStateZero_def, gyrotropicStatePM_def]
    ring

private lemma gyrotropic_d2_matrix_elems (α k₁ k₂ : ℝ) :
    let d2L : Mat3C := Matrix.of ![![0, 0, -1], ![0, 0, 0], ![-1, 0, 0]]
    let ksq := k₁ ^ 2 + k₂ ^ 2
    let k := Real.sqrt ksq
    let S := Real.sqrt (ksq + α ^ 2)
    hermitianInner (gyrotropicStatePM (-1) α k₁ k₂) (d2L *ᵥ gyrotropicStateZero α k₁ k₂) =
        ((Real.sqrt 2 * k * S ^ 2 : ℝ) : ℂ)⁻¹ *
          (-((S : ℂ) * (k₂ : ℂ) - Complex.I * (α : ℂ) * (k₁ : ℂ)) * (Complex.I * (α : ℂ)) -
            (ksq : ℂ) * (k₁ : ℂ)) ∧
      hermitianInner (gyrotropicStateZero α k₁ k₂) (d2L *ᵥ gyrotropicStatePM (-1) α k₁ k₂) =
        ((Real.sqrt 2 * k * S ^ 2 : ℝ) : ℂ)⁻¹ *
          (-(k₁ : ℂ) * (ksq : ℂ) +
            Complex.I * (α : ℂ) * ((S : ℂ) * (k₂ : ℂ) + Complex.I * (α : ℂ) * (k₁ : ℂ))) := by
  dsimp only
  constructor <;>
  · simp [hermitianInner_apply, Fin.sum_univ_three, gyrotropicStateZero_def, gyrotropicStatePM_def]
    ring

private lemma gyrotropic_pm_matrix_elems (α k₁ k₂ : ℝ) :
    let d1L : Mat3C := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    let d2L : Mat3C := Matrix.of ![![0, 0, -1], ![0, 0, 0], ![-1, 0, 0]]
    hermitianInner (gyrotropicStatePM (-1) α k₁ k₂) (d1L *ᵥ gyrotropicStatePM 1 α k₁ k₂) = 0 ∧
      hermitianInner (gyrotropicStatePM 1 α k₁ k₂) (d2L *ᵥ gyrotropicStatePM (-1) α k₁ k₂) = 0 ∧
      hermitianInner (gyrotropicStatePM (-1) α k₁ k₂) (d2L *ᵥ gyrotropicStatePM 1 α k₁ k₂) = 0 ∧
      hermitianInner (gyrotropicStatePM 1 α k₁ k₂) (d1L *ᵥ gyrotropicStatePM (-1) α k₁ k₂) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [hermitianInner_apply, Fin.sum_univ_three, gyrotropicStatePM_def]
    ring

/-- Exact cartesian lower-band Berry curvature $\alpha / (k_1^2 + k_2^2 + \alpha^2)^{3/2}$ of the
repaired gyrotropic Maxwell eigenmode via `bandOperatorCurvature`. -/
theorem gyrotropicLowerBandCurvature (α k₁ k₂ : ℝ) (hk : (k₁, k₂) ≠ (0, 0)) :
    let S := Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2)
    let eig : Fin 3 → ℝ := ![0, S, -S]
    let v : Fin 3 → Vec3C :=
      ![gyrotropicStateZero α k₁ k₂, gyrotropicStatePM 1 α k₁ k₂, gyrotropicStatePM (-1) α k₁ k₂]
    let d1L : Mat3C := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    let d2L : Mat3C := Matrix.of ![![0, 0, -1], ![0, 0, 0], ![-1, 0, 0]]
    bandOperatorCurvature eig v d1L d2L 2 =
      ((α / (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  have hksq_pos : 0 < k₁ ^ 2 + k₂ ^ 2 := by
    by_contra h; push Not at h; exact hk (Prod.ext (by nlinarith) (by nlinarith))
  have hSsq_pos : 0 < k₁ ^ 2 + k₂ ^ 2 + α ^ 2 := by positivity
  have hSsqC : ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ) ^ 2 =
      ((k₁ ^ 2 + k₂ ^ 2 + α ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hSsq_pos.le
  have hksq_ne : ((k₁ ^ 2 + k₂ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hksq_pos.ne'
  have hSsq_ne : ((k₁ ^ 2 + k₂ ^ 2 + α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSsq_pos.ne'
  have hS_ne : ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hSsq_pos).ne'
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hksqC : ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2) : ℝ) : ℂ) ^ 2 = ((k₁ ^ 2 + k₂ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hksq_pos.le
  obtain ⟨hd1_a, hd1_b⟩ := gyrotropic_d1_matrix_elems α k₁ k₂
  obtain ⟨hd2_a, hd2_b⟩ := gyrotropic_d2_matrix_elems α k₁ k₂
  obtain ⟨hp1, hp2, hp3, hp4⟩ := gyrotropic_pm_matrix_elems α k₁ k₂
  dsimp only
  rw [bandOperatorCurvature_def, rpow_three_halves_eq_gyro hSsq_pos]
  simp only [Fin.sum_univ_three, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte,
    not_true_eq_false, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hd1_a, hd1_b, hd2_a, hd2_b, hp1, hp2, hp3, hp4]
  set ksq : ℂ := ((k₁ ^ 2 + k₂ ^ 2 : ℝ) : ℂ)
  set Ssq : ℂ := ((k₁ ^ 2 + k₂ ^ 2 + α ^ 2 : ℝ) : ℂ)
  set S : ℂ := ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ)
  have h0_comm :
      (((Real.sqrt 2 * Real.sqrt (k₁ ^ 2 + k₂ ^ 2) *
          Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ *
        ((-S * (k₁ : ℂ) - Complex.I * (α : ℂ) * (k₂ : ℂ)) * (Complex.I * (α : ℂ)) +
          ksq * (k₂ : ℂ))) *
      (((Real.sqrt 2 * Real.sqrt (k₁ ^ 2 + k₂ ^ 2) *
          Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ *
        (-(k₁ : ℂ) * ksq +
          Complex.I * (α : ℂ) * (S * (k₂ : ℂ) + Complex.I * (α : ℂ) * (k₁ : ℂ)))) -
      (((Real.sqrt 2 * Real.sqrt (k₁ ^ 2 + k₂ ^ 2) *
          Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ *
        (-(S * (k₂ : ℂ) - Complex.I * (α : ℂ) * (k₁ : ℂ)) * (Complex.I * (α : ℂ)) -
          ksq * (k₁ : ℂ))) *
      (((Real.sqrt 2 * Real.sqrt (k₁ ^ 2 + k₂ ^ 2) *
          Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ *
        ((k₂ : ℂ) * ksq -
          Complex.I * (α : ℂ) * (-S * (k₁ : ℂ) + Complex.I * (α : ℂ) * (k₂ : ℂ)))) =
      (Complex.I * (α : ℂ) * S) / Ssq := by
    have hksq_eq : ksq = (k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2 := by simp [ksq]
    have hSsq_eq : Ssq = ksq + (α : ℂ) ^ 2 := by simp [Ssq, ksq]
    have hinv2 : (((Real.sqrt 2 * Real.sqrt (k₁ ^ 2 + k₂ ^ 2) *
        Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 * ksq * Ssq ^ 2)⁻¹ := by
      have hprod : ((Real.sqrt 2 * Real.sqrt (k₁ ^ 2 + k₂ ^ 2) *
          Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ) ^ 2 = 2 * ksq * Ssq ^ 2 := by
        calc _ = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2) : ℝ) : ℂ) ^ 2 *
              (((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ) ^ 2) ^ 2 := by push_cast; ring
          _ = 2 * ksq * Ssq ^ 2 := by rw [h2C, hksqC, hSsqC]
      rw [inv_pow, hprod]
    have hnum :
        ((-S * (k₁ : ℂ) - Complex.I * (α : ℂ) * (k₂ : ℂ)) * (Complex.I * (α : ℂ)) +
            ksq * (k₂ : ℂ)) *
          (-(k₁ : ℂ) * ksq +
            Complex.I * (α : ℂ) * (S * (k₂ : ℂ) + Complex.I * (α : ℂ) * (k₁ : ℂ))) -
        (-(S * (k₂ : ℂ) - Complex.I * (α : ℂ) * (k₁ : ℂ)) * (Complex.I * (α : ℂ)) -
            ksq * (k₁ : ℂ)) *
          ((k₂ : ℂ) * ksq -
            Complex.I * (α : ℂ) * (-S * (k₁ : ℂ) + Complex.I * (α : ℂ) * (k₂ : ℂ))) =
        2 * Complex.I * (α : ℂ) * S * ksq * Ssq := by
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [hSsq_eq, hksq_eq]; ring_nf; simp only [hI3]; ring
    calc _ = (((Real.sqrt 2 * Real.sqrt (k₁ ^ 2 + k₂ ^ 2) *
            Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ)⁻¹) ^ 2 *
          (((-S * (k₁ : ℂ) - Complex.I * (α : ℂ) * (k₂ : ℂ)) * (Complex.I * (α : ℂ)) +
              ksq * (k₂ : ℂ)) *
            (-(k₁ : ℂ) * ksq + Complex.I * (α : ℂ) *
              (S * (k₂ : ℂ) + Complex.I * (α : ℂ) * (k₁ : ℂ))) -
          (-(S * (k₂ : ℂ) - Complex.I * (α : ℂ) * (k₁ : ℂ)) * (Complex.I * (α : ℂ)) -
              ksq * (k₁ : ℂ)) *
            ((k₂ : ℂ) * ksq - Complex.I * (α : ℂ) *
              (-S * (k₁ : ℂ) + Complex.I * (α : ℂ) * (k₂ : ℂ)))) := by ring
      _ = (2 * ksq * Ssq ^ 2)⁻¹ * (2 * Complex.I * (α : ℂ) * S * ksq * Ssq) := by
          rw [hinv2, hnum]
      _ = _ := by field_simp [hksq_ne, hSsq_ne]
  have hden0 : (((-Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) - 0) ^ 2 : ℝ) : ℂ) = Ssq := by
    rw [sub_zero, neg_sq]; dsimp only [Ssq]; exact_mod_cast Real.sq_sqrt hSsq_pos.le
  rw [h0_comm, hden0]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Complex.ofReal_div, Complex.ofReal_mul]
  simp only [mul_zero, sub_self, zero_div, add_zero]
  change -Complex.I * (Complex.I * (α : ℂ) * S / Ssq / Ssq) = (α : ℂ) / (Ssq * S)
  field_simp [hSsq_ne, hS_ne]
  rw [hSsqC, hI2]; ring

/-- Polar/radial first Chern number integral of the lower gyrotropic band for $\alpha \neq 0$:
$(2\pi)^{-1} \int_0^{2\pi} d\phi \int_0^\infty \frac{\alpha k}{(k^2 + \alpha^2)^{3/2}}\,dk =
\mathrm{sign}(\alpha)$. -/
theorem gyrotropicLowerBand_chern_integral {α : ℝ} (hα : α ≠ 0) :
    (2 * Real.pi)⁻¹ *
      (∫ _φ in (0 : ℝ)..(2 * Real.pi),
        ∫ k in Set.Ioi (0 : ℝ), α * k / (k ^ 2 + α ^ 2) ^ (3 / 2 : ℝ)) = realSign α := by
  have hrad : (∫ k in Set.Ioi (0 : ℝ), α * k / (k ^ 2 + α ^ 2) ^ (3 / 2 : ℝ)) = realSign α := by
    have hprim : ∀ k ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -α / Real.sqrt (t ^ 2 + α ^ 2))
        (α * k / (k ^ 2 + α ^ 2) ^ (3 / 2 : ℝ)) k := fun k _ ↦ by
      have hpos : 0 < k ^ 2 + α ^ 2 := by positivity
      have hsp : 0 < Real.sqrt (k ^ 2 + α ^ 2) := Real.sqrt_pos.mpr hpos
      have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + α ^ 2) (2 * k) k := by
        simpa using (hasDerivAt_pow 2 k).add_const (α ^ 2)
      have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + α ^ 2))
          (k / Real.sqrt (k ^ 2 + α ^ 2)) k := by
        refine ((Real.hasDerivAt_sqrt hpos.ne').comp k hbase).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        field_simp [hsp.ne']
      refine ((hasDerivAt_const k (-α)).div hsqrt hsp.ne').congr_deriv ?_
      rw [rpow_three_halves_eq_gyro hpos]; have hsq := Real.sq_sqrt hpos.le
      rw [hsq]
      calc (0 * Real.sqrt (k ^ 2 + α ^ 2) - -α * (k / Real.sqrt (k ^ 2 + α ^ 2))) /
              (k ^ 2 + α ^ 2)
          = (α * k / Real.sqrt (k ^ 2 + α ^ 2)) / (k ^ 2 + α ^ 2) := by ring
        _ = α * k / ((k ^ 2 + α ^ 2) * Real.sqrt (k ^ 2 + α ^ 2)) := by
            field_simp [hsp.ne', hpos.ne']
    have htend : Tendsto (fun t : ℝ ↦ -α / Real.sqrt (t ^ 2 + α ^ 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun t : ℝ ↦ |α| / t) ?_
        (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul |α|)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      have hle : t ≤ Real.sqrt (t ^ 2 + α ^ 2) := by
        calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
          _ ≤ Real.sqrt (t ^ 2 + α ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg α))
      exact div_le_div_of_nonneg_left (abs_nonneg α) ht hle
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · rw [integral_Ioi_of_hasDerivAt_of_nonpos' hprim
        (fun k hk ↦ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg.le hk.le)
          (Real.rpow_nonneg (by positivity) _)) htend, realSign_of_neg hneg]
      simp only [sq, zero_mul, zero_add, Real.sqrt_mul_self_eq_abs, abs_of_neg hneg]
      field_simp [hneg.ne]; ring
    · rw [integral_Ioi_of_hasDerivAt_of_nonneg' hprim
        (fun k hk ↦ div_nonneg (mul_nonneg hpos.le hk.le) (Real.rpow_nonneg (by positivity) _))
        htend, realSign_of_pos hpos]
      simp only [sq, zero_mul, zero_add, Real.sqrt_mul_self_eq_abs, abs_of_pos hpos]
      field_simp [hpos.ne']; ring
  rw [hrad, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- Interface mode jump $N = \mathrm{Ch}_1(\alpha_+) - \mathrm{Ch}_1(\alpha_-) = (+1) - (-1) = 2$
across a sign reversal $\alpha_- < 0 < \alpha_+$ of the gyrotropy parameter. -/
theorem gyrotropic_interface_mode_jump {αMinus αPlus : ℝ} (hneg : αMinus < 0) (hpos : 0 < αPlus) :
    ((2 * Real.pi)⁻¹ * (∫ _φ in (0 : ℝ)..(2 * Real.pi),
        ∫ k in Set.Ioi (0 : ℝ), αPlus * k / (k ^ 2 + αPlus ^ 2) ^ (3 / 2 : ℝ))) -
      ((2 * Real.pi)⁻¹ * (∫ _φ in (0 : ℝ)..(2 * Real.pi),
          ∫ k in Set.Ioi (0 : ℝ), αMinus * k / (k ^ 2 + αMinus ^ 2) ^ (3 / 2 : ℝ))) = 2 := by
  rw [gyrotropicLowerBand_chern_integral hpos.ne', gyrotropicLowerBand_chern_integral hneg.ne,
    realSign_of_pos hpos, realSign_of_neg hneg]
  norm_num

end Papers.arxiv_2202_08643

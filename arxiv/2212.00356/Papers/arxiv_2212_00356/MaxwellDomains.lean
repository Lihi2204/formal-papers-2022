module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, Rune Mittet,
   "Controlled-source electromagnetic modelling using high order finite-difference time-domain
   method on a nonuniform grid", arXiv:2212.00356, https://arxiv.org/abs/2212.00356, DOI:
   https://doi.org/10.1190/geo2022-0134.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Conductivity Tensors and Frequency-Domain Diffusion-to-Wave Correspondence (`arXiv:2212.00356`)

Formalizes the 3D vertical transverse isotropic (VTI) and isotropic conductivity tensors, the
fictitious complex angular frequency $\omega' = (1 + i)\sqrt{\omega \omega_0}$, the correspondence
scaling factor $\gamma = \frac{1 - i}{2}\sqrt{\omega / \omega_0}$, spatial partial derivatives
and curl of 3D complex vector fields on `EuclideanSpace ℝ (Fin 3)`, and the exact equivalence
between the frequency-domain quasi-static diffusive Maxwell system and the fictitious wave-domain
Maxwell system under $\sigma = 2\omega_0 \varepsilon$.

## Main declarations

* `Papers.arxiv_2212_00356.vtiConductivity`, `Papers.arxiv_2212_00356.isotropicConductivity`,
  `Papers.arxiv_2212_00356.IsIsotropicConductivity`,
  `Papers.arxiv_2212_00356.vtiAnisotropyRatio`: diagonal symmetric 3×3 VTI and isotropic
  conductivity tensors and resistivity anisotropy ratio.
* `Papers.arxiv_2212_00356.fictitiousFreq`, `Papers.arxiv_2212_00356.correspondenceFactor`,
  `Papers.arxiv_2212_00356.norm_exp_I_mul_fictitiousFreq_mul_t`,
  `Papers.arxiv_2212_00356.damping_strictAnti_in_freq`: fictitious complex frequency,
  correspondence factor, algebraic identities, and exponential damping monotonicity.
* `Papers.arxiv_2212_00356.complexPartialDeriv`, `Papers.arxiv_2212_00356.complexCurl`,
  `Papers.arxiv_2212_00356.HasAxisDerivsAt`: spatial partial derivatives and curl on
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2212_00356.IsFreqDiffusiveMaxwell`, `Papers.arxiv_2212_00356.IsFreqWaveMaxwell`,
  `Papers.arxiv_2212_00356.isFreqDiffusiveMaxwell_iff_isFreqWaveMaxwell`: frequency-domain
  diffusive and fictitious wave Maxwell equations and their exact correspondence principle.

## Source correspondence

Formalizes Section 2 (`eq:freq`, `eq:mittet`, `eq:omega_`, `eq:correspondence`, conductivity
definitions, and Subsection 2.4 damping rate comparison) and the VTI anisotropy definition in
Section 3.2 of `HFD_CSEM_NUgrid.tex` (`arXiv:2212.00356`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_00356

/-! ### 3D Conductivity Tensors -/

/-- Diagonal 3×3 conductivity tensor for a vertical transverse isotropic (VTI) medium with
horizontal conductivity `σh` (`σ_{xx} = σ_{yy} = σh`) and vertical conductivity `σv`
(`σ_{zz} = σv`). -/
def vtiConductivity (σh σv : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![σh, σh, σv]

theorem vtiConductivity_def (σh σv : ℝ) :
    vtiConductivity σh σv = Matrix.diagonal ![σh, σh, σv] := rfl

@[simp, grind =]
theorem vtiConductivity_apply (σh σv : ℝ) (i j : Fin 3) :
    vtiConductivity σh σv i j = if i = j then ![σh, σh, σv] i else 0 := by
  simp [vtiConductivity, Matrix.diagonal]

/-- Isotropic 3×3 conductivity tensor `σ₀ I₃` with equal diagonal entries `σ₀`. -/
def isotropicConductivity (σ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  vtiConductivity σ₀ σ₀

theorem isotropicConductivity_def (σ₀ : ℝ) :
    isotropicConductivity σ₀ = vtiConductivity σ₀ σ₀ := rfl

@[simp, grind =]
theorem isotropicConductivity_apply (σ₀ : ℝ) (i j : Fin 3) :
    isotropicConductivity σ₀ i j = if i = j then σ₀ else 0 := by
  fin_cases i <;> simp [isotropicConductivity, vtiConductivity_apply]

/-- Predicate asserting that a 3×3 conductivity tensor `σ` is isotropic (`σ = σ₀ I₃` for some
scalar conductivity `σ₀ : ℝ`). -/
def IsIsotropicConductivity (σ : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ σ₀ : ℝ, σ = isotropicConductivity σ₀

theorem isIsotropicConductivity_iff (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    IsIsotropicConductivity σ ↔ ∃ σ₀ : ℝ, σ = isotropicConductivity σ₀ := Iff.rfl

/-- Every VTI conductivity tensor is symmetric. -/
@[simp]
theorem vtiConductivity_isSymm (σh σv : ℝ) : (vtiConductivity σh σv).IsSymm := by
  rw [vtiConductivity_def]
  exact Matrix.isSymm_diagonal _

/-- Every isotropic conductivity tensor is symmetric. -/
@[simp]
theorem isotropicConductivity_isSymm (σ₀ : ℝ) : (isotropicConductivity σ₀).IsSymm :=
  vtiConductivity_isSymm σ₀ σ₀

/-- Every isotropic conductivity tensor satisfies `IsIsotropicConductivity`. -/
@[simp]
theorem isIsotropicConductivity_isotropic (σ₀ : ℝ) :
    IsIsotropicConductivity (isotropicConductivity σ₀) :=
  ⟨σ₀, rfl⟩

/-- VTI anisotropy ratio `λ = ρv / ρh` defined as the ratio of vertical to horizontal
resistivity. -/
noncomputable def vtiAnisotropyRatio (ρh ρv : ℝ) : ℝ :=
  ρv / ρh

theorem vtiAnisotropyRatio_def (ρh ρv : ℝ) :
    vtiAnisotropyRatio ρh ρv = ρv / ρh := rfl

/-- For nonzero horizontal and vertical conductivities `σh` and `σv` with reciprocals
`ρh = σh⁻¹` and `ρv = σv⁻¹`, the VTI anisotropy ratio `ρv / ρh` equals `σh / σv`. -/
theorem vtiAnisotropyRatio_eq_conductivity_ratio {σh σv : ℝ} (hσh : σh ≠ 0) (hσv : σv ≠ 0) :
    vtiAnisotropyRatio σh⁻¹ σv⁻¹ = σh / σv := by
  rw [vtiAnisotropyRatio_def]
  field_simp

/-! ### Fictitious Complex Frequency and Correspondence Factor -/

/-- Fictitious complex angular frequency `ω' = (1 + i) √(ω ω₀)` mapping the quasi-static
diffusive Maxwell system at angular frequency `ω` to a fictitious wave-domain system with
reference frequency `ω₀`. -/
noncomputable def fictitiousFreq (ω ω₀ : ℝ) : ℂ :=
  (1 + Complex.I) * Real.sqrt (ω * ω₀)

theorem fictitiousFreq_def (ω ω₀ : ℝ) :
    fictitiousFreq ω ω₀ = (1 + Complex.I) * Real.sqrt (ω * ω₀) := rfl

@[simp, grind =]
theorem fictitiousFreq_re (ω ω₀ : ℝ) :
    (fictitiousFreq ω ω₀).re = Real.sqrt (ω * ω₀) := by
  simp [fictitiousFreq]

@[simp, grind =]
theorem fictitiousFreq_im (ω ω₀ : ℝ) :
    (fictitiousFreq ω ω₀).im = Real.sqrt (ω * ω₀) := by
  simp [fictitiousFreq]

/-- Correspondence scaling factor `γ = ((1 - i) / 2) √(ω / ω₀)` relating magnetic fields and
electric current sources between the diffusive and fictitious wave domains
(`γ = √(-i ω / (2 ω₀))` on the principal branch). -/
noncomputable def correspondenceFactor (ω ω₀ : ℝ) : ℂ :=
  ((1 - Complex.I) / 2) * Real.sqrt (ω / ω₀)

theorem correspondenceFactor_def (ω ω₀ : ℝ) :
    correspondenceFactor ω ω₀ = ((1 - Complex.I) / 2) * Real.sqrt (ω / ω₀) := rfl

@[simp, grind =]
theorem correspondenceFactor_re (ω ω₀ : ℝ) :
    (correspondenceFactor ω ω₀).re = Real.sqrt (ω / ω₀) / 2 := by
  simp [correspondenceFactor]
  ring

@[simp, grind =]
theorem correspondenceFactor_im (ω ω₀ : ℝ) :
    (correspondenceFactor ω ω₀).im = -(Real.sqrt (ω / ω₀) / 2) := by
  simp [correspondenceFactor]
  ring

/-- For positive `ω` and `ω₀`, the correspondence factor `γ` is nonzero. -/
theorem correspondenceFactor_ne_zero {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    correspondenceFactor ω ω₀ ≠ 0 := by
  rw [correspondenceFactor_def]
  apply mul_ne_zero
  · intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (div_pos hω hω₀))

/-- For positive `ω` and `ω₀`, `(-i ω')² = -i (2 ω ω₀)`. -/
theorem neg_I_mul_fictitiousFreq_sq {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    (-Complex.I * fictitiousFreq ω ω₀) ^ 2 = -Complex.I * (2 * ω * ω₀) := by
  have hsq : ((Real.sqrt (ω * ω₀) : ℂ)) ^ 2 = (ω * ω₀ : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (mul_nonneg hω.le hω₀.le)
  rw [fictitiousFreq_def]
  calc
    (-Complex.I * ((1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ))) ^ 2
        = (-Complex.I * (1 + Complex.I)) ^ 2 * ((Real.sqrt (ω * ω₀) : ℂ)) ^ 2 := by ring
    _ = (-Complex.I * (1 + Complex.I)) ^ 2 * (ω * ω₀ : ℂ) := by rw [hsq]
    _ = -Complex.I * (2 * ω * ω₀) := by
        have h1 : (-Complex.I * (1 + Complex.I) : ℂ) ^ 2 = -Complex.I * 2 := by
          apply Complex.ext
          · simp [sq]
          · simp [sq]
            norm_num
        rw [h1]
        ring

/-- For positive `ω` and `ω₀`, `γ² = -i ω / (2 ω₀)`. -/
theorem correspondenceFactor_sq {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    (correspondenceFactor ω ω₀) ^ 2 = -Complex.I * ω / (2 * ω₀) := by
  have hsq : ((Real.sqrt (ω / ω₀) : ℂ)) ^ 2 = (ω / ω₀ : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (div_nonneg hω.le hω₀.le)
  have hω₀c : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
  rw [correspondenceFactor_def]
  calc
    (((1 - Complex.I) / 2) * (Real.sqrt (ω / ω₀) : ℂ)) ^ 2
        = ((1 - Complex.I) / 2) ^ 2 * ((Real.sqrt (ω / ω₀) : ℂ)) ^ 2 := by ring
    _ = ((1 - Complex.I) / 2) ^ 2 * (ω / ω₀ : ℂ) := by rw [hsq]
    _ = -Complex.I * ω / (2 * ω₀) := by
        have h1 : ((1 - Complex.I) / 2 : ℂ) ^ 2 = -Complex.I / 2 := by
          apply Complex.ext <;> simp [sq] <;> norm_num
        rw [h1]
        field_simp

/-- For positive `ω` and `ω₀`, `(-i ω') γ = -i ω`. -/
theorem neg_I_mul_fictitiousFreq_mul_correspondenceFactor {ω ω₀ : ℝ}
    (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    (-Complex.I * fictitiousFreq ω ω₀) * correspondenceFactor ω ω₀ = -Complex.I * ω := by
  have hsqrt : Real.sqrt (ω * ω₀) * Real.sqrt (ω / ω₀) = ω := by
    rw [← Real.sqrt_mul (mul_nonneg hω.le hω₀.le)]
    have hmul : ω * ω₀ * (ω / ω₀) = ω * ω := by field_simp
    rw [hmul, Real.sqrt_mul_self hω.le]
  have hsqrtC : (Real.sqrt (ω * ω₀) : ℂ) * (Real.sqrt (ω / ω₀) : ℂ) = (ω : ℂ) := by
    norm_cast
  rw [fictitiousFreq_def, correspondenceFactor_def]
  calc
    -Complex.I * ((1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ)) *
        (((1 - Complex.I) / 2) * (Real.sqrt (ω / ω₀) : ℂ))
        = (-Complex.I * (1 + Complex.I) * ((1 - Complex.I) / 2)) *
          ((Real.sqrt (ω * ω₀) : ℂ) * (Real.sqrt (ω / ω₀) : ℂ)) := by ring
    _ = (-Complex.I * (1 + Complex.I) * ((1 - Complex.I) / 2)) * (ω : ℂ) := by rw [hsqrtC]
    _ = -Complex.I * ω := by
        have h1 : (-Complex.I * (1 + Complex.I) * ((1 - Complex.I) / 2) : ℂ) = -Complex.I := by
          apply Complex.ext <;> norm_num
        rw [h1]

/-- For positive `ω` and `ω₀`, `γ (2 ω₀) = -i ω'`. -/
theorem correspondenceFactor_mul_two_omega0 {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    correspondenceFactor ω ω₀ * (2 * ω₀) = -Complex.I * fictitiousFreq ω ω₀ := by
  have hsqrt : Real.sqrt (ω / ω₀) * ω₀ = Real.sqrt (ω * ω₀) := by
    rw [Real.sqrt_div hω.le, Real.sqrt_mul hω.le]
    have hne : Real.sqrt ω₀ ≠ 0 := Real.sqrt_ne_zero'.mpr hω₀
    field_simp
    rw [Real.sq_sqrt hω₀.le]
  have hsqrtC : (Real.sqrt (ω / ω₀) : ℂ) * (ω₀ : ℂ) = (Real.sqrt (ω * ω₀) : ℂ) := by norm_cast
  have h1 : (1 - Complex.I : ℂ) = -Complex.I * (1 + Complex.I) := by
    apply Complex.ext <;> norm_num
  rw [correspondenceFactor_def, fictitiousFreq_def]
  calc
    ((1 - Complex.I) / 2) * (Real.sqrt (ω / ω₀) : ℂ) * (2 * (ω₀ : ℂ))
        = (1 - Complex.I) * ((Real.sqrt (ω / ω₀) : ℂ) * (ω₀ : ℂ)) := by ring
    _ = (1 - Complex.I) * (Real.sqrt (ω * ω₀) : ℂ) := by rw [hsqrtC]
    _ = -Complex.I * ((1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ)) := by rw [h1]; ring

/-- Modulus of the fictitious wave kernel `exp (i ω' t)`:
`‖exp (i ω' t)‖ = exp (-√(ω ω₀) t)`. -/
@[simp, grind =]
theorem norm_exp_I_mul_fictitiousFreq_mul_t (ω ω₀ t : ℝ) :
    ‖Complex.exp (Complex.I * fictitiousFreq ω ω₀ * t)‖ =
      Real.exp (-Real.sqrt (ω * ω₀) * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [fictitiousFreq]

/-- For fixed `ω₀ > 0` and `t > 0`, the damping factor `‖exp (i ω' t)‖` is strictly decreasing
in the angular frequency `ω > 0`: lower frequencies experience less exponential damping. -/
theorem damping_strictAnti_in_freq {ω₁ ω₂ ω₀ t : ℝ} (hω₁ : 0 < ω₁) (h₁₂ : ω₁ < ω₂)
    (hω₀ : 0 < ω₀) (ht : 0 < t) :
    ‖Complex.exp (Complex.I * fictitiousFreq ω₂ ω₀ * t)‖ <
      ‖Complex.exp (Complex.I * fictitiousFreq ω₁ ω₀ * t)‖ := by
  rw [norm_exp_I_mul_fictitiousFreq_mul_t, norm_exp_I_mul_fictitiousFreq_mul_t]
  apply Real.exp_lt_exp.mpr
  have hsqrt : Real.sqrt (ω₁ * ω₀) < Real.sqrt (ω₂ * ω₀) :=
    Real.sqrt_lt_sqrt (mul_nonneg hω₁.le hω₀.le) (mul_lt_mul_of_pos_right h₁₂ hω₀)
  nlinarith

/-! ### 3D Complex Vector Fields, Spatial Curl, and Frequency-Domain Maxwell Systems -/

/-- Directional partial derivative of the `k`-th component of a 3D complex vector field `F`
along coordinate axis `j` at `x ∈ EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def complexPartialDeriv (j : Fin 3)
    (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : ℂ :=
  deriv (fun s : ℝ ↦ F (x + s • EuclideanSpace.single j 1) k) 0

theorem complexPartialDeriv_def (j : Fin 3)
    (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    complexPartialDeriv j F x k =
      deriv (fun s : ℝ ↦ F (x + s • EuclideanSpace.single j 1) k) 0 := rfl

/-- Spatial curl `∇ × F` of a 3D complex vector field `F` at `x ∈ EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def complexCurl (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![complexPartialDeriv 1 F x 2 - complexPartialDeriv 2 F x 1,
    complexPartialDeriv 2 F x 0 - complexPartialDeriv 0 F x 2,
    complexPartialDeriv 0 F x 1 - complexPartialDeriv 1 F x 0]

theorem complexCurl_def (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexCurl F x =
      ![complexPartialDeriv 1 F x 2 - complexPartialDeriv 2 F x 1,
        complexPartialDeriv 2 F x 0 - complexPartialDeriv 0 F x 2,
        complexPartialDeriv 0 F x 1 - complexPartialDeriv 1 F x 0] := rfl

/-- Predicate stating that every component `F (·) k` of a 3D complex vector field is
differentiable along all three coordinate axes at `x`. -/
def HasAxisDerivsAt (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ j k : Fin 3, DifferentiableAt ℝ (fun s : ℝ ↦ F (x + s • EuclideanSpace.single j 1) k) 0

theorem hasAxisDerivsAt_iff (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasAxisDerivsAt F x ↔
      ∀ j k : Fin 3, DifferentiableAt ℝ (fun s : ℝ ↦ F (x + s • EuclideanSpace.single j 1) k) 0 :=
  Iff.rfl

private theorem complexPartialDeriv_zero (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    complexPartialDeriv j (0 : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) x k = 0 := by
  simp [complexPartialDeriv]

private theorem complexPartialDeriv_add {F G : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : HasAxisDerivsAt F x) (hG : HasAxisDerivsAt G x)
    (j k : Fin 3) :
    complexPartialDeriv j (F + G) x k =
      complexPartialDeriv j F x k + complexPartialDeriv j G x k := by
  have h := deriv_add (hF j k) (hG j k)
  simpa [complexPartialDeriv, Pi.add_def] using h

private theorem complexPartialDeriv_smul (c : ℂ) (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) :
    complexPartialDeriv j (fun y ↦ c • F y) x k = c * complexPartialDeriv j F x k := by
  simp [complexPartialDeriv, Pi.smul_apply, smul_eq_mul]

/-- The curl of the zero vector field vanishes everywhere. -/
@[simp, grind =]
theorem complexCurl_zero (x : EuclideanSpace ℝ (Fin 3)) :
    complexCurl (0 : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) x = 0 := by
  ext i
  fin_cases i <;> simp [complexCurl, complexPartialDeriv_zero]

/-- Additivity of `complexCurl` at any point where both fields have coordinate axis derivatives. -/
theorem complexCurl_add {F G : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : HasAxisDerivsAt F x) (hG : HasAxisDerivsAt G x) :
    complexCurl (F + G) x = complexCurl F x + complexCurl G x := by
  ext i
  fin_cases i <;>
    simp [complexCurl, complexPartialDeriv_add hF hG] <;> ring

/-- Complex scalar homogeneity of `complexCurl`. -/
theorem complexCurl_smul (c : ℂ) (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexCurl (fun y ↦ c • F y) x = c • complexCurl F x := by
  ext i
  fin_cases i <;>
    simp [complexCurl, complexPartialDeriv_smul c F x, smul_eq_mul] <;> ring

/-- Scalar multiplication by a nonzero complex constant preserves coordinate axis
differentiability. -/
theorem hasAxisDerivsAt_smul_iff {c : ℂ} (hc : c ≠ 0)
    (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasAxisDerivsAt (fun y ↦ c • F y) x ↔ HasAxisDerivsAt F x := by
  constructor
  · intro h j k
    have h1 := (h j k).const_mul c⁻¹
    have hfun : (fun s : ℝ ↦ c⁻¹ * (c • F (x + s • EuclideanSpace.single j 1)) k) =
        (fun s : ℝ ↦ F (x + s • EuclideanSpace.single j 1) k) := by
      ext s
      simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc]
    rwa [hfun] at h1
  · intro h j k
    simpa [Pi.smul_apply, smul_eq_mul] using (h j k).const_mul c

/-- Frequency-domain quasi-static diffusive Maxwell equations in a medium with permeability `μ`
and conductivity tensor `σ` at angular frequency `ω`: `E` and `H` are differentiable along every
coordinate axis everywhere, `∇ × E - i ω μ H = -M`, and `-∇ × H + σ E = -J`. -/
def IsFreqDiffusiveMaxwell (μ : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ)
    (E H M J : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) : Prop :=
  (∀ x, HasAxisDerivsAt E x) ∧
  (∀ x, HasAxisDerivsAt H x) ∧
  (∀ x, complexCurl E x - (Complex.I * ω * μ) • H x = -M x) ∧
  (∀ x, -complexCurl H x + (σ.map Complex.ofReal) *ᵥ E x = -J x)

theorem isFreqDiffusiveMaxwell_iff (μ : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ)
    (E H M J : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) :
    IsFreqDiffusiveMaxwell μ σ ω E H M J ↔
      (∀ x, HasAxisDerivsAt E x) ∧
      (∀ x, HasAxisDerivsAt H x) ∧
      (∀ x, complexCurl E x - (Complex.I * ω * μ) • H x = -M x) ∧
      (∀ x, -complexCurl H x + (σ.map Complex.ofReal) *ᵥ E x = -J x) := Iff.rfl

/-- Frequency-domain fictitious wave Maxwell equations in a medium with permeability `μ` and
fictitious dielectric permittivity tensor `ε` at complex angular frequency `ω'`: `E'` and `H'`
are differentiable along every coordinate axis everywhere, `∇ × E' - i ω' μ H' = -M'`, and
`-∇ × H' - i ω' ε E' = -J'`. -/
def IsFreqWaveMaxwell (μ : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) (ω' : ℂ)
    (E' H' M' J' : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) : Prop :=
  (∀ x, HasAxisDerivsAt E' x) ∧
  (∀ x, HasAxisDerivsAt H' x) ∧
  (∀ x, complexCurl E' x - (Complex.I * ω' * μ) • H' x = -M' x) ∧
  (∀ x, -complexCurl H' x - (Complex.I * ω') • ((ε.map Complex.ofReal) *ᵥ E' x) = -J' x)

theorem isFreqWaveMaxwell_iff (μ : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) (ω' : ℂ)
    (E' H' M' J' : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) :
    IsFreqWaveMaxwell μ ε ω' E' H' M' J' ↔
      (∀ x, HasAxisDerivsAt E' x) ∧
      (∀ x, HasAxisDerivsAt H' x) ∧
      (∀ x, complexCurl E' x - (Complex.I * ω' * μ) • H' x = -M' x) ∧
      (∀ x, -complexCurl H' x - (Complex.I * ω') • ((ε.map Complex.ofReal) *ᵥ E' x) = -J' x) :=
  Iff.rfl

/-- Exact diffusion-to-fictitious-wave correspondence principle: for `ω > 0`, `ω₀ > 0`,
`σ = (2 ω₀) • ε`, and magnetic field `H`, `(E, H, M, J)` solves the frequency-domain diffusive
Maxwell equations if and only if `(E, γ H, M, γ J)` solves the frequency-domain fictitious wave
Maxwell equations at `ω' = fictitiousFreq ω ω₀`, where `γ = correspondenceFactor ω ω₀`. -/
theorem isFreqDiffusiveMaxwell_iff_isFreqWaveMaxwell
    {μ ω ω₀ : ℝ} {σ ε : Matrix (Fin 3) (Fin 3) ℝ}
    {E H M J : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ}
    (hω : 0 < ω) (hω₀ : 0 < ω₀) (hσε : σ = (2 * ω₀) • ε) :
    IsFreqDiffusiveMaxwell μ σ ω E H M J ↔
      IsFreqWaveMaxwell μ ε (fictitiousFreq ω ω₀)
        E (fun x ↦ correspondenceFactor ω ω₀ • H x)
        M (fun x ↦ correspondenceFactor ω ω₀ • J x) := by
  set γ := correspondenceFactor ω ω₀
  set ω' := fictitiousFreq ω ω₀
  have hγ : γ ≠ 0 := correspondenceFactor_ne_zero hω hω₀
  have h1 : Complex.I * ω' * γ = Complex.I * ω := by
    have h := neg_I_mul_fictitiousFreq_mul_correspondenceFactor hω hω₀
    linear_combination -h
  have h2 : γ * (2 * (ω₀ : ℂ)) = -(Complex.I * ω') := by
    have h := correspondenceFactor_mul_two_omega0 hω hω₀
    linear_combination h
  have hσ_map : (σ.map Complex.ofReal) = (2 * (ω₀ : ℂ)) • (ε.map Complex.ofReal) := by
    rw [hσε]
    ext i j
    simp [Matrix.map_apply]
  have hsc : ∀ x,
      (Complex.I * ω' * (μ : ℂ)) • (γ • H x) = (Complex.I * (ω : ℂ) * (μ : ℂ)) • H x := by
    intro x
    rw [smul_smul]
    congr 1
    calc
      Complex.I * ω' * (μ : ℂ) * γ = (Complex.I * ω' * γ) * (μ : ℂ) := by ring
      _ = Complex.I * (ω : ℂ) * (μ : ℂ) := by rw [h1]
  constructor
  · rintro ⟨hdE, hdH, hFar, hAmp⟩
    refine ⟨hdE, fun x ↦ (hasAxisDerivsAt_smul_iff hγ H x).mpr (hdH x), fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hsc x]
      exact hFar x
    · have hax := congr_arg (fun v ↦ γ • v) (hAmp x)
      rw [smul_add, smul_neg, smul_neg, hσ_map, Matrix.smul_mulVec, smul_smul, h2, neg_smul,
        ← sub_eq_add_neg] at hax
      rw [complexCurl_smul γ H x]
      exact hax
  · rintro ⟨hdE, hdH', hFar', hAmp'⟩
    refine ⟨hdE, fun x ↦ (hasAxisDerivsAt_smul_iff hγ H x).mp (hdH' x), fun x ↦ ?_, fun x ↦ ?_⟩
    · have hfx := hFar' x
      rw [hsc x] at hfx
      exact hfx
    · have hax : γ • (-complexCurl H x + (σ.map Complex.ofReal) *ᵥ E x) = γ • (-J x) := by
        calc
          γ • (-complexCurl H x + (σ.map Complex.ofReal) *ᵥ E x)
              = -(γ • complexCurl H x) + γ • ((σ.map Complex.ofReal) *ᵥ E x) := by
                rw [smul_add, smul_neg]
          _ = -complexCurl (fun y ↦ γ • H y) x +
                (γ * (2 * (ω₀ : ℂ))) • ((ε.map Complex.ofReal) *ᵥ E x) := by
                rw [complexCurl_smul γ H x, hσ_map, Matrix.smul_mulVec, smul_smul]
          _ = -complexCurl (fun y ↦ γ • H y) x -
                (Complex.I * ω') • ((ε.map Complex.ofReal) *ᵥ E x) := by
                rw [h2, neg_smul, ← sub_eq_add_neg]
          _ = -(γ • J x) := hAmp' x
          _ = γ • (-J x) := (smul_neg γ (J x)).symm
      exact smul_right_injective (Fin 3 → ℂ) hγ hax

end Papers.arxiv_2212_00356

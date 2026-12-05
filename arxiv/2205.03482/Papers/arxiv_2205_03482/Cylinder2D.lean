module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Tribelsky, Boris Y. Rubinstein,
   "Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by
   Nanoparticles", arXiv:2205.03482 (v1), https://arxiv.org/abs/2205.03482, DOI:
   https://doi.org/10.3390/nano12111878. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2205_03482.Defs

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2205_03482.StreamlinesAnd3D

/-!
# Two-Dimensional Cylinder Poynting Singularities and Lossless Streamlines

This module formalizes the two-dimensional cylindrical light-scattering setup and lossless
classification in Section 3.2 of `arXiv:2205.03482v1` (M. I. Tribelsky and B. Y. Rubinstein,
*Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by Nanoparticles*,
*Nanomaterials* 2022, 12(11), 1878) under standard Lean axioms (the dissipative cylinder analysis of
line 325 resides in `Papers.arxiv_2205_03482.DissipativeCylinder2D`):

1. **Incident TE and TM plane waves and planar reduction**: verification that
   `incidentCylinderTE` and `incidentCylinderTM` solve the vacuum monochromatic Maxwell equations
   with Poynting vector $(-E_0^2, 0, 0)$ antiparallel to the $x$-axis, equivalence of 2D and 3D
   Poincaré singularities on the cylinder cross-section, Fréchet linearization via `jacobian2D`,
   and reduction of the 3D Poynting divergence to `div2D` for TE and TM cylinder fields.
2. **Divergence-free 2D singularity classification and integrated streamlines**: eigenvalue
   characterization $\kappa = \pm\sqrt{s_{xx}^2 + s_{xy} s_{yx}}$, exhaustive saddle-or-center
   dichotomy for trace-zero non-degenerate $2 \times 2$ Jacobians, sign-invariance
   $\kappa \mapsto -\kappa$ of the integrated trajectory `streamline2DCurve`, exact solution of the
   linearized 2D streamline ODE, and real hyperbolic and trigonometric forms in the saddle and
   center regimes.

## Source correspondence

- `nanomaterials.tex`:
  - Section 3.2,  and – (lines
    284–308): `incidentCylinderTE_spec`, `incidentCylinderTM_spec`,
    `poyntingField_cylinder_slice`, `isPoincareSingularity2D_planarSliceField_iff`,
    `hasFDerivAt_planar2D`.
  - Section 3.2,  and Conclusion Bullet 5 (lines 310–316, 351):
    `kappa2DComplex_sq`, `charpoly_eval_jacobian2D_divZero_iff`,
    `saddle_or_center_of_div2D_zero`.
  - Section 3.2, – (lines 318–323):
    `streamline2DCurve_neg_kappa`, `streamline2DCurve_isStreamline`,
    `streamline2DCurve_eq_real_cosh_sinh`, `streamline2DCurve_eq_real_cos_sin`.

## Formalization Notes

- Section 3.2, line 316 of `arXiv:2205.03482v1` writes that trace-zero non-degenerate 2D singular
  points are saddles at $s_{xx}^2 > s_{xy} s_{yx}$ and centers at $s_{xx}^2 < s_{xy} s_{yx}$
  (dropping the minus sign when rearranging $s_{xx}^2 + s_{xy} s_{yx} \gtrless 0$ from
  ). The sharp conditions are $s_{xx}^2 + s_{xy} s_{yx} > 0$
  ($s_{xx}^2 > -s_{xy} s_{yx}$) for saddles and $s_{xx}^2 + s_{xy} s_{yx} < 0$
  ($s_{xx}^2 < -s_{xy} s_{yx}$) for centers (`saddle_or_center_of_div2D_zero`), and
  `counterexample_line316_sign_slip` exhibits two closed-form smooth lossless 2D TE Maxwell
  solutions refuting both literal inequalities of line 316. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Filter Matrix MeasureTheory Metric Polynomial Set WithLp
open scoped Topology

/-! ### 1. Calculus Helpers on `Euclid3` and `Euclid2` -/

private def coordCLM3 (j : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private lemma coordCLM3_apply (j : Fin 3) (r : Euclid3) : coordCLM3 j r = r j := rfl

private lemma coordCLM3_single (j i : Fin 3) :
    coordCLM3 j (EuclideanSpace.single i 1) = if i = j then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> simp [coordCLM3]

private def embedXYCLM : Euclid2 →L[ℝ] Euclid3 :=
  (EuclideanSpace.proj 0 : Euclid2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1 : Euclid2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

private lemma embedXYCLM_eq (p : Euclid2) : embedXYCLM p = embedXY p := by
  ext i; fin_cases i <;> simp [embedXYCLM]

private lemma embedXYCLM_single_zero :
    embedXYCLM (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [embedXYCLM]

private lemma embedXYCLM_single_one :
    embedXYCLM (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [embedXYCLM]

private def complexToEuclid2CLM : ℂ →L[ℝ] Euclid2 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

private lemma complexToEuclid2CLM_apply (z : ℂ) :
    complexToEuclid2CLM z = WithLp.toLp 2 ![z.re, z.im] := by
  ext i; fin_cases i <;> simp [complexToEuclid2CLM]

private lemma complexToEuclid2CLM_one :
    complexToEuclid2CLM 1 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [complexToEuclid2CLM]

private lemma complexToEuclid2CLM_I :
    complexToEuclid2CLM Complex.I = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [complexToEuclid2CLM]

private lemma partialDerivComplex_const (j : Fin 3) (c : ℂ) (r : Euclid3) :
    partialDerivComplex j (fun _ ↦ c) r = 0 := by
  simp [partialDerivComplex_apply]

private lemma partialDerivComplex_planeExp_mul (k : ℝ) (c : ℂ) (j : Fin 3) (r : Euclid3) :
    partialDerivComplex j (fun q ↦ c * Complex.exp (-Complex.I * (k : ℂ) * (q 0 : ℂ))) r =
      if j = 0 then
        c * (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)))
      else 0 := by
  have hlin : HasFDerivAt (fun q : Euclid3 ↦ -Complex.I * (k : ℂ) * (q 0 : ℂ))
      ((-Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (coordCLM3 0))) r :=
    (Complex.ofRealCLM.comp (coordCLM3 0)).hasFDerivAt.const_mul (-Complex.I * (k : ℂ))
  have hexp := ((Complex.hasDerivAt_exp
    (-Complex.I * (k : ℂ) * (r 0 : ℂ))).comp_hasFDerivAt r hlin).const_mul c
  have hf : fderiv ℝ (fun q : Euclid3 ↦ c * Complex.exp (-Complex.I * (k : ℂ) * (q 0 : ℂ))) r =
      c • (Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)) •
        ((-Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (coordCLM3 0)))) := hexp.fderiv
  rw [partialDerivComplex_apply, hf]
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, coordCLM3_single,
      Complex.ofReal_one, smul_eq_mul]
    ring
  · simp [coordCLM3_single]
  · simp [coordCLM3_single]

private lemma contDiff_planeExp_mul (k : ℝ) (c : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Euclid3 ↦ c * Complex.exp (-Complex.I * (k : ℂ) * (q 0 : ℂ))) :=
  contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.comp (coordCLM3 0)).contDiff))

/-! ### 2. Incident TE and TM Cylinder Plane Waves and Planar Divergence Reduction -/

/-- The incident TE cylinder plane wave solves the lossless monochromatic Maxwell system on
$\mathbb{R}^3$, satisfies `IsCylinderTEField`, and carries uniform Poynting vector
$(-E_0^2, 0, 0)$ antiparallel to the $x$-axis. -/
theorem incidentCylinderTE_spec (k E₀ : ℝ) :
    IsCylinderTEField (incidentCylinderTE k E₀).1 (incidentCylinderTE k E₀).2 ∧
    IsMonochromaticMaxwell k 1 1 (incidentCylinderTE k E₀).1 (incidentCylinderTE k E₀).2 univ ∧
    ∀ r : Euclid3,
      poyntingField (incidentCylinderTE k E₀).1 (incidentCylinderTE k E₀).2 r =
        WithLp.toLp 2 ![-(E₀ ^ 2), 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCylinderTEField_iff]
    refine ⟨fun r ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩,
      fun r ↦ by simp⟩
  · rw [isMonochromaticMaxwell_iff]
    have hE : ContDiff ℝ (⊤ : ℕ∞) (incidentCylinderTE k E₀).1 := by
      refine contDiff_piLp' 2 fun i ↦ ?_
      fin_cases i
      · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Euclid3 ↦ (0 : ℂ))
      · simpa using contDiff_planeExp_mul k (-(E₀ : ℂ))
      · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Euclid3 ↦ (0 : ℂ))
    have hH : ContDiff ℝ (⊤ : ℕ∞) (incidentCylinderTE k E₀).2 := by
      refine contDiff_piLp' 2 fun i ↦ ?_
      fin_cases i
      · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Euclid3 ↦ (0 : ℂ))
      · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Euclid3 ↦ (0 : ℂ))
      · simpa using contDiff_planeExp_mul k (E₀ : ℂ)
    refine ⟨(hE.of_le (by simp)).contDiffOn, (hH.of_le (by simp)).contDiffOn,
      fun r _ ↦ ?_, fun r _ ↦ ?_⟩
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, incidentCylinderTE_fst_apply,
          incidentCylinderTE_snd_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_one, Matrix.cons_val_zero, partialDerivComplex_const,
          partialDerivComplex_planeExp_mul, smul_eq_mul]
        simp
      · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, incidentCylinderTE_fst_apply,
          incidentCylinderTE_snd_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Matrix.cons_val_one, partialDerivComplex_const, smul_eq_mul]
        simp
      · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, incidentCylinderTE_fst_apply,
          incidentCylinderTE_snd_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, partialDerivComplex_const,
          partialDerivComplex_planeExp_mul, ↓reduceIte, smul_eq_mul]
        ring
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, incidentCylinderTE_snd_apply,
          incidentCylinderTE_fst_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_one, Matrix.cons_val_zero, partialDerivComplex_const,
          partialDerivComplex_planeExp_mul, smul_eq_mul]
        simp
      · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, incidentCylinderTE_snd_apply,
          incidentCylinderTE_fst_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Matrix.cons_val_one, partialDerivComplex_const,
          partialDerivComplex_planeExp_mul, ↓reduceIte, smul_eq_mul]
        ring
      · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, incidentCylinderTE_snd_apply,
          incidentCylinderTE_fst_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, partialDerivComplex_const,
          smul_eq_mul]
        simp
  · intro r
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, poyntingField_apply, poyntingVecAt_apply_zero,
        incidentCylinderTE_fst_apply, incidentCylinderTE_snd_apply,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_zero, zero_mul, sub_zero]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (-Complex.I * (k : ℂ) * (r 0 : ℂ)) =
          Complex.I * (k : ℂ) * (r 0 : ℂ) := by simp
      rw [hconj]
      have hprod : (-(E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ))) *
          ((E₀ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r 0 : ℂ))) = -((E₀ : ℂ) ^ 2) := by
        calc
          (-(E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ))) *
              ((E₀ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r 0 : ℂ)))
            = -((E₀ : ℂ) ^ 2) * (Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ) * (r 0 : ℂ))) := by ring
          _ = -((E₀ : ℂ) ^ 2) * Complex.exp 0 := by rw [← Complex.exp_add]; congr 2; ring
          _ = -((E₀ : ℂ) ^ 2) := by simp
      rw [hprod]
      norm_cast
    · simp
    · simp

/-- The incident TM cylinder plane wave solves the lossless monochromatic Maxwell system on
$\mathbb{R}^3$, satisfies `IsCylinderTMField`, and carries uniform Poynting vector
$(-E_0^2, 0, 0)$ antiparallel to the $x$-axis. -/
theorem incidentCylinderTM_spec (k E₀ : ℝ) :
    IsCylinderTMField (incidentCylinderTM k E₀).1 (incidentCylinderTM k E₀).2 ∧
    IsMonochromaticMaxwell k 1 1 (incidentCylinderTM k E₀).1 (incidentCylinderTM k E₀).2 univ ∧
    ∀ r : Euclid3,
      poyntingField (incidentCylinderTM k E₀).1 (incidentCylinderTM k E₀).2 r =
        WithLp.toLp 2 ![-(E₀ ^ 2), 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCylinderTMField_iff]
    refine ⟨fun r ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩,
      fun r ↦ by simp⟩
  · rw [isMonochromaticMaxwell_iff]
    have hE : ContDiff ℝ (⊤ : ℕ∞) (incidentCylinderTM k E₀).1 := by
      refine contDiff_piLp' 2 fun i ↦ ?_
      fin_cases i
      · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Euclid3 ↦ (0 : ℂ))
      · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Euclid3 ↦ (0 : ℂ))
      · simpa using contDiff_planeExp_mul k (E₀ : ℂ)
    have hH : ContDiff ℝ (⊤ : ℕ∞) (incidentCylinderTM k E₀).2 := by
      refine contDiff_piLp' 2 fun i ↦ ?_
      fin_cases i
      · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Euclid3 ↦ (0 : ℂ))
      · simpa using contDiff_planeExp_mul k (E₀ : ℂ)
      · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Euclid3 ↦ (0 : ℂ))
    refine ⟨(hE.of_le (by simp)).contDiffOn, (hH.of_le (by simp)).contDiffOn,
      fun r _ ↦ ?_, fun r _ ↦ ?_⟩
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, incidentCylinderTM_fst_apply,
          incidentCylinderTM_snd_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_one, Matrix.cons_val_zero, partialDerivComplex_const,
          partialDerivComplex_planeExp_mul, smul_eq_mul]
        simp
      · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, incidentCylinderTM_fst_apply,
          incidentCylinderTM_snd_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Matrix.cons_val_one, partialDerivComplex_const,
          partialDerivComplex_planeExp_mul, ↓reduceIte, smul_eq_mul]
        ring
      · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, incidentCylinderTM_fst_apply,
          incidentCylinderTM_snd_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, partialDerivComplex_const,
          smul_eq_mul]
        simp
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, incidentCylinderTM_snd_apply,
          incidentCylinderTM_fst_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_one, Matrix.cons_val_zero, partialDerivComplex_const,
          partialDerivComplex_planeExp_mul, smul_eq_mul]
        simp
      · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, incidentCylinderTM_snd_apply,
          incidentCylinderTM_fst_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Matrix.cons_val_one, partialDerivComplex_const, smul_eq_mul]
        simp
      · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, incidentCylinderTM_snd_apply,
          incidentCylinderTM_fst_apply, PiLp.smul_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, partialDerivComplex_const,
          partialDerivComplex_planeExp_mul, ↓reduceIte, smul_eq_mul]
        ring
  · intro r
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, poyntingField_apply, poyntingVecAt_apply_zero,
        incidentCylinderTM_fst_apply, incidentCylinderTM_snd_apply,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_zero, zero_mul, zero_sub]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (-Complex.I * (k : ℂ) * (r 0 : ℂ)) =
          Complex.I * (k : ℂ) * (r 0 : ℂ) := by simp
      rw [hconj]
      have hprod : -((E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)) *
          ((E₀ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r 0 : ℂ)))) = -((E₀ : ℂ) ^ 2) := by
        calc
          -((E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)) *
              ((E₀ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r 0 : ℂ))))
            = -((E₀ : ℂ) ^ 2) * (Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ) * (r 0 : ℂ))) := by ring
          _ = -((E₀ : ℂ) ^ 2) * Complex.exp 0 := by rw [← Complex.exp_add]; congr 2; ring
          _ = -((E₀ : ℂ) ^ 2) := by simp
      rw [hprod]
      norm_cast
    · simp
    · simp

/-- For any TE or TM cylinder field configuration, the axial Poynting component $S_z$ vanishes
identically, the Poynting field is independent of $z$, and at every point where the 3D Poynting
field is differentiable, the 2D cross-section divergence equals the 3D divergence. -/
theorem poyntingField_cylinder_slice {E H : Euclid3 → Vec3C}
    (hPol : IsCylinderTEField E H ∨ IsCylinderTMField E H) :
    (∀ r : Euclid3, poyntingField E H r 2 = 0) ∧
    (∀ r : Euclid3, poyntingField E H r = poyntingField E H (WithLp.toLp 2 ![r 0, r 1, 0])) ∧
    (∀ p : Euclid2, DifferentiableAt ℝ (poyntingField E H) (embedXY p) →
      div2D (planarSliceField (poyntingField E H)) p =
        div3D (poyntingField E H) (embedXY p)) := by
  have hz : ∀ r : Euclid3, poyntingField E H r 2 = 0 := by
    intro r
    rcases hPol with hTE | hTM
    · obtain ⟨_, hH0, hH1⟩ := (isCylinderTEField_iff.mp hTE).2 r
      simp [hH0, hH1]
    · obtain ⟨hE0, hE1, _⟩ := (isCylinderTMField_iff.mp hTM).2 r
      simp [hE0, hE1]
  have hinv : ∀ r : Euclid3,
      poyntingField E H r = poyntingField E H (WithLp.toLp 2 ![r 0, r 1, 0]) := by
    intro r
    rcases hPol with hTE | hTM
    · obtain ⟨hE, hH⟩ := (isCylinderTEField_iff.mp hTE).1 r
      simp [poyntingField_apply, hE, hH]
    · obtain ⟨hE, hH⟩ := (isCylinderTMField_iff.mp hTM).1 r
      simp [poyntingField_apply, hE, hH]
  refine ⟨hz, hinv, fun p hdiff ↦ ?_⟩
  have hd0 : DifferentiableAt ℝ (fun r ↦ poyntingField E H r 0) (embedXY p) :=
    (coordCLM3 0).differentiableAt.comp (embedXY p) hdiff
  have hd1 : DifferentiableAt ℝ (fun r ↦ poyntingField E H r 1) (embedXY p) :=
    (coordCLM3 1).differentiableAt.comp (embedXY p) hdiff
  have hcomp0 : (fun q : Euclid2 ↦ planarSliceField (poyntingField E H) q 0) =
      (fun r : Euclid3 ↦ poyntingField E H r 0) ∘ embedXYCLM := by
    funext q; simp [embedXYCLM_eq]
  have hcomp1 : (fun q : Euclid2 ↦ planarSliceField (poyntingField E H) q 1) =
      (fun r : Euclid3 ↦ poyntingField E H r 1) ∘ embedXYCLM := by
    funext q; simp [embedXYCLM_eq]
  have hp0 : partialDeriv2D 0 (fun q ↦ planarSliceField (poyntingField E H) q 0) p =
      partialDerivReal 0 (fun r ↦ poyntingField E H r 0) (embedXY p) := by
    rw [partialDeriv2D_apply, hcomp0,
      fderiv_comp p (by simpa [embedXYCLM_eq] using hd0) embedXYCLM.differentiableAt,
      ContinuousLinearMap.comp_apply, embedXYCLM.fderiv, embedXYCLM_single_zero,
      embedXYCLM_eq, partialDerivReal_apply]
  have hp1 : partialDeriv2D 1 (fun q ↦ planarSliceField (poyntingField E H) q 1) p =
      partialDerivReal 1 (fun r ↦ poyntingField E H r 1) (embedXY p) := by
    rw [partialDeriv2D_apply, hcomp1,
      fderiv_comp p (by simpa [embedXYCLM_eq] using hd1) embedXYCLM.differentiableAt,
      ContinuousLinearMap.comp_apply, embedXYCLM.fderiv, embedXYCLM_single_one,
      embedXYCLM_eq, partialDerivReal_apply]
  have hp2 : partialDerivReal 2 (fun r ↦ poyntingField E H r 2) (embedXY p) = 0 := by
    rw [funext hz]; simp [partialDerivReal_apply]
  rw [div2D_apply, div3D_def, hp0, hp1, hp2, add_zero]

/-- For any TE or TM cylinder field configuration, a cross-section point $p_0 \in \mathbb{R}^2$ is
a 2D Poincaré singularity of the planar Poynting slice if and only if $\mathrm{embedXY}\,p_0$ is a
3D Poincaré singularity of the full 3D Poynting field. -/
theorem isPoincareSingularity2D_planarSliceField_iff {E H : Euclid3 → Vec3C}
    (hPol : IsCylinderTEField E H ∨ IsCylinderTMField E H) (p₀ : Euclid2) :
    IsPoincareSingularity2D (planarSliceField (poyntingField E H)) p₀ ↔
      IsPoincareSingularity3D (poyntingField E H) (embedXY p₀) := by
  rw [isPoincareSingularity2D_iff, isPoincareSingularity3D_iff]
  have hz := (poyntingField_cylinder_slice hPol).1 (embedXY p₀)
  constructor
  · intro h
    have h0 := congrArg (fun q : Euclid2 ↦ q 0) h
    have h1 := congrArg (fun q : Euclid2 ↦ q 1) h
    simp only [planarSliceField_apply_zero, planarSliceField_apply_one, PiLp.zero_apply] at h0 h1
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact hz
  · intro h
    ext i; fin_cases i
    · simp only [Fin.zero_eta, planarSliceField_apply_zero, h, PiLp.zero_apply]
    · simp only [Fin.mk_one, planarSliceField_apply_one, h, PiLp.zero_apply]

/-- First-order Taylor linearization of a differentiable 2D vector field `S` around $p_0 \in
\mathbb{R}^2$: `S` has Fréchet derivative $\mathbf{v} \mapsto M \mathbf{v}$ at $p_0$, where
$M = \mathrm{jacobian2D}\,S\,p_0$. -/
theorem hasFDerivAt_planar2D {S : Euclid2 → Euclid2} {p₀ : Euclid2}
    (hS : DifferentiableAt ℝ S p₀) :
    HasFDerivAt S (fderiv ℝ S p₀) p₀ ∧
      ∀ v : Euclid2, fderiv ℝ S p₀ v = WithLp.toLp 2 ((jacobian2D S p₀).mulVec v.ofLp) := by
  refine ⟨hS.hasFDerivAt, fun v ↦ ?_⟩
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  ext n
  have hproj : fderiv ℝ (fun p ↦ S p n) p₀ =
      (EuclideanSpace.proj n : Euclid2 →L[ℝ] ℝ).comp (fderiv ℝ S p₀) :=
    ((EuclideanSpace.proj n : Euclid2 →L[ℝ] ℝ).hasFDerivAt.comp p₀ hS.hasFDerivAt).fderiv
  have hcoord : (fderiv ℝ S p₀ v) n = fderiv ℝ (fun p ↦ S p n) p₀ v :=
    (DFunLike.congr_fun hproj v).symm
  rw [hcoord]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, ← partialDeriv2D_apply, ← jacobian2D_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-! ### 3. Divergence-Free 2D Singularity Classification & Line 316 Counterexamples -/

/-- The complex 2D spectral parameter $\kappa = \mathrm{kappa2DComplex}(M)$ satisfies
$\kappa^2 = s_{xx}^2 + s_{xy} s_{yx}$ unconditionally for every real $2 \times 2$ matrix $M$. -/
theorem kappa2DComplex_sq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    kappa2DComplex M ^ 2 = ((M 0 0 ^ 2 + M 0 1 * M 1 0 : ℝ) : ℂ) := by
  rw [kappa2DComplex_def]
  split_ifs with hd
  · norm_cast; exact Real.sq_sqrt hd
  · push Not at hd
    calc
      (Complex.I * ((Real.sqrt (-(M 0 0 ^ 2 + M 0 1 * M 1 0)) : ℝ) : ℂ)) ^ 2
        = Complex.I ^ 2 * (((Real.sqrt (-(M 0 0 ^ 2 + M 0 1 * M 1 0))) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((M 0 0 ^ 2 + M 0 1 * M 1 0 : ℝ) : ℂ) := by
            rw [Complex.I_sq, Real.sq_sqrt (by linarith)]; push_cast; ring

/-- For any trace-zero real $2 \times 2$ matrix $M$, the eigenvalues of $M$ over $\mathbb{C}$ are
precisely $\pm \mathrm{kappa2DComplex}(M)$. -/
theorem charpoly_eval_jacobian2D_divZero_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) (κ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval κ = 0 ↔
      κ = kappa2DComplex M ∨ κ = -kappa2DComplex M := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = -(M 0 0 ^ 2 + M 0 1 * M 1 0) := by
    rw [show M 1 1 = -M 0 0 by linarith]; ring
  rw [htr', hdet]
  push_cast
  have hsq := (kappa2DComplex_sq M).symm
  push_cast at hsq
  calc
    κ ^ 2 - 0 * κ + -((M 0 0 : ℂ) ^ 2 + (M 0 1 : ℂ) * (M 1 0 : ℂ)) = 0
      ↔ κ ^ 2 = kappa2DComplex M ^ 2 := by
          rw [← hsq]; constructor <;> intro h <;> linear_combination h
    _ ↔ κ = kappa2DComplex M ∨ κ = -kappa2DComplex M := sq_eq_sq_iff_eq_or_eq_neg

/-- **Divergence-free 2D singularity dichotomy**: any trace-zero non-degenerate real $2 \times 2$
matrix $M$ is either a planar saddle (precisely when $0 < M_{00}^2 + M_{01} M_{10}$, i.e.,
$-M_{01} M_{10} < M_{00}^2$) or a planar center (precisely when $M_{00}^2 + M_{01} M_{10} < 0$,
i.e., $M_{00}^2 < -M_{01} M_{10}$), and is never a node or a focus. -/
theorem saddle_or_center_of_div2D_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) (hdet : M.det ≠ 0) :
    (IsPlanarSaddle M ↔ 0 < M 0 0 ^ 2 + M 0 1 * M 1 0) ∧
    (IsPlanarCenter M ↔ M 0 0 ^ 2 + M 0 1 * M 1 0 < 0) ∧
    (IsPlanarSaddle M ∨ IsPlanarCenter M) ∧
    ¬ IsPlanarNode M ∧ ¬ IsPlanarFocus M := by
  have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h11 : M 1 1 = -M 0 0 := by linarith
  have hdet_eq : M.det = -(M 0 0 ^ 2 + M 0 1 * M 1 0) := by rw [Matrix.det_fin_two, h11]; ring
  have hdisc_eq : planarDiscriminant M = 4 * (M 0 0 ^ 2 + M 0 1 * M 1 0) := by
    rw [planarDiscriminant_apply, h11]; ring
  have hne : M 0 0 ^ 2 + M 0 1 * M 1 0 ≠ 0 := fun h0 ↦ hdet (by linarith)
  have hsaddle : IsPlanarSaddle M ↔ 0 < M 0 0 ^ 2 + M 0 1 * M 1 0 := by
    rw [isPlanarSaddle_iff, hdet_eq]; constructor <;> intro h <;> linarith
  have hcenter : IsPlanarCenter M ↔ M 0 0 ^ 2 + M 0 1 * M 1 0 < 0 := by
    rw [isPlanarCenter_iff, hdisc_eq]
    exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨htr, by linarith⟩⟩
  refine ⟨hsaddle, hcenter, ?_, ?_, fun hf ↦ (isPlanarFocus_iff.mp hf).1 htr⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr (hcenter.mpr hlt)
    · exact Or.inl (hsaddle.mpr hgt)
  · rw [isPlanarNode_iff, hdet_eq, hdisc_eq]; rintro ⟨h1, h2⟩; linarith

/-! ### 4. Scalar Helmholtz Builder for Genuine 2D TE Maxwell Fields -/

private def teFieldEFromHz (ψ : Euclid3 → ℂ) (r : Euclid3) : Vec3C :=
  WithLp.toLp 2 ![Complex.I * partialDerivComplex 1 ψ r, -Complex.I * partialDerivComplex 0 ψ r, 0]

private def teFieldHFromHz (ψ : Euclid3 → ℂ) (r : Euclid3) : Vec3C :=
  WithLp.toLp 2 ![0, 0, ψ r]

private lemma partialDerivComplex_sin_coord (c : ℝ) (i j : Fin 3) (r : Euclid3) :
    partialDerivComplex j (fun q : Euclid3 ↦ (Real.sin (c * q i) : ℂ)) r =
      if i = j then ((c * Real.cos (c * r i) : ℝ) : ℂ) else 0 := by
  have hl : HasFDerivAt (fun q : Euclid3 ↦ c * q i) (c • coordCLM3 i) r :=
    (coordCLM3 i).hasFDerivAt.const_mul c
  have hs := Complex.ofRealCLM.hasFDerivAt.comp r
    ((Real.hasDerivAt_sin (c * r i)).comp_hasFDerivAt r hl)
  have hf : fderiv ℝ (fun q : Euclid3 ↦ (Real.sin (c * q i) : ℂ)) r =
      Complex.ofRealCLM.comp (Real.cos (c * r i) • (c • coordCLM3 i)) := hs.fderiv
  rw [partialDerivComplex_apply, hf]
  fin_cases i <;> fin_cases j <;> simp [coordCLM3_single, mul_comm]

private lemma partialDerivComplex_cos_coord (c : ℝ) (i j : Fin 3) (r : Euclid3) :
    partialDerivComplex j (fun q : Euclid3 ↦ (Real.cos (c * q i) : ℂ)) r =
      if i = j then ((-(c * Real.sin (c * r i)) : ℝ) : ℂ) else 0 := by
  have hl : HasFDerivAt (fun q : Euclid3 ↦ c * q i) (c • coordCLM3 i) r :=
    (coordCLM3 i).hasFDerivAt.const_mul c
  have hs := Complex.ofRealCLM.hasFDerivAt.comp r
    ((Real.hasDerivAt_cos (c * r i)).comp_hasFDerivAt r hl)
  have hf : fderiv ℝ (fun q : Euclid3 ↦ (Real.cos (c * q i) : ℂ)) r =
      Complex.ofRealCLM.comp ((-Real.sin (c * r i)) • (c • coordCLM3 i)) := hs.fderiv
  rw [partialDerivComplex_apply, hf]
  fin_cases i <;> fin_cases j <;> simp [coordCLM3_single, mul_comm]

private lemma partialDerivComplex_add_at {f g : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (j : Fin 3) :
    partialDerivComplex j (fun q ↦ f q + g q) r =
      partialDerivComplex j f r + partialDerivComplex j g r := by
  rw [partialDerivComplex_apply, fderiv_fun_add hf hg]
  rfl

private lemma partialDerivComplex_const_mul_at (c : ℂ) {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (j : Fin 3) :
    partialDerivComplex j (fun q ↦ c * f q) r = c * partialDerivComplex j f r := by
  rw [partialDerivComplex_apply, fderiv_const_mul hf]
  rfl

private lemma partialDerivComplex_mul_at {f g : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (j : Fin 3) :
    partialDerivComplex j (fun q ↦ f q * g q) r =
      partialDerivComplex j f r * g r + f r * partialDerivComplex j g r := by
  rw [partialDerivComplex_apply, fderiv_fun_mul hf hg]
  simp [partialDerivComplex_apply]
  ring

private lemma isCylinderTEField_and_maxwell_from_hz {ψ : Euclid3 → ℂ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_z : ∀ r : Euclid3, ψ r = ψ (WithLp.toLp 2 ![r 0, r 1, 0]))
    (hhelm : ∀ r : Euclid3,
      partialDerivComplex 0 (partialDerivComplex 0 ψ) r +
        partialDerivComplex 1 (partialDerivComplex 1 ψ) r + ψ r = 0) :
    IsCylinderTEField (teFieldEFromHz ψ) (teFieldHFromHz ψ) ∧
    IsMonochromaticMaxwell 1 1 1 (teFieldEFromHz ψ) (teFieldHFromHz ψ) univ := by
  let projZ0 : Euclid3 →L[ℝ] Euclid3 :=
    (coordCLM3 0).smulRight (EuclideanSpace.single 0 1) +
      (coordCLM3 1).smulRight (EuclideanSpace.single 1 1)
  have hproj_eq : ∀ r : Euclid3, projZ0 r = WithLp.toLp 2 ![r 0, r 1, 0] := by
    intro r; ext i; fin_cases i <;> simp [projZ0, coordCLM3_apply]
  have hproj_e2 : projZ0 (EuclideanSpace.single 2 1) = 0 := by
    ext i; fin_cases i <;> simp [projZ0, coordCLM3_apply]
  have hψ_diff : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
  have hpd_inv : ∀ (j : Fin 3) (r : Euclid3), j ≠ 2 →
      partialDerivComplex j ψ r = partialDerivComplex j ψ (WithLp.toLp 2 ![r 0, r 1, 0]) := by
    intro j r hj
    have hcomp : ψ = ψ ∘ projZ0 := by funext q; rw [Function.comp_apply, hproj_eq, ← hψ_z]
    have hej : projZ0 (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := by
      ext i; fin_cases j <;> fin_cases i <;> simp at hj ⊢ <;> simp [projZ0, coordCLM3_apply]
    calc
      partialDerivComplex j ψ r
        = fderiv ℝ (ψ ∘ projZ0) r (EuclideanSpace.single j 1) := by
            rw [← hcomp, partialDerivComplex_apply]
      _ = fderiv ℝ ψ (projZ0 r) (projZ0 (EuclideanSpace.single j 1)) := by
            rw [fderiv_comp r (hψ_diff (projZ0 r)) projZ0.differentiableAt,
              ContinuousLinearMap.comp_apply, projZ0.fderiv]
      _ = partialDerivComplex j ψ (WithLp.toLp 2 ![r 0, r 1, 0]) := by
            rw [hej, hproj_eq, partialDerivComplex_apply]
  have hTE : IsCylinderTEField (teFieldEFromHz ψ) (teFieldHFromHz ψ) := by
    rw [isCylinderTEField_iff]
    refine ⟨fun r ↦ ⟨?_, ?_⟩, fun r ↦ by simp [teFieldEFromHz, teFieldHFromHz]⟩
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, teFieldEFromHz, PiLp.toLp_apply, Matrix.cons_val_zero,
          hpd_inv 1 r (by decide)]
      · simp only [Fin.mk_one, teFieldEFromHz, PiLp.toLp_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, hpd_inv 0 r (by decide)]
      · simp [teFieldEFromHz]
    · ext i; fin_cases i <;> simp [teFieldHFromHz, ← hψ_z r]
  have hpd_smooth : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (partialDerivComplex j ψ) := fun j ↦ by
    rw [funext (partialDerivComplex_apply j ψ)]
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.comp
      (hψ_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (teFieldEFromHz ψ) := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.mul (hpd_smooth 1)
    · exact contDiff_const.mul (hpd_smooth 0)
    · exact contDiff_const
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (teFieldHFromHz ψ) := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact hψ_smooth
  have hdz_zero : ∀ {φ : Euclid3 → ℂ}, Differentiable ℝ φ →
      (∀ r, φ r = φ (WithLp.toLp 2 ![r 0, r 1, 0])) → ∀ r, partialDerivComplex 2 φ r = 0 := by
    intro φ hφ hφ_z r
    have hcomp : φ = φ ∘ projZ0 := by funext q; rw [Function.comp_apply, hproj_eq, ← hφ_z]
    rw [partialDerivComplex_apply, hcomp,
      fderiv_comp r (hφ (projZ0 r)) projZ0.differentiableAt,
      ContinuousLinearMap.comp_apply, projZ0.fderiv, hproj_e2, map_zero]
  refine ⟨hTE, isMonochromaticMaxwell_iff.mpr
    ⟨(hE_smooth.of_le (by simp)).contDiffOn, (hH_smooth.of_le (by simp)).contDiffOn,
      fun r _ ↦ ?_, fun r _ ↦ ?_⟩⟩
  · ext i
    fin_cases i
    · have hz2 := hdz_zero ((contDiff_const.mul (hpd_smooth 0)).differentiable (by simp))
        (fun q ↦ congrArg (-Complex.I * ·) (hpd_inv 0 q (by decide))) r
      simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, teFieldEFromHz, teFieldHFromHz,
        PiLp.smul_apply]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_one, Matrix.cons_val_zero, partialDerivComplex_const]
      rw [hz2]; simp
    · have hz0 := hdz_zero ((contDiff_const.mul (hpd_smooth 1)).differentiable (by simp))
        (fun q ↦ congrArg (Complex.I * ·) (hpd_inv 1 q (by decide))) r
      simp only [Fin.mk_one, classicalCurlVec3C_apply_one, teFieldEFromHz, teFieldHFromHz,
        PiLp.smul_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Matrix.cons_val_one, partialDerivComplex_const]
      rw [hz0]; simp
    · have hc0 := partialDerivComplex_const_mul_at (-Complex.I)
        ((hpd_smooth 0).differentiable (by simp) r) 0
      have hc1 := partialDerivComplex_const_mul_at Complex.I
        ((hpd_smooth 1).differentiable (by simp) r) 1
      simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, teFieldEFromHz, teFieldHFromHz,
        PiLp.smul_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hc0, hc1, smul_eq_mul, Complex.ofReal_one, mul_one]
      linear_combination -Complex.I * hhelm r
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, teFieldHFromHz, teFieldEFromHz,
        PiLp.smul_apply]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_one, Matrix.cons_val_zero, partialDerivComplex_const, smul_eq_mul,
        Complex.ofReal_one, mul_one]
      linear_combination partialDerivComplex 1 ψ r * Complex.I_sq
    · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, teFieldHFromHz, teFieldEFromHz,
        PiLp.smul_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Matrix.cons_val_one, partialDerivComplex_const, smul_eq_mul,
        Complex.ofReal_one, mul_one]
      linear_combination -partialDerivComplex 0 ψ r * Complex.I_sq
    · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, teFieldHFromHz, teFieldEFromHz,
        PiLp.smul_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, partialDerivComplex_const, smul_eq_mul]
      simp

/-- **Genuine Maxwell counterexamples to the flipped inequality signs**: there exist two smooth
lossless 2D TE monochromatic Maxwell solutions $(E_1, H_1)$ and $(E_2, H_2)$ on $\mathbb{R}^3$,
both having non-degenerate divergence-free Poynting singularities at the origin
$0 \in \mathbb{R}^2$, such that:
1. the Jacobian $M_1$ of $(E_1, H_1)$ at $0$ satisfies $M_{1,01} M_{1,10} < M_{1,00}^2$, yet $M_1$
   is a planar center and not a saddle;
2. the Jacobian $M_2$ of $(E_2, H_2)$ at $0$ satisfies $M_{2,00}^2 < M_{2,01} M_{2,10}$, yet $M_2$
   is a planar saddle and not a center. -/
theorem counterexample_line316_sign_slip :
    ∃ (E₁ H₁ E₂ H₂ : Euclid3 → Vec3C),
      IsCylinderTEField E₁ H₁ ∧ IsMonochromaticMaxwell 1 1 1 E₁ H₁ univ ∧
      IsCylinderTEField E₂ H₂ ∧ IsMonochromaticMaxwell 1 1 1 E₂ H₂ univ ∧
      planarSliceField (poyntingField E₁ H₁) 0 = 0 ∧
      div2D (planarSliceField (poyntingField E₁ H₁)) 0 = 0 ∧
      (jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0).det ≠ 0 ∧
      jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0 0 1 *
        jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0 1 0 <
        jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0 0 0 ^ 2 ∧
      IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0) ∧
      ¬ IsPlanarSaddle (jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0) ∧
      planarSliceField (poyntingField E₂ H₂) 0 = 0 ∧
      div2D (planarSliceField (poyntingField E₂ H₂)) 0 = 0 ∧
      (jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0).det ≠ 0 ∧
      jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0 0 0 ^ 2 <
        jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0 0 1 *
          jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0 1 0 ∧
      IsPlanarSaddle (jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0) ∧
      ¬ IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0) := by
  let sx1 : Euclid3 → ℂ := fun r ↦ (Real.sin (1 * r 0) : ℂ)
  let sy1 : Euclid3 → ℂ := fun r ↦ (Real.sin (1 * r 1) : ℂ)
  let cx1 : Euclid3 → ℂ := fun r ↦ (Real.cos (1 * r 0) : ℂ)
  let a : ℝ := Real.sqrt 2 / 2
  let sxa : Euclid3 → ℂ := fun r ↦ (Real.sin (a * r 0) : ℂ)
  let sya : Euclid3 → ℂ := fun r ↦ (Real.sin (a * r 1) : ℂ)
  let ψ₁ : Euclid3 → ℂ := fun r ↦ sx1 r + Complex.I * sy1 r
  let ψ₂ : Euclid3 → ℂ := fun r ↦ cx1 r + Complex.I * (sxa r * sya r)
  have ha_sq : a ^ 2 = 1 / 2 := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha_sqC : (a : ℂ) ^ 2 = 1 / 2 := by
    calc (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) := by norm_cast
    _ = 1 / 2 := by rw [ha_sq]; norm_num
  have hsx1_sm : ContDiff ℝ (⊤ : ℕ∞) sx1 := Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_sin.comp (contDiff_const.mul (coordCLM3 0).contDiff))
  have hsy1_sm : ContDiff ℝ (⊤ : ℕ∞) sy1 := Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_sin.comp (contDiff_const.mul (coordCLM3 1).contDiff))
  have hcx1_sm : ContDiff ℝ (⊤ : ℕ∞) cx1 := Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_cos.comp (contDiff_const.mul (coordCLM3 0).contDiff))
  have hsxa_sm : ContDiff ℝ (⊤ : ℕ∞) sxa := Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_sin.comp (contDiff_const.mul (coordCLM3 0).contDiff))
  have hsya_sm : ContDiff ℝ (⊤ : ℕ∞) sya := Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_sin.comp (contDiff_const.mul (coordCLM3 1).contDiff))
  have hψ₁_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := hsx1_sm.add (contDiff_const.mul hsy1_sm)
  have hψ₂_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₂ := hcx1_sm.add (contDiff_const.mul (hsxa_sm.mul hsya_sm))
  have hψ₁_pd0 : partialDerivComplex 0 ψ₁ = fun r ↦ (Real.cos (1 * r 0) : ℂ) := by
    funext r
    rw [partialDerivComplex_add_at (hsx1_sm.differentiable (by simp) r)
        ((contDiff_const.mul hsy1_sm).differentiable (by simp) r) 0,
      partialDerivComplex_const_mul_at Complex.I (hsy1_sm.differentiable (by simp) r) 0,
      partialDerivComplex_sin_coord 1 0 0 r, partialDerivComplex_sin_coord 1 1 0 r]
    simp
  have hψ₁_pd1 : partialDerivComplex 1 ψ₁ = fun r ↦ Complex.I * (Real.cos (1 * r 1) : ℂ) := by
    funext r
    rw [partialDerivComplex_add_at (hsx1_sm.differentiable (by simp) r)
        ((contDiff_const.mul hsy1_sm).differentiable (by simp) r) 1,
      partialDerivComplex_const_mul_at Complex.I (hsy1_sm.differentiable (by simp) r) 1,
      partialDerivComplex_sin_coord 1 0 1 r, partialDerivComplex_sin_coord 1 1 1 r]
    simp
  have hψ₁_helm : ∀ r : Euclid3,
      partialDerivComplex 0 (partialDerivComplex 0 ψ₁) r +
        partialDerivComplex 1 (partialDerivComplex 1 ψ₁) r + ψ₁ r = 0 := by
    intro r
    have hcy_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euclid3 ↦ (Real.cos (1 * q 1) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_cos.comp (contDiff_const.mul (coordCLM3 1).contDiff))
    rw [hψ₁_pd0, hψ₁_pd1, partialDerivComplex_cos_coord 1 0 0 r,
      partialDerivComplex_const_mul_at Complex.I (hcy_sm.differentiable (by simp) r) 1,
      partialDerivComplex_cos_coord 1 1 1 r]
    simp [ψ₁, sx1, sy1]; ring
  have hψ₂_pd0 : partialDerivComplex 0 ψ₂ = fun r ↦
      -((Real.sin (1 * r 0) : ℝ) : ℂ) +
        Complex.I * (((a * Real.cos (a * r 0) : ℝ) : ℂ) * sya r) := by
    funext r
    rw [partialDerivComplex_add_at (hcx1_sm.differentiable (by simp) r)
        ((contDiff_const.mul (hsxa_sm.mul hsya_sm)).differentiable (by simp) r) 0,
      partialDerivComplex_const_mul_at Complex.I
        ((hsxa_sm.mul hsya_sm).differentiable (by simp) r) 0,
      partialDerivComplex_mul_at (hsxa_sm.differentiable (by simp) r)
        (hsya_sm.differentiable (by simp) r) 0,
      partialDerivComplex_cos_coord 1 0 0 r,
      partialDerivComplex_sin_coord a 0 0 r, partialDerivComplex_sin_coord a 1 0 r]
    simp [sya]
  have hψ₂_pd1 : partialDerivComplex 1 ψ₂ = fun r ↦
      Complex.I * (sxa r * ((a * Real.cos (a * r 1) : ℝ) : ℂ)) := by
    funext r
    rw [partialDerivComplex_add_at (hcx1_sm.differentiable (by simp) r)
        ((contDiff_const.mul (hsxa_sm.mul hsya_sm)).differentiable (by simp) r) 1,
      partialDerivComplex_const_mul_at Complex.I
        ((hsxa_sm.mul hsya_sm).differentiable (by simp) r) 1,
      partialDerivComplex_mul_at (hsxa_sm.differentiable (by simp) r)
        (hsya_sm.differentiable (by simp) r) 1,
      partialDerivComplex_cos_coord 1 0 1 r,
      partialDerivComplex_sin_coord a 0 1 r, partialDerivComplex_sin_coord a 1 1 r]
    simp [sxa]
  have hψ₂_helm : ∀ r : Euclid3,
      partialDerivComplex 0 (partialDerivComplex 0 ψ₂) r +
        partialDerivComplex 1 (partialDerivComplex 1 ψ₂) r + ψ₂ r = 0 := by
    intro r
    let cxa : Euclid3 → ℂ := fun q ↦ (Real.cos (a * q 0) : ℂ)
    let cya : Euclid3 → ℂ := fun q ↦ (Real.cos (a * q 1) : ℂ)
    have hcxa_sm : ContDiff ℝ (⊤ : ℕ∞) cxa := Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul (coordCLM3 0).contDiff))
    have hcya_sm : ContDiff ℝ (⊤ : ℕ∞) cya := Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul (coordCLM3 1).contDiff))
    have h0_eq : partialDerivComplex 0 ψ₂ =
        fun q ↦ (-1 : ℂ) * sx1 q + (Complex.I * (a : ℂ)) * (cxa q * sya q) := by
      funext q; rw [hψ₂_pd0]; simp [sx1, cxa, sya]; ring
    have h1_eq : partialDerivComplex 1 ψ₂ =
        fun q ↦ (Complex.I * (a : ℂ)) * (sxa q * cya q) := by
      funext q; rw [hψ₂_pd1]; simp [sxa, cya]; ring
    rw [h0_eq, h1_eq,
      partialDerivComplex_add_at ((contDiff_const.mul hsx1_sm).differentiable (by simp) r)
        ((contDiff_const.mul (hcxa_sm.mul hsya_sm)).differentiable (by simp) r) 0,
      partialDerivComplex_const_mul_at (-1 : ℂ) (hsx1_sm.differentiable (by simp) r) 0,
      partialDerivComplex_const_mul_at (Complex.I * (a : ℂ))
        ((hcxa_sm.mul hsya_sm).differentiable (by simp) r) 0,
      partialDerivComplex_mul_at (hcxa_sm.differentiable (by simp) r)
        (hsya_sm.differentiable (by simp) r) 0,
      partialDerivComplex_const_mul_at (Complex.I * (a : ℂ))
        ((hsxa_sm.mul hcya_sm).differentiable (by simp) r) 1,
      partialDerivComplex_mul_at (hsxa_sm.differentiable (by simp) r)
        (hcya_sm.differentiable (by simp) r) 1,
      partialDerivComplex_sin_coord 1 0 0 r, partialDerivComplex_cos_coord a 0 0 r,
      partialDerivComplex_sin_coord a 1 0 r, partialDerivComplex_sin_coord a 0 1 r,
      partialDerivComplex_cos_coord a 1 1 r]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, mul_zero, zero_mul, add_zero,
      zero_add, ψ₂, cx1, sxa, sya, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
    linear_combination -2 * Complex.I * (Real.sin (a * r 0) : ℂ) * (Real.sin (a * r 1) : ℂ) * ha_sqC
  obtain ⟨hTE₁, hMax₁⟩ := isCylinderTEField_and_maxwell_from_hz hψ₁_sm
    (fun r ↦ by simp [ψ₁, sx1, sy1]) hψ₁_helm
  obtain ⟨hTE₂, hMax₂⟩ := isCylinderTEField_and_maxwell_from_hz hψ₂_sm
    (fun r ↦ by simp [ψ₂, cx1, sxa, sya]) hψ₂_helm
  let E₁ := teFieldEFromHz ψ₁
  let H₁ := teFieldHFromHz ψ₁
  let E₂ := teFieldEFromHz ψ₂
  let H₂ := teFieldHFromHz ψ₂
  refine ⟨E₁, H₁, E₂, H₂, hTE₁, hMax₁, hTE₂, hMax₂, ?_⟩
  have hS₁_0 : ∀ p : Euclid2,
      planarSliceField (poyntingField E₁ H₁) p 0 = -Real.cos (p 0) * Real.sin (p 1) := by
    intro p
    simp only [planarSliceField_apply_zero, poyntingField_apply, poyntingVecAt_apply_zero,
      E₁, H₁, teFieldEFromHz, teFieldHFromHz, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
    rw [congrFun hψ₁_pd0 (embedXY p)]
    simp only [ψ₁, sx1, sy1, embedXY_apply_zero, embedXY_apply_one, one_mul, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
    ring
  have hS₁_1 : ∀ p : Euclid2,
      planarSliceField (poyntingField E₁ H₁) p 1 = Real.sin (p 0) * Real.cos (p 1) := by
    intro p
    simp only [planarSliceField_apply_one, poyntingField_apply, poyntingVecAt_apply_one,
      E₁, H₁, teFieldEFromHz, teFieldHFromHz, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
    rw [congrFun hψ₁_pd1 (embedXY p)]
    simp only [ψ₁, sx1, sy1, embedXY_apply_zero, embedXY_apply_one, one_mul, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
    ring
  have hS₂_0 : ∀ p : Euclid2,
      planarSliceField (poyntingField E₂ H₂) p 0 =
        Real.cos (p 0) * (a * Real.cos (a * p 0) * Real.sin (a * p 1)) +
          Real.sin (p 0) * (Real.sin (a * p 0) * Real.sin (a * p 1)) := by
    intro p
    simp only [planarSliceField_apply_zero, poyntingField_apply, poyntingVecAt_apply_zero,
      E₂, H₂, teFieldEFromHz, teFieldHFromHz, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
    rw [congrFun hψ₂_pd0 (embedXY p)]
    simp only [ψ₂, cx1, sxa, sya, embedXY_apply_zero, embedXY_apply_one, one_mul, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
    ring
  have hS₂_1 : ∀ p : Euclid2,
      planarSliceField (poyntingField E₂ H₂) p 1 =
        Real.cos (p 0) * (a * Real.sin (a * p 0) * Real.cos (a * p 1)) := by
    intro p
    simp only [planarSliceField_apply_one, poyntingField_apply, poyntingVecAt_apply_one,
      E₂, H₂, teFieldEFromHz, teFieldHFromHz, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
    rw [congrFun hψ₂_pd1 (embedXY p)]
    simp only [ψ₂, cx1, sxa, sya, embedXY_apply_zero, embedXY_apply_one, one_mul, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
    ring
  let c2_0 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c2_1 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hS₁_0_fd : HasFDerivAt (fun p : Euclid2 ↦ planarSliceField (poyntingField E₁ H₁) p 0)
      ((-1 : ℝ) • c2_1) 0 := by
    rw [funext hS₁_0]
    have hf0 := ((Real.hasDerivAt_cos ((0 : Euclid2) 0)).comp_hasFDerivAt (0 : Euclid2)
      c2_0.hasFDerivAt).neg
    have hf1 := (Real.hasDerivAt_sin ((0 : Euclid2) 1)).comp_hasFDerivAt (0 : Euclid2)
      c2_1.hasFDerivAt
    exact (hf0.mul hf1).congr_fderiv (by ext v; simp [c2_0, c2_1])
  have hS₁_1_fd : HasFDerivAt (fun p : Euclid2 ↦ planarSliceField (poyntingField E₁ H₁) p 1)
      ((1 : ℝ) • c2_0) 0 := by
    rw [funext hS₁_1]
    have hf0 := (Real.hasDerivAt_sin ((0 : Euclid2) 0)).comp_hasFDerivAt (0 : Euclid2)
      c2_0.hasFDerivAt
    have hf1 := (Real.hasDerivAt_cos ((0 : Euclid2) 1)).comp_hasFDerivAt (0 : Euclid2)
      c2_1.hasFDerivAt
    exact (hf0.mul hf1).congr_fderiv (by ext v; simp [c2_0, c2_1])
  have hS₂_0_fd : HasFDerivAt (fun p : Euclid2 ↦ planarSliceField (poyntingField E₂ H₂) p 0)
      ((a ^ 2) • c2_1) 0 := by
    rw [funext hS₂_0]
    have hc0 := (Real.hasDerivAt_cos ((0 : Euclid2) 0)).comp_hasFDerivAt (0 : Euclid2)
      c2_0.hasFDerivAt
    have hca0 := (Real.hasDerivAt_cos (a * (0 : Euclid2) 0)).comp_hasFDerivAt (0 : Euclid2)
      (c2_0.hasFDerivAt.const_mul a)
    have hsa1 := (Real.hasDerivAt_sin (a * (0 : Euclid2) 1)).comp_hasFDerivAt (0 : Euclid2)
      (c2_1.hasFDerivAt.const_mul a)
    have hs0 := (Real.hasDerivAt_sin ((0 : Euclid2) 0)).comp_hasFDerivAt (0 : Euclid2)
      c2_0.hasFDerivAt
    have hsa0 := (Real.hasDerivAt_sin (a * (0 : Euclid2) 0)).comp_hasFDerivAt (0 : Euclid2)
      (c2_0.hasFDerivAt.const_mul a)
    exact ((hc0.mul ((hca0.const_mul a).mul hsa1)).add (hs0.mul (hsa0.mul hsa1))).congr_fderiv
      (by ext v; simp [c2_0, c2_1]; ring)
  have hS₂_1_fd : HasFDerivAt (fun p : Euclid2 ↦ planarSliceField (poyntingField E₂ H₂) p 1)
      ((a ^ 2) • c2_0) 0 := by
    rw [funext hS₂_1]
    have hc0 := (Real.hasDerivAt_cos ((0 : Euclid2) 0)).comp_hasFDerivAt (0 : Euclid2)
      c2_0.hasFDerivAt
    have hsa0 := (Real.hasDerivAt_sin (a * (0 : Euclid2) 0)).comp_hasFDerivAt (0 : Euclid2)
      (c2_0.hasFDerivAt.const_mul a)
    have hca1 := (Real.hasDerivAt_cos (a * (0 : Euclid2) 1)).comp_hasFDerivAt (0 : Euclid2)
      (c2_1.hasFDerivAt.const_mul a)
    exact (hc0.mul ((hsa0.const_mul a).mul hca1)).congr_fderiv
      (by ext v; simp [c2_0, c2_1]; ring)
  have hM₁_00 : jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0 0 0 = 0 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS₁_0_fd.fderiv]; simp [c2_1]
  have hM₁_01 : jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0 0 1 = -1 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS₁_0_fd.fderiv]; simp [c2_1]
  have hM₁_10 : jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0 1 0 = 1 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS₁_1_fd.fderiv]; simp [c2_0]
  have hM₁_11 : jacobian2D (planarSliceField (poyntingField E₁ H₁)) 0 1 1 = 0 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS₁_1_fd.fderiv]; simp [c2_0]
  have hM₂_00 : jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0 0 0 = 0 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS₂_0_fd.fderiv]; simp [c2_1]
  have hM₂_01 : jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0 0 1 = 1 / 2 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS₂_0_fd.fderiv]; simp [c2_1, ha_sq]
  have hM₂_10 : jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0 1 0 = 1 / 2 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS₂_1_fd.fderiv]; simp [c2_0, ha_sq]
  have hM₂_11 : jacobian2D (planarSliceField (poyntingField E₂ H₂)) 0 1 1 = 0 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS₂_1_fd.fderiv]; simp [c2_0]
  have htr_fin2 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.trace = M 0 0 + M 1 1 := fun M ↦ by
    simp [Matrix.trace, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simpa using hS₁_0 0
    · simpa using hS₁_1 0
  · rw [← trace_jacobian2D, htr_fin2, hM₁_00, hM₁_11]; norm_num
  · rw [Matrix.det_fin_two, hM₁_00, hM₁_01, hM₁_10, hM₁_11]; norm_num
  · rw [hM₁_00, hM₁_01, hM₁_10]; norm_num
  · rw [isPlanarCenter_iff, planarDiscriminant_apply, htr_fin2, hM₁_00, hM₁_01, hM₁_10, hM₁_11]
    norm_num
  · rw [isPlanarSaddle_iff, Matrix.det_fin_two, hM₁_00, hM₁_01, hM₁_10, hM₁_11]; norm_num
  · ext i; fin_cases i
    · simpa using hS₂_0 0
    · simpa using hS₂_1 0
  · rw [← trace_jacobian2D, htr_fin2, hM₂_00, hM₂_11]; norm_num
  · rw [Matrix.det_fin_two, hM₂_00, hM₂_01, hM₂_10, hM₂_11]; norm_num
  · rw [hM₂_00, hM₂_01, hM₂_10]; norm_num
  · rw [isPlanarSaddle_iff, Matrix.det_fin_two, hM₂_00, hM₂_01, hM₂_10, hM₂_11]; norm_num
  · rw [isPlanarCenter_iff, planarDiscriminant_apply, hM₂_00, hM₂_01, hM₂_10, hM₂_11]
    rintro ⟨_, h⟩; norm_num at h

/-! ### 5. Exact Integrated 2D Streamlines & Sign Invariance -/

/-- The integrated 2D streamline trajectory `streamline2DCurve M κ c₁ c₂ t` is an even function of
the complex spectral parameter $\kappa$. -/
theorem streamline2DCurve_neg_kappa (M : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℂ) (c₁ c₂ t : ℝ) :
    streamline2DCurve M (-κ) c₁ c₂ t = streamline2DCurve M κ c₁ c₂ t := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, streamline2DCurve_apply_zero, neg_mul, Complex.cosh_neg,
      Complex.sinh_neg, div_neg, mul_neg, neg_neg]
  · simp only [Fin.mk_one, streamline2DCurve_apply_one, neg_mul, Complex.cosh_neg,
      Complex.sinh_neg, div_neg, mul_neg, neg_neg]

/-- For any trace-zero non-degenerate real $2 \times 2$ matrix $M$, the integrated curve
`streamline2DCurve M (kappa2DComplex M) c₁ c₂` starts at $(c_1, c_2)$ at $t = 0$ and solves the
autonomous linear 2D streamline ODE $d\mathbf{r}/dt = M \mathbf{r}$ on all of $\mathbb{R}$. -/
theorem streamline2DCurve_isStreamline {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) (hdet : M.det ≠ 0) (c₁ c₂ : ℝ) :
    streamline2DCurve M (kappa2DComplex M) c₁ c₂ 0 = WithLp.toLp 2 ![c₁, c₂] ∧
    IsStreamline2D (fun p ↦ WithLp.toLp 2 (M.mulVec p.ofLp))
      (streamline2DCurve M (kappa2DComplex M) c₁ c₂) univ := by
  let κ := kappa2DComplex M
  have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h11 : M 1 1 = -M 0 0 := by linarith
  have hκ_sq : κ ^ 2 = ((M 0 0 ^ 2 + M 0 1 * M 1 0 : ℝ) : ℂ) := kappa2DComplex_sq M
  have hκ_ne : κ ≠ 0 := by
    intro h0; apply hdet
    rw [Matrix.det_fin_two, h11]
    have hsq0 : ((M 0 0 ^ 2 + M 0 1 * M 1 0 : ℝ) : ℂ) = 0 := by rw [← hκ_sq, h0, sq, zero_mul]
    have hsqR : M 0 0 ^ 2 + M 0 1 * M 1 0 = 0 := Complex.ofReal_eq_zero.mp hsq0
    linarith
  refine ⟨by ext i; fin_cases i <;> simp, ?_⟩
  rw [isStreamline2D_iff]
  intro t _
  let Z₀ : ℝ → ℂ := fun s ↦ (c₁ : ℂ) * Complex.cosh (κ * (s : ℂ)) +
    ((c₁ * M 0 0 + c₂ * M 0 1 : ℝ) : ℂ) / κ * Complex.sinh (κ * (s : ℂ))
  let Z₁ : ℝ → ℂ := fun s ↦ (c₂ : ℂ) * Complex.cosh (κ * (s : ℂ)) +
    ((c₁ * M 1 0 - c₂ * M 0 0 : ℝ) : ℂ) / κ * Complex.sinh (κ * (s : ℂ))
  have hlin : HasDerivAt (fun s : ℝ ↦ κ * (s : ℂ)) κ t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul κ
  have hcosh : HasDerivAt (fun s : ℝ ↦ Complex.cosh (κ * (s : ℂ)))
      (Complex.sinh (κ * (t : ℂ)) * κ) t := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_cosh (κ * (t : ℂ))).comp t hlin
  have hsinh : HasDerivAt (fun s : ℝ ↦ Complex.sinh (κ * (s : ℂ)))
      (Complex.cosh (κ * (t : ℂ)) * κ) t := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_sinh (κ * (t : ℂ))).comp t hlin
  have hZ₀_deriv : HasDerivAt Z₀ ((M 0 0 : ℂ) * Z₀ t + (M 0 1 : ℂ) * Z₁ t) t := by
    have hd := (hcosh.const_mul (c₁ : ℂ)).add
      (hsinh.const_mul (((c₁ * M 0 0 + c₂ * M 0 1 : ℝ) : ℂ) / κ))
    convert hd using 1
    dsimp [Z₀, Z₁]; push_cast at hκ_sq ⊢; field_simp [hκ_ne]
    linear_combination (c₁ : ℂ) * Complex.sinh (κ * (t : ℂ)) * hκ_sq.symm
  have hZ₁_deriv : HasDerivAt Z₁ ((M 1 0 : ℂ) * Z₀ t + (M 1 1 : ℂ) * Z₁ t) t := by
    have hd := (hcosh.const_mul (c₂ : ℂ)).add
      (hsinh.const_mul (((c₁ * M 1 0 - c₂ * M 0 0 : ℝ) : ℂ) / κ))
    convert hd using 1
    dsimp [Z₀, Z₁]; rw [h11]; push_cast at hκ_sq ⊢; field_simp [hκ_ne]
    linear_combination (c₂ : ℂ) * Complex.sinh (κ * (t : ℂ)) * hκ_sq.symm
  have hre₀ : HasDerivAt (fun s ↦ (Z₀ s).re) (M 0 0 * (Z₀ t).re + M 0 1 * (Z₁ t).re) t := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hZ₀_deriv
  have hre₁ : HasDerivAt (fun s ↦ (Z₁ s).re) (M 1 0 * (Z₀ t).re + M 1 1 * (Z₁ t).re) t := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hZ₁_deriv
  have hcurve_eq : streamline2DCurve M κ c₁ c₂ = fun s ↦
      (Z₀ s).re • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (Z₁ s).re • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext s; ext i; fin_cases i <;> simp [κ, Z₀, Z₁]
  have hsum := (hre₀.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hre₁.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [hcurve_eq]
  convert hsum using 1
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- In the planar saddle regime $0 < M_{00}^2 + M_{01} M_{10}$, the complex-unified trajectory
`streamline2DCurve M (kappa2DComplex M) c₁ c₂ t` coincides with the real hyperbolic formula in
terms of `Real.cosh` and `Real.sinh`. -/
theorem streamline2DCurve_eq_real_cosh_sinh {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : 0 < M 0 0 ^ 2 + M 0 1 * M 1 0) (c₁ c₂ t : ℝ) :
    let k := Real.sqrt (M 0 0 ^ 2 + M 0 1 * M 1 0)
    streamline2DCurve M (kappa2DComplex M) c₁ c₂ t =
      WithLp.toLp 2
        ![c₁ * Real.cosh (k * t) + (c₁ * M 0 0 + c₂ * M 0 1) / k * Real.sinh (k * t),
          c₂ * Real.cosh (k * t) + (c₁ * M 1 0 - c₂ * M 0 0) / k * Real.sinh (k * t)] := by
  intro k
  have hκ : kappa2DComplex M = (k : ℂ) := by
    rw [kappa2DComplex_def, ite_eq_left_iff.mpr fun h ↦ absurd hd.le h]
  ext i
  fin_cases i
  · rw [Fin.zero_eta, streamline2DCurve_apply_zero, hκ, ← Complex.ofReal_mul,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Matrix.cons_val_zero]
    norm_cast
  · rw [Fin.mk_one, streamline2DCurve_apply_one, hκ, ← Complex.ofReal_mul,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_cast

/-- In the planar center regime $M_{00}^2 + M_{01} M_{10} < 0$, the complex-unified trajectory
`streamline2DCurve M (kappa2DComplex M) c₁ c₂ t` coincides with the real elliptic formula in terms
of `Real.cos` and `Real.sin` with angular frequency
$\omega = \sqrt{-(M_{00}^2 + M_{01} M_{10})}$. -/
theorem streamline2DCurve_eq_real_cos_sin {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : M 0 0 ^ 2 + M 0 1 * M 1 0 < 0) (c₁ c₂ t : ℝ) :
    let ω := Real.sqrt (-(M 0 0 ^ 2 + M 0 1 * M 1 0))
    streamline2DCurve M (kappa2DComplex M) c₁ c₂ t =
      WithLp.toLp 2
        ![c₁ * Real.cos (ω * t) + (c₁ * M 0 0 + c₂ * M 0 1) / ω * Real.sin (ω * t),
          c₂ * Real.cos (ω * t) + (c₁ * M 1 0 - c₂ * M 0 0) / ω * Real.sin (ω * t)] := by
  intro ω
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hd)
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hκ : kappa2DComplex M = Complex.I * (ω : ℂ) := by
    rw [kappa2DComplex_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hd)]
  have harg : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hterm (c A : ℝ) :
      (((c : ℂ) * Complex.cosh (Complex.I * (ω : ℂ) * (t : ℂ)) +
          (A : ℂ) / (Complex.I * (ω : ℂ)) *
            Complex.sinh (Complex.I * (ω : ℂ) * (t : ℂ)))).re =
        c * Real.cos (ω * t) + A / ω * Real.sin (ω * t) := by
    rw [harg, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc : (c : ℂ) * (Real.cos (ω * t) : ℂ) +
        (A : ℂ) / (Complex.I * (ω : ℂ)) * ((Real.sin (ω * t) : ℂ) * Complex.I) =
        ((c * Real.cos (ω * t) + A / ω * Real.sin (ω * t) : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [hc, Complex.ofReal_re]
  ext i
  fin_cases i
  · rw [Fin.zero_eta, streamline2DCurve_apply_zero, hκ]
    simpa only [Matrix.cons_val_zero] using hterm c₁ (c₁ * M 0 0 + c₂ * M 0 1)
  · rw [Fin.mk_one, streamline2DCurve_apply_one, hκ]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hterm c₂ (c₁ * M 1 0 - c₂ * M 0 0)

end Papers.arxiv_2205_03482

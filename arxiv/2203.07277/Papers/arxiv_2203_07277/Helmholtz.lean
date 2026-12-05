module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A short note on the
   appearance of the simplest antilinear ODE in several physical contexts", arXiv:2203.07277
   (v1), https://arxiv.org/abs/2203.07277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07277.GeneralSystems
public import Papers.arxiv_2203_07277.NonhomogeneousTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Helmholtz Equation Reduction to the Antilinear ODE

Formalizes Section 3.2 (`subsec:cont_Helmh`, `eq:Helmh_eq`--`eq:Helm_W_eq`) of Dmitry Ponomarev,
"A short note on the appearance of the simplest antilinear ODE in several physical contexts"
(`arXiv:2203.07277v1`) under standard Lean axioms, together with an erratum counterexample
(`helmholtz_printed_g1_counterexample`) to the printed integrand endpoint in `g₁(x)`
(`main.tex:640`) and its sharp repair (`helmG1`).

## Main declarations

* `Papers.arxiv_2203_07277.helmholtz_complex_split` & `helmholtz_complex_recombine`: splitting of
  complex-valued Helmholtz problems into real and imaginary parts (`main.tex:540-545`).
* `Papers.arxiv_2203_07277.helmVecU`, `helmMatrixA`, `helmVecV`, `helmMatrixB`, `helmVecW`,
  `helmCoeffC1`, `helmVecG`, `helmG1`: Helmholtz state vectors, matrices, and forcing terms.
* `Papers.arxiv_2203_07277.hasDerivAt_helmVecW`, `helm_reduces_to_antilinear`,
  `helm_recover_u_u'`, `helm_solution_unique`: full reduction to Section 2.2 and uniqueness.
* `Papers.arxiv_2203_07277.helmPrintedG1` & `helmholtz_printed_g1_counterexample`: counterexample
  refuting the printed `x`-dependent integrand endpoint in `g₁(x)` (`main.tex:640`).

## Source correspondence

* Section 3.2 (`subsec:cont_Helmh`, `eq:Helmh_eq`--`eq:Helm_W_eq`) in
  `main.tex` (`arXiv:2203.07277v1`).

## Formalization Notes

* `main.tex:640` (`g₁(x)` integrand endpoint `x` instead of `τ`), refuted by
  `Papers.arxiv_2203_07277.helmholtz_printed_g1_counterexample` and repaired by `helmG1`.
-/

public section

namespace Papers.arxiv_2203_07277

open Complex Matrix MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Complex-to-real splitting (`main.tex:540-545`) -/

/-- Splitting of the complex Helmholtz IVP into real and imaginary parts (`main.tex:540-545`):
when `α, β` are real-valued, `(u, u')` solves `(α u')' + β u = f` iff `(Re ∘ u, Re ∘ u')` and
`(Im ∘ u, Im ∘ u')` solve the real-valued problems for `Re ∘ f` and `Im ∘ f`. -/
theorem helmholtz_complex_split {x₀ : ℝ} {α β : ℝ → ℝ} {u u' f : ℝ → ℂ} {u₀ u₁ : ℂ} :
    (ContinuousOn u (Icc 0 x₀) ∧ ContinuousOn u' (Icc 0 x₀) ∧
      (∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x) ∧
      (∀ x ∈ Ioo 0 x₀,
        HasDerivAt (fun t ↦ (α t : ℂ) * u' t) (f x - (β x : ℂ) * u x) x) ∧
      u 0 = u₀ ∧ u' 0 = u₁) ↔
    ((ContinuousOn (Complex.re ∘ u) (Icc 0 x₀) ∧
        ContinuousOn (Complex.re ∘ u') (Icc 0 x₀) ∧
        (∀ x ∈ Ioo 0 x₀, HasDerivAt (Complex.re ∘ u) ((u' x).re) x) ∧
        (∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * (u' t).re)
          ((f x).re - β x * (u x).re) x) ∧
        (u 0).re = u₀.re ∧ (u' 0).re = u₁.re) ∧
      (ContinuousOn (Complex.im ∘ u) (Icc 0 x₀) ∧
        ContinuousOn (Complex.im ∘ u') (Icc 0 x₀) ∧
        (∀ x ∈ Ioo 0 x₀, HasDerivAt (Complex.im ∘ u) ((u' x).im) x) ∧
        (∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * (u' t).im)
          ((f x).im - β x * (u x).im) x) ∧
        (u 0).im = u₀.im ∧ (u' 0).im = u₁.im)) := by
  have hre : ∀ g g' : ℝ → ℂ, ∀ x, HasDerivAt g (g' x) x →
      HasDerivAt (Complex.re ∘ g) ((g' x).re) x := fun g g' x hg ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg
  have him : ∀ g g' : ℝ → ℂ, ∀ x, HasDerivAt g (g' x) x →
      HasDerivAt (Complex.im ∘ g) ((g' x).im) x := fun g g' x hg ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg
  have hcomb : ∀ g : ℝ → ℂ, ∀ dR dI : ℝ, ∀ x,
      HasDerivAt (Complex.re ∘ g) dR x → HasDerivAt (Complex.im ∘ g) dI x →
      HasDerivAt g ((dR : ℂ) + Complex.I * (dI : ℂ)) x := fun g dR dI x hR hI ↦
    ((hR.ofReal_comp).add ((hI.ofReal_comp).const_mul Complex.I)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.add_apply, Function.comp_def, mul_comm Complex.I, Complex.re_add_im])
  constructor
  · rintro ⟨hu_c, hu'_c, hu_d, hu'_d, hu0, hu'0⟩
    refine ⟨⟨Complex.continuous_re.comp_continuousOn hu_c,
        Complex.continuous_re.comp_continuousOn hu'_c,
        fun x hx ↦ hre u u' x (hu_d x hx), fun x hx ↦ ?_,
        congrArg Complex.re hu0, congrArg Complex.re hu'0⟩,
      ⟨Complex.continuous_im.comp_continuousOn hu_c,
        Complex.continuous_im.comp_continuousOn hu'_c,
        fun x hx ↦ him u u' x (hu_d x hx), fun x hx ↦ ?_,
        congrArg Complex.im hu0, congrArg Complex.im hu'0⟩⟩
    · simpa [Function.comp_def] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hu'_d x hx))
    · simpa [Function.comp_def] using
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hu'_d x hx))
  · rintro ⟨⟨huRc, hu'Rc, huRd, hu'Rd, hu0R, hu'0R⟩,
      ⟨huIc, hu'Ic, huId, hu'Id, hu0I, hu'0I⟩⟩
    have hcont : ∀ g : ℝ → ℂ, ContinuousOn (Complex.re ∘ g) (Icc 0 x₀) →
        ContinuousOn (Complex.im ∘ g) (Icc 0 x₀) → ContinuousOn g (Icc 0 x₀) :=
      fun g hRc hIc ↦
        ((Complex.continuous_ofReal.comp_continuousOn hRc).add
          ((continuousOn_const (c := Complex.I)).mul
            (Complex.continuous_ofReal.comp_continuousOn hIc))).congr
          fun t _ ↦ by
            simp only [Pi.add_apply, Pi.mul_apply, Function.comp_def,
              mul_comm Complex.I, Complex.re_add_im]
    refine ⟨hcont u huRc huIc, hcont u' hu'Rc hu'Ic, fun x hx ↦ ?_, fun x hx ↦ ?_,
      Complex.ext hu0R hu0I, Complex.ext hu'0R hu'0I⟩
    · exact (hcomb u (u' x).re (u' x).im x (huRd x hx) (huId x hx)).congr_deriv
        (by simp [mul_comm Complex.I, Complex.re_add_im])
    · refine (hcomb (fun t ↦ (α t : ℂ) * u' t) ((f x).re - β x * (u x).re)
        ((f x).im - β x * (u x).im) x ?_ ?_).congr_deriv ?_
      · simpa [Function.comp_def] using hu'Rd x hx
      · simpa [Function.comp_def] using hu'Id x hx
      · apply Complex.ext <;> simp

/-- Recombination of two real-valued Helmholtz IVP solutions into a complex solution. -/
theorem helmholtz_complex_recombine {x₀ : ℝ} {α β uR uR' fR uI uI' fI : ℝ → ℝ}
    {u₀R u₁R u₀I u₁I : ℝ}
    (hR_c : ContinuousOn uR (Icc 0 x₀)) (hR'_c : ContinuousOn uR' (Icc 0 x₀))
    (hR_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt uR (uR' x) x)
    (hR'_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * uR' t) (fR x - β x * uR x) x)
    (hR_0 : uR 0 = u₀R) (hR'_0 : uR' 0 = u₁R)
    (hI_c : ContinuousOn uI (Icc 0 x₀)) (hI'_c : ContinuousOn uI' (Icc 0 x₀))
    (hI_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt uI (uI' x) x)
    (hI'_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * uI' t) (fI x - β x * uI x) x)
    (hI_0 : uI 0 = u₀I) (hI'_0 : uI' 0 = u₁I) :
    let u : ℝ → ℂ := fun t ↦ (uR t : ℂ) + Complex.I * (uI t : ℂ)
    let u' : ℝ → ℂ := fun t ↦ (uR' t : ℂ) + Complex.I * (uI' t : ℂ)
    let f : ℝ → ℂ := fun t ↦ (fR t : ℂ) + Complex.I * (fI t : ℂ)
    ContinuousOn u (Icc 0 x₀) ∧ ContinuousOn u' (Icc 0 x₀) ∧
      (∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x) ∧
      (∀ x ∈ Ioo 0 x₀,
        HasDerivAt (fun t ↦ (α t : ℂ) * u' t) (f x - (β x : ℂ) * u x) x) ∧
      u 0 = (u₀R : ℂ) + Complex.I * (u₀I : ℂ) ∧
      u' 0 = (u₁R : ℂ) + Complex.I * (u₁I : ℂ) := by
  intro u u' f
  have hre_u : Complex.re ∘ u = uR := by ext t; simp [u]
  have him_u : Complex.im ∘ u = uI := by ext t; simp [u]
  have hre_u' : Complex.re ∘ u' = uR' := by ext t; simp [u']
  have him_u' : Complex.im ∘ u' = uI' := by ext t; simp [u']
  refine (helmholtz_complex_split (u₀ := (u₀R : ℂ) + Complex.I * (u₀I : ℂ))
    (u₁ := (u₁R : ℂ) + Complex.I * (u₁I : ℂ))).mpr ⟨?_, ?_⟩
  · refine ⟨by simpa [hre_u], by simpa [hre_u'], ?_, ?_, ?_, ?_⟩
    · simpa [hre_u, u'] using hR_d
    · simpa [u, u', f] using hR'_d
    · simp [u, hR_0]
    · simp [u', hR'_0]
  · refine ⟨by simpa [him_u], by simpa [him_u'], ?_, ?_, ?_, ?_⟩
    · simpa [him_u, u'] using hI_d
    · simpa [u, u', f] using hI'_d
    · simp [u, hI_0]
    · simp [u', hI'_0]

/-! ### Algebraic objects and matrix identities (`eq:Helm_U_eq`--`eq:Helm_W_eq`) -/

/-- State vector `U(x) = (α^{1/2}(x) β^{1/2}(x) u(x), α(x) u'(x))` (`main.tex:549-552`). -/
noncomputable def helmVecU (α β u u' : ℝ → ℝ) (x : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt (α x) * Real.sqrt (β x) : ℝ) : ℂ) * (u x : ℂ), ((α x * u' x : ℝ) : ℂ)]
/-- Definitional equation for `helmVecU`. -/
theorem helmVecU_def (α β u u' : ℝ → ℝ) (x : ℝ) : helmVecU α β u u' x =
    ![((Real.sqrt (α x) * Real.sqrt (β x) : ℝ) : ℂ) * (u x : ℂ),
      ((α x * u' x : ℝ) : ℂ)] := by rfl
@[simp] theorem helmVecU_apply_0 (α β u u' : ℝ → ℝ) (x : ℝ) :
    helmVecU α β u u' x 0 =
      ((Real.sqrt (α x) * Real.sqrt (β x) : ℝ) : ℂ) * (u x : ℂ) := by rfl
@[simp] theorem helmVecU_apply_1 (α β u u' : ℝ → ℝ) (x : ℝ) :
    helmVecU α β u u' x 1 = ((α x * u' x : ℝ) : ℂ) := by rfl

/-- Coefficient matrix `A(x)` for `U' = A U + F₀` (`main.tex:560-563`). -/
noncomputable def helmMatrixA (α α' β β' : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (((α' x * β x + α x * β' x) / (2 * α x * β x) : ℝ) : ℂ)
    | 0, 1 => (Real.sqrt (β x / α x) : ℂ)
    | 1, 0 => -(Real.sqrt (β x / α x) : ℂ)
    | _, _ => 0
/-- Definitional equation for `helmMatrixA`. -/
theorem helmMatrixA_def (α α' β β' : ℝ → ℝ) (x : ℝ) : helmMatrixA α α' β β' x =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (((α' x * β x + α x * β' x) / (2 * α x * β x) : ℝ) : ℂ)
      | 0, 1 => (Real.sqrt (β x / α x) : ℂ)
      | 1, 0 => -(Real.sqrt (β x / α x) : ℂ)
      | _, _ => 0 := by rfl
@[simp] theorem helmMatrixA_mulVec_0 (α α' β β' : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (helmMatrixA α α' β β' x *ᵥ v) 0 =
      (((α' x * β x + α x * β' x) / (2 * α x * β x) : ℝ) : ℂ) * v 0 +
        (Real.sqrt (β x / α x) : ℂ) * v 1 := by
  simp [helmMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem helmMatrixA_mulVec_1 (α α' β β' : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (helmMatrixA α α' β β' x *ᵥ v) 1 = -(Real.sqrt (β x / α x) : ℂ) * v 0 := by
  simp [helmMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Forcing vector `F₀(x) = (0, f(x))` (`main.tex:563-566`). -/
noncomputable def helmF0 (f : ℝ → ℝ) (x : ℝ) : Fin 2 → ℂ := ![0, (f x : ℂ)]
/-- Definitional equation for `helmF0`. -/
theorem helmF0_def (f : ℝ → ℝ) (x : ℝ) : helmF0 f x = ![0, (f x : ℂ)] := by rfl
@[simp] theorem helmF0_apply_0 (f : ℝ → ℝ) (x : ℝ) : helmF0 f x 0 = 0 := by rfl
@[simp] theorem helmF0_apply_1 (f : ℝ → ℝ) (x : ℝ) : helmF0 f x 1 = (f x : ℂ) := by rfl

/-- Diagonal entry `b₁(x) = i (β/α)^{1/2} + (αβ)' / (4 α β)` (`main.tex:608`). -/
noncomputable def helmB1 (α α' β β' : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.I * (Real.sqrt (β x / α x) : ℂ) +
    (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ)
/-- Definitional equation for `helmB1`. -/
theorem helmB1_def (α α' β β' : ℝ → ℝ) (x : ℝ) : helmB1 α α' β β' x =
    Complex.I * (Real.sqrt (β x / α x) : ℂ) +
      (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) := by rfl
/-- Complex conjugate of `helmB1`. -/
theorem conj_helmB1 (α α' β β' : ℝ → ℝ) (x : ℝ) : starRingEnd ℂ (helmB1 α α' β β' x) =
    -Complex.I * (Real.sqrt (β x / α x) : ℂ) +
      (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) := by
  rw [helmB1_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
/-- Difference `b₁(x) - conj (b₁(x)) = 2 i (β/α)^{1/2}`. -/
theorem helmB1_sub_conj (α α' β β' : ℝ → ℝ) (x : ℝ) :
    helmB1 α α' β β' x - starRingEnd ℂ (helmB1 α α' β β' x) =
      2 * Complex.I * (Real.sqrt (β x / α x) : ℂ) := by
  rw [conj_helmB1, helmB1_def]; ring

/-- Transformed matrix `B(x) = P A(x) P⁻¹` (`main.tex:596-601`). -/
noncomputable def helmMatrixB (α α' β β' : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => helmB1 α α' β β' x
    | 0, 1 => Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ)
    | 1, 0 => -Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ)
    | 1, 1 => starRingEnd ℂ (helmB1 α α' β β' x)
/-- Definitional equation for `helmMatrixB`. -/
theorem helmMatrixB_def (α α' β β' : ℝ → ℝ) (x : ℝ) : helmMatrixB α α' β β' x =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => helmB1 α α' β β' x
      | 0, 1 => Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ)
      | 1, 0 => -Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ)
      | 1, 1 => starRingEnd ℂ (helmB1 α α' β β' x) := by rfl
@[simp] theorem helmMatrixB_mulVec_0 (α α' β β' : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (helmMatrixB α α' β β' x *ᵥ v) 0 = helmB1 α α' β β' x * v 0 +
      Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) * v 1 := by
  simp [helmMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem helmMatrixB_mulVec_1 (α α' β β' : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (helmMatrixB α α' β β' x *ᵥ v) 1 =
      -Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) * v 0 +
        starRingEnd ℂ (helmB1 α α' β β' x) * v 1 := by
  simp [helmMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Skew-plus-rank-one decomposition of `A(x)` (`main.tex:579-585`). -/
theorem helmMatrixA_decomp (α α' β β' : ℝ → ℝ) (x : ℝ) : helmMatrixA α α' β β' x =
    (Real.sqrt (β x / α x) : ℂ) • (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 1 => (1 : ℂ) | 1, 0 => (-1 : ℂ) | _, _ => 0) +
    (((α' x * β x + α x * β' x) / (2 * α x * β x) : ℝ) : ℂ) •
      (Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => (1 : ℂ) | _, _ => 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [helmMatrixA_def]

/-- Conjugation identity `P A(x) P⁻¹ = B(x)` (`main.tex:587-601`). -/
theorem diagTransformP_conj_helmMatrixA (α α' β β' : ℝ → ℝ) (x : ℝ) :
    diagTransformP * helmMatrixA α α' β β' x * diagTransformPInv =
      helmMatrixB α α' β β' x := by
  rw [helmMatrixA_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  erw [diagTransformP_conj_skew, diagTransformP_conj_e11]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [helmMatrixB_def, helmB1_def, map_ofNat] <;> ring

/-- Transformed forcing vector `F₁(x) = P F₀(x)` (`main.tex:602-605`). -/
noncomputable def helmF1 (f : ℝ → ℝ) (x : ℝ) : Fin 2 → ℂ :=
  ![(f x : ℂ) / (Real.sqrt 2 : ℂ), Complex.I * (f x : ℂ) / (Real.sqrt 2 : ℂ)]
/-- Definitional equation for `helmF1`. -/
theorem helmF1_def (f : ℝ → ℝ) (x : ℝ) : helmF1 f x =
    ![(f x : ℂ) / (Real.sqrt 2 : ℂ), Complex.I * (f x : ℂ) / (Real.sqrt 2 : ℂ)] := by rfl
@[simp] theorem helmF1_apply_0 (f : ℝ → ℝ) (x : ℝ) :
    helmF1 f x 0 = (f x : ℂ) / (Real.sqrt 2 : ℂ) := by rfl
@[simp] theorem helmF1_apply_1 (f : ℝ → ℝ) (x : ℝ) :
    helmF1 f x 1 = Complex.I * (f x : ℂ) / (Real.sqrt 2 : ℂ) := by rfl

/-- Exact identity `P F₀(x) = F₁(x)` (`main.tex:602-605`). -/
theorem diagTransformP_mulVec_helmF0 (f : ℝ → ℝ) (x : ℝ) :
    diagTransformP *ᵥ helmF0 f x = helmF1 f x := by
  ext i; fin_cases i <;> simp [helmF0_def] <;> ring

/-- Transformed state vector `V(x) = P U(x)` (`main.tex:589`). -/
noncomputable def helmVecV (α β u u' : ℝ → ℝ) (x : ℝ) : Fin 2 → ℂ :=
  diagTransformP *ᵥ helmVecU α β u u' x
/-- Definitional equation for `helmVecV`. -/
theorem helmVecV_def (α β u u' : ℝ → ℝ) (x : ℝ) :
    helmVecV α β u u' x = diagTransformP *ᵥ helmVecU α β u u' x := by rfl
@[simp] theorem helmVecV_apply_0 (α β u u' : ℝ → ℝ) (x : ℝ) : helmVecV α β u u' x 0 =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.I * (((Real.sqrt (α x) * Real.sqrt (β x) : ℝ) : ℂ) * (u x : ℂ)) +
        ((α x * u' x : ℝ) : ℂ)) := by
  simp [helmVecV_def]
@[simp] theorem helmVecV_apply_1 (α β u u' : ℝ → ℝ) (x : ℝ) : helmVecV α β u u' x 1 =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (((Real.sqrt (α x) * Real.sqrt (β x) : ℝ) : ℂ) * (u x : ℂ) +
        Complex.I * ((α x * u' x : ℝ) : ℂ)) := by
  simp [helmVecV_def]

/-- Off-diagonal coupling coefficient `c₁(x)` in `W'(x) = C(x) W(x) + G(x)` (`main.tex:634`). -/
noncomputable def helmCoeffC1 (α α' β β' : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) *
    Complex.exp (-2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ))
/-- Definitional equation for `helmCoeffC1`. -/
theorem helmCoeffC1_def (α α' β β' : ℝ → ℝ) (x : ℝ) : helmCoeffC1 α α' β β' x =
    Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) *
      Complex.exp (-2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ)) := by rfl

/-- Symmetric forcing vector `G(x) = (g₁(x), i conj g₁(x))` (`main.tex:637-640`). -/
noncomputable def helmVecG (g₁ : ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![g₁ x, Complex.I * starRingEnd ℂ (g₁ x)]
/-- Definitional equation for `helmVecG`. -/
theorem helmVecG_def (g₁ : ℝ → ℂ) (x : ℝ) :
    helmVecG g₁ x = ![g₁ x, Complex.I * starRingEnd ℂ (g₁ x)] := by rfl
@[simp] theorem helmVecG_apply_0 (g₁ : ℝ → ℂ) (x : ℝ) : helmVecG g₁ x 0 = g₁ x := by rfl
@[simp] theorem helmVecG_apply_1 (g₁ : ℝ → ℂ) (x : ℝ) :
    helmVecG g₁ x 1 = Complex.I * starRingEnd ℂ (g₁ x) := by rfl

/-- Forcing symmetry `G₁(x) = i conj G₀(x)` matching `eq:f_U0_cond` (`main.tex:637-652`). -/
theorem helmVecG_symm (g₁ : ℝ → ℂ) (x : ℝ) :
    helmVecG g₁ x 1 = Complex.I * starRingEnd ℂ (helmVecG g₁ x 0) := by rfl

/-- Repaired first forcing coordinate `g₁(x)` with integrand evaluated at `τ`
(correcting the printed `x`-dependence typo in `main.tex:640`). -/
noncomputable def helmG1 (α α' β β' f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((f x : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ)
/-- Definitional equation for `helmG1`. -/
theorem helmG1_def (α α' β β' f : ℝ → ℝ) (x : ℝ) : helmG1 α α' β β' f x =
    ((f x : ℂ) / (Real.sqrt 2 : ℂ)) *
      Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) := by rfl

/-- Verbatim printed `g₁(x)` from `main.tex:640`, evaluating `(α β)' / (4 α β)` at `x`. -/
noncomputable def helmPrintedG1 (α α' β β' f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((f x : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.exp (-∫ τ in (0 : ℝ)..x,
    (Complex.I * (Real.sqrt (β τ / α τ) : ℂ) +
      (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ)))
/-- Definitional equation for `helmPrintedG1`. -/
theorem helmPrintedG1_def (α α' β β' f : ℝ → ℝ) (x : ℝ) : helmPrintedG1 α α' β β' f x =
    ((f x : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.exp (-∫ τ in (0 : ℝ)..x,
      (Complex.I * (Real.sqrt (β τ / α τ) : ℂ) +
        (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ))) := by rfl

/-- Reduced state vector `W(x)` via exponential diagonal transform (`main.tex:620-623`). -/
noncomputable def helmVecW (α α' β β' u u' : ℝ → ℝ) (x : ℝ) : Fin 2 → ℂ :=
  expDiagTransform (helmB1 α α' β β') (starRingEnd ℂ ∘ helmB1 α α' β β')
    (helmVecV α β u u') x
/-- Definitional equation for `helmVecW`. -/
theorem helmVecW_def (α α' β β' u u' : ℝ → ℝ) (x : ℝ) : helmVecW α α' β β' u u' x =
    expDiagTransform (helmB1 α α' β β') (starRingEnd ℂ ∘ helmB1 α α' β β')
      (helmVecV α β u u') x := by rfl
@[simp] theorem helmVecW_apply_0 (α α' β β' u u' : ℝ → ℝ) (x : ℝ) :
    helmVecW α α' β β' u u' x 0 =
      Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) * helmVecV α β u u' x 0 :=
  expDiagTransform_apply_0 _ _ _ _
@[simp] theorem helmVecW_apply_1 (α α' β β' u u' : ℝ → ℝ) (x : ℝ) :
    helmVecW α α' β β' u u' x 1 =
      Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) *
        helmVecV α β u u' x 1 :=
  expDiagTransform_apply_1 _ _ _ _
@[simp] theorem helmVecW_zero (α α' β β' u u' : ℝ → ℝ) :
    helmVecW α α' β β' u u' 0 = helmVecV α β u u' 0 := by simp [helmVecW_def]

/-! ### `C¹([0, x₀])` helpers and continuity on `[0, x₀]` -/

private theorem hasDerivWithinAt_of_contDiffOn_one {x₀ : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt a (derivWithin a (Icc 0 x₀) x) (Icc 0 x₀) x :=
  (ha.differentiableOn (by simp) x hx).hasDerivWithinAt
private theorem continuousOn_derivWithin_of_contDiffOn_one {x₀ : ℝ} (hx₀ : 0 < x₀)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Icc 0 x₀)) :
    ContinuousOn (derivWithin a (Icc 0 x₀)) (Icc 0 x₀) :=
  ha.continuousOn_derivWithin (uniqueDiffOn_Icc hx₀) le_rfl

private theorem continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 x₀) := by
  simpa [uIcc_of_le hx₀] using intervalIntegral.continuousOn_primitive_interval'
    ((by rwa [uIcc_of_le hx₀] : ContinuousOn g (uIcc 0 x₀)).intervalIntegrable (μ := volume))
    left_mem_uIcc

private theorem continuousOn_logDerivProd {x₀ : ℝ} {α α' β β' : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα : ContinuousOn α (Icc 0 x₀)) (hα' : ContinuousOn α' (Icc 0 x₀))
    (hβ : ContinuousOn β (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ (((α' t * β t + α t * β' t) / (4 * α t * β t) : ℝ) : ℂ))
      (Icc 0 x₀) :=
  Complex.continuous_ofReal.comp_continuousOn
    (((hα'.mul hβ).add (hα.mul hβ')).div ((continuousOn_const.mul hα).mul hβ) fun t ht ↦
      mul_ne_zero (mul_ne_zero (by norm_num) (hα_pos t ht).ne') (hβ_pos t ht).ne')

private theorem continuousOn_sqrtRatio {x₀ : ℝ} {α β : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x)
    (hα : ContinuousOn α (Icc 0 x₀)) (hβ : ContinuousOn β (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ (Real.sqrt (β t / α t) : ℂ)) (Icc 0 x₀) :=
  Complex.continuous_ofReal.comp_continuousOn
    ((hβ.div hα fun t ht ↦ (hα_pos t ht).ne').sqrt)

private theorem continuousOn_helmB1 {x₀ : ℝ} {α α' β β' : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα : ContinuousOn α (Icc 0 x₀)) (hα' : ContinuousOn α' (Icc 0 x₀))
    (hβ : ContinuousOn β (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀)) :
    ContinuousOn (helmB1 α α' β β') (Icc 0 x₀) :=
  (continuousOn_const.fun_mul (continuousOn_sqrtRatio hα_pos hα hβ)).fun_add
    (continuousOn_logDerivProd hα_pos hβ_pos hα hα' hβ hβ')

/-- Continuity of `helmCoeffC1 α α' β β'` on `[0, x₀]`. -/
theorem continuousOn_helmCoeffC1 {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {α α' β β' : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα : ContinuousOn α (Icc 0 x₀)) (hα' : ContinuousOn α' (Icc 0 x₀))
    (hβ : ContinuousOn β (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀)) :
    ContinuousOn (helmCoeffC1 α α' β β') (Icc 0 x₀) :=
  (continuousOn_const.fun_mul
    (continuousOn_logDerivProd hα_pos hβ_pos hα hα' hβ hβ')).fun_mul
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.fun_mul
      (continuousOn_primitive_Icc hx₀ (continuousOn_sqrtRatio hα_pos hα hβ))))

/-- Continuity of `helmG1 α α' β β' f` on `[0, x₀]`. -/
theorem continuousOn_helmG1 {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {α α' β β' f : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα : ContinuousOn α (Icc 0 x₀)) (hα' : ContinuousOn α' (Icc 0 x₀))
    (hβ : ContinuousOn β (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀))
    (hf : ContinuousOn f (Icc 0 x₀)) :
    ContinuousOn (helmG1 α α' β β' f) (Icc 0 x₀) :=
  ((Complex.continuous_ofReal.comp_continuousOn hf).div_const _).fun_mul
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_primitive_Icc hx₀
        (continuousOn_helmB1 hα_pos hβ_pos hα hα' hβ hβ')).fun_neg)

/-- Continuity of `helmVecG g₁` on `[0, x₀]`. -/
theorem continuousOn_helmVecG {x₀ : ℝ} {g₁ : ℝ → ℂ} (hg₁ : ContinuousOn g₁ (Icc 0 x₀)) :
    ContinuousOn (helmVecG g₁) (Icc 0 x₀) := by
  rw [continuousOn_pi, Fin.forall_fin_two]
  exact ⟨hg₁, continuousOn_const.fun_mul (continuous_conj.comp_continuousOn hg₁)⟩

private theorem continuousOn_helmVecV {x₀ : ℝ} {α β u u' : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 x₀)) (hβ : ContinuousOn β (Icc 0 x₀))
    (hu : ContinuousOn u (Icc 0 x₀)) (hu' : ContinuousOn u' (Icc 0 x₀)) :
    ContinuousOn (helmVecV α β u u') (Icc 0 x₀) := by
  have h0 : ContinuousOn (fun t ↦
      ((Real.sqrt (α t) * Real.sqrt (β t) : ℝ) : ℂ) * (u t : ℂ)) (Icc 0 x₀) :=
    (Complex.continuous_ofReal.comp_continuousOn (hα.sqrt.mul hβ.sqrt)).mul
      (Complex.continuous_ofReal.comp_continuousOn hu)
  have h1 : ContinuousOn (fun t ↦ ((α t * u' t : ℝ) : ℂ)) (Icc 0 x₀) :=
    Complex.continuous_ofReal.comp_continuousOn (hα.mul hu')
  rw [continuousOn_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [helmVecV_apply_0]; exact continuousOn_const.fun_mul
      ((continuousOn_const.fun_mul h0).fun_add h1)
  · simp only [helmVecV_apply_1]; exact continuousOn_const.fun_mul
      (h0.fun_add (continuousOn_const.fun_mul h1))

/-- Continuity of `helmVecW α α' β β' u u'` on `[0, x₀]`. -/
theorem continuousOn_helmVecW {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {α α' β β' u u' : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα : ContinuousOn α (Icc 0 x₀)) (hα' : ContinuousOn α' (Icc 0 x₀))
    (hβ : ContinuousOn β (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀))
    (hu : ContinuousOn u (Icc 0 x₀)) (hu' : ContinuousOn u' (Icc 0 x₀)) :
    ContinuousOn (helmVecW α α' β β' u u') (Icc 0 x₀) := by
  have hB1 := continuousOn_helmB1 hα_pos hβ_pos hα hα' hβ hβ'
  have hV := continuousOn_pi.mp (continuousOn_helmVecV hα hβ hu hu')
  rw [continuousOn_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [helmVecW_apply_0]
    exact (continuousOn_primitive_Icc hx₀ hB1).fun_neg.cexp.fun_mul (hV 0)
  · simp only [helmVecW_apply_1]
    exact (continuousOn_primitive_Icc hx₀
      (continuous_conj.comp_continuousOn hB1)).fun_neg.cexp.fun_mul (hV 1)

/-! ### ODE reduction (`eq:Helmh_eq` -> `eq:Helm_U_eq` -> `eq:Helm_V_eq` -> `eq:Helm_W_eq`) -/

private theorem hasDerivAt_mulVec_const (M : Matrix (Fin 2) (Fin 2) ℂ) {F : ℝ → Fin 2 → ℂ}
    {d : Fin 2 → ℂ} {x : ℝ} (hF : HasDerivAt F d x) :
    HasDerivAt (fun t ↦ M *ᵥ F t) (M *ᵥ d) x := by
  rw [hasDerivAt_pi, Fin.forall_fin_two] at hF ⊢; refine ⟨?_, ?_⟩ <;>
    · simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hF.1.const_mul (M _ 0)).add (hF.2.const_mul (M _ 1))

/-- Reduction from `(α u')' + β u = f` (`eq:Helmh_eq`) to `U' = A U + F₀` (`eq:Helm_U_eq`). -/
theorem hasDerivAt_helmVecU {x₀ : ℝ} {α α' β β' u u' f : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x)
    (hβ_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x)
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u' t) (f x - β x * u x) x)
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (helmVecU α β u u')
      (helmMatrixA α α' β β' x *ᵥ helmVecU α β u u' x + helmF0 f x) x := by
  have hx' := Ioo_subset_Icc_self hx
  have hαx := hα_pos x hx'; have hβx := hβ_pos x hx'
  have hsα : Real.sqrt (α x) ≠ 0 := (Real.sqrt_pos.mpr hαx).ne'
  have hsβ : Real.sqrt (β x) ≠ 0 := (Real.sqrt_pos.mpr hβx).ne'
  have hαd := (hα_deriv x hx').hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hβd := (hβ_deriv x hx').hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hd0 : HasDerivAt (fun t ↦ Real.sqrt (α t) * Real.sqrt (β t) * u t)
      (((α' x * β x + α x * β' x) / (2 * α x * β x)) * (Real.sqrt (α x) * Real.sqrt (β x) * u x) +
        Real.sqrt (β x / α x) * (α x * u' x)) x := by
    refine (((((Real.hasDerivAt_sqrt hαx.ne').comp x hαd).mul
      ((Real.hasDerivAt_sqrt hβx.ne').comp x hβd)).mul
      (hu_deriv x hx)).congr_deriv ?_)
    simp only [Function.comp_apply, Pi.mul_apply]
    rw [Real.sqrt_div hβx.le]
    field_simp [hsα, hsβ, hαx.ne', hβx.ne']
    rw [Real.sq_sqrt hαx.le, Real.sq_sqrt hβx.le]; ring
  rw [hasDerivAt_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · refine ((hd0.ofReal_comp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [helmVecU_apply_0])).congr_deriv ?_
    simp only [Pi.add_apply, helmMatrixA_mulVec_0, helmVecU_apply_0, helmVecU_apply_1,
      helmF0_apply_0]
    push_cast; ring
  · refine ((hu'_deriv x hx).ofReal_comp).congr_deriv ?_
    simp only [Pi.add_apply, helmMatrixA_mulVec_1, helmVecU_apply_0, helmF0_apply_1]
    rw [Real.sqrt_div hβx.le]; push_cast
    field_simp [hsα]
    rw [show (Real.sqrt (β x) : ℂ) ^ 2 = (β x : ℂ) by norm_cast; exact Real.sq_sqrt hβx.le]
    ring

/-- Reduction from `eq:Helmh_eq` to `V' = B V + F₁` (`eq:Helm_V_eq`) on `(0, x₀)`. -/
theorem hasDerivAt_helmVecV {x₀ : ℝ} {α α' β β' u u' f : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x)
    (hβ_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x)
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u' t) (f x - β x * u x) x)
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (helmVecV α β u u')
      (helmMatrixB α α' β β' x *ᵥ helmVecV α β u u' x + helmF1 f x) x := by
  refine (hasDerivAt_mulVec_const diagTransformP
    (hasDerivAt_helmVecU hα_pos hβ_pos hα_deriv hβ_deriv hu_deriv hu'_deriv hx)).congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, diagTransformP_mulVec_helmF0,
    show diagTransformP * helmMatrixA α α' β β' x = helmMatrixB α α' β β' x * diagTransformP by
      rw [← Matrix.mul_one (diagTransformP * _), ← diagTransformPInv_mul, ← Matrix.mul_assoc,
        diagTransformP_conj_helmMatrixA],
    ← Matrix.mulVec_mulVec, helmVecV_def]

/-- Reduction of `eq:Helmh_eq` to `W' = antidiagMatrix c₁ W + G` on `(0, x₀)` (`eq:Helm_W_eq`). -/
theorem hasDerivAt_helmVecW {x₀ : ℝ} {α α' β β' u u' f : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα' : ContinuousOn α' (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀))
    (hα_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x)
    (hβ_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x)
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u' t) (f x - β x * u x) x)
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (helmVecW α α' β β' u u')
      (antidiagMatrix (helmCoeffC1 α α' β β') x *ᵥ helmVecW α α' β β' u u' x +
        helmVecG (helmG1 α α' β β' f) x) x := by
  have hα : ContinuousOn α (Icc 0 x₀) := fun t ht ↦ (hα_deriv t ht).continuousWithinAt
  have hβ : ContinuousOn β (Icc 0 x₀) := fun t ht ↦ (hβ_deriv t ht).continuousWithinAt
  have hB1 := continuousOn_helmB1 hα_pos hβ_pos hα hα' hβ hβ'
  have hcB1 := continuous_conj.comp_continuousOn hB1
  have hB1_int : IntervalIntegrable (helmB1 α α' β β') volume 0 x :=
    (hB1.mono (uIcc_subset_Icc ⟨le_rfl, (hx.1.trans hx.2).le⟩
      (Ioo_subset_Icc_self hx))).intervalIntegrable
  have hcB1_int : IntervalIntegrable (starRingEnd ℂ ∘ helmB1 α α' β β') volume 0 x :=
    (hcB1.mono (uIcc_subset_Icc ⟨le_rfl, (hx.1.trans hx.2).le⟩
      (Ioo_subset_Icc_self hx))).intervalIntegrable
  have hsub : ∫ τ in (0 : ℝ)..x,
      (helmB1 α α' β β' τ - starRingEnd ℂ (helmB1 α α' β β' τ)) =
      (∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) -
        ∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ) :=
    intervalIntegral.integral_sub hB1_int hcB1_int
  have hsub_val : ∫ τ in (0 : ℝ)..x,
      (helmB1 α α' β β' τ - starRingEnd ℂ (helmB1 α α' β β' τ)) =
      2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ) := by
    simp_rw [helmB1_sub_conj, intervalIntegral.integral_const_mul]
  have hE1 : HasDerivAt (fun t ↦ Complex.exp (-∫ τ in (0 : ℝ)..t, helmB1 α α' β β' τ))
      (-helmB1 α α' β β' x * Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ)) x :=
    ((Complex.hasDerivAt_exp _).comp x (hasDerivAt_integral_Ioo hB1 hx).neg).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hE2 : HasDerivAt
      (fun t ↦ Complex.exp (-∫ τ in (0 : ℝ)..t, starRingEnd ℂ (helmB1 α α' β β' τ)))
      (-starRingEnd ℂ (helmB1 α α' β β' x) *
        Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ))) x :=
    ((Complex.hasDerivAt_exp _).comp x (hasDerivAt_integral_Ioo hcB1 hx).neg).congr_deriv
      (by simp only [Function.comp_def, Pi.neg_apply]; ring)
  have hV := (hasDerivAt_pi.mp
    (hasDerivAt_helmVecV hα_pos hβ_pos hα_deriv hβ_deriv hu_deriv hu'_deriv hx))
  have hV0 := hV 0; have hV1 := hV 1
  simp only [Pi.add_apply, helmMatrixB_mulVec_0, helmMatrixB_mulVec_1, helmF1_apply_0,
    helmF1_apply_1] at hV0 hV1
  rw [hasDerivAt_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · refine ((hE1.mul hV0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [Pi.mul_apply, helmVecW_apply_0])).congr_deriv ?_
    simp only [Pi.add_apply, antidiagMatrix_mulVec_0, helmVecW_apply_1, helmVecG_apply_0,
      helmCoeffC1_def, helmG1_def]
    have hexp : Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) =
        Complex.exp (-2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ)) *
          Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) := by
      have hdiff : (∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) -
          ∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ) =
          2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ) := hsub.symm.trans hsub_val
      rw [← Complex.exp_add]; congr 1; rw [eq_add_of_sub_eq hdiff]; ring
    calc
      -helmB1 α α' β β' x * Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) *
          helmVecV α β u u' x 0 +
          Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) *
            (helmB1 α α' β β' x * helmVecV α β u u' x 0 +
              Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) *
                helmVecV α β u u' x 1 +
              (f x : ℂ) / (Real.sqrt 2 : ℂ))
        = Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) *
            Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) *
              helmVecV α β u u' x 1 +
            ((f x : ℂ) / (Real.sqrt 2 : ℂ)) *
              Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) := by ring
      _ = _ := by rw [hexp]; ring
  · refine ((hE2.mul hV1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [Pi.mul_apply, helmVecW_apply_1])).congr_deriv ?_
    simp only [Pi.add_apply, antidiagMatrix_mulVec_1, helmVecW_apply_0, helmVecG_apply_1,
      helmCoeffC1_def, helmG1_def]
    have hconj_c1 : starRingEnd ℂ
        (Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) *
          Complex.exp (-2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ))) =
        -Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) *
          Complex.exp (2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ)) := by
      have hconj_s : starRingEnd ℂ (∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ)) =
          ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ) := by
        rw [← intervalIntegral.intervalIntegral_conj]
        exact intervalIntegral.integral_congr fun τ _ ↦ Complex.conj_ofReal _
      rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        map_mul, map_neg, map_ofNat, Complex.conj_I, hconj_s]
      congr 2; ring
    have hexp1 : Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) =
        Complex.exp (2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (β τ / α τ) : ℂ)) *
          Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) := by
      rw [← Complex.exp_add, ← hsub_val, hsub]; congr 1; ring
    have hconj_g1 : Complex.I * starRingEnd ℂ (((f x : ℂ) / (Real.sqrt 2 : ℂ)) *
        Complex.exp (-∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ)) =
        Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) *
          (Complex.I * (f x : ℂ) / (Real.sqrt 2 : ℂ)) := by
      rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj,
        map_neg, intervalIntegral.intervalIntegral_conj]; ring
    calc
      -starRingEnd ℂ (helmB1 α α' β β' x) *
          Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) *
          helmVecV α β u u' x 1 +
          Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) *
            (-Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) *
                helmVecV α β u u' x 0 +
              starRingEnd ℂ (helmB1 α α' β β' x) * helmVecV α β u u' x 1 +
              Complex.I * (f x : ℂ) / (Real.sqrt 2 : ℂ))
        = -Complex.I * (((α' x * β x + α x * β' x) / (4 * α x * β x) : ℝ) : ℂ) *
            Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) *
              helmVecV α β u u' x 0 +
            Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) *
              (Complex.I * (f x : ℂ) / (Real.sqrt 2 : ℂ)) := by ring
      _ = _ := by rw [hconj_c1, hconj_g1, hexp1]; ring

/-- Reduction of `eq:Helmh_eq` to `W' = antidiagMatrix c₁ W + G` within `[0, x₀]`
(`eq:Helm_W_eq`). -/
theorem hasDerivWithinAt_helmVecW {x₀ : ℝ} (hx₀ : 0 < x₀) {α α' β β' u u' f : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα' : ContinuousOn α' (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀))
    (hα_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x)
    (hβ_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x)
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hf_cont : ContinuousOn f (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u' t) (f x - β x * u x) x)
    {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt (helmVecW α α' β β' u u')
      (antidiagMatrix (helmCoeffC1 α α' β β') x *ᵥ helmVecW α α' β β' u u' x +
        helmVecG (helmG1 α α' β β' f) x) (Icc 0 x₀) x := by
  have hα : ContinuousOn α (Icc 0 x₀) := fun t ht ↦ (hα_deriv t ht).continuousWithinAt
  have hβ : ContinuousOn β (Icc 0 x₀) := fun t ht ↦ (hβ_deriv t ht).continuousWithinAt
  have hc₁ := continuousOn_helmCoeffC1 hx₀.le hα_pos hβ_pos hα hα' hβ hβ'
  have hW := continuousOn_helmVecW hx₀.le hα_pos hβ_pos hα hα' hβ hβ' hu_cont hu'_cont
  have hG := continuousOn_helmVecG
    (continuousOn_helmG1 hx₀.le hα_pos hβ_pos hα hα' hβ hβ' hf_cont)
  have hRHS : ContinuousOn (fun t ↦ antidiagMatrix (helmCoeffC1 α α' β β') t *ᵥ
      helmVecW α α' β β' u u' t + helmVecG (helmG1 α α' β β' f) t) (Icc 0 x₀) := by
    refine ((continuousOn_pi.mpr fun i ↦ ?_).add hG)
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · simp only [antidiagMatrix_mulVec_0]; exact hc₁.mul ((continuousOn_pi.mp hW) 1)
    · simp only [antidiagMatrix_mulVec_1]
      exact (continuous_conj.comp_continuousOn hc₁).mul ((continuousOn_pi.mp hW) 0)
  exact hasDerivWithinAt_Icc_of_continuousOn_hasDerivAt_Ioo hx₀ hW hRHS
    (fun _ ht ↦ hasDerivAt_helmVecW hα_pos hβ_pos hα' hβ' hα_deriv hβ_deriv hu_deriv hu'_deriv ht)
    hx

/-- Conjugate symmetry `W₁(x) = i conj (W₀(x))` for real-valued `α, β, u, u'`. -/
theorem helmVecW_real_symm (α α' β β' u u' : ℝ → ℝ) (x : ℝ) :
    helmVecW α α' β β' u u' x 1 =
      Complex.I * starRingEnd ℂ (helmVecW α α' β β' u u' x 0) := by
  simp only [helmVecW_apply_0, helmVecW_apply_1, helmVecV_apply_0, helmVecV_apply_1, map_mul,
    ← Complex.exp_conj, map_neg, intervalIntegral.intervalIntegral_conj, map_add, Complex.conj_I,
    Complex.conj_ofReal]
  ring_nf; simp [Complex.I_sq]

/-- Initial condition symmetry `W₁(0) = i conj (W₀(0))` (`main.tex:644-652`). -/
theorem helmVecW_zero_symm (α α' β β' u u' : ℝ → ℝ) :
    helmVecW α α' β β' u u' 0 1 =
      Complex.I * starRingEnd ℂ (helmVecW α α' β β' u u' 0 0) :=
  helmVecW_real_symm α α' β β' u u' 0

/-- Full reduction of the real-valued Helmholtz IVP (`eq:Helmh_eq`) to Section 2.2
(`NonhomogeneousTransform`): `inhomSolVec` representation and decoupled scalar antilinear ODEs
for `ZPlusInhom` and `ZMinusInhom`. -/
theorem helm_reduces_to_antilinear {x₀ : ℝ} (hx₀ : 0 < x₀) {α α' β β' u u' f : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα' : ContinuousOn α' (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀))
    (hα_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x)
    (hβ_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x)
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hf_cont : ContinuousOn f (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u' t) (f x - β x * u x) x) :
    let c₁ := helmCoeffC1 α α' β β'
    let g₁ := helmG1 α α' β β' f
    let V₀ := helmVecV α β u u' 0
    let h₁ := inhomH1 g₁ (V₀ 0)
    let h₂ := inhomH2 (fun t ↦ Complex.I * starRingEnd ℂ (g₁ t)) (V₀ 1)
    (∀ x ∈ Icc 0 x₀, helmVecW α α' β β' u u' x = inhomSolVec c₁ h₁ h₂ x) ∧
    helmVecW α α' β β' u u' 0 = V₀ ∧
    (∀ x ∈ Icc 0 x₀, helmVecW α α' β β' u u' x 0 =
      Complex.I * (ZPlusInhom c₁ h₁ x - ZMinusInhom c₁ h₁ x) / 2 +
        (ZPlusInhom c₁ h₁ x + ZMinusInhom c₁ h₁ x) / 2) ∧
    (∀ x ∈ Icc 0 x₀, helmVecW α α' β β' u u' x 1 =
      starRingEnd ℂ ((ZPlusInhom c₁ h₁ x - ZMinusInhom c₁ h₁ x) / 2) +
        Complex.I * starRingEnd ℂ ((ZPlusInhom c₁ h₁ x + ZMinusInhom c₁ h₁ x) / 2)) ∧
    ZPlusInhom c₁ h₁ 0 = V₀ 0 ∧ ZMinusInhom c₁ h₁ 0 = V₀ 0 ∧
    (∀ x ∈ Ioo 0 x₀,
      HasDerivAt (ZPlusInhom c₁ h₁) (c₁ x * starRingEnd ℂ (ZPlusInhom c₁ h₁ x) + g₁ x) x) ∧
    (∀ x ∈ Ioo 0 x₀,
      HasDerivAt (ZMinusInhom c₁ h₁)
        (-c₁ x * starRingEnd ℂ (ZMinusInhom c₁ h₁ x) + g₁ x) x) := by
  intro c₁ g₁ V₀ h₁ h₂
  have hα : ContinuousOn α (Icc 0 x₀) := fun t ht ↦ (hα_deriv t ht).continuousWithinAt
  have hβ : ContinuousOn β (Icc 0 x₀) := fun t ht ↦ (hβ_deriv t ht).continuousWithinAt
  have hc₁ := continuousOn_helmCoeffC1 hx₀.le hα_pos hβ_pos hα hα' hβ hβ'
  have hg₁ := continuousOn_helmG1 hx₀.le hα_pos hβ_pos hα hα' hβ hβ' hf_cont
  have hG := continuousOn_helmVecG hg₁
  have hWc := continuousOn_helmVecW hx₀.le hα_pos hβ_pos hα hα' hβ hβ' hu_cont hu'_cont
  have hWd : ∀ x ∈ Ioo 0 x₀, HasDerivAt (helmVecW α α' β β' u u')
      (antidiagMatrix c₁ x *ᵥ helmVecW α α' β β' u u' x + helmVecG g₁ x) x :=
    fun _ hx ↦ hasDerivAt_helmVecW hα_pos hβ_pos hα' hβ' hα_deriv hβ_deriv hu_deriv hu'_deriv hx
  have hW_sol : ∀ x ∈ Icc 0 x₀, helmVecW α α' β β' u u' x = inhomSolVec c₁ h₁ h₂ x := by
    intro x hx
    have h := eqOn_inhomSolVec_of_antidiag_inhom hx₀ hc₁ hG hWc hWd hx
    simp only [helmVecG_apply_0, helmVecG_apply_1, helmVecW_zero] at h
    exact h
  have hh₁ := continuousOn_inhomH1 hg₁ (V₀ 0)
  have hV0_symm : V₀ 1 = Complex.I * starRingEnd ℂ (V₀ 0) := by
    simpa only [helmVecW_zero] using helmVecW_zero_symm α α' β β' u u'
  have hfrom := inhom_antidiag_from_ZPlus_ZMinus hx₀ hc₁ hg₁ (fun _ _ ↦ rfl) hV0_symm
    (continuousOn_ZPlusInhom hc₁ hh₁) (continuousOn_ZMinusInhom hc₁ hh₁)
    (fun _ hx ↦ hasDerivAt_ZPlusInhom hc₁ hg₁ (V₀ 0) hx)
    (fun _ hx ↦ hasDerivAt_ZMinusInhom hc₁ hg₁ (V₀ 0) hx)
    ((ZPlusInhom_at_zero c₁ (inhomH1 g₁ (V₀ 0))).trans (inhomH1_zero g₁ (V₀ 0)))
    ((ZMinusInhom_at_zero c₁ (inhomH1 g₁ (V₀ 0))).trans (inhomH1_zero g₁ (V₀ 0)))
  have hW0_eq : helmVecW α α' β β' u u' 0 = ![V₀ 0, V₀ 1] := by
    ext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl <;>
      · simp only [helmVecW_zero, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  have hW_rec := hfrom.2.2.2.2.2.2 _ hWc
    (fun x hx ↦ by simpa only [helmVecG_def] using hWd x hx) hW0_eq
  refine ⟨hW_sol, helmVecW_zero α α' β β' u u', fun x hx ↦ ?_, fun x hx ↦ ?_,
    (ZPlusInhom_at_zero c₁ (inhomH1 g₁ (V₀ 0))).trans (inhomH1_zero g₁ (V₀ 0)),
    (ZMinusInhom_at_zero c₁ (inhomH1 g₁ (V₀ 0))).trans (inhomH1_zero g₁ (V₀ 0)),
    fun _ hx ↦ hasDerivAt_ZPlusInhom hc₁ hg₁ (V₀ 0) hx,
    fun _ hx ↦ hasDerivAt_ZMinusInhom hc₁ hg₁ (V₀ 0) hx⟩
  · simpa only [Matrix.cons_val_zero] using congrFun (hW_rec hx) 0
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using congrFun (hW_rec hx) 1

/-- Literal `α, β ∈ C¹([0, x₀])` specialization of `helm_reduces_to_antilinear`. -/
theorem helm_reduces_to_antilinear_of_contDiffOn {x₀ : ℝ} (hx₀ : 0 < x₀)
    {α β u u' f : ℝ → ℝ} (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x)
    (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα : ContDiffOn ℝ 1 α (Icc 0 x₀)) (hβ : ContDiffOn ℝ 1 β (Icc 0 x₀))
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hf_cont : ContinuousOn f (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u' t) (f x - β x * u x) x) :
    let α' := derivWithin α (Icc 0 x₀)
    let β' := derivWithin β (Icc 0 x₀)
    let c₁ := helmCoeffC1 α α' β β'
    let g₁ := helmG1 α α' β β' f
    let V₀ := helmVecV α β u u' 0
    EqOn (helmVecW α α' β β' u u')
      (inhomSolVec c₁ (inhomH1 g₁ (V₀ 0))
        (inhomH2 (fun t ↦ Complex.I * starRingEnd ℂ (g₁ t)) (V₀ 1))) (Icc 0 x₀) :=
  (helm_reduces_to_antilinear hx₀ hα_pos hβ_pos
    (continuousOn_derivWithin_of_contDiffOn_one hx₀ hα)
    (continuousOn_derivWithin_of_contDiffOn_one hx₀ hβ)
    (fun _ hx ↦ hasDerivWithinAt_of_contDiffOn_one hα hx)
    (fun _ hx ↦ hasDerivWithinAt_of_contDiffOn_one hβ hx)
    hu_cont hu'_cont hf_cont hu_deriv hu'_deriv).1

/-! ### Inverse recovery, uniqueness, and complex-valued reduction -/

/-- Exact recovery of `U(x)` from `W(x)` via inverse exponential factor and `P⁻¹`. -/
theorem helmVecU_recover (α α' β β' u u' : ℝ → ℝ) (x : ℝ) : helmVecU α β u u' x =
    diagTransformPInv *ᵥ
      ![Complex.exp (∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) * helmVecW α α' β β' u u' x 0,
        Complex.exp (∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) *
          helmVecW α α' β β' u u' x 1] := by
  rw [show (![_, _] : Fin 2 → ℂ) = helmVecV α β u u' x from by
    ext i; fin_cases i <;> simp [← mul_assoc, ← Complex.exp_add],
    helmVecV_def, Matrix.mulVec_mulVec, diagTransformPInv_mul, one_mulVec]

/-- Recovery of `u(x)` and `u'(x)` from `helmVecW α α' β β' u u' x`. -/
theorem helm_recover_u_u' (α α' β β' u u' : ℝ → ℝ) {x : ℝ}
    (hαx : 0 < α x) (hβx : 0 < β x) :
    let Vrec : Fin 2 → ℂ :=
      ![Complex.exp (∫ τ in (0 : ℝ)..x, helmB1 α α' β β' τ) * helmVecW α α' β β' u u' x 0,
        Complex.exp (∫ τ in (0 : ℝ)..x, starRingEnd ℂ (helmB1 α α' β β' τ)) *
          helmVecW α α' β β' u u' x 1]
    u x = ((diagTransformPInv *ᵥ Vrec) 0).re / (Real.sqrt (α x) * Real.sqrt (β x)) ∧
      u' x = ((diagTransformPInv *ᵥ Vrec) 1).re / α x := by
  have hU := helmVecU_recover α α' β β' u u' x
  have hprod : Real.sqrt (α x) * Real.sqrt (β x) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hαx).ne' (Real.sqrt_pos.mpr hβx).ne'
  refine ⟨?_, ?_⟩
  · have h0 := congrArg Complex.re (congrFun hU 0)
    simp only [helmVecU_apply_0, ← Complex.ofReal_mul, Complex.ofReal_re] at h0
    exact (eq_div_iff_mul_eq hprod).mpr (by linarith)
  · have h1 := congrArg Complex.re (congrFun hU 1)
    simp only [helmVecU_apply_1, Complex.ofReal_re] at h1
    exact (eq_div_iff_mul_eq hαx.ne').mpr (by linarith)

/-- Uniqueness of solutions `(u, u')` to the real-valued Helmholtz IVP on `[0, x₀]`. -/
theorem helm_solution_unique {x₀ : ℝ} (hx₀ : 0 < x₀) {α α' β β' f : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα' : ContinuousOn α' (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀))
    (hα_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x)
    (hβ_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x)
    (hf_cont : ContinuousOn f (Icc 0 x₀))
    {u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (hu₁c : ContinuousOn u₁ (Icc 0 x₀)) (hu₁'c : ContinuousOn u₁' (Icc 0 x₀))
    (hu₂c : ContinuousOn u₂ (Icc 0 x₀)) (hu₂'c : ContinuousOn u₂' (Icc 0 x₀))
    (hu₁d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u₁ (u₁' x) x)
    (hu₁'d : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u₁' t) (f x - β x * u₁ x) x)
    (hu₂d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u₂ (u₂' x) x)
    (hu₂'d : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u₂' t) (f x - β x * u₂ x) x)
    (h0 : u₁ 0 = u₂ 0) (h0' : u₁' 0 = u₂' 0) :
    EqOn u₁ u₂ (Icc 0 x₀) ∧ EqOn u₁' u₂' (Icc 0 x₀) := by
  have hW₁ := (helm_reduces_to_antilinear hx₀ hα_pos hβ_pos hα' hβ' hα_deriv hβ_deriv
    hu₁c hu₁'c hf_cont hu₁d hu₁'d).1
  have hW₂ := (helm_reduces_to_antilinear hx₀ hα_pos hβ_pos hα' hβ' hα_deriv hβ_deriv
    hu₂c hu₂'c hf_cont hu₂d hu₂'d).1
  have hV0 : helmVecV α β u₁ u₁' 0 = helmVecV α β u₂ u₂' 0 := by
    ext i; fin_cases i <;> simp [h0, h0']
  have hW : ∀ x ∈ Icc 0 x₀, helmVecW α α' β β' u₁ u₁' x = helmVecW α α' β β' u₂ u₂' x :=
    fun x hx ↦ by rw [hW₁ x hx, hW₂ x hx, hV0]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hr₁ := (helm_recover_u_u' α α' β β' u₁ u₁' (hα_pos x hx) (hβ_pos x hx)).1
    have hr₂ := (helm_recover_u_u' α α' β β' u₂ u₂' (hα_pos x hx) (hβ_pos x hx)).1
    rw [hr₁, hr₂, hW x hx]
  · have hr₁ := (helm_recover_u_u' α α' β β' u₁ u₁' (hα_pos x hx) (hβ_pos x hx)).2
    have hr₂ := (helm_recover_u_u' α α' β β' u₂ u₂' (hα_pos x hx) (hβ_pos x hx)).2
    rw [hr₁, hr₂, hW x hx]

/-- Complex-valued Helmholtz IVP reduction via `helmholtz_complex_split` and
`helm_reduces_to_antilinear`. -/
theorem helm_complex_reduces_to_antilinear {x₀ : ℝ} (hx₀ : 0 < x₀) {α α' β β' : ℝ → ℝ}
    (hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x) (hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x)
    (hα' : ContinuousOn α' (Icc 0 x₀)) (hβ' : ContinuousOn β' (Icc 0 x₀))
    (hα_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x)
    (hβ_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x)
    {u u' f : ℝ → ℂ} (hf_cont : ContinuousOn f (Icc 0 x₀))
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀,
      HasDerivAt (fun t ↦ (α t : ℂ) * u' t) (f x - (β x : ℂ) * u x) x) :
    let uR := Complex.re ∘ u; let uR' := Complex.re ∘ u'; let fR := Complex.re ∘ f
    let uI := Complex.im ∘ u; let uI' := Complex.im ∘ u'; let fI := Complex.im ∘ f
    let c₁ := helmCoeffC1 α α' β β'
    let g₁R := helmG1 α α' β β' fR; let g₁I := helmG1 α α' β β' fI
    let VR₀ := helmVecV α β uR uR' 0; let VI₀ := helmVecV α β uI uI' 0
    (∀ x ∈ Icc 0 x₀, helmVecW α α' β β' uR uR' x = inhomSolVec c₁ (inhomH1 g₁R (VR₀ 0))
      (inhomH2 (fun t ↦ Complex.I * starRingEnd ℂ (g₁R t)) (VR₀ 1)) x) ∧
    (∀ x ∈ Icc 0 x₀, helmVecW α α' β β' uI uI' x = inhomSolVec c₁ (inhomH1 g₁I (VI₀ 0))
      (inhomH2 (fun t ↦ Complex.I * starRingEnd ℂ (g₁I t)) (VI₀ 1)) x) ∧
    (∀ x ∈ Icc 0 x₀, u x = (uR x : ℂ) + Complex.I * (uI x : ℂ)) := by
  intro uR uR' fR uI uI' fI c₁ g₁R g₁I VR₀ VI₀
  obtain ⟨⟨huRc, hu'Rc, huRd, hu'Rd, _, _⟩, ⟨huIc, hu'Ic, huId, hu'Id, _, _⟩⟩ :=
    (helmholtz_complex_split (u₀ := u 0) (u₁ := u' 0)).mp
      ⟨hu_cont, hu'_cont, hu_deriv, hu'_deriv, rfl, rfl⟩
  have hR := (helm_reduces_to_antilinear hx₀ hα_pos hβ_pos hα' hβ' hα_deriv hβ_deriv
    huRc hu'Rc (Complex.continuous_re.comp_continuousOn hf_cont) huRd hu'Rd).1
  have hI := (helm_reduces_to_antilinear hx₀ hα_pos hβ_pos hα' hβ' hα_deriv hβ_deriv
    huIc hu'Ic (Complex.continuous_im.comp_continuousOn hf_cont) huId hu'Id).1
  refine ⟨hR, hI, fun x _ ↦ ?_⟩
  simp only [uR, uI, Function.comp_def, mul_comm Complex.I, Complex.re_add_im]

/-! ### Erratum disproof for printed `g₁(x)` (`main.tex:640`) -/

/-- Counterexample to the printed `g₁(x)` formula (`main.tex:640`): on `[0, 1]` with
`α(x) = 1`, `β(x) = (1 + x)²`, `u(x) = 1`, `f(x) = (1 + x)²`, all standing and regularity
assumptions hold and `helmVecW` solves `eq:Helm_W_eq` with the repaired `helmG1`, whereas
`eq:Helm_W_eq` with `helmPrintedG1` fails at `x = 1 / 2`. -/
theorem helmholtz_printed_g1_counterexample :
    let x₀ : ℝ := 1
    let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun x ↦ (1 + x) ^ 2
    let α' : ℝ → ℝ := fun _ ↦ 0
    let β' : ℝ → ℝ := fun x ↦ 2 * (1 + x)
    let u : ℝ → ℝ := fun _ ↦ 1
    let u' : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun x ↦ (1 + x) ^ 2
    (∀ x ∈ Icc 0 x₀, 0 < α x) ∧ (∀ x ∈ Icc 0 x₀, 0 < β x) ∧
    (∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x) ∧
    (∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x) ∧
    (∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x) ∧
    (∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u' t) (f x - β x * u x) x) ∧
    (∀ x ∈ Ioo 0 x₀, HasDerivAt (helmVecW α α' β β' u u')
      (antidiagMatrix (helmCoeffC1 α α' β β') x *ᵥ helmVecW α α' β β' u u' x +
        helmVecG (helmG1 α α' β β' f) x) x) ∧
    (∀ x ∈ Icc 0 x₀, helmVecW α α' β β' u u' x =
      inhomSolVec (helmCoeffC1 α α' β β')
        (inhomH1 (helmG1 α α' β β' f) (helmVecV α β u u' 0 0))
        (inhomH2 (fun t ↦ Complex.I * starRingEnd ℂ (helmG1 α α' β β' f t))
          (helmVecV α β u u' 0 1)) x) ∧
    (1 / 2 : ℝ) ∈ Ioo 0 x₀ ∧
    ¬ HasDerivAt (helmVecW α α' β β' u u')
      (antidiagMatrix (helmCoeffC1 α α' β β') (1 / 2) *ᵥ helmVecW α α' β β' u u' (1 / 2) +
        helmVecG (helmPrintedG1 α α' β β' f) (1 / 2)) (1 / 2) := by
  intro x₀ α β α' β' u u' f
  have hα_pos : ∀ x ∈ Icc 0 x₀, 0 < α x := fun _ _ ↦ by norm_num [α]
  have hβ_pos : ∀ x ∈ Icc 0 x₀, 0 < β x := fun x hx ↦ pow_pos (by linarith [hx.1]) 2
  have hα_d : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt α (α' x) (Icc 0 x₀) x :=
    fun x _ ↦ (hasDerivAt_const x 1).hasDerivWithinAt
  have hβ_d : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt β (β' x) (Icc 0 x₀) x := fun x _ ↦
    ((((hasDerivAt_id x).const_add 1).pow 2).congr_deriv (by simp [β'])).hasDerivWithinAt
  have hu_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x := fun x _ ↦ hasDerivAt_const x 1
  have hu'_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun t ↦ α t * u' t) (f x - β x * u x) x :=
    fun x _ ↦ (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [α, u']) |>.congr_deriv
      (by simp [f, β, u])
  have hW_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt (helmVecW α α' β β' u u')
      (antidiagMatrix (helmCoeffC1 α α' β β') x *ᵥ helmVecW α α' β β' u u' x +
        helmVecG (helmG1 α α' β β' f) x) x := fun _ hx ↦
    hasDerivAt_helmVecW hα_pos hβ_pos continuousOn_const (by fun_prop)
      hα_d hβ_d hu_d hu'_d hx
  have hW_sol := (helm_reduces_to_antilinear (by norm_num : 0 < x₀) hα_pos hβ_pos
    continuousOn_const (by fun_prop) hα_d hβ_d (by fun_prop) (by fun_prop) (by fun_prop)
    hu_d hu'_d).1
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 x₀ := by norm_num [x₀]
  refine ⟨hα_pos, hβ_pos, hα_d, hβ_d, hu_d, hu'_d, hW_d, hW_sol, hhalf, fun hprint ↦ ?_⟩
  have heq_g1 : helmG1 α α' β β' f (1 / 2) = helmPrintedG1 α α' β β' f (1 / 2) := by
    have huniq := add_left_cancel ((hW_d (1 / 2) hhalf).unique hprint)
    simpa [helmVecG_apply_0] using congrFun huniq 0
  rw [helmG1_def, helmPrintedG1_def] at heq_g1
  have hfac : ((f (1 / 2) : ℂ) / (Real.sqrt 2 : ℂ)) ≠ 0 := by
    refine div_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num [f])) ?_
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hexp_eq := mul_left_cancel₀ hfac heq_g1
  have hnorm_eq := congrArg norm hexp_eq
  simp only [Complex.norm_exp, Complex.neg_re] at hnorm_eq
  have hre_eq : (∫ τ in (0 : ℝ)..(1 / 2), helmB1 α α' β β' τ).re =
      (∫ τ in (0 : ℝ)..(1 / 2), (Complex.I * (Real.sqrt (β τ / α τ) : ℂ) +
        (((α' (1 / 2) * β (1 / 2) + α (1 / 2) * β' (1 / 2)) /
          (4 * α (1 / 2) * β (1 / 2)) : ℝ) : ℂ))).re :=
    neg_inj.mp (Real.exp_injective hnorm_eq)
  have hα_c : ContinuousOn α (Icc 0 x₀) := by fun_prop
  have hβ_c : ContinuousOn β (Icc 0 x₀) := by fun_prop
  have hB1_int : IntervalIntegrable (helmB1 α α' β β') volume 0 (1 / 2) :=
    ((continuousOn_helmB1 hα_pos hβ_pos hα_c continuousOn_const hβ_c (by fun_prop)).mono
      (uIcc_subset_Icc ⟨le_rfl, by norm_num [x₀]⟩
        ⟨by norm_num, by norm_num [x₀]⟩)).intervalIntegrable
  have hPr_c : ContinuousOn (fun τ : ℝ ↦ Complex.I * (Real.sqrt (β τ / α τ) : ℂ) +
      (((α' (1 / 2) * β (1 / 2) + α (1 / 2) * β' (1 / 2)) /
        (4 * α (1 / 2) * β (1 / 2)) : ℝ) : ℂ)) (Icc 0 x₀) :=
    (continuousOn_const.fun_mul (continuousOn_sqrtRatio hα_pos hα_c hβ_c)).fun_add
      continuousOn_const
  have hPr_int : IntervalIntegrable (fun τ : ℝ ↦ Complex.I * (Real.sqrt (β τ / α τ) : ℂ) +
      (((α' (1 / 2) * β (1 / 2) + α (1 / 2) * β' (1 / 2)) /
        (4 * α (1 / 2) * β (1 / 2)) : ℝ) : ℂ)) volume 0 (1 / 2) :=
    (hPr_c.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num [x₀]⟩
      ⟨by norm_num, by norm_num [x₀]⟩)).intervalIntegrable
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hB1_int,
    ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hPr_int] at hre_eq
  simp only [Complex.reCLM_apply] at hre_eq
  have hL_re : ∫ τ in (0 : ℝ)..(1 / 2), (helmB1 α α' β β' τ).re =
      (1 / 2 : ℝ) * Real.log (3 / 2) := by
    have hcongr : EqOn (fun τ ↦ (helmB1 α α' β β' τ).re)
        (fun τ ↦ (1 / 2 : ℝ) * (1 + τ)⁻¹) (uIcc 0 (1 / 2)) := fun τ hτ ↦ by
      rw [uIcc_of_le (by norm_num)] at hτ
      have h1τ : (1 + τ : ℝ) ≠ 0 := by linarith [hτ.1]
      simp only [helmB1_def, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, α, α', β, β']
      field_simp [h1τ]; ring
    have hd_log : ∀ τ ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun s ↦ Real.log (1 + s)) (1 + τ)⁻¹ τ := fun τ hτ ↦ by
      rw [uIcc_of_le (by norm_num)] at hτ
      exact ((Real.hasDerivAt_log (by linarith [hτ.1] : 1 + τ ≠ 0)).comp τ
        ((hasDerivAt_id τ).const_add 1)).congr_deriv (mul_one _)
    have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ (1 + τ)⁻¹) volume 0 (1 / 2) :=
      ((ContinuousOn.inv₀ (by fun_prop) fun τ hτ ↦ by
        rw [uIcc_of_le (by norm_num)] at hτ; linarith [hτ.1])).intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hint_inv]
    norm_num [Real.log_one]
  have hR_re : ∫ τ in (0 : ℝ)..(1 / 2), (Complex.I * (Real.sqrt (β τ / α τ) : ℂ) +
      (((α' (1 / 2) * β (1 / 2) + α (1 / 2) * β' (1 / 2)) /
        (4 * α (1 / 2) * β (1 / 2)) : ℝ) : ℂ)).re = 1 / 6 := by
    have hcongr : EqOn (fun τ ↦ (Complex.I * (Real.sqrt (β τ / α τ) : ℂ) +
        (((α' (1 / 2) * β (1 / 2) + α (1 / 2) * β' (1 / 2)) /
          (4 * α (1 / 2) * β (1 / 2)) : ℝ) : ℂ)).re)
        (fun _ ↦ (1 / 3 : ℝ)) (uIcc 0 (1 / 2)) := fun τ _ ↦ by
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, α, α', β, β']
      norm_num
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      smul_eq_mul]; norm_num
  rw [hL_re, hR_re] at hre_eq
  have hlog : Real.log ((3 / 2 : ℝ) ^ 3) = 1 := by
    rw [Real.log_pow]; push_cast; linarith
  have hexp : Real.exp 1 = 27 / 8 := by
    rw [← hlog, Real.exp_log (by norm_num)]; norm_num
  linarith [Real.exp_one_lt_d9]

end Papers.arxiv_2203_07277

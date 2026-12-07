module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.StructuredHermite.BarycentricPencil
public import PaperLib.NumericalAnalysis.ModelReduction.StructuredHermite.SecondOrderKrylov
public import Papers.arxiv_2201_06518.VibroAcoustic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# AAA Barycentric Realizations and Shifted Matrix Power Series for Case C Systems

Shifted bidiagonal pencil realizations of AAA barycentric rational scalar functions inside Case C
frequency-domain vibro-acoustic stiffness, transfer, and affine input/output matrices, exact
Taylor–Neumann matrix series coefficients around an expansion shift `s₀`, convergence of the
shifted matrix power series in the `ℓ^∞` operator norm, and a regular two-degree-of-freedom
counterexample to the literal `s₀^ℓ` exponent base under standard Lean axioms.

## Main declarations

* `aaaScalarCoeff`, `aaaScalarCoeff_def`, `aaaScalarCoeff_zero`,
  `aaaCaseCDynStiff`, `aaaCaseCDynStiff_def`, `aaaCaseCDynStiff_eq`,
  `aaaCaseCTransfer`, `aaaCaseCTransfer_def`, `aaaCaseCTransfer_eq_structuredTransfer`,
  `aaaCaseCDynStiff_eq_caseCDynStiff_barycentricEval`,
  `aaaCaseCTransfer_eq_caseCTransfer_barycentricEval`.
* `aaaAffineMat`, `aaaAffineMat_def`, `aaaAffineMat_eq_sum_barycentricEval`,
  `aaaAffineMatCoeff`, `aaaAffineMatCoeff_def`, `aaaAffineMat_self`,
  `analyticAt_aaaAffineMat`, `iteratedDeriv_aaaAffineMat`, `hasSum_aaaAffineMat_shifted`.
* `aaaCaseCCoeff0`, `aaaCaseCCoeff0_def`, `aaaCaseCDynStiff_self`,
  `aaaCaseCCoeff1`, `aaaCaseCCoeff1_def`, `aaaCaseCCoeff2`, `aaaCaseCCoeff2_def`,
  `aaaCaseCCoeff`, `aaaCaseCCoeff_def`, `aaaCaseCCoeff_zero`, `aaaCaseCCoeff_one`,
  `aaaCaseCCoeff_two`, `aaaCaseCCoeff_add_three`,
  `analyticAt_aaaCaseCDynStiff`, `iteratedDeriv_aaaCaseCDynStiff`,
  `hasSum_aaaCaseCDynStiff_shifted`.
* `not_hasSum_literal_seriesexp_s0_pow_fin_two`.

## Source correspondence

Formalizes the AAA barycentric realization and Taylor–Neumann series expansion of Subsection 3.3
of Q. Aumann and S. W. R. Werner, *Structured model order reduction for
vibro-acoustic problems using interpolation and balancing methods* (`arXiv:2201.06518v1`):
* Equation (17) (`sections/mor.tex`, lines 328–384):
  `aaaScalarCoeff`, `aaaCaseCDynStiff`, `aaaCaseCTransfer`,
  `aaaCaseCDynStiff_eq_caseCDynStiff_barycentricEval`,
  `aaaCaseCTransfer_eq_caseCTransfer_barycentricEval`.
* Equation (16) and Subsection 3.3 affine input/output and Case C stiffness expansion
  formulas (`sections/mor.tex`, lines 315–405):
  `aaaAffineMat`, `aaaAffineMatCoeff`, `analyticAt_aaaAffineMat`, `iteratedDeriv_aaaAffineMat`,
  `hasSum_aaaAffineMat_shifted`, `aaaCaseCCoeff0`, `aaaCaseCCoeff1`, `aaaCaseCCoeff2`,
  `aaaCaseCCoeff`, `analyticAt_aaaCaseCDynStiff`, `iteratedDeriv_aaaCaseCDynStiff`,
  `hasSum_aaaCaseCDynStiff_shifted`, `not_hasSum_literal_seriesexp_s0_pow_fin_two`.

## Formalization notes

In Subsection 3.3, Equation (16) (`sections/mor.tex`, lines 317–322 of
`arXiv:2201.06518v1`), the shifted power-series expansions of `\mathcal{K}(s + s_0)`,
`\mathcal{F}(s + s_0)`, and `\mathcal{G}(s + s_0)` around `s_0` are printed with powers
`s_0^\ell` of the fixed expansion point (`\sum_{\ell = 0}^\infty s_0^\ell \mathcal{K}_\ell`,
which is independent of the increment `s` and sums to `\mathcal{K}(2 s_0)` inside the convergence
disk) rather than powers `s^\ell` of the frequency increment `s`.
`not_hasSum_literal_seriesexp_s0_pow_fin_two` exhibits a regular two-degree-of-freedom Case C
system where both series converge absolutely in operator norm, the repaired series
`\sum_{\ell = 0}^\infty s^\ell \mathcal{K}_\ell` sums to `\mathcal{K}(s + s_0)`
(`hasSum_aaaCaseCDynStiff_shifted`), and the literal `s_0^\ell` series does not sum to
`\mathcal{K}(s + s_0)`.
-/

public section

namespace Papers.arxiv_2201_06518

open Filter Matrix
open scoped ContDiff Matrix Matrix.Norms.Operator Topology ComplexConjugate NNReal

/-! ### 1. AAA Barycentric Realization inside Case C Dynamic Stiffness -/

section Realization

/-- Scalar `ℓ`-th Taylor–Neumann coefficient `a(f_val, w) ⬝ᵥ ((D̃(t, w; s₀) ^ ℓ) *ᵥ b̃(t, w; s₀))`
of a shifted barycentric rational realization around `s₀`. -/
noncomputable def aaaScalarCoeff {q : ℕ} (t f_val w : Fin (q + 1) → ℂ) (s₀ : ℂ) (ℓ : ℕ) : ℂ :=
  Complex.barycentricPencilA f_val w ⬝ᵥ
    ((Complex.barycentricShiftedD t w s₀ ^ ℓ) *ᵥ Complex.barycentricShiftedB t w s₀)

/-- Definitional expansion of `aaaScalarCoeff`. -/
theorem aaaScalarCoeff_def {q : ℕ} (t f_val w : Fin (q + 1) → ℂ) (s₀ : ℂ) (ℓ : ℕ) :
    aaaScalarCoeff t f_val w s₀ ℓ =
      Complex.barycentricPencilA f_val w ⬝ᵥ
        ((Complex.barycentricShiftedD t w s₀ ^ ℓ) *ᵥ Complex.barycentricShiftedB t w s₀) := by
  rfl

/-- Evaluation of `aaaScalarCoeff` at order `ℓ = 0`. -/
@[simp, grind =]
theorem aaaScalarCoeff_zero {q : ℕ} (t f_val w : Fin (q + 1) → ℂ) (s₀ : ℂ) :
    aaaScalarCoeff t f_val w s₀ 0 =
      Complex.barycentricPencilA f_val w ⬝ᵥ Complex.barycentricShiftedB t w s₀ := by
  simp [aaaScalarCoeff_def]

/-- Case C dynamic stiffness matrix whose scalar material laws are given by shifted barycentric
resolvent realizations `Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀` around `s₀`. -/
noncomputable def aaaCaseCDynStiff {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ s : ℂ) : Matrix n n ℂ :=
  caseCDynStiff M C K
    (fun i z ↦ Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ z) C_visc s

/-- Definitional expansion of `aaaCaseCDynStiff`. -/
theorem aaaCaseCDynStiff_def {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ s : ℂ) :
    aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s =
      caseCDynStiff M C K
        (fun i z ↦ Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ z) C_visc s := by
  rfl

/-- Explicit affine matrix sum representation of `aaaCaseCDynStiff`. -/
theorem aaaCaseCDynStiff_eq {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ s : ℂ) :
    aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s =
      (s ^ 2) • M + s • C + K +
        ∑ i : ι, Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ s • C_visc i := by
  rw [aaaCaseCDynStiff_def, caseCDynStiff_def]

/-- Case C frequency-domain transfer matrix realized via shifted barycentric rational pencils
around `s₀`. -/
noncomputable def aaaCaseCTransfer {n m p ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s₀ s : ℂ) :
    Matrix p m ℂ :=
  caseCTransfer M C K
    (fun i z ↦ Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ z) C_visc F G s

/-- Definitional expansion of `aaaCaseCTransfer`. -/
theorem aaaCaseCTransfer_def {n m p ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s₀ s : ℂ) :
    aaaCaseCTransfer M C K q t f_val w C_visc F G s₀ s =
      caseCTransfer M C K
        (fun i z ↦ Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ z) C_visc F G s := by
  rfl

/-- Identification of `aaaCaseCTransfer` with `Matrix.structuredTransfer` for the stiffness
family `aaaCaseCDynStiff M C K q t f_val w C_visc s₀`. -/
theorem aaaCaseCTransfer_eq_structuredTransfer {n m p ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s₀ s : ℂ) :
    aaaCaseCTransfer M C K q t f_val w C_visc F G s₀ s =
      structuredTransfer (fun _ ↦ G) (aaaCaseCDynStiff M C K q t f_val w C_visc s₀) F s := by
  rw [aaaCaseCTransfer_def, caseCTransfer_def]
  congr 2

/-- Whenever each support vector `t i` is injective and the bidiagonal pencils `D(t i, w i) + z E`
are nonsingular at both `z = s₀` and `z = s`, `aaaCaseCDynStiff` agrees with `caseCDynStiff`
evaluated on `Complex.barycentricEval`. -/
theorem aaaCaseCDynStiff_eq_caseCDynStiff_barycentricEval {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) {t : (i : ι) → Fin (q i + 1) → ℂ}
    (f_val : (i : ι) → Fin (q i + 1) → ℂ) {w : (i : ι) → Fin (q i + 1) → ℂ}
    (C_visc : ι → Matrix n n ℂ) {s₀ s : ℂ}
    (ht : ∀ i, Function.Injective (t i))
    (h₀ : ∀ i,
      IsUnit (Complex.barycentricPencilD (t i) (w i) +
        s₀ • Complex.bidiagonalBarycentricPencilE (q i)))
    (hs : ∀ i,
      IsUnit (Complex.barycentricPencilD (t i) (w i) +
        s • Complex.bidiagonalBarycentricPencilE (q i))) :
    aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s =
      caseCDynStiff M C K
        (fun i z ↦ Complex.barycentricEval (t i) (f_val i) (w i) z) C_visc s := by
  rw [aaaCaseCDynStiff_eq, caseCDynStiff_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.barycentricShiftedEval_eq_barycentricEval (ht i) (f_val i) (h₀ i) (hs i)]

/-- Whenever each support vector `t i` is injective and the bidiagonal pencils `D(t i, w i) + z E`
are nonsingular at both `z = s₀` and `z = s`, `aaaCaseCTransfer` agrees with `caseCTransfer`
evaluated on `Complex.barycentricEval`. -/
theorem aaaCaseCTransfer_eq_caseCTransfer_barycentricEval {n m p ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) {t : (i : ι) → Fin (q i + 1) → ℂ}
    (f_val : (i : ι) → Fin (q i + 1) → ℂ) {w : (i : ι) → Fin (q i + 1) → ℂ}
    (C_visc : ι → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) {s₀ s : ℂ}
    (ht : ∀ i, Function.Injective (t i))
    (h₀ : ∀ i,
      IsUnit (Complex.barycentricPencilD (t i) (w i) +
        s₀ • Complex.bidiagonalBarycentricPencilE (q i)))
    (hs : ∀ i,
      IsUnit (Complex.barycentricPencilD (t i) (w i) +
        s • Complex.bidiagonalBarycentricPencilE (q i))) :
    aaaCaseCTransfer M C K q t f_val w C_visc F G s₀ s =
      caseCTransfer M C K
        (fun i z ↦ Complex.barycentricEval (t i) (f_val i) (w i) z) C_visc F G s := by
  rw [aaaCaseCTransfer_eq_structuredTransfer, caseCTransfer_def, structuredTransfer_def,
    structuredTransfer_def,
    aaaCaseCDynStiff_eq_caseCDynStiff_barycentricEval M C K q f_val C_visc ht h₀ hs]

end Realization

/-! ### 2. Affine Rectangular AAA Matrix Series and Case C Taylor–Neumann Factors -/

section SeriesExpansion

/-- Frequency-affine rectangular matrix family `∑ i, r_i(s) • A_mat i` whose scalar weights are
realized via shifted barycentric pencils around `s₀`, modeling frequency-dependent input/output or
material sums. -/
noncomputable def aaaAffineMat {r c ι : Type*} [Fintype ι]
    (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (A_mat : ι → Matrix r c ℂ) (s₀ s : ℂ) : Matrix r c ℂ :=
  ∑ i : ι, Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ s • A_mat i

/-- Definitional expansion of `aaaAffineMat`. -/
theorem aaaAffineMat_def {r c ι : Type*} [Fintype ι]
    (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (A_mat : ι → Matrix r c ℂ) (s₀ s : ℂ) :
    aaaAffineMat q t f_val w A_mat s₀ s =
      ∑ i : ι, Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ s • A_mat i := by
  rfl

/-- Agreement of `aaaAffineMat` with the true barycentric rational sum whenever each support
vector `t i` is injective and the bidiagonal pencils are nonsingular at `s₀` and `s`. -/
theorem aaaAffineMat_eq_sum_barycentricEval {r c ι : Type*} [Fintype ι]
    (q : ι → ℕ) {t : (i : ι) → Fin (q i + 1) → ℂ}
    (f_val : (i : ι) → Fin (q i + 1) → ℂ) {w : (i : ι) → Fin (q i + 1) → ℂ}
    (A_mat : ι → Matrix r c ℂ) {s₀ s : ℂ}
    (ht : ∀ i, Function.Injective (t i))
    (h₀ : ∀ i,
      IsUnit (Complex.barycentricPencilD (t i) (w i) +
        s₀ • Complex.bidiagonalBarycentricPencilE (q i)))
    (hs : ∀ i,
      IsUnit (Complex.barycentricPencilD (t i) (w i) +
        s • Complex.bidiagonalBarycentricPencilE (q i))) :
    aaaAffineMat q t f_val w A_mat s₀ s =
      ∑ i : ι, Complex.barycentricEval (t i) (f_val i) (w i) s • A_mat i := by
  rw [aaaAffineMat_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.barycentricShiftedEval_eq_barycentricEval (ht i) (f_val i) (h₀ i) (hs i)]

/-- `ℓ`-th Taylor–Neumann matrix series coefficient `∑ i, aaaScalarCoeff ... ℓ • A_mat i` of
`aaaAffineMat` around `s₀`. -/
noncomputable def aaaAffineMatCoeff {r c ι : Type*} [Fintype ι]
    (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (A_mat : ι → Matrix r c ℂ) (s₀ : ℂ) (ℓ : ℕ) : Matrix r c ℂ :=
  ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ ℓ • A_mat i

/-- Definitional expansion of `aaaAffineMatCoeff`. -/
theorem aaaAffineMatCoeff_def {r c ι : Type*} [Fintype ι]
    (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (A_mat : ι → Matrix r c ℂ) (s₀ : ℂ) (ℓ : ℕ) :
    aaaAffineMatCoeff q t f_val w A_mat s₀ ℓ =
      ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ ℓ • A_mat i := by
  rfl

/-- Evaluation of `aaaAffineMat` at its shift `s₀` recovers `aaaAffineMatCoeff ... s₀ 0`. -/
@[simp, grind =]
theorem aaaAffineMat_self {r c ι : Type*} [Fintype ι]
    (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (A_mat : ι → Matrix r c ℂ) (s₀ : ℂ) :
    aaaAffineMat q t f_val w A_mat s₀ s₀ = aaaAffineMatCoeff q t f_val w A_mat s₀ 0 := by
  simp [aaaAffineMat_def, aaaAffineMatCoeff_def]

/-- `aaaAffineMat` is complex-analytic at its expansion shift `s₀`. -/
theorem analyticAt_aaaAffineMat {r c ι : Type*} [Fintype r] [Fintype c] [Fintype ι]
    (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (A_mat : ι → Matrix r c ℂ) (s₀ : ℂ) :
    AnalyticAt ℂ (aaaAffineMat q t f_val w A_mat s₀) s₀ := by
  rw [funext (aaaAffineMat_def q t f_val w A_mat s₀)]
  refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
  refine analyticAt_iff_apply.mpr fun row col ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (Complex.analyticAt_barycentricShiftedEval (t i) (f_val i) (w i) s₀).fun_mul
    analyticAt_const

/-- Exact `ℓ`-th complex derivative of `aaaAffineMat` at `s₀`:
`iteratedDeriv ℓ (aaaAffineMat ... s₀) s₀ = ℓ! • aaaAffineMatCoeff ... s₀ ℓ`. -/
theorem iteratedDeriv_aaaAffineMat {r c ι : Type*} [Fintype r] [Fintype c] [Fintype ι]
    (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (A_mat : ι → Matrix r c ℂ) (s₀ : ℂ) (ℓ : ℕ) :
    iteratedDeriv ℓ (aaaAffineMat q t f_val w A_mat s₀) s₀ =
      (ℓ.factorial : ℂ) • aaaAffineMatCoeff q t f_val w A_mat s₀ ℓ := by
  rw [funext (aaaAffineMat_def q t f_val w A_mat s₀), aaaAffineMatCoeff_def,
    iteratedDeriv_fun_sum fun i _ ↦
      (analyticAt_iff_apply.mpr fun row col ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact (Complex.analyticAt_barycentricShiftedEval (t i) (f_val i) (w i) s₀).fun_mul
          analyticAt_const).contDiffAt]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L : ℂ →L[ℂ] Matrix r c ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight (A_mat i)
  have hcd : ContDiffAt ℂ ℓ (Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀) s₀ :=
    (Complex.analyticAt_barycentricShiftedEval (t i) (f_val i) (w i) s₀).contDiffAt
  have hcomp : iteratedDeriv ℓ
      (fun s ↦ L (Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ s)) s₀ =
      L (iteratedDeriv ℓ (Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀) s₀) :=
    congrArg (fun p : ContinuousMultilinearMap ℂ (fun _ : Fin ℓ ↦ ℂ) (Matrix r c ℂ) ↦ p fun _ ↦ 1)
      (L.iteratedFDeriv_comp_left hcd (le_refl (ℓ : ℕ∞ω)))
  simpa only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    Complex.iteratedDeriv_barycentricShiftedEval, ← aaaScalarCoeff_def, mul_smul] using hcomp

/-- **Shifted matrix power-series expansion of `aaaAffineMat`**: whenever
`‖s • D̃_i(s₀)‖ < 1` in the `ℓ^∞` operator norm for every `i : ι`, the rectangular matrix series
`∑_{ℓ = 0}^∞ s^ℓ • aaaAffineMatCoeff ... s₀ ℓ` converges to `aaaAffineMat ... s₀ (s + s₀)`. -/
theorem hasSum_aaaAffineMat_shifted {r c ι : Type*} [Fintype ι]
    (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (A_mat : ι → Matrix r c ℂ) {s₀ s : ℂ}
    (hs : ∀ i : ι, ‖s • Complex.barycentricShiftedD (t i) (w i) s₀‖ < 1) :
    HasSum (fun ℓ : ℕ ↦ (s ^ ℓ) • aaaAffineMatCoeff q t f_val w A_mat s₀ ℓ)
      (aaaAffineMat q t f_val w A_mat s₀ (s + s₀)) := by
  have heach : ∀ i ∈ (Finset.univ : Finset ι),
      HasSum (fun ℓ : ℕ ↦ (s ^ ℓ) • (aaaScalarCoeff (t i) (f_val i) (w i) s₀ ℓ • A_mat i))
        (Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ (s + s₀) • A_mat i) := by
    intro i _
    have hnorm : ‖((s + s₀) - s₀) • Complex.barycentricShiftedD (t i) (w i) s₀‖ < 1 := by
      simpa only [add_sub_cancel_right] using hs i
    have hsc := Complex.hasSum_barycentricShiftedEval (t i) (f_val i) (w i) hnorm
    refine (hsc.smul_const (A_mat i)).congr_fun fun ℓ ↦ ?_
    simp [add_sub_cancel_right, ← aaaScalarCoeff_def, mul_smul]
  rw [aaaAffineMat_def]
  refine (hasSum_sum heach).congr_fun fun ℓ ↦ ?_
  rw [aaaAffineMatCoeff_def, Finset.smul_sum]

/-- Zeroth-order Case C Taylor–Neumann stiffness coefficient
`s₀^2 • M + s₀ • C + K + ∑ i, (a_i ⬝ᵥ b̃_i) • C_visc i` at shift `s₀`. -/
noncomputable def aaaCaseCCoeff0 {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) : Matrix n n ℂ :=
  s₀ ^ 2 • M + s₀ • C + K + ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ 0 • C_visc i

/-- Definitional expansion of `aaaCaseCCoeff0`. -/
theorem aaaCaseCCoeff0_def {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ =
      s₀ ^ 2 • M + s₀ • C + K +
        ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ 0 • C_visc i := by
  rfl

/-- Evaluation of `aaaCaseCDynStiff` at its shift `s₀` recovers `aaaCaseCCoeff0`. -/
@[simp, grind =]
theorem aaaCaseCDynStiff_self {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s₀ =
      aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ := by
  rw [aaaCaseCDynStiff_eq, aaaCaseCCoeff0_def]
  simp

/-- First-order Case C Taylor–Neumann stiffness coefficient
`(2 * s₀) • M + C + ∑ i, (a_i ⬝ᵥ (D̃_i *ᵥ b̃_i)) • C_visc i` at shift `s₀`. -/
noncomputable def aaaCaseCCoeff1 {n ι : Type*} [Fintype ι]
    (M C : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) : Matrix n n ℂ :=
  (2 * s₀) • M + C + ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ 1 • C_visc i

/-- Definitional expansion of `aaaCaseCCoeff1`. -/
theorem aaaCaseCCoeff1_def {n ι : Type*} [Fintype ι]
    (M C : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCCoeff1 M C q t f_val w C_visc s₀ =
      (2 * s₀) • M + C + ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ 1 • C_visc i := by
  rfl

/-- Second-order Case C Taylor–Neumann stiffness coefficient
`M + ∑ i, (a_i ⬝ᵥ (D̃_i^2 *ᵥ b̃_i)) • C_visc i` at shift `s₀`. -/
noncomputable def aaaCaseCCoeff2 {n ι : Type*} [Fintype ι]
    (M : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) : Matrix n n ℂ :=
  M + ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ 2 • C_visc i

/-- Definitional expansion of `aaaCaseCCoeff2`. -/
theorem aaaCaseCCoeff2_def {n ι : Type*} [Fintype ι]
    (M : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCCoeff2 M q t f_val w C_visc s₀ =
      M + ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ 2 • C_visc i := by
  rfl

/-- General `ℓ`-th Case C Taylor–Neumann matrix series coefficient `\mathcal{K}_ℓ` around `s₀`,
combining the shifted quadratic polynomial terms at orders `0, 1, 2` with the pure rational
Neumann moments for `ℓ ≥ 3`. -/
noncomputable def aaaCaseCCoeff {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) : ℕ → Matrix n n ℂ
  | 0 => aaaCaseCCoeff0 M C K q t f_val w C_visc s₀
  | 1 => aaaCaseCCoeff1 M C q t f_val w C_visc s₀
  | 2 => aaaCaseCCoeff2 M q t f_val w C_visc s₀
  | ℓ + 3 => ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ (ℓ + 3) • C_visc i

/-- Definitional expansion of `aaaCaseCCoeff`. -/
theorem aaaCaseCCoeff_def {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) (ℓ : ℕ) :
    aaaCaseCCoeff M C K q t f_val w C_visc s₀ ℓ = match ℓ with
      | 0 => aaaCaseCCoeff0 M C K q t f_val w C_visc s₀
      | 1 => aaaCaseCCoeff1 M C q t f_val w C_visc s₀
      | 2 => aaaCaseCCoeff2 M q t f_val w C_visc s₀
      | k + 3 => ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ (k + 3) • C_visc i := by
  cases ℓ with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

/-- Zeroth-order evaluation of `aaaCaseCCoeff`. -/
@[simp, grind =]
theorem aaaCaseCCoeff_zero {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCCoeff M C K q t f_val w C_visc s₀ 0 =
      aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ := by
  rfl

/-- First-order evaluation of `aaaCaseCCoeff`. -/
@[simp, grind =]
theorem aaaCaseCCoeff_one {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCCoeff M C K q t f_val w C_visc s₀ 1 =
      aaaCaseCCoeff1 M C q t f_val w C_visc s₀ := by
  rfl

/-- Second-order evaluation of `aaaCaseCCoeff`. -/
@[simp, grind =]
theorem aaaCaseCCoeff_two {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCCoeff M C K q t f_val w C_visc s₀ 2 =
      aaaCaseCCoeff2 M q t f_val w C_visc s₀ := by
  rfl

/-- Higher-order (`ℓ + 3`) evaluation of `aaaCaseCCoeff`. -/
@[simp, grind =]
theorem aaaCaseCCoeff_add_three {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) (ℓ : ℕ) :
    aaaCaseCCoeff M C K q t f_val w C_visc s₀ (ℓ + 3) =
      ∑ i : ι, aaaScalarCoeff (t i) (f_val i) (w i) s₀ (ℓ + 3) • C_visc i := by
  rfl

private lemma aaaCaseCDynStiff_eq_quadPencil_add_affineMat {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCDynStiff M C K q t f_val w C_visc s₀ =
      fun s ↦ quadPencil M C K s + aaaAffineMat q t f_val w C_visc s₀ s :=
  funext fun s ↦ by rw [aaaCaseCDynStiff_eq, quadPencil_def, aaaAffineMat_def]

/-- `aaaCaseCDynStiff` is complex-analytic at its expansion shift `s₀`. -/
theorem analyticAt_aaaCaseCDynStiff {n ι : Type*} [Fintype n] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    AnalyticAt ℂ (aaaCaseCDynStiff M C K q t f_val w C_visc s₀) s₀ := by
  rw [aaaCaseCDynStiff_eq_quadPencil_add_affineMat]
  exact (analyticAt_quadPencil M C K s₀).fun_add (analyticAt_aaaAffineMat q t f_val w C_visc s₀)

/-- Exact `ℓ`-th complex derivative of `aaaCaseCDynStiff` at `s₀`: for every `ℓ : ℕ`,
`iteratedDeriv ℓ (aaaCaseCDynStiff ... s₀) s₀ = ℓ! • aaaCaseCCoeff ... s₀ ℓ`. -/
theorem iteratedDeriv_aaaCaseCDynStiff {n ι : Type*} [Fintype n] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) (ℓ : ℕ) :
    iteratedDeriv ℓ (aaaCaseCDynStiff M C K q t f_val w C_visc s₀) s₀ =
      (ℓ.factorial : ℂ) • aaaCaseCCoeff M C K q t f_val w C_visc s₀ ℓ := by
  rw [aaaCaseCDynStiff_eq_quadPencil_add_affineMat,
    iteratedDeriv_fun_add (analyticAt_quadPencil M C K s₀).contDiffAt
      (analyticAt_aaaAffineMat q t f_val w C_visc s₀).contDiffAt,
    iteratedDeriv_aaaAffineMat, aaaAffineMatCoeff_def]
  rcases ℓ with _ | _ | _ | k
  · simp [quadPencil_def, aaaCaseCCoeff0_def]
  · simp [iteratedDeriv_one_quadPencil, aaaCaseCCoeff1_def]
  · rw [iteratedDeriv_two_quadPencil, aaaCaseCCoeff_two, aaaCaseCCoeff2_def, smul_add]
    simp [Nat.factorial]
  · rw [iteratedDeriv_quadPencil_eq_zero_of_ge_three M C K s₀ (by omega), zero_add,
      aaaCaseCCoeff_add_three]

/-- **Shifted matrix power-series expansion of Case C dynamic stiffness**: under the `ℓ^∞`
operator norm, whenever `‖s • D̃_i(s₀)‖ < 1` for every material index `i : ι`, the matrix power
series `∑_{ℓ = 0}^∞ s^ℓ • aaaCaseCCoeff ... s₀ ℓ` converges to
`aaaCaseCDynStiff ... s₀ (s + s₀)`. -/
theorem hasSum_aaaCaseCDynStiff_shifted {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) {s₀ s : ℂ}
    (hs : ∀ i : ι, ‖s • Complex.barycentricShiftedD (t i) (w i) s₀‖ < 1) :
    HasSum (fun ℓ : ℕ ↦ (s ^ ℓ) • aaaCaseCCoeff M C K q t f_val w C_visc s₀ ℓ)
      (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ (s + s₀)) := by
  let quadTerm : ℕ → Matrix n n ℂ := fun ℓ ↦ match ℓ with
    | 0 => s₀ ^ 2 • M + s₀ • C + K
    | 1 => s • ((2 * s₀) • M + C)
    | 2 => (s ^ 2) • M
    | _ + 3 => 0
  have hquad_supp : ∀ ℓ ∉ ({0, 1, 2} : Finset ℕ), quadTerm ℓ = 0 := by
    intro ℓ hℓ
    rcases ℓ with _ | _ | _ | k
    · exact absurd (by simp) hℓ
    · exact absurd (by simp) hℓ
    · exact absurd (by simp) hℓ
    · rfl
  have hquad_sum : HasSum quadTerm (((s + s₀) ^ 2) • M + (s + s₀) • C + K) := by
    have hfin : HasSum quadTerm (∑ ℓ ∈ ({0, 1, 2} : Finset ℕ), quadTerm ℓ) :=
      hasSum_sum_of_ne_finset_zero hquad_supp
    have heval : (∑ ℓ ∈ ({0, 1, 2} : Finset ℕ), quadTerm ℓ) =
        ((s + s₀) ^ 2) • M + (s + s₀) • C + K := by
      simp only [Finset.mem_insert, OfNat.zero_ne_ofNat, Finset.mem_singleton, Nat.reduceEqDiff,
        or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, quadTerm]
      have hsh := quadPencil_eq_shifted M C K (s + s₀) s₀
      simp only [quadPencil_def, add_sub_cancel_right] at hsh
      rw [hsh]
      abel
    rwa [heval] at hfin
  have hvisc_sum := hasSum_aaaAffineMat_shifted q t f_val w C_visc hs
  rw [aaaAffineMat_def] at hvisc_sum
  rw [aaaCaseCDynStiff_eq]
  refine (hquad_sum.add hvisc_sum).congr_fun fun ℓ ↦ ?_
  rw [aaaAffineMatCoeff_def]
  rcases ℓ with _ | _ | _ | k
  · simp [quadTerm, aaaCaseCCoeff0_def, add_assoc]
  · simp [quadTerm, aaaCaseCCoeff1_def, smul_add, add_assoc]
  · simp [quadTerm, aaaCaseCCoeff2_def, smul_add]
  · simp [quadTerm]

end SeriesExpansion

/-! ### 3. Discrepancy Counterexample for the Literal `s₀^ℓ` Exponent Base -/

section DiscrepancyCounterexample

private lemma linfty_opNorm_fin_two_lt_one {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i : Fin 2, ‖A i 0‖ + ‖A i 1‖ < 1) : ‖A‖ < 1 := by
  rw [← coe_nnNorm, ← NNReal.coe_one, NNReal.coe_lt_coe, linfty_opNNNorm_def,
    Finset.sup_lt_iff zero_lt_one]
  intro i _
  rw [← NNReal.coe_lt_coe, NNReal.coe_sum, Fin.sum_univ_two]
  exact h i

private lemma isUnit_and_inv_of_mul_eq_one_fin_two
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : A * B = 1) : IsUnit A ∧ A⁻¹ = B :=
  ⟨(isUnit_iff_isUnit_det A).mpr
    (IsUnit.of_mul_eq_one B.det (by rw [← det_mul, h, det_one])),
   Matrix.inv_eq_right_inv h⟩

private lemma barycentricPencilD_fin2_apply (t w : Fin 2 → ℂ) (i j : Fin 2) :
    Complex.barycentricPencilD t w i j =
      if i = 0 then w j else if j = 0 then -t 0 else t 1 := by
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · simp
  · rw [Fin.eq_zero r, Complex.barycentricPencilD_succ]
    fin_cases j <;> simp

private lemma barycentricPencilE_fin2_apply (i j : Fin 2) :
    Complex.bidiagonalBarycentricPencilE 1 i j =
      if i = 0 then 0 else if j = 0 then 1 else -1 := by
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · simp
  · rw [Fin.eq_zero r, Complex.bidiagonalBarycentricPencilE_succ]
    fin_cases j <;> simp

/-- **Concrete `Fin 2` counterexample to the literal `s₀^ℓ` series base**: for a regular `2`-DOF
Case C vibro-acoustic system (`M = 1`, `C = 1`, `K = diag(1, 4)`, `t 0 = ![4, 8]`,
`f_val 0 = ![1, 3]`, `w 0 = ![1, 1]`, `C_visc 0 = 1`) at shift `s₀ = 1 / 8` and increment
`s = 1 / 16`, the system is regular (`IsRegularVibroSystem` and `IsUnit` at `s + s₀`), both
`‖s • D̃‖ < 1` and `‖s₀ • D̃‖ < 1` hold, the repaired series `∑ ℓ, s^ℓ • K_ℓ` converges to
`K(s + s₀)`, and the literal `∑ ℓ, s₀^ℓ • K_ℓ` series is summable (converging to `K(2 * s₀)`)
yet does not sum to `K(s + s₀)`. -/
theorem not_hasSum_literal_seriesexp_s0_pow_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 4]
    let q : Fin 1 → ℕ := fun _ ↦ 1
    let t : (i : Fin 1) → Fin (q i + 1) → ℂ := fun _ ↦ ![4, 8]
    let f_val : (i : Fin 1) → Fin (q i + 1) → ℂ := fun _ ↦ ![1, 3]
    let w : (i : Fin 1) → Fin (q i + 1) → ℂ := fun _ ↦ ![1, 1]
    let C_visc : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let s₀ : ℂ := 1 / 8
    let s : ℂ := 1 / 16
    IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ C)
      (fun z ↦ K + ∑ i, Complex.barycentricShiftedEval (t i) (f_val i) (w i) s₀ z • C_visc i) ∧
    IsUnit (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ (s + s₀)) ∧
    (Function.Injective (t 0) ∧
      IsUnit (Complex.barycentricPencilD (t 0) (w 0) +
        s₀ • Complex.bidiagonalBarycentricPencilE 1) ∧
      ‖s • Complex.barycentricShiftedD (t 0) (w 0) s₀‖ < 1 ∧
      ‖s₀ • Complex.barycentricShiftedD (t 0) (w 0) s₀‖ < 1) ∧
    HasSum (fun ℓ : ℕ ↦ (s ^ ℓ) • aaaCaseCCoeff M C K q t f_val w C_visc s₀ ℓ)
      (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ (s + s₀)) ∧
    (Summable (fun ℓ : ℕ ↦ (s₀ ^ ℓ) • aaaCaseCCoeff M C K q t f_val w C_visc s₀ ℓ) ∧
      ¬ HasSum (fun ℓ : ℕ ↦ (s₀ ^ ℓ) • aaaCaseCCoeff M C K q t f_val w C_visc s₀ ℓ)
        (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ (s + s₀))) := by
  dsimp only
  let t₀ : Fin 2 → ℂ := ![4, 8]
  let f₀ : Fin 2 → ℂ := ![1, 3]
  let w₀ : Fin 2 → ℂ := ![1, 1]
  let s₀ : ℂ := 1 / 8
  let s : ℂ := 1 / 16
  have ht0 : Function.Injective t₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t₀] at hij ⊢
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Complex.barycentricPencilD t₀ w₀ + s₀ • Complex.bidiagonalBarycentricPencilE 1
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 63 / 94 else -(4 / 47))
      else (if j = 0 then 31 / 94 else 4 / 47)
  have hmul : D₀ * B₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D₀, B₀, barycentricPencilD_fin2_apply, barycentricPencilE_fin2_apply,
        t₀, w₀, s₀, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  obtain ⟨hD₀_unit, hD₀_inv⟩ := isUnit_and_inv_of_mul_eq_one_fin_two hmul
  let D_sh : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (4 / 47 : ℂ) else -(4 / 47)
  have hDtilde : Complex.barycentricShiftedD t₀ w₀ s₀ = D_sh := by
    rw [Complex.barycentricShiftedD_def]
    change -D₀⁻¹ * Complex.bidiagonalBarycentricPencilE 1 = D_sh
    rw [hD₀_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₀, D_sh, barycentricPencilE_fin2_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_s : ‖s • Complex.barycentricShiftedD t₀ w₀ s₀‖ < 1 := by
    rw [hDtilde]
    refine linfty_opNorm_fin_two_lt_one fun i ↦ ?_
    fin_cases i <;> simp [D_sh, s] <;> norm_num
  have hnorm_s0 : ‖s₀ • Complex.barycentricShiftedD t₀ w₀ s₀‖ < 1 := by
    rw [hDtilde]
    refine linfty_opNorm_fin_two_lt_one fun i ↦ ?_
    fin_cases i <;> simp [D_sh, s₀] <;> norm_num
  have hsum_s := hasSum_aaaCaseCDynStiff_shifted
    (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (Matrix.diagonal ![1, 4])
    (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀) (fun _ ↦ w₀) (fun _ ↦ 1) (s₀ := s₀) (s := s)
    (fun i ↦ by fin_cases i; exact hnorm_s)
  have hsum_s0 := hasSum_aaaCaseCDynStiff_shifted
    (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (Matrix.diagonal ![1, 4])
    (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀) (fun _ ↦ w₀) (fun _ ↦ 1) (s₀ := s₀) (s := s₀)
    (fun i ↦ by fin_cases i; exact hnorm_s0)
  have hunit_eval : ∀ z : ℂ, z ≠ 4 → z ≠ 8 → z - 6 ≠ 0 →
      IsUnit (Complex.barycentricPencilD t₀ w₀ + z • Complex.bidiagonalBarycentricPencilE 1) ∧
      Complex.barycentricEval t₀ f₀ w₀ z =
        ((1 / (z - 4)) + (3 / (z - 8))) / ((1 / (z - 4)) + (1 / (z - 8))) := by
    intro z hz4 hz8 hz6
    have hnotmem : z ∉ Set.range t₀ := by
      rintro ⟨k, hk⟩
      fin_cases k
      · exact hz4 (by simpa [t₀] using hk.symm)
      · exact hz8 (by simpa [t₀] using hk.symm)
    have hden_ne : Complex.barycentricDen t₀ w₀ z ≠ 0 := by
      rw [Complex.barycentricDen_def, Fin.sum_univ_two]
      simp only [w₀, t₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro h0
      have h4 : z - 4 ≠ 0 := sub_ne_zero.mpr hz4
      have h8 : z - 8 ≠ 0 := sub_ne_zero.mpr hz8
      have hclr : (z - 4) * (z - 8) * (1 / (z - 4) + 1 / (z - 8)) = 2 * (z - 6) := by
        field_simp
        ring
      rw [h0, mul_zero] at hclr
      exact hz6 ((mul_eq_zero.mp hclr.symm).resolve_left (by norm_num))
    refine ⟨(Complex.isUnit_barycentricPencilD_add_smul_iff_barycentricDen_ne_zero hnotmem).mpr
      hden_ne, ?_⟩
    have hforall : ∀ k : Fin 2, z ≠ t₀ k := fun k ↦ by fin_cases k <;> simp [t₀, hz4, hz8]
    rw [Complex.barycentricEval_of_forall_ne hforall, Complex.barycentricNum_def,
      Complex.barycentricDen_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [t₀, f₀, w₀]
  obtain ⟨hu_2s0, hev_2s0⟩ := hunit_eval (s₀ + s₀) (by norm_num [s₀]) (by norm_num [s₀])
    (by norm_num [s₀])
  obtain ⟨hu_ss0, hev_ss0⟩ := hunit_eval (s + s₀) (by norm_num [s, s₀]) (by norm_num [s, s₀])
    (by norm_num [s, s₀])
  have hstiff_ss0 : aaaCaseCDynStiff (1 : Matrix (Fin 2) (Fin 2) ℂ) 1
      (Matrix.diagonal ![1, 4]) (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀)
      (fun _ ↦ w₀) (fun _ ↦ 1) s₀ (s + s₀) =
      caseCDynStiff 1 1 (Matrix.diagonal ![1, 4])
        (fun _ z ↦ Complex.barycentricEval t₀ f₀ w₀ z) (fun _ ↦ 1) (s + s₀) :=
    aaaCaseCDynStiff_eq_caseCDynStiff_barycentricEval _ _ _ _ _ _
      (fun i ↦ by fin_cases i; exact ht0) (fun i ↦ by fin_cases i; exact hD₀_unit)
      (fun i ↦ by fin_cases i; exact hu_ss0)
  have hu_stiff : IsUnit (aaaCaseCDynStiff (1 : Matrix (Fin 2) (Fin 2) ℂ) 1
      (Matrix.diagonal ![1, 4]) (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀)
      (fun _ ↦ w₀) (fun _ ↦ 1) s₀ (s + s₀)) := by
    rw [hstiff_ss0, isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [caseCDynStiff_def, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, one_ne_zero, zero_ne_one,
      ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero, hev_ss0]
    exact isUnit_iff_ne_zero.mpr (by norm_num [s, s₀])
  have hreg : IsRegularVibroSystem (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ ↦ 1)
      (fun z ↦ Matrix.diagonal ![1, 4] +
        ∑ _ : Fin 1, Complex.barycentricShiftedEval t₀ f₀ w₀ s₀ z •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [isRegularVibroSystem_iff]
    refine ⟨s + s₀, ?_⟩
    simpa only [vibroDynStiff_def, aaaCaseCDynStiff_eq, add_assoc] using hu_stiff
  have hnot_hasSum : ¬ HasSum
      (fun ℓ : ℕ ↦ (s₀ ^ ℓ) • aaaCaseCCoeff (1 : Matrix (Fin 2) (Fin 2) ℂ) 1
        (Matrix.diagonal ![1, 4]) (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀)
        (fun _ ↦ w₀) (fun _ ↦ 1) s₀ ℓ)
      (aaaCaseCDynStiff 1 1 (Matrix.diagonal ![1, 4]) (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀)
        (fun _ ↦ f₀) (fun _ ↦ w₀) (fun _ ↦ 1) s₀ (s + s₀)) := fun hbad ↦ by
    have heq := hsum_s0.unique hbad
    rw [aaaCaseCDynStiff_eq_caseCDynStiff_barycentricEval _ _ _ _ _ _
        (fun i ↦ by fin_cases i; exact ht0) (fun i ↦ by fin_cases i; exact hD₀_unit)
        (fun i ↦ by fin_cases i; exact hu_2s0),
      hstiff_ss0] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [caseCDynStiff_def, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, diagonal_apply_eq, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h00
    rw [hev_2s0, hev_ss0] at h00
    norm_num [s, s₀] at h00
  exact ⟨hreg, hu_stiff, ⟨ht0, hD₀_unit, hnorm_s, hnorm_s0⟩, hsum_s, hsum_s0.summable,
    hnot_hasSum⟩

end DiscrepancyCounterexample

end Papers.arxiv_2201_06518

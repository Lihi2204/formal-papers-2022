module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.WaveGoursat
public import Papers.arxiv_2204_09408.WaveMixed
public import Papers.arxiv_2204_09408.DarbouxNonlinear
public import Papers.arxiv_2204_09408.GoursatRegularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Vacuity Witnesses and Literal-Text Errata Counterexamples

This module establishes non-vacuity witnesses for the general curvilinear characteristic
parallelogram identity, Section 5 applications, and explicit counterexamples refuting literal
typographical misprints in `char_pal_gen.tex`, all proved under
standard Lean axioms.

## Main declarations

* `curvGamma₁`, `curvGamma₂`, `curvGammaInv`, `curvA`, `curvB`, `curvC`, `curvSol`, `curvRhs`
  (with API lemmas `curvGamma₁_def`, `curvGamma₂_def`, `curvGammaInv_def`, `curvA_def`,
  `curvB_def`, `curvC_def`, `curvSol_def`, `curvRhs_def`, `curvGamma₁_apply`, `curvGamma₂_apply`,
  `curvGammaInv_apply`, `curvA_apply`, `curvB_apply`, `curvC_apply`, `curvSol_apply`,
  `curvRhs_apply`), `curvilinear_witness_nonvacuous`, `curvilinear_witness_nonzero_integral`:
  non-degenerate curvilinear witness with variable coefficients `a, b`, genuinely nonlinear
  characteristics satisfying `A γ₁ = 4 ≠ 0` and `A γ₂ = 4 ≠ 0`, and direct invocations of Lemma 1
  and Theorem 1.
* `wave_parallelogram_nonvacuous`, `waveGoursat_nonvacuous`, `waveMixed_matching_nonvacuous`,
  `darbouxNonlinear_nonvacuous`, `goursatLinear_nonvacuous`: joint non-vacuity witnesses for all
  Section 5 theorems.
* `erratum_eq_5_10_corner_counterexample`, `erratum_eq_5_2_boundary_counterexample`,
  `erratum_eq_5_3_boundary_counterexample`: counterexamples for the literal printed typos in
  Eqs. (5.10), (5.2), and (5.3).

## Source correspondence

* `char_pal_gen.tex`:
  - Sections 2–4:
    `curvilinear_witness_nonvacuous`, `curvilinear_witness_nonzero_integral`.
  - Section 5.1: `wave_parallelogram_nonvacuous`,
    `waveGoursat_nonvacuous`, `waveMixed_matching_nonvacuous`.
  - Section 5.2 (–): `darbouxNonlinear_nonvacuous`.
  - Section 5.3 (–): `goursatLinear_nonvacuous`.

## Formalization Notes

* `char_pal_gen.tex` line 498, Eq. (5.10): literal corner term `\psi(x_2^{(0)})` instead of
  `\psi(x_1^{(0)})` (`erratum_eq_5_10_corner_counterexample`).
* `char_pal_gen.tex` line 359, Eq. (5.2): literal second boundary condition `\phi^{(1)}(x_2)`
  along `x₂ = -a x₁` instead of `\phi^{(2)}(x_1)` (`erratum_eq_5_2_boundary_counterexample`).
* `char_pal_gen.tex` line 382, Eq. (5.3): literal boundary condition `u(0, x₂) = \phi(x_1)` for
  `x_1 > 0` instead of `u(0, x₂) = \phi(x₂)` for `x_2 > 0`
  (`erratum_eq_5_3_boundary_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Part 1: Non-degenerate curvilinear witness (`A γ₁ ≠ 0`, `A γ₂ ≠ 0`, variable `a`, `b`) -/

section CurvilinearWitness

/-- First curvilinear witness characteristic `γ₁(x₁, x₂) = x₁ + x₂²`. -/
def curvGamma₁ (x : ℝ × ℝ) : ℝ := x.1 + x.2 ^ 2

/-- Second curvilinear witness characteristic `γ₂(x₁, x₂) = x₁ + x₂ + x₂²`. -/
def curvGamma₂ (x : ℝ × ℝ) : ℝ := x.1 + x.2 + x.2 ^ 2

/-- Inverse curvilinear witness map `γ⁻¹(y₁, y₂) = (y₁ - (y₂ - y₁)², y₂ - y₁)`. -/
def curvGammaInv (y : ℝ × ℝ) : ℝ × ℝ := (y.1 - (y.2 - y.1) ^ 2, y.2 - y.1)

/-- Variable leading coefficient `a(x₁, x₂) = 4 x₂ (2 x₂ + 1)`. -/
def curvA (x : ℝ × ℝ) : ℝ := 2 * (2 * x.2) * (2 * x.2 + 1)

/-- Variable mixed coefficient `b(x₁, x₂) = -(4 x₂ + 1)`. -/
def curvB (x : ℝ × ℝ) : ℝ := -(4 * x.2 + 1)

/-- Constant second coefficient `c(x₁, x₂) = 2`. -/
def curvC (_ : ℝ × ℝ) : ℝ := 2

/-- Witness solution `u(x₁, x₂) = x₁² + x₂`. -/
def curvSol (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2

/-- Semilinear right-hand side `f(x, (p, q, r)) = 4 (2 x₂)(2 x₂ + 1) + q - 2 x₁`. -/
def curvRhs (p : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ :=
  4 * (2 * p.1.2) * (2 * p.1.2 + 1) + p.2.2.1 - 2 * p.1.1

theorem curvGamma₁_def : curvGamma₁ = fun x : ℝ × ℝ ↦ x.1 + x.2 ^ 2 := by rfl

@[simp]
theorem curvGamma₁_apply (x : ℝ × ℝ) : curvGamma₁ x = x.1 + x.2 ^ 2 := by rfl

theorem curvGamma₂_def : curvGamma₂ = fun x : ℝ × ℝ ↦ x.1 + x.2 + x.2 ^ 2 := by rfl

@[simp]
theorem curvGamma₂_apply (x : ℝ × ℝ) : curvGamma₂ x = x.1 + x.2 + x.2 ^ 2 := by rfl

theorem curvGammaInv_def :
    curvGammaInv = fun y : ℝ × ℝ ↦ (y.1 - (y.2 - y.1) ^ 2, y.2 - y.1) := by rfl

@[simp]
theorem curvGammaInv_apply (y : ℝ × ℝ) :
    curvGammaInv y = (y.1 - (y.2 - y.1) ^ 2, y.2 - y.1) := by rfl

theorem curvA_def : curvA = fun x : ℝ × ℝ ↦ 2 * (2 * x.2) * (2 * x.2 + 1) := by rfl

@[simp]
theorem curvA_apply (x : ℝ × ℝ) : curvA x = 2 * (2 * x.2) * (2 * x.2 + 1) := by rfl

theorem curvB_def : curvB = fun x : ℝ × ℝ ↦ -(4 * x.2 + 1) := by rfl

@[simp]
theorem curvB_apply (x : ℝ × ℝ) : curvB x = -(4 * x.2 + 1) := by rfl

theorem curvC_def : curvC = fun _ : ℝ × ℝ ↦ (2 : ℝ) := by rfl

@[simp]
theorem curvC_apply (x : ℝ × ℝ) : curvC x = 2 := by rfl

theorem curvSol_def : curvSol = fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 := by rfl

@[simp]
theorem curvSol_apply (x : ℝ × ℝ) : curvSol x = x.1 ^ 2 + x.2 := by rfl

theorem curvRhs_def :
    curvRhs = fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      4 * (2 * p.1.2) * (2 * p.1.2 + 1) + p.2.2.1 - 2 * p.1.1 := by rfl

@[simp]
theorem curvRhs_apply (p : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    curvRhs p = 4 * (2 * p.1.2) * (2 * p.1.2 + 1) + p.2.2.1 - 2 * p.1.1 := by rfl

private lemma contDiff_curvGamma₁ : ContDiff ℝ 2 curvGamma₁ := by
  rw [curvGamma₁_def]; exact contDiff_fst.add (contDiff_snd.pow 2)

private lemma contDiff_curvGamma₂ : ContDiff ℝ 2 curvGamma₂ := by
  rw [curvGamma₂_def]; exact (contDiff_fst.add contDiff_snd).add (contDiff_snd.pow 2)

private lemma contDiff_curvGammaInv : ContDiff ℝ 2 curvGammaInv := by
  rw [curvGammaInv_def]
  exact (contDiff_fst.sub ((contDiff_snd.sub contDiff_fst).pow 2)).prodMk
    (contDiff_snd.sub contDiff_fst)

private lemma contDiff_curvA : ContDiff ℝ 2 curvA := by
  rw [curvA_def]
  exact (contDiff_const.mul (contDiff_const.mul contDiff_snd)).mul
    ((contDiff_const.mul contDiff_snd).add contDiff_const)

private lemma contDiff_curvB : ContDiff ℝ 2 curvB := by
  rw [curvB_def]; exact ((contDiff_const.mul contDiff_snd).add contDiff_const).neg

private lemma contDiff_curvC : ContDiff ℝ 2 curvC := by
  rw [curvC_def]; exact contDiff_const

private lemma contDiff_curvSol : ContDiff ℝ 2 curvSol := by
  rw [curvSol_def]; exact (contDiff_fst.pow 2).add contDiff_snd

private lemma contDiff_curvRhs : ContDiff ℝ 1 curvRhs := by
  rw [curvRhs_def]
  have h1 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have h2 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.1.1) :=
    contDiff_fst.comp contDiff_fst
  exact (((contDiff_const.mul (contDiff_const.mul h1)).mul
    ((contDiff_const.mul h1).add contDiff_const)).add h2).sub (contDiff_const.mul h3)

private lemma partialX₁_curvGamma₁_eq : partialX₁ curvGamma₁ = fun _ ↦ 1 := by
  ext x
  rw [partialX₁_eq_deriv (contDiff_curvGamma₁.differentiable (by norm_num) x)]
  exact (by simpa [curvGamma₁_apply] using (hasDerivAt_id' x.1).add_const (x.2 ^ 2) :
    HasDerivAt (fun t ↦ curvGamma₁ (t, x.2)) 1 x.1).deriv

private lemma partialX₂_curvGamma₁_eq : partialX₂ curvGamma₁ = fun x ↦ 2 * x.2 := by
  ext x
  rw [partialX₂_eq_deriv (contDiff_curvGamma₁.differentiable (by norm_num) x)]
  have hd : HasDerivAt (fun s ↦ curvGamma₁ (x.1, s)) (2 * x.2) x.2 := by
    simpa [curvGamma₁_apply, sq] using
      (((hasDerivAt_id' x.2).fun_mul (hasDerivAt_id' x.2)).const_add x.1).congr_deriv (by ring)
  exact hd.deriv

private lemma partialX₁_curvGamma₂_eq : partialX₁ curvGamma₂ = fun _ ↦ 1 := by
  ext x
  rw [partialX₁_eq_deriv (contDiff_curvGamma₂.differentiable (by norm_num) x)]
  exact (by simpa [curvGamma₂_apply] using
    ((hasDerivAt_id' x.1).add_const x.2).add_const (x.2 ^ 2) :
    HasDerivAt (fun t ↦ curvGamma₂ (t, x.2)) 1 x.1).deriv

private lemma partialX₂_curvGamma₂_eq : partialX₂ curvGamma₂ = fun x ↦ 2 * x.2 + 1 := by
  ext x
  rw [partialX₂_eq_deriv (contDiff_curvGamma₂.differentiable (by norm_num) x)]
  have hd : HasDerivAt (fun s ↦ curvGamma₂ (x.1, s)) (2 * x.2 + 1) x.2 := by
    have hsq := (hasDerivAt_id' x.2).fun_mul (hasDerivAt_id' x.2)
    simpa [curvGamma₂_apply, sq] using
      (((hasDerivAt_id' x.2).const_add x.1).fun_add hsq).congr_deriv (by ring)
  exact hd.deriv

private lemma partialX₁_curvSol_eq : partialX₁ curvSol = fun x ↦ 2 * x.1 := by
  ext x
  rw [partialX₁_eq_deriv (contDiff_curvSol.differentiable (by norm_num) x)]
  have hd : HasDerivAt (fun t ↦ curvSol (t, x.2)) (2 * x.1) x.1 := by
    simpa [curvSol_apply, sq] using
      (((hasDerivAt_id' x.1).fun_mul (hasDerivAt_id' x.1)).add_const x.2).congr_deriv (by ring)
  exact hd.deriv

private lemma partialX₂_curvSol_eq : partialX₂ curvSol = fun _ ↦ 1 := by
  ext x
  rw [partialX₂_eq_deriv (contDiff_curvSol.differentiable (by norm_num) x)]
  exact (by simpa [curvSol_apply] using (hasDerivAt_id' x.2).const_add (x.1 ^ 2) :
    HasDerivAt (fun s ↦ curvSol (x.1, s)) 1 x.2).deriv

private lemma hyperbolicOp_curvGamma₁_eq (x : ℝ × ℝ) :
    hyperbolicOp curvA curvB curvC curvGamma₁ x = 4 := by
  rw [hyperbolicOp_apply, partialX₁X₁_apply, ← partialX₁_apply, partialX₁X₂_apply,
    ← partialX₁_apply, partialX₂X₂_apply, ← partialX₂_apply, partialX₁_curvGamma₁_eq,
    partialX₂_curvGamma₁_eq, partialX₁_const, partialX₁_const_mul, partialX₁_snd,
    partialX₂_const_mul, partialX₂_snd, curvC_apply]
  ring

private lemma hyperbolicOp_curvGamma₂_eq (x : ℝ × ℝ) :
    hyperbolicOp curvA curvB curvC curvGamma₂ x = 4 := by
  rw [hyperbolicOp_apply, partialX₁X₁_apply, ← partialX₁_apply, partialX₁X₂_apply,
    ← partialX₁_apply, partialX₂X₂_apply, ← partialX₂_apply, partialX₁_curvGamma₂_eq,
    partialX₂_curvGamma₂_eq, partialX₁_const]
  have h12 : partialX₁ (fun y : ℝ × ℝ ↦ 2 * y.2 + 1) x = 0 := by
    rw [partialX₁_add ((differentiableAt_snd.const_mul 2)) (differentiableAt_const 1),
      partialX₁_const_mul, partialX₁_snd, partialX₁_const]
    ring
  have h22 : partialX₂ (fun y : ℝ × ℝ ↦ 2 * y.2 + 1) x = 2 := by
    rw [partialX₂_add ((differentiableAt_snd.const_mul 2)) (differentiableAt_const 1),
      partialX₂_const_mul, partialX₂_snd, partialX₂_const]
    ring
  rw [h12, h22, curvC_apply]
  ring

private lemma hyperbolicOp_curvSol_eq (x : ℝ × ℝ) :
    hyperbolicOp curvA curvB curvC curvSol x = 4 * (2 * x.2) * (2 * x.2 + 1) := by
  rw [hyperbolicOp_apply, partialX₁X₁_apply, ← partialX₁_apply, partialX₁X₂_apply,
    ← partialX₁_apply, partialX₂X₂_apply, ← partialX₂_apply, partialX₁_curvSol_eq,
    partialX₂_curvSol_eq, partialX₁_const_mul, partialX₁_fst, partialX₁_const, partialX₂_const,
    curvA_apply]
  ring

/-- Joint non-vacuity witness for the general curvilinear characteristic parallelogram theory with
variable coefficients `a, b`, genuinely curved characteristics `γ₁, γ₂` satisfying `A γ₁ = 4 ≠ 0`
and `A γ₂ = 4 ≠ 0`, nonlinear right-hand side depending on `∂_{x₁} u`, and direct invocations of
the characteristic integral representation and curvilinear parallelogram identity on
`[0, 1] × [0, 1]`. -/
theorem curvilinear_witness_nonvacuous :
    IsHyperbolicOn curvA curvB curvC univ ∧
    IsCharacteristicOn curvA curvB curvC curvGamma₁ univ ∧
    IsCharacteristicOn curvA curvB curvC curvGamma₂ univ ∧
    IsCharDiffeoOn curvGamma₁ curvGamma₂ curvGammaInv univ univ ∧
    (∀ x : ℝ × ℝ,
      hyperbolicOp curvA curvB curvC curvGamma₁ x = 4 ∧
      hyperbolicOp curvA curvB curvC curvGamma₁ x ≠ 0 ∧
      hyperbolicOp curvA curvB curvC curvGamma₂ x = 4 ∧
      hyperbolicOp curvA curvB curvC curvGamma₂ x ≠ 0) ∧
    IsSemilinearSolution curvA curvB curvC curvRhs curvSol univ ∧
    (ContDiffOn ℝ 2 curvA univ ∧ ContDiffOn ℝ 2 curvB univ ∧ ContDiffOn ℝ 2 curvC univ ∧
      ContDiffOn ℝ 1 curvRhs (univ ×ˢ univ) ∧ ContDiffOn ℝ 2 curvSol univ) ∧
    (∃ g₁ g₂ : ℝ → ℝ, ContDiffOn ℝ 2 g₁ (Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ 2 g₂ (Icc (0 : ℝ) 1) ∧
      ∀ x ∈ charParallelogram curvGamma₁ curvGamma₂ 0 1 0 1 ∩ univ,
        curvSol x = g₁ (curvGamma₁ x) + g₂ (curvGamma₂ x) +
          ∫ z₁ in (0 : ℝ)..curvGamma₁ x, ∫ z₂ in (0 : ℝ)..curvGamma₂ x,
            kernelKTilde curvA curvB curvC curvRhs curvGamma₁ curvGamma₂ curvGammaInv (z₁, z₂)
              (curvSol (curvGammaInv (z₁, z₂)))
              (partialX₁ curvSol (curvGammaInv (z₁, z₂)))
              (partialX₂ curvSol (curvGammaInv (z₁, z₂)))) ∧
    (curvSol (curvGammaInv (0, 0)) - curvSol (curvGammaInv (0, 1)) +
        curvSol (curvGammaInv (1, 1)) - curvSol (curvGammaInv (1, 0)) =
      ∫ z₁ in (0 : ℝ)..1, ∫ z₂ in (0 : ℝ)..1,
        kernelKTilde curvA curvB curvC curvRhs curvGamma₁ curvGamma₂ curvGammaInv (z₁, z₂)
          (curvSol (curvGammaInv (z₁, z₂)))
          (partialX₁ curvSol (curvGammaInv (z₁, z₂)))
          (partialX₂ curvSol (curvGammaInv (z₁, z₂)))) := by
  have hhyp : IsHyperbolicOn curvA curvB curvC univ :=
    (isHyperbolicOn_iff ..).mpr fun x _ ↦ by
      simp only [curvA_apply, curvB_apply, curvC_apply]; nlinarith
  have h₁ : IsCharacteristicOn curvA curvB curvC curvGamma₁ univ :=
    (isCharacteristicOn_iff ..).mpr fun x _ ↦ by
      rw [curvA_apply, curvB_apply, curvC_apply, partialX₁_curvGamma₁_eq, partialX₂_curvGamma₁_eq]
      ring
  have h₂ : IsCharacteristicOn curvA curvB curvC curvGamma₂ univ :=
    (isCharacteristicOn_iff ..).mpr fun x _ ↦ by
      rw [curvA_apply, curvB_apply, curvC_apply, partialX₁_curvGamma₂_eq, partialX₂_curvGamma₂_eq]
      ring
  have hd : IsCharDiffeoOn curvGamma₁ curvGamma₂ curvGammaInv univ univ :=
    (isCharDiffeoOn_iff ..).mpr
      ⟨isOpen_univ, isOpen_univ, (contDiff_curvGamma₁.prodMk contDiff_curvGamma₂).contDiffOn,
        contDiff_curvGammaInv.contDiffOn, mapsTo_univ _ _, mapsTo_univ _ _,
        fun x _ ↦ by
          simp only [curvGammaInv_apply, curvGamma₁_apply, curvGamma₂_apply]; ext <;> ring,
        fun y _ ↦ by
          simp only [curvGamma₁_apply, curvGamma₂_apply, curvGammaInv_apply]; ext <;> ring⟩
  have hop : ∀ x : ℝ × ℝ,
      hyperbolicOp curvA curvB curvC curvGamma₁ x = 4 ∧
      hyperbolicOp curvA curvB curvC curvGamma₁ x ≠ 0 ∧
      hyperbolicOp curvA curvB curvC curvGamma₂ x = 4 ∧
      hyperbolicOp curvA curvB curvC curvGamma₂ x ≠ 0 := fun x ↦ by
    refine ⟨hyperbolicOp_curvGamma₁_eq x, ?_, hyperbolicOp_curvGamma₂_eq x, ?_⟩
    · rw [hyperbolicOp_curvGamma₁_eq]; norm_num
    · rw [hyperbolicOp_curvGamma₂_eq]; norm_num
  have hsol : IsSemilinearSolution curvA curvB curvC curvRhs curvSol univ :=
    (isSemilinearSolution_iff ..).mpr fun x _ ↦ by
      rw [hyperbolicOp_curvSol_eq, curvRhs_apply, partialX₁_curvSol_eq]; ring
  have ha : ContDiffOn ℝ 2 curvA univ := contDiff_curvA.contDiffOn
  have hb : ContDiffOn ℝ 2 curvB univ := contDiff_curvB.contDiffOn
  have hc : ContDiffOn ℝ 2 curvC univ := contDiff_curvC.contDiffOn
  have hf : ContDiffOn ℝ 1 curvRhs (univ ×ˢ univ) := contDiff_curvRhs.contDiffOn
  have hu : ContDiffOn ℝ 2 curvSol univ := contDiff_curvSol.contDiffOn
  have hsol_sub : IsSemilinearSolution curvA curvB curvC curvRhs curvSol
      (charParallelogram curvGamma₁ curvGamma₂ 0 1 0 1 ∩ univ) :=
    (isSemilinearSolution_iff ..).mpr fun x hx ↦
      (isSemilinearSolution_iff ..).mp hsol x hx.2
  have hlem := (lemma_3_1 (zero_lt_one' ℝ) (zero_lt_one' ℝ)
    (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    hhyp h₁ h₂ hd (subset_univ _) ha hb hc hf hu).mp hsol_sub
  have hthm := theorem_4_1 zero_le_one zero_le_one hhyp h₁ h₂ hd ha hb hc hf hu hsol
    (subset_univ _)
  exact ⟨hhyp, h₁, h₂, hd, hop, hsol, ⟨ha, hb, hc, hf, hu⟩, hlem, hthm⟩

/-- Evaluating the curvilinear parallelogram identity on `[0, 2] × [0, 1]` yields the nonzero
integral value `-4`. -/
theorem curvilinear_witness_nonzero_integral :
    (∫ z₁ in (0 : ℝ)..2, ∫ z₂ in (0 : ℝ)..1,
      kernelKTilde curvA curvB curvC curvRhs curvGamma₁ curvGamma₂ curvGammaInv (z₁, z₂)
        (curvSol (curvGammaInv (z₁, z₂)))
        (partialX₁ curvSol (curvGammaInv (z₁, z₂)))
        (partialX₂ curvSol (curvGammaInv (z₁, z₂)))) = -4 := by
  obtain ⟨hhyp, h₁, h₂, hd, _, hsol, ⟨ha, hb, hc, hf, hu⟩, _, _⟩ :=
    curvilinear_witness_nonvacuous
  have hthm := theorem_4_1 (l₁ := 0) (l₂ := 2) (r₁ := 0) (r₂ := 1)
    (by norm_num) zero_le_one hhyp h₁ h₂ hd ha hb hc hf hu hsol (subset_univ _)
  rw [← hthm]
  simp only [curvSol_apply, curvGammaInv_apply]
  norm_num

end CurvilinearWitness

/-! ### Part 2: Joint non-vacuity witnesses for Section 5 theorems -/

section Section5Witnesses

private lemma contDiff_sqSum : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

private lemma partialX₁_sqSum_eq :
    partialX₁ (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) = fun x ↦ 2 * x.1 := by
  ext x
  rw [partialX₁_eq_deriv (contDiff_sqSum.differentiable (by norm_num) x)]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + x.2 ^ 2) (2 * x.1) x.1 := by
    simpa [sq] using
      (((hasDerivAt_id' x.1).fun_mul (hasDerivAt_id' x.1)).add_const (x.2 ^ 2)).congr_deriv
        (by ring)
  exact hd.deriv

private lemma partialX₂_sqSum_eq :
    partialX₂ (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) = fun x ↦ 2 * x.2 := by
  ext x
  rw [partialX₂_eq_deriv (contDiff_sqSum.differentiable (by norm_num) x)]
  have hd : HasDerivAt (fun s : ℝ ↦ x.1 ^ 2 + s ^ 2) (2 * x.2) x.2 := by
    simpa [sq] using
      (((hasDerivAt_id' x.2).fun_mul (hasDerivAt_id' x.2)).const_add (x.1 ^ 2)).congr_deriv
        (by ring)
  exact hd.deriv

private lemma partialX₁X₁_sqSum_eq (x : ℝ × ℝ) :
    partialX₁X₁ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x = 2 := by
  rw [partialX₁X₁_apply, ← partialX₁_apply, partialX₁_sqSum_eq, partialX₁_const_mul,
    partialX₁_fst, mul_one]

private lemma partialX₂X₂_sqSum_eq (x : ℝ × ℝ) :
    partialX₂X₂ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x = 2 := by
  rw [partialX₂X₂_apply, ← partialX₂_apply, partialX₂_sqSum_eq, partialX₂_const_mul,
    partialX₂_snd, mul_one]

/-- Joint non-vacuity witness for the wave-equation parallelogram identity (`a = 1`,
`u(x₁, x₂) = x₁² + x₂²`). -/
theorem wave_parallelogram_nonvacuous :
    ContDiffOn ℝ 2 (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) univ ∧
    (∀ x : ℝ × ℝ,
      partialX₁X₁ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x -
        (1 : ℝ) ^ 2 * partialX₂X₂ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x = 0) ∧
    (∀ l₁ l₂ r₁ r₂ : ℝ, l₁ ≤ l₂ → r₁ ≤ r₂ →
      ((fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) ((r₁ - l₁) / (2 * 1), (l₁ + r₁) / 2) -
        (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) ((r₂ - l₁) / (2 * 1), (l₁ + r₂) / 2) +
        (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) ((r₂ - l₂) / (2 * 1), (l₂ + r₂) / 2) -
        (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) ((r₁ - l₂) / (2 * 1), (l₂ + r₁) / 2) = 0)) := by
  have hu : ContDiffOn ℝ 2 (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) univ := contDiff_sqSum.contDiffOn
  have hpde : ∀ x ∈ (univ : Set (ℝ × ℝ)),
      partialX₁X₁ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x -
        (1 : ℝ) ^ 2 * partialX₂X₂ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x = 0 := fun x _ ↦ by
    rw [partialX₁X₁_sqSum_eq, partialX₂X₂_sqSum_eq]; norm_num
  refine ⟨hu, fun x ↦ hpde x (mem_univ x), fun l₁ l₂ r₁ r₂ hl hr ↦ ?_⟩
  exact wave_parallelogram_identity zero_lt_one isOpen_univ hu hpde hl hr (subset_univ _)

/-- Joint non-vacuity witness for classical `C²` Goursat solvability of the 1D wave equation
(`a = 1`, `f = 2`, `φ₁(t) = φ₂(t) = t²`). -/
theorem waveGoursat_nonvacuous :
    ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (2 : ℝ)) (goursatCone 1) ∧
    ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ici 0) ∧
    ContDiffOn ℝ 2
      (waveGoursatSol 1 (fun _ ↦ (2 : ℝ)) (fun t ↦ t ^ 2) (fun t ↦ t ^ 2))
      (goursatCone 1) ∧
    (∀ x ∈ openGoursatCone 1,
      partialX₁X₁ (waveGoursatSol 1 (fun _ ↦ (2 : ℝ)) (fun t ↦ t ^ 2) (fun t ↦ t ^ 2)) x -
        (1 : ℝ) ^ 2 *
          partialX₂X₂ (waveGoursatSol 1 (fun _ ↦ (2 : ℝ)) (fun t ↦ t ^ 2) (fun t ↦ t ^ 2)) x =
        2) ∧
    (∀ x₁ ≥ 0,
      waveGoursatSol 1 (fun _ ↦ (2 : ℝ)) (fun t ↦ t ^ 2) (fun t ↦ t ^ 2) (x₁, 1 * x₁) =
          x₁ ^ 2 ∧
        waveGoursatSol 1 (fun _ ↦ (2 : ℝ)) (fun t ↦ t ^ 2) (fun t ↦ t ^ 2) (x₁, -1 * x₁) =
          x₁ ^ 2) := by
  have hf : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (2 : ℝ)) (goursatCone 1) := contDiffOn_const
  have hφ : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ici 0) := (contDiff_id.pow 2).contDiffOn
  obtain ⟨hc2, hpde, hbc⟩ := waveGoursat_classical_solution zero_lt_one hf hφ hφ rfl
  exact ⟨hf, hφ, hc2, hpde, hbc⟩

/-- Joint non-vacuity witness for the first mixed problem matching conditions and representation
(`a = 1`, `f = 0`, `φ(t) = t²`, `ψ = 0`, `μ(t) = t²`, realized by `u(x₁, x₂) = x₁² + x₂²`). -/
theorem waveMixed_matching_nonvacuous :
    IsWaveMixedMatching 1 (fun _ ↦ (0 : ℝ)) (fun t ↦ t ^ 2) (fun _ ↦ (0 : ℝ)) (fun t ↦ t ^ 2) ∧
    ∀ x ∈ firstQuad,
      x.1 ^ 2 + x.2 ^ 2 =
        waveMixedSol 1 (fun _ ↦ (0 : ℝ)) (fun t ↦ t ^ 2) (fun _ ↦ (0 : ℝ)) (fun t ↦ t ^ 2) x := by
  let u : ℝ × ℝ → ℝ := fun x ↦ x.1 ^ 2 + x.2 ^ 2
  have hu : ContDiffOn ℝ 2 u firstQuad := contDiff_sqSum.contDiffOn
  have hpde : ∀ x ∈ openFirstQuad, partialX₁X₁ u x - (1 : ℝ) ^ 2 * partialX₂X₂ u x = 0 :=
    fun x _ ↦ by rw [partialX₁X₁_sqSum_eq, partialX₂X₂_sqSum_eq]; norm_num
  have hφ : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ici 0) := (contDiff_id.pow 2).contDiffOn
  have hψ : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) := contDiffOn_const
  have hμ : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ici 0) := (contDiff_id.pow 2).contDiffOn
  have hbc_φ : ∀ x₂ > (0 : ℝ), u (0, x₂) = x₂ ^ 2 := fun x₂ _ ↦ by simp [u]
  have hbc_ψ : ∀ x₂ > (0 : ℝ), fderivWithin ℝ u firstQuad (0, x₂) (1, 0) = 0 := fun x₂ hx₂ ↦ by
    have hmem : (0, x₂) ∈ firstQuad := (mem_firstQuad_iff (0, x₂)).mpr ⟨le_rfl, hx₂.le⟩
    have hd : HasFDerivAt u (0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * x₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, x₂) := by
      have hf1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 ^ 2)
          ((2 * (0 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x₂) := by
        simpa [sq] using ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0, x₂))).fun_mul
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (0, x₂)))).congr_fderiv (by ext <;> simp)
      have hf2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2 ^ 2)
          ((2 * x₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, x₂) := by
        simpa [sq] using ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0, x₂))).fun_mul
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (0, x₂)))).congr_fderiv (by ext <;> simp [two_mul])
      simpa [u] using hf1.fun_add hf2
    rw [(hd.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_firstQuad (0, x₂) hmem)]
    simp
  have hbc_μ : ∀ x₁ > (0 : ℝ), u (x₁, 0) = x₁ ^ 2 := fun x₁ _ ↦ by simp [u]
  have hmatch := waveMixed_matching_necessary (a := 1) (f := fun _ ↦ 0) (φ := fun t ↦ t ^ 2)
    (ψ := fun _ ↦ 0) (μ := fun t ↦ t ^ 2) zero_lt_one continuousOn_const hφ hψ hμ hu hpde
    hbc_φ hbc_ψ hbc_μ
  have hrep := waveMixed_representation (a := 1) (f := fun _ ↦ 0) (φ := fun t ↦ t ^ 2)
    (ψ := fun _ ↦ 0) (μ := fun t ↦ t ^ 2) zero_lt_one continuousOn_const hφ.continuousOn
    hψ.continuousOn hμ.continuousOn hu hpde hbc_φ hbc_ψ hbc_μ
  exact ⟨hmatch, hrep⟩

/-- Joint non-vacuity witness for global `C²` existence and uniqueness of the nonlinear second
Darboux problem (`λ = 1`, `α = 1/2`, `β = 2`, `L₁ = L₂ = 1`, `f = 1`,
`g((x, z)) = z / (1 + z²)`). -/
theorem darbouxNonlinear_nonvacuous :
    ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (darbouxCone (1 / 2) 2) ∧
    ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ p.2 / (1 + p.2 ^ 2))
      (darbouxCone (1 / 2) 2 ×ˢ univ) ∧
    (∀ x ∈ darbouxCone (1 / 2) 2, ∀ z : ℝ, |z / (1 + z ^ 2)| ≤ 1 + 1 * |z|) ∧
    ∃ u : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 u (darbouxCone (1 / 2) 2) ∧
      IsDarbouxNonlinearSol 1 (1 / 2) 2 (fun _ ↦ 1) (fun p ↦ p.2 / (1 + p.2 ^ 2)) u ∧
      (∀ p ∈ darbouxCone (1 / 2) 2,
        u p = darbouxOperator (fun z ↦ 1 - 1 * (u z / (1 + u z ^ 2))) (1 / 2) 2 p) ∧
      (∀ x ∈ openDarbouxCone (1 / 2) 2,
        partialX₁X₂ u x + 1 * (u x / (1 + u x ^ 2)) = 1) ∧
      (∀ x₁ ≥ 0, u (x₁, (1 / 2 : ℝ) * x₁) = 0 ∧ u (x₁, (2 : ℝ) * x₁) = 0) := by
  have hf : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (darbouxCone (1 / 2) 2) := contDiffOn_const
  have hg : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ p.2 / (1 + p.2 ^ 2))
      (darbouxCone (1 / 2) 2 ×ˢ univ) :=
    (contDiff_snd.div (contDiff_const.add (contDiff_snd.pow 2)) fun p ↦ by positivity).contDiffOn
  have hg_bd : ∀ x ∈ darbouxCone (1 / 2) 2, ∀ z : ℝ, |z / (1 + z ^ 2)| ≤ 1 + 1 * |z| :=
    fun _ _ z ↦ by
      have hpos : (0 : ℝ) < 1 + z ^ 2 := by positivity
      have h1 : (1 : ℝ) ≤ 1 + z ^ 2 := by linarith [sq_nonneg z]
      rw [abs_div, abs_of_pos hpos]
      have hdiv : |z| / (1 + z ^ 2) ≤ |z| := div_le_self (abs_nonneg z) h1
      linarith
  obtain ⟨u, hc2, hsol, hint, hpde, hbc, _⟩ := darbouxNonlinear_exists_c2_solution
    (lam := 1) (α := 1 / 2) (β := 2) (L₁ := 1) (L₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) zero_le_one zero_le_one hf hg hg_bd
  exact ⟨hf, hg, hg_bd, u, hc2, hsol, hint, hpde, hbc⟩

/-- Joint non-vacuity witness for global `C²` existence and uniqueness of the linear Goursat
problem (`x₁₀ = 1`, `x₂₀ = 2`, `a = b = 0`, `c = f = 1`, `φ(x₂) = x₂ - 2`, `ψ(x₁) = x₁ - 1`). -/
theorem goursatLinear_nonvacuous :
    ContDiffOn ℝ 2 (fun x₂ : ℝ ↦ x₂ - 2) (Ici (2 : ℝ)) ∧
    ContDiffOn ℝ 2 (fun x₁ : ℝ ↦ x₁ - 1) (Ici (1 : ℝ)) ∧
    ∃ u : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 u (goursatQuad 1 2) ∧
      SatisfiesGoursatIntEq (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun x₂ ↦ x₂ - 2) (fun x₁ ↦ x₁ - 1) 1 2 u ∧
      IsGoursatClassicalSol (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun x₂ ↦ x₂ - 2) (fun x₁ ↦ x₁ - 1) 1 2 u ∧
      (∀ x ∈ openGoursatQuad 1 2,
        partialX₁X₂ u x + 0 * partialX₁ u x + 0 * partialX₂ u x + 1 * u x = 1) ∧
      (∀ x₂, 2 ≤ x₂ → u (1, x₂) = x₂ - 2) ∧ (∀ x₁, 1 ≤ x₁ → u (x₁, 2) = x₁ - 1) := by
  have hφ : ContDiffOn ℝ 2 (fun x₂ : ℝ ↦ x₂ - 2) (Ici (2 : ℝ)) :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have hψ : ContDiffOn ℝ 2 (fun x₁ : ℝ ↦ x₁ - 1) (Ici (1 : ℝ)) :=
    (contDiff_id.sub contDiff_const).contDiffOn
  obtain ⟨u, hc2, hint, hsol, hpde, hbc1, hbc2, _⟩ := goursatLinear_exists_c2_solution
    (a := fun _ ↦ 0) (b := fun _ ↦ 0) (c := fun _ ↦ 1) (f := fun _ ↦ 1)
    (x₁₀ := 1) (x₂₀ := 2)
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const hφ hψ (by norm_num)
  exact ⟨hφ, hψ, u, hc2, hint, hsol, hpde, hbc1, hbc2⟩

end Section5Witnesses

/-! ### Part 3: Counterexamples for literal printed typos in `char_pal_gen.tex` -/

section ErrataCounterexamples

/-- Counterexample for the literal corner term `ψ(x₂₀)` in the linear Goursat integral formula:
with `x₁₀ = 1`, `x₂₀ = 2`, `a = b = c = f = 0`, `φ(x₂) = 0`, and `ψ(x₁) = x₁ - 1`
(`φ(2) = ψ(1) = 0`), the classical solution `u(x₁, x₂) = x₁ - 1` solves the PDE and the
repaired integral equation, whereas at `(3, 3)` the literal formula with corner term `ψ(2)`
evaluates to `φ(3) + ψ(3) - ψ(2) + 0 = 1 ≠ 2 = u(3, 3)`. -/
theorem erratum_eq_5_10_corner_counterexample :
    let φ : ℝ → ℝ := fun _ ↦ 0
    let ψ : ℝ → ℝ := fun x₁ ↦ x₁ - 1
    let u : ℝ × ℝ → ℝ := fun x ↦ x.1 - 1
    φ 2 = ψ 1 ∧
    ContDiffOn ℝ 2 u (goursatQuad 1 2) ∧
    IsGoursatClassicalSol (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ ψ 1 2 u ∧
    SatisfiesGoursatIntEq (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ ψ 1 2 u ∧
    (3, 3) ∈ goursatQuad 1 2 ∧
    u (3, 3) = 2 ∧
    (φ 3 + ψ 3 - ψ 2 +
      ∫ y₁ in (1 : ℝ)..3, ∫ y₂ in (2 : ℝ)..3,
        ((0 : ℝ) - 0 * partialX₁ u (y₁, y₂) - 0 * partialX₂ u (y₁, y₂) - 0 * u (y₁, y₂))) = 1 ∧
    u (3, 3) ≠ φ 3 + ψ 3 - ψ 2 +
      ∫ y₁ in (1 : ℝ)..3, ∫ y₂ in (2 : ℝ)..3,
        ((0 : ℝ) - 0 * partialX₁ u (y₁, y₂) - 0 * partialX₂ u (y₁, y₂) - 0 * u (y₁, y₂)) := by
  intro φ ψ u
  have hu_cd : ContDiff ℝ 2 u := contDiff_fst.sub contDiff_const
  have hp2 : ∀ x : ℝ × ℝ, partialX₂ u x = 0 := fun x ↦ by
    rw [partialX₂_eq_deriv (hu_cd.differentiable (by norm_num) x)]
    exact (hasDerivAt_const x.2 (x.1 - 1)).deriv
  have hsol : IsGoursatClassicalSol (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      φ ψ 1 2 u := by
    rw [isGoursatClassicalSol_iff]
    refine ⟨(hu_cd.of_le (by norm_num)).contDiffOn, fun x _ ↦ ?_,
      fun x₂ _ ↦ by simp [u, φ], fun x₁ _ ↦ by simp [u, ψ]⟩
    have heq : (fun t : ℝ ↦ partialX₂ u (t, x.2)) = fun _ ↦ (0 : ℝ) := funext fun t ↦ hp2 (t, x.2)
    rw [heq]
    simpa using hasDerivAt_const x.1 (0 : ℝ)
  have hint : SatisfiesGoursatIntEq (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      φ ψ 1 2 u := by
    rw [satisfiesGoursatIntEq_iff]; intro x _; simp [u, φ, ψ]
  refine ⟨by norm_num [φ, ψ], hu_cd.contDiffOn, hsol, hint,
    (mem_goursatQuad_iff 1 2 (3, 3)).mpr ⟨by norm_num, by norm_num⟩,
    by norm_num [u], ?_, ?_⟩
  · simp only [zero_mul, sub_zero, intervalIntegral.integral_zero, add_zero]
    norm_num [φ, ψ]
  · simp only [zero_mul, sub_zero, intervalIntegral.integral_zero, add_zero]
    norm_num [u, φ, ψ]

/-- Counterexample for the literal printed second boundary condition `φ₁(x₂)` along `x₂ = -a x₁` in
the wave Goursat problem: with `a = 1`, `f = 0`, `φ₁(t) = t`, `φ₂ = 0` (`φ₁(0) = φ₂(0) = 0`), the
representation solution `u = waveGoursatSol 1 0 φ₁ φ₂` solves the PDE and intended boundary
conditions on `goursatCone 1`, yet at `(1, -1)` we have `u(1, -1) = 0 ≠ -1 = φ₁(-1)`. -/
theorem erratum_eq_5_2_boundary_counterexample :
    let φ₁ : ℝ → ℝ := fun t ↦ t
    let φ₂ : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ × ℝ → ℝ := waveGoursatSol 1 (fun _ ↦ 0) φ₁ φ₂
    φ₁ 0 = φ₂ 0 ∧
    ContDiffOn ℝ 2 u (goursatCone 1) ∧
    (∀ x ∈ openGoursatCone 1, partialX₁X₁ u x - (1 : ℝ) ^ 2 * partialX₂X₂ u x = 0) ∧
    (∀ x₁ ≥ 0, u (x₁, 1 * x₁) = φ₁ x₁ ∧ u (x₁, -1 * x₁) = φ₂ x₁) ∧
    (1, -1) ∈ goursatCone 1 ∧
    u (1, -1 * 1) = 0 ∧ φ₁ (-1 * 1) = -1 ∧ u (1, -1 * 1) ≠ φ₁ (-1 * 1) := by
  intro φ₁ φ₂ u
  obtain ⟨hc2, hpde, hbc⟩ := waveGoursat_classical_solution (a := 1) (f := fun _ ↦ 0)
    (φ₁ := φ₁) (φ₂ := φ₂) zero_lt_one contDiffOn_const contDiff_id.contDiffOn contDiffOn_const rfl
  have hu_at : u (1, -1 * 1) = 0 := (hbc 1 zero_le_one).2
  refine ⟨rfl, hc2, hpde, hbc, (mem_goursatCone_iff 1 (1, -1)).mpr (by norm_num), hu_at,
    by norm_num [φ₁], ?_⟩
  rw [hu_at]
  norm_num [φ₁]

/-- Counterexample for the literal printed boundary condition `u(0, x₂) = φ(x₁)` (`x₁ > 0`) in the
first mixed problem: with `φ(t) = t`, no function `u` can satisfy
`∀ x₁ > 0, ∀ x₂ > 0, u (0, x₂) = φ x₁`, evaluating at `x₁ = 0` gives `u (0, 2) = 0 ≠ 2 = φ 2`, and
the matching explicit mixed-problem solution `waveMixedSol 1 0 φ 0 0` satisfies
`u (0, 1) = 1` and `u (0, 2) = 2 ≠ φ 0`. -/
theorem erratum_eq_5_3_boundary_counterexample :
    let φ : ℝ → ℝ := fun t ↦ t
    let u : ℝ × ℝ → ℝ := waveMixedSol 1 (fun _ ↦ 0) φ (fun _ ↦ 0) (fun _ ↦ 0)
    (¬ ∃ v : ℝ × ℝ → ℝ, ∀ x₁ > (0 : ℝ), ∀ x₂ > (0 : ℝ), v (0, x₂) = φ x₁) ∧
    (∀ v : ℝ × ℝ → ℝ, (∀ x₂ > (0 : ℝ), v (0, x₂) = φ 0) → v (0, 2) = 0 ∧ v (0, 2) ≠ φ 2) ∧
    IsWaveMixedMatching 1 (fun _ ↦ 0) φ (fun _ ↦ 0) (fun _ ↦ 0) ∧
    u (0, 1) = 1 ∧ u (0, 2) = 2 ∧ u (0, 2) ≠ φ 0 := by
  intro φ u
  have hno : ¬ ∃ v : ℝ × ℝ → ℝ, ∀ x₁ > (0 : ℝ), ∀ x₂ > (0 : ℝ), v (0, x₂) = φ x₁ := by
    rintro ⟨v, hv⟩
    have h1 := hv 1 one_pos 1 one_pos
    have h2 := hv 2 (by norm_num) 1 one_pos
    dsimp only [φ] at h1 h2
    linarith
  have heval0 : ∀ v : ℝ × ℝ → ℝ, (∀ x₂ > (0 : ℝ), v (0, x₂) = φ 0) →
      v (0, 2) = 0 ∧ v (0, 2) ≠ φ 2 := fun v hv ↦ by
    have h := hv 2 (by norm_num)
    dsimp only [φ] at h ⊢
    exact ⟨h, by linarith⟩
  have hmatch : IsWaveMixedMatching 1 (fun _ ↦ 0) φ (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isWaveMixedMatching_iff]
    have hμ0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) 0 = 0 := by simp
    have hμ00 : derivWithin (derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0)) (Ici 0) 0 = 0 := by simp
    have hφ' : EqOn (derivWithin φ (Ici 0)) (fun _ ↦ (1 : ℝ)) (Ici 0) := fun t ht ↦
      ((hasDerivAt_id' t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hφ00 : derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 = 0 := by
      rw [derivWithin_congr hφ' (hφ' le_rfl)]; simp
    refine ⟨rfl, hμ0, ?_⟩
    rw [hμ00, hφ00]; norm_num
  have hu1 : u (0, 1) = 1 := by simp [u, φ, waveMixedSol_apply, waveMixedUpperSol_apply]
  have hu2 : u (0, 2) = 2 := by simp [u, φ, waveMixedSol_apply, waveMixedUpperSol_apply]
  exact ⟨hno, heval0, hmatch, hu1, hu2, by rw [hu2]; norm_num [φ]⟩

end ErrataCounterexamples

end Papers.arxiv_2204_09408

end

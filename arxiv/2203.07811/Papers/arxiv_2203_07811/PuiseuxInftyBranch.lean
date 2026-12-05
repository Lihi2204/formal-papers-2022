module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Ran, Michal Wojtylak, "Global
   properties of eigenvalues of parametric rank one perturbations for unstructured and
   structured matrices II", arXiv:2203.07811, https://arxiv.org/abs/2203.07811. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07811.Preliminaries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.LocalNormalForm

/-!
# Puiseux Coefficients and Uniformizing Branch at Infinity

This module defines the Puiseux expansion coefficients $c_{-1}, c_0, c_1$ at $\tau = \infty$ for
parametric rank-one perturbations $B(\tau) = A + \tau u v^*$ when $\kappa < \deg(m_A)$ satisfies
$v^* u = \dots = v^* A^{\kappa - 1} u = 0$ and $v^* A^\kappa u \neq 0$, and constructs the local
holomorphic uniformizing coordinate $g(w)$ near $w = 0$ inverting $Q(g(w)^{-1}) = w^{\kappa + 1}$.

## Main declarations

- `Papers.arxiv_2203_07811.puiseuxInftyCoeffNegOne`,
  `Papers.arxiv_2203_07811.puiseuxInftyCoeffZero`,
  `Papers.arxiv_2203_07811.puiseuxInftyCoeffOneWith`,
  `Papers.arxiv_2203_07811.puiseuxInftyCoeffOne`:
  explicit Puiseux expansion coefficients $c_{-1}, c_0, c_1$ at $\tau = \infty$ and their basic
  identities.
- `Papers.arxiv_2203_07811.exists_puiseux_branch_at_infty`:
  local analytic uniformizing coordinate $g(w)$ near $w = 0$ with
  $g(w)^{-1} \in \sigma(B(w^{-(\kappa+1)}))$ and three-term Laurent/Puiseux expansion.

## Source correspondence

Corresponds to the local inversion and Puiseux coefficient computation at $\tau = \infty$ in the
proof of Theorem 1(iii) in Section 2 of
`Erratum_2021_12_13_arXiv_version.tex` (arXiv:2203.07811).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Polynomial Filter Metric Topology
open scoped Matrix NNReal Real

namespace Papers.arxiv_2203_07811

section Coefficients

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Leading Puiseux coefficient `c_{-1} = (v* A^κ u)^{1/(κ+1)}` at `τ = ∞`. -/
noncomputable def puiseuxInftyCoeffNegOne (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ) : ℂ :=
  (dotProduct (star v) ((A ^ κ) *ᵥ u)) ^ ((1 : ℂ) / (κ + 1 : ℂ))

/-- Defining formula for `puiseuxInftyCoeffNegOne`. -/
theorem puiseuxInftyCoeffNegOne_def (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ) :
    puiseuxInftyCoeffNegOne A u v κ =
      (dotProduct (star v) ((A ^ κ) *ᵥ u)) ^ ((1 : ℂ) / (κ + 1 : ℂ)) :=
  rfl

/-- Raising `puiseuxInftyCoeffNegOne A u v κ` to the `(κ + 1)`-st power recovers `v* A^κ u`. -/
theorem puiseuxInftyCoeffNegOne_pow (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ) :
    puiseuxInftyCoeffNegOne A u v κ ^ (κ + 1) = dotProduct (star v) ((A ^ κ) *ᵥ u) := by
  rw [puiseuxInftyCoeffNegOne_def]
  set M := dotProduct (star v) ((A ^ κ) *ᵥ u)
  have hne : (κ + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero κ
  rcases eq_or_ne M 0 with hM0 | hM
  · rw [hM0, Complex.zero_cpow (one_div_ne_zero hne), zero_pow (Nat.succ_ne_zero κ)]
  · rw [Complex.cpow_def_of_ne_zero hM, ← Complex.exp_nat_mul]
    have hexp : ((κ + 1 : ℕ) : ℂ) * (Complex.log M * (1 / (κ + 1 : ℂ))) = Complex.log M := by
      push_cast
      field_simp
    rw [hexp, Complex.exp_log hM]

/-- Nonvanishing of `puiseuxInftyCoeffNegOne` when `v* A^κ u ≠ 0`. -/
theorem puiseuxInftyCoeffNegOne_ne_zero (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0) :
    puiseuxInftyCoeffNegOne A u v κ ≠ 0 := by
  intro h0
  have hp := puiseuxInftyCoeffNegOne_pow A u v κ
  rw [h0, zero_pow (Nat.succ_ne_zero κ)] at hp
  exact hne hp.symm

/-- Constant-term Puiseux coefficient `c_0 = (1/(κ+1)) * (v* A^{κ+1} u / v* A^κ u)` at `τ = ∞`. -/
noncomputable def puiseuxInftyCoeffZero (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ) : ℂ :=
  (1 / (κ + 1 : ℂ)) *
    (dotProduct (star v) ((A ^ (κ + 1)) *ᵥ u) / dotProduct (star v) ((A ^ κ) *ᵥ u))

/-- Defining formula for `puiseuxInftyCoeffZero`. -/
theorem puiseuxInftyCoeffZero_def (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ) :
    puiseuxInftyCoeffZero A u v κ =
      (1 / (κ + 1 : ℂ)) *
        (dotProduct (star v) ((A ^ (κ + 1)) *ᵥ u) / dotProduct (star v) ((A ^ κ) *ᵥ u)) :=
  rfl

/-- Subleading Puiseux coefficient `c_1` parameterized by a chosen `(κ+1)`-st root `cNegOne` of
`v* A^κ u`. -/
noncomputable def puiseuxInftyCoeffOneWith (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (cNegOne : ℂ) : ℂ :=
  (1 / (κ + 1 : ℂ)) * (1 / (dotProduct (star v) ((A ^ κ) *ᵥ u) * cNegOne)) *
    (dotProduct (star v) ((A ^ (κ + 2)) *ᵥ u) -
      ((κ + 2 : ℂ) / (2 * (κ + 1 : ℂ))) *
        ((dotProduct (star v) ((A ^ (κ + 1)) *ᵥ u)) ^ 2 / dotProduct (star v) ((A ^ κ) *ᵥ u)))

/-- Defining formula for `puiseuxInftyCoeffOneWith`. -/
theorem puiseuxInftyCoeffOneWith_def (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (cNegOne : ℂ) :
    puiseuxInftyCoeffOneWith A u v κ cNegOne =
      (1 / (κ + 1 : ℂ)) * (1 / (dotProduct (star v) ((A ^ κ) *ᵥ u) * cNegOne)) *
        (dotProduct (star v) ((A ^ (κ + 2)) *ᵥ u) -
          ((κ + 2 : ℂ) / (2 * (κ + 1 : ℂ))) *
            ((dotProduct (star v) ((A ^ (κ + 1)) *ᵥ u)) ^ 2 /
              dotProduct (star v) ((A ^ κ) *ᵥ u))) :=
  rfl

/-- Subleading Puiseux coefficient `c_1` at `τ = ∞` using the principal root `c_{-1}`. -/
noncomputable def puiseuxInftyCoeffOne (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ) : ℂ :=
  puiseuxInftyCoeffOneWith A u v κ (puiseuxInftyCoeffNegOne A u v κ)

/-- Defining formula for `puiseuxInftyCoeffOne`. -/
theorem puiseuxInftyCoeffOne_def (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ) :
    puiseuxInftyCoeffOne A u v κ =
      puiseuxInftyCoeffOneWith A u v κ (puiseuxInftyCoeffNegOne A u v κ) :=
  rfl

/-- When `v* A^κ u ≠ 0`, `puiseuxInftyCoeffOne` agrees with the complex-power expression
`(v* A^κ u)^{1 + 1/(κ+1)}` in the denominator. -/
theorem puiseuxInftyCoeffOne_eq_cpow (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0) :
    puiseuxInftyCoeffOne A u v κ =
      (1 / (κ + 1 : ℂ)) *
        (1 / (dotProduct (star v) ((A ^ κ) *ᵥ u)) ^ (1 + (1 : ℂ) / (κ + 1 : ℂ))) *
        (dotProduct (star v) ((A ^ (κ + 2)) *ᵥ u) -
          ((κ + 2 : ℂ) / (2 * (κ + 1 : ℂ))) *
            ((dotProduct (star v) ((A ^ (κ + 1)) *ᵥ u)) ^ 2 /
              dotProduct (star v) ((A ^ κ) *ᵥ u))) := by
  rw [puiseuxInftyCoeffOne_def, puiseuxInftyCoeffOneWith_def, puiseuxInftyCoeffNegOne_def,
    Complex.cpow_add _ _ hne, Complex.cpow_one]

end Coefficients

section PuiseuxBranch

private lemma powerSeries_coeff_zero_mul (P Q : PowerSeries ℂ) :
    PowerSeries.coeff 0 (P * Q) = PowerSeries.coeff 0 P * PowerSeries.coeff 0 Q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma powerSeries_coeff_one_mul (P Q : PowerSeries ℂ) :
    PowerSeries.coeff 1 (P * Q) =
      PowerSeries.coeff 0 P * PowerSeries.coeff 1 Q +
        PowerSeries.coeff 1 P * PowerSeries.coeff 0 Q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private lemma powerSeries_coeff_two_mul (P Q : PowerSeries ℂ) :
    PowerSeries.coeff 2 (P * Q) =
      PowerSeries.coeff 0 P * PowerSeries.coeff 2 Q +
        (PowerSeries.coeff 1 P * PowerSeries.coeff 1 Q +
          PowerSeries.coeff 2 P * PowerSeries.coeff 0 Q) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma powerSeries_coeff_pow_zero (P : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff 0 (P ^ m) = PowerSeries.coeff 0 P ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, powerSeries_coeff_zero_mul, ih, pow_succ]

private lemma powerSeries_coeff_pow_one (P : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff 1 (P ^ (m + 1)) =
      ((m + 1 : ℕ) : ℂ) * PowerSeries.coeff 0 P ^ m * PowerSeries.coeff 1 P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ P (m + 1), powerSeries_coeff_one_mul, powerSeries_coeff_pow_zero, ih]
    push_cast
    ring

private lemma powerSeries_coeff_pow_two (P : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff 2 (P ^ (m + 2)) =
      ((m + 2 : ℕ) : ℂ) * PowerSeries.coeff 0 P ^ (m + 1) * PowerSeries.coeff 2 P +
        (((m + 2).choose 2 : ℕ) : ℂ) * PowerSeries.coeff 0 P ^ m * PowerSeries.coeff 1 P ^ 2 := by
  induction m with
  | zero =>
    rw [zero_add, zero_add, pow_two, powerSeries_coeff_two_mul, Nat.choose_self]
    push_cast
    ring
  | succ m ih =>
    rw [pow_succ P (m + 2), powerSeries_coeff_two_mul, powerSeries_coeff_pow_zero,
      powerSeries_coeff_pow_one, ih]
    have hchoose : ((m + 3).choose 2 : ℂ) = ((m + 2).choose 2 : ℂ) + (m + 2 : ℂ) := by
      have hnat : (m + 3).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 :=
        Nat.choose_succ_succ (m + 2) 1
      rw [hnat, Nat.choose_one_right]
      push_cast
      ring
    push_cast
    rw [hchoose]
    ring

private lemma taylorSeries_three_term_remainder {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      ∀ w : ℂ, f w =
        PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) +
        PowerSeries.coeff 1 (TauCeti.taylorSeries f 0) * w +
        PowerSeries.coeff 2 (TauCeti.taylorSeries f 0) * w ^ 2 + w ^ 3 * R w := by
  set a₀ := PowerSeries.coeff 0 (TauCeti.taylorSeries f 0)
  set a₁ := PowerSeries.coeff 1 (TauCeti.taylorSeries f 0)
  set a₂ := PowerSeries.coeff 2 (TauCeti.taylorSeries f 0)
  let poly : ℂ → ℂ := fun z ↦ a₀ + a₁ * z + a₂ * z ^ 2
  let fRem : ℂ → ℂ := fun z ↦ f z - poly z
  have hpoly_an : AnalyticAt ℂ poly 0 := by fun_prop
  have hfRem_an : AnalyticAt ℂ fRem 0 := hf.sub hpoly_an
  have hts_poly : TauCeti.taylorSeries poly 0 =
      PowerSeries.C a₀ + PowerSeries.C a₁ * PowerSeries.X +
        PowerSeries.C a₂ * PowerSeries.X ^ 2 := by
    have hid : TauCeti.taylorSeries (fun z : ℂ ↦ z) 0 = PowerSeries.X := by
      simpa using (TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ)))
    have h1 : TauCeti.taylorSeries (fun z : ℂ ↦ a₀ + a₁ * z) 0 =
        PowerSeries.C a₀ + PowerSeries.C a₁ * PowerSeries.X := by
      rw [show (fun z : ℂ ↦ a₀ + a₁ * z) = (fun _ ↦ a₀) + (fun _ ↦ a₁) * (fun z ↦ z) from rfl,
        TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul analyticAt_id),
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_mul analyticAt_const analyticAt_id,
        TauCeti.taylorSeries_const, hid]
    have hsq : AnalyticAt ℂ ((fun z : ℂ ↦ z) ^ 2) 0 := analyticAt_id.pow 2
    have h2 : TauCeti.taylorSeries (fun z : ℂ ↦ a₂ * z ^ 2) 0 =
        PowerSeries.C a₂ * PowerSeries.X ^ 2 := by
      rw [show (fun z : ℂ ↦ a₂ * z ^ 2) = (fun _ ↦ a₂) * ((fun z : ℂ ↦ z) ^ 2) from rfl,
        TauCeti.taylorSeries_mul analyticAt_const hsq, TauCeti.taylorSeries_const,
        TauCeti.taylorSeries_pow analyticAt_id 2, hid]
    have hadd_an : AnalyticAt ℂ (fun z : ℂ ↦ a₀ + a₁ * z) 0 := by fun_prop
    have hmul_an : AnalyticAt ℂ (fun z : ℂ ↦ a₂ * z ^ 2) 0 := by fun_prop
    rw [show poly = (fun z : ℂ ↦ a₀ + a₁ * z) + (fun z : ℂ ↦ a₂ * z ^ 2) from rfl,
      TauCeti.taylorSeries_add hadd_an hmul_an, h1, h2]
  have hts_rem : TauCeti.taylorSeries fRem 0 = TauCeti.taylorSeries f 0 -
      (PowerSeries.C a₀ + PowerSeries.C a₁ * PowerSeries.X +
        PowerSeries.C a₂ * PowerSeries.X ^ 2) := by
    rw [show fRem = f + (fun _ ↦ (-1 : ℂ)) * poly from by
        ext z; simp [fRem, sub_eq_add_neg],
      TauCeti.taylorSeries_add hf (analyticAt_const.mul hpoly_an),
      TauCeti.taylorSeries_mul analyticAt_const hpoly_an,
      TauCeti.taylorSeries_const, hts_poly]
    simp only [map_neg, map_one]
    ring
  have hzero : ∀ k < 3, (Function.swap dslope 0)^[k] fRem 0 = 0 := by
    intro k hk
    rw [← TauCeti.coeff_taylorSeries fRem 0 k, hts_rem, map_sub]
    rcases k with _ | _ | _ | k
    · simp [a₀]
    · simp [a₁]
    · simp [a₂, PowerSeries.coeff_X_pow]
    · omega
  refine ⟨(Function.swap dslope 0)^[3] fRem, hfRem_an.iterate_dslope 3, fun w ↦ ?_⟩
  have hpow := pow_sub_smul_iterate_dslope_of_zero 3 hzero w
  rw [sub_zero, smul_eq_mul] at hpow
  change f w = poly w + w ^ 3 * (Function.swap dslope 0)^[3] fRem w
  rw [hpow]
  ring

section ResolventSeries

open scoped Matrix.Norms.L2Operator

private noncomputable def momentFunctional {n : Type*} [Fintype n]
    (u v : n → ℂ) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ dotProduct (star v) (M *ᵥ u)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private lemma resolventForm_inv_eq_of_small {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    {Φ : ℂ → ℂ}
    (hΦ : ∀ μ : ℂ, ‖μ‖ < (‖A‖ + 1)⁻¹ →
      HasSum (fun m : ℕ ↦ μ ^ m * dotProduct (star v) ((A ^ (κ + m)) *ᵥ u)) (Φ μ))
    {μ : ℂ} (hμ0 : μ ≠ 0) (hμr : ‖μ‖ < (‖A‖ + 1)⁻¹) :
    μ⁻¹ ∉ spectrum ℂ A ∧ resolventForm A u v μ⁻¹ = μ ^ (κ + 1) * Φ μ := by
  have hnorm_lt : ‖μ • A‖ < 1 := by
    rw [norm_smul]
    calc ‖μ‖ * ‖A‖
        ≤ (‖A‖ + 1)⁻¹ * ‖A‖ := mul_le_mul_of_nonneg_right hμr.le (norm_nonneg A)
      _ < 1 := by
          rw [mul_comm, ← div_eq_mul_inv, div_lt_one (by positivity)]
          linarith
  set U := Units.oneSub (μ • A) hnorm_lt
  let V : Matrix n n ℂ := Ring.inverse (1 - μ • A)
  have hV_eq : V = ↑(U⁻¹) := NormedRing.inverse_one_sub (μ • A) hnorm_lt
  have hprod : (μ⁻¹ • (1 : Matrix n n ℂ) - A) * (μ • V) = 1 := by
    have hfac : μ⁻¹ • (1 : Matrix n n ℂ) - A = μ⁻¹ • (1 - μ • A : Matrix n n ℂ) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    have hU : (1 - μ • A : Matrix n n ℂ) * V = 1 := by
      rw [hV_eq]
      exact U.mul_inv
    calc (μ⁻¹ • (1 : Matrix n n ℂ) - A) * (μ • V)
        = (μ⁻¹ • (1 - μ • A : Matrix n n ℂ)) * (μ • V) := by rw [hfac]
      _ = (μ⁻¹ * μ) • ((1 - μ • A : Matrix n n ℂ) * V) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hμ0, hU, one_smul]
  have hdet : IsUnit (μ⁻¹ • (1 : Matrix n n ℂ) - A).det := by
    have hdet_prod : (μ⁻¹ • (1 : Matrix n n ℂ) - A).det * (μ • V).det = 1 := by
      rw [← Matrix.det_mul, hprod, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_prod)
  have hnot_mem : μ⁻¹ ∉ spectrum ℂ A :=
    (isUnit_sub_iff_notMem_spectrum A μ⁻¹).mp ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  have hinv_eq : (μ⁻¹ • (1 : Matrix n n ℂ) - A)⁻¹ = μ • V := by
    calc (μ⁻¹ • (1 : Matrix n n ℂ) - A)⁻¹
        = (μ⁻¹ • (1 : Matrix n n ℂ) - A)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (μ⁻¹ • (1 : Matrix n n ℂ) - A)⁻¹ * ((μ⁻¹ • (1 : Matrix n n ℂ) - A) * (μ • V)) := by
          rw [hprod]
      _ = ((μ⁻¹ • (1 : Matrix n n ℂ) - A)⁻¹ * (μ⁻¹ • (1 : Matrix n n ℂ) - A)) * (μ • V) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = μ • V := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hgeom : HasSum (fun j : ℕ ↦ (μ • A) ^ j) V := by
    rw [hV_eq]
    exact (summable_geometric_of_norm_lt_one hnorm_lt).hasSum
  let F := momentFunctional u v
  have hF_sum : HasSum (fun j : ℕ ↦ F ((μ • A) ^ j)) (F V) := F.hasSum hgeom
  have hres_sum : HasSum (fun j : ℕ ↦ μ ^ (j + 1) * dotProduct (star v) ((A ^ j) *ᵥ u))
      (resolventForm A u v μ⁻¹) := by
    have hmul := hF_sum.mul_left μ
    have hval : μ * F V = resolventForm A u v μ⁻¹ := by
      rw [resolventForm_def, hinv_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rfl
    rw [hval] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    have hFj : F ((μ • A) ^ j) = μ ^ j * dotProduct (star v) ((A ^ j) *ᵥ u) := by
      simp [F, momentFunctional, smul_pow]
    rw [hFj]
    ring
  have hshift : HasSum (fun m : ℕ ↦ μ ^ (m + κ + 1) * dotProduct (star v) ((A ^ (m + κ)) *ᵥ u))
      (resolventForm A u v μ⁻¹) := by
    have h0 : ∑ i ∈ Finset.range κ, μ ^ (i + 1) * dotProduct (star v) ((A ^ i) *ᵥ u) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hzero j (Finset.mem_range.mp hj)]
    have hs := (hasSum_nat_add_iff' κ).mpr hres_sum
    rwa [h0, sub_zero] at hs
  have hΦ_mul : HasSum (fun m : ℕ ↦ μ ^ (m + κ + 1) * dotProduct (star v) ((A ^ (m + κ)) *ᵥ u))
      (μ ^ (κ + 1) * Φ μ) := by
    refine (hΦ μ hμr).mul_left (μ ^ (κ + 1)) |>.congr_fun fun m ↦ ?_
    rw [add_comm m κ]
    ring
  exact ⟨hnot_mem, hshift.unique hΦ_mul⟩

end ResolventSeries

section BranchTheorem

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Existence of an analytic uniformizing coordinate `g` near `0` parametrizing the Puiseux
branch of eigenvalues of `A + τ u v*` at `τ = ∞`, together with its three-term Laurent expansion
and a surjectivity disc `Metric.ball 0 δ ⊆ g '' Metric.ball 0 r`. -/
theorem exists_puiseux_branch_at_infty (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ Set.InjOn g (Metric.ball 0 r) ∧
        (∃ δ > (0 : ℝ), Metric.ball (0 : ℂ) δ ⊆ g '' Metric.ball (0 : ℂ) r) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) r, w ≠ 0 →
          g w ≠ 0 ∧ (g w)⁻¹ ∉ spectrum ℂ A ∧
          resolventForm A u v (g w)⁻¹ = w ^ (κ + 1) ∧
          (∀ τ : ℂ, τ * w ^ (κ + 1) = 1 → (g w)⁻¹ ∈ spectrum ℂ (perturbMatrix A u v τ)) ∧
          ‖(g w)⁻¹ - (puiseuxInftyCoeffNegOne A u v κ * w⁻¹ +
            puiseuxInftyCoeffZero A u v κ + puiseuxInftyCoeffOne A u v κ * w)‖ ≤ C * ‖w‖ ^ 2) := by
  let M : ℕ → ℂ := fun j ↦ dotProduct (star v) ((A ^ j) *ᵥ u)
  let c : ℕ → ℂ := fun m ↦ M (κ + m)
  let pΦ := FormalMultilinearSeries.ofScalars ℂ c
  let Φ : ℂ → ℂ := pΦ.sum
  let F := momentFunctional u v
  let r₀ : ℝ≥0 := ⟨(‖A‖ + 1)⁻¹, inv_nonneg.mpr (by positivity)⟩
  have hr₀_pos : 0 < (r₀ : ℝ) := inv_pos.mpr (by positivity)
  have hr₀_le : (r₀ : ENNReal) ≤ pΦ.radius := by
    refine pΦ.le_radius_of_bound (max ‖c 0‖ (‖F‖ * ‖A‖ ^ κ)) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases m with _ | m
    · simp
    · have hcm : ‖c (m + 1)‖ ≤ ‖F‖ * ‖A‖ ^ (κ + (m + 1)) := by
        change ‖F (A ^ (κ + (m + 1)))‖ ≤ ‖F‖ * ‖A‖ ^ (κ + (m + 1))
        exact (F.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le' A (Nat.add_pos_right κ (Nat.succ_pos m)))
            (norm_nonneg F))
      have hAr : ‖A‖ * (r₀ : ℝ) ≤ 1 := by
        change ‖A‖ * (‖A‖ + 1)⁻¹ ≤ 1
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      calc ‖c (m + 1)‖ * (r₀ : ℝ) ^ (m + 1)
          ≤ (‖F‖ * ‖A‖ ^ (κ + (m + 1))) * (r₀ : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hcm (pow_nonneg hr₀_pos.le (m + 1))
        _ = (‖F‖ * ‖A‖ ^ κ) * (‖A‖ * (r₀ : ℝ)) ^ (m + 1) := by
            rw [pow_add, mul_pow]
            ring
        _ ≤ (‖F‖ * ‖A‖ ^ κ) * 1 ^ (m + 1) := by gcongr
        _ ≤ max ‖c 0‖ (‖F‖ * ‖A‖ ^ κ) := by rw [one_pow, mul_one]; exact le_max_right _ _
  have hΦ_ball : HasFPowerSeriesOnBall Φ pΦ 0 r₀ :=
    { r_le := hr₀_le
      r_pos := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr₀_pos)
      hasSum := fun {μ} hμ ↦ by
        rw [zero_add]
        exact (pΦ.summable (Metric.eball_subset_eball hr₀_le hμ)).hasSum }
  have hpΦ_at : HasFPowerSeriesAt Φ pΦ 0 := ⟨r₀, hΦ_ball⟩
  have hΦ_an : AnalyticAt ℂ Φ 0 := hpΦ_at.analyticAt
  have hΦ_sum : ∀ μ : ℂ, ‖μ‖ < (‖A‖ + 1)⁻¹ →
      HasSum (fun m : ℕ ↦ μ ^ m * M (κ + m)) (Φ μ) := by
    intro μ hμ
    have hmem : μ ∈ Metric.eball (0 : ℂ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
      exact hμ
    have hs := hΦ_ball.hasSum hmem
    rw [zero_add] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hΦ0 : Φ 0 = M κ := by
    have h0 := (hΦ_sum 0 (by rw [norm_zero]; exact hr₀_pos)).unique
      (hasSum_single 0 fun m hm ↦ by simp [hm])
    simpa using h0
  let S : ℂ → ℂ := fun μ ↦ μ ^ (κ + 1) * Φ μ
  have hS_an : AnalyticAt ℂ S 0 := (analyticAt_id.pow (κ + 1)).mul hΦ_an
  have hS0 : S 0 = 0 := by simp [S]
  have hS_ord : analyticOrderAt (fun μ ↦ S μ - S 0) 0 = ((κ + 1 : ℕ) : ℕ∞) := by
    have heq : (fun μ ↦ S μ - S 0) = (fun μ : ℂ ↦ (μ - 0) ^ (κ + 1)) * Φ := by
      ext μ
      simp [S, hS0]
    have hΦ0_ord : analyticOrderAt Φ 0 = 0 :=
      hΦ_an.analyticOrderAt_eq_zero.mpr (hΦ0 ▸ hne)
    have hpow_an : AnalyticAt ℂ (fun μ : ℂ ↦ (μ - 0) ^ (κ + 1)) 0 := by fun_prop
    have hmon : analyticOrderAt (fun μ : ℂ ↦ (μ - 0) ^ (κ + 1)) 0 = ((κ + 1 : ℕ) : ℕ∞) :=
      analyticOrderAt_centeredMonomial
    rw [heq, analyticOrderAt_mul hpow_an hΦ_an, hmon, hΦ0_ord, add_zero]
  obtain ⟨e, h0_src, he0, he_sub, -, hesymm_an, he_pow⟩ :=
    hS_an.exists_openPartialHomeomorph_sub_eq_pow (Nat.succ_pos κ) hS_ord
      (Metric.ball_mem_nhds 0 hr₀_pos)
  have h0_tgt : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source h0_src
  have hesymm0 : e.symm 0 = 0 := by
    calc e.symm 0 = e.symm (e 0) := by rw [he0]
      _ = 0 := e.left_inv h0_src
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 h0_tgt
  let h₀ : ℂ → ℂ := dslope e.symm 0
  have hh₀_an : AnalyticAt ℂ h₀ 0 := (hesymm_an 0 h0_tgt).dslope 0
  have hesymm_eq : ∀ w : ℂ, e.symm w = w * h₀ w := fun w ↦ by
    have h := sub_smul_dslope_of_zero hesymm0 w
    rw [sub_zero, smul_eq_mul] at h
    exact h.symm
  have hh₀_pow : h₀ 0 ^ (κ + 1) * Φ 0 = 1 := by
    have hlim : Tendsto (fun w : ℂ ↦ h₀ w ^ (κ + 1) * Φ (e.symm w))
        (𝓝[≠] 0) (𝓝 (h₀ 0 ^ (κ + 1) * Φ 0)) := by
      have hΦ_e0 : ContinuousAt Φ (e.symm 0) := by
        rw [hesymm0]
        exact hΦ_an.continuousAt
      have hcont : ContinuousAt (fun w : ℂ ↦ h₀ w ^ (κ + 1) * Φ (e.symm w)) 0 :=
        (hh₀_an.continuousAt.pow (κ + 1)).mul (hΦ_e0.comp (hesymm_an 0 h0_tgt).continuousAt)
      simpa [hesymm0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hev : (fun w : ℂ ↦ h₀ w ^ (κ + 1) * Φ (e.symm w)) =ᶠ[𝓝[≠] 0] fun _ ↦ 1 := by
      filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hr₁_pos)] with
        w ⟨hw_ne, hw_ball⟩
      have hw_tgt : w ∈ e.target := hr₁_sub hw_ball
      have hw_src : e.symm w ∈ e.source := e.map_target hw_tgt
      have hSw : S (e.symm w) = w ^ (κ + 1) := by
        have hp := he_pow (e.symm w) hw_src
        rw [hS0, sub_zero, e.right_inv hw_tgt] at hp
        exact hp
      have hpow_ne : w ^ (κ + 1) ≠ 0 := pow_ne_zero _ hw_ne
      have hmul : w ^ (κ + 1) * (h₀ w ^ (κ + 1) * Φ (e.symm w)) = w ^ (κ + 1) * 1 := by
        calc w ^ (κ + 1) * (h₀ w ^ (κ + 1) * Φ (e.symm w))
            = (w * h₀ w) ^ (κ + 1) * Φ (e.symm w) := by rw [mul_pow, mul_assoc]
          _ = S (e.symm w) := by rw [← hesymm_eq w]
          _ = w ^ (κ + 1) * 1 := by rw [hSw, mul_one]
      exact mul_left_cancel₀ hpow_ne hmul
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have hh₀_ne : h₀ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero κ), zero_mul] at hh₀_pow
    exact zero_ne_one hh₀_pow
  set cNegOne := puiseuxInftyCoeffNegOne A u v κ
  have hcNegOne_ne : cNegOne ≠ 0 := puiseuxInftyCoeffNegOne_ne_zero A u v κ hne
  let η : ℂ := (h₀ 0)⁻¹ / cNegOne
  have hη_ne : η ≠ 0 := div_ne_zero (inv_ne_zero hh₀_ne) hcNegOne_ne
  have hη_pow : η ^ (κ + 1) = 1 := by
    rw [div_pow, inv_pow, puiseuxInftyCoeffNegOne_pow]
    change (h₀ 0 ^ (κ + 1))⁻¹ / M κ = 1
    rw [← hΦ0]
    have hmul : h₀ 0 ^ (κ + 1) * Φ 0 = 1 := hh₀_pow
    have hΦ0_ne : Φ 0 ≠ 0 := hΦ0 ▸ hne
    rw [div_eq_one_iff_eq hΦ0_ne]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  let g : ℂ → ℂ := fun w ↦ e.symm (η * w)
  have hg_an : AnalyticAt ℂ g 0 :=
    (hesymm_an 0 h0_tgt).comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero η)
  have hg0 : g 0 = 0 := by simp [g, hesymm0]
  let h : ℂ → ℂ := dslope g 0
  have hh_an : AnalyticAt ℂ h 0 := hg_an.dslope 0
  have hg_eq : ∀ w : ℂ, g w = w * h w := fun w ↦ by
    have hw := sub_smul_dslope_of_zero hg0 w
    rw [sub_zero, smul_eq_mul] at hw
    exact hw.symm
  have hh_eq_h₀ : ∀ w : ℂ, h w = η * h₀ (η * w) := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · have hlim : Tendsto h (𝓝[≠] 0) (𝓝 (h 0)) :=
        hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim' : Tendsto (fun z : ℂ ↦ η * h₀ (η * z)) (𝓝[≠] 0) (𝓝 (η * h₀ (η * 0))) := by
        have hc : ContinuousAt (fun z : ℂ ↦ η * h₀ (η * z)) 0 :=
          continuousAt_const.mul (hh₀_an.continuousAt.comp_of_eq
            (continuousAt_const.mul continuousAt_id) (mul_zero η))
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hev : h =ᶠ[𝓝[≠] 0] fun z : ℂ ↦ η * h₀ (η * z) := by
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
        have hmul : z * h z = z * (η * h₀ (η * z)) := by
          calc z * h z = g z := (hg_eq z).symm
            _ = e.symm (η * z) := rfl
            _ = (η * z) * h₀ (η * z) := hesymm_eq (η * z)
            _ = z * (η * h₀ (η * z)) := by ring
        exact mul_left_cancel₀ hz hmul
      simpa using tendsto_nhds_unique hlim (hlim'.congr' hev.symm)
    · have hmul : w * h w = w * (η * h₀ (η * w)) := by
        calc w * h w = g w := (hg_eq w).symm
          _ = e.symm (η * w) := rfl
          _ = (η * w) * h₀ (η * w) := hesymm_eq (η * w)
          _ = w * (η * h₀ (η * w)) := by ring
      exact mul_left_cancel₀ hw hmul
  have hh0 : h 0 = cNegOne⁻¹ := by
    rw [hh_eq_h₀ 0, mul_zero]
    simp [η, div_eq_mul_inv]
    field_simp [hh₀_ne, hcNegOne_ne]
  have hh0_ne : h 0 ≠ 0 := hh0 ▸ inv_ne_zero hcNegOne_ne
  let Ψ : ℂ → ℂ := fun w ↦ (h w)⁻¹
  have hΨ_an : AnalyticAt ℂ Ψ 0 := hh_an.inv hh0_ne
  have hΨ0 : Ψ 0 = cNegOne := by simp [Ψ, hh0]
  obtain ⟨r₂, hr₂_pos, hr₂_ne⟩ : ∃ r₂ > (0 : ℝ), ∀ w ∈ Metric.ball (0 : ℂ) r₂, h w ≠ 0 :=
    Metric.mem_nhds_iff.mp (hh_an.continuousAt.eventually_ne hh0_ne)
  let r₃ : ℝ := min (r₁ / ‖η‖) r₂
  have hr₃_pos : 0 < r₃ := lt_min (div_pos hr₁_pos (norm_pos_iff.mpr hη_ne)) hr₂_pos
  have hη_mem_tgt : ∀ w ∈ Metric.ball (0 : ℂ) r₃, η * w ∈ e.target := by
    intro w hw
    apply hr₁_sub
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right, norm_mul]
    have hw1 : ‖w‖ < r₁ / ‖η‖ := lt_of_lt_of_le hw (min_le_left _ _)
    exact (lt_div_iff₀' (norm_pos_iff.mpr hη_ne)).mp hw1
  have hΦg_eq : ∀ w ∈ Metric.ball (0 : ℂ) r₃, Φ (g w) = Ψ w ^ (κ + 1) := by
    intro w hw
    have hw_ne : h w ≠ 0 := hr₂_ne w (Metric.ball_subset_ball (min_le_right _ _) hw)
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [hg0, hΦ0, hΨ0, puiseuxInftyCoeffNegOne_pow]
    · have hw_tgt : η * w ∈ e.target := hη_mem_tgt w hw
      have hw_src : g w ∈ e.source := e.map_target hw_tgt
      have hSg : S (g w) = w ^ (κ + 1) := by
        have hp := he_pow (g w) hw_src
        rw [hS0, sub_zero] at hp
        change S (e.symm (η * w)) = (e (e.symm (η * w))) ^ (κ + 1) at hp
        rw [e.right_inv hw_tgt, mul_pow, hη_pow, one_mul] at hp
        exact hp
      have hpow_ne : w ^ (κ + 1) ≠ 0 := pow_ne_zero _ hw0
      have hmul : w ^ (κ + 1) * Φ (g w) = w ^ (κ + 1) * Ψ w ^ (κ + 1) := by
        calc w ^ (κ + 1) * Φ (g w)
            = w ^ (κ + 1) * (h w ^ (κ + 1) * Ψ w ^ (κ + 1)) * Φ (g w) := by
                rw [← mul_pow, mul_inv_cancel₀ hw_ne, one_pow, mul_one]
          _ = ((w * h w) ^ (κ + 1) * Φ (g w)) * Ψ w ^ (κ + 1) := by
                rw [mul_pow]; ring
          _ = S (g w) * Ψ w ^ (κ + 1) := by rw [← hg_eq w]
          _ = w ^ (κ + 1) * Ψ w ^ (κ + 1) := by rw [hSg]
      exact mul_left_cancel₀ hpow_ne hmul
  -- Expand `Φ` to order 3 around `0` and identify the Taylor coefficients of `Ψ`
  obtain ⟨Φ₃, hΦ₃_an, hΦ_exp⟩ := taylorSeries_three_term_remainder hΦ_an
  have hts_Φ : ∀ m : ℕ, PowerSeries.coeff m (TauCeti.taylorSeries Φ 0) = M (κ + m) := fun m ↦ by
    rw [hpΦ_at.coeff_taylorSeries m, FormalMultilinearSeries.coeff_ofScalars]
  set G := TauCeti.taylorSeries g 0
  set P := TauCeti.taylorSeries Ψ 0
  have hG0 : PowerSeries.coeff 0 G = 0 := by
    rw [TauCeti.coeff_taylorSeries, Function.iterate_zero_apply, hg0]
  have hGP : G * P = PowerSeries.X := by
    have hev : g * Ψ =ᶠ[𝓝 0] fun w : ℂ ↦ w - 0 := by
      filter_upwards [Metric.ball_mem_nhds 0 hr₂_pos] with w hw
      have hw_ne : h w ≠ 0 := hr₂_ne w hw
      simp only [Pi.mul_apply, Ψ, hg_eq w, mul_assoc, mul_inv_cancel₀ hw_ne, mul_one, sub_zero]
    rw [← TauCeti.taylorSeries_mul hg_an hΨ_an, TauCeti.taylorSeries_congr hev,
      TauCeti.taylorSeries_sub_const]
  have hP0 : PowerSeries.coeff 0 P = cNegOne := by
    rw [TauCeti.coeff_taylorSeries, Function.iterate_zero_apply, hΨ0]
  have hG1 : PowerSeries.coeff 1 G = cNegOne⁻¹ := by
    have h1 := congrArg (PowerSeries.coeff 1) hGP
    rw [powerSeries_coeff_one_mul, hG0, zero_mul, zero_add, hP0] at h1
    simp only [PowerSeries.coeff_X, ↓reduceIte] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hG2 : PowerSeries.coeff 2 G = -(PowerSeries.coeff 1 P / cNegOne ^ 2) := by
    have h2 := congrArg (PowerSeries.coeff 2) hGP
    rw [powerSeries_coeff_two_mul, hG0, zero_mul, zero_add, hG1, hP0,
      show PowerSeries.coeff 2 (PowerSeries.X : PowerSeries ℂ) = 0 from by
        simp [PowerSeries.coeff_X]] at h2
    have h2' : PowerSeries.coeff 2 G = -(PowerSeries.coeff 1 P * (cNegOne ^ 2)⁻¹) := by
      field_simp [hcNegOne_ne] at h2 ⊢
      linear_combination h2
    rwa [div_eq_mul_inv]
  have hts_comp_eq : TauCeti.taylorSeries (Φ ∘ g) 0 = TauCeti.taylorSeries (Ψ ^ (κ + 1)) 0 :=
    TauCeti.taylorSeries_congr <| by
      filter_upwards [Metric.ball_mem_nhds 0 hr₃_pos] with w hw
      exact hΦg_eq w hw
  let RΦ : ℂ → ℂ := fun w ↦ h w ^ 3 * Φ₃ (g w)
  have hRΦ_an : AnalyticAt ℂ RΦ 0 := by
    have hΦ₃_g : AnalyticAt ℂ Φ₃ (g 0) := by rwa [hg0]
    exact (hh_an.pow 3).mul (hΦ₃_g.comp hg_an)
  have hΦg_fun : Φ ∘ g =
      (fun _ : ℂ ↦ M κ) + (fun _ : ℂ ↦ M (κ + 1)) * g +
        (fun _ : ℂ ↦ M (κ + 2)) * (g ^ 2) + ((fun w : ℂ ↦ w - 0) ^ 3) * RΦ := by
    ext w
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, sub_zero, RΦ]
    have hΦw := hΦ_exp (g w)
    rw [hts_Φ 0, hts_Φ 1, hts_Φ 2, add_zero] at hΦw
    have hgw1 : g w = w * h w := hg_eq w
    have hgw2 : g w ^ 2 = w ^ 2 * h w ^ 2 := by rw [hgw1, mul_pow]
    have hgw3 : g w ^ 3 = w ^ 3 * h w ^ 3 := by rw [hgw1, mul_pow]
    rw [hΦw]
    nth_rw 2 [hgw1]
    rw [hgw2, hgw3]
    ring
  have hts_Φg : TauCeti.taylorSeries (Φ ∘ g) 0 =
      PowerSeries.C (M κ) + PowerSeries.C (M (κ + 1)) * G +
        PowerSeries.C (M (κ + 2)) * G ^ 2 +
        PowerSeries.X ^ 3 * TauCeti.taylorSeries RΦ 0 := by
    have hid : TauCeti.taylorSeries (fun w : ℂ ↦ w - 0) 0 = PowerSeries.X :=
      TauCeti.taylorSeries_sub_const
    have hcube_an : AnalyticAt ℂ ((fun w : ℂ ↦ w - 0) ^ 3) 0 := by fun_prop
    have hcube : TauCeti.taylorSeries ((fun w : ℂ ↦ w - 0) ^ 3) 0 = PowerSeries.X ^ 3 := by
      rw [TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) 3, hid]
    have h1 : AnalyticAt ℂ (fun _ : ℂ ↦ M κ) 0 := analyticAt_const
    have h2 : AnalyticAt ℂ ((fun _ : ℂ ↦ M (κ + 1)) * g) 0 := analyticAt_const.mul hg_an
    have h3 : AnalyticAt ℂ ((fun _ : ℂ ↦ M (κ + 2)) * (g ^ 2)) 0 :=
      analyticAt_const.mul (hg_an.pow 2)
    rw [hΦg_fun, TauCeti.taylorSeries_add ((h1.add h2).add h3) (hcube_an.mul hRΦ_an),
      TauCeti.taylorSeries_add (h1.add h2) h3, TauCeti.taylorSeries_add h1 h2,
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_mul analyticAt_const hg_an,
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_mul analyticAt_const (hg_an.pow 2),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hg_an 2,
      TauCeti.taylorSeries_mul hcube_an hRΦ_an, hcube]
  have hts_eq : TauCeti.taylorSeries (Ψ ^ (κ + 1)) 0 =
      PowerSeries.C (M κ) + PowerSeries.C (M (κ + 1)) * G +
        PowerSeries.C (M (κ + 2)) * G ^ 2 +
        PowerSeries.X ^ 3 * TauCeti.taylorSeries RΦ 0 :=
    hts_comp_eq.symm.trans hts_Φg
  have hP1 : PowerSeries.coeff 1 P = puiseuxInftyCoeffZero A u v κ := by
    have h1 := congrArg (PowerSeries.coeff 1) hts_eq
    rw [TauCeti.taylorSeries_pow hΨ_an (κ + 1), powerSeries_coeff_pow_one P κ, hP0] at h1
    simp only [map_add, PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte, zero_add,
      powerSeries_coeff_one_mul, hG0, mul_zero, add_zero, pow_two,
      PowerSeries.coeff_X_pow, Nat.reduceEqDiff, zero_mul] at h1
    rw [hG1] at h1
    have hcPow : cNegOne ^ κ * cNegOne = M κ := by
      rw [← pow_succ, puiseuxInftyCoeffNegOne_pow]
    have hk_ne : (κ + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero κ
    push_cast at h1
    have h1' : (↑κ + 1 : ℂ) * M κ * PowerSeries.coeff 1 P = M (κ + 1) := by
      calc (↑κ + 1 : ℂ) * M κ * PowerSeries.coeff 1 P
          = (↑κ + 1 : ℂ) * (cNegOne ^ κ * cNegOne) * PowerSeries.coeff 1 P := by rw [hcPow]
        _ = ((↑κ + 1 : ℂ) * cNegOne ^ κ * PowerSeries.coeff 1 P) * cNegOne := by ring
        _ = (M (κ + 1) * cNegOne⁻¹) * cNegOne := by rw [h1]
        _ = M (κ + 1) := inv_mul_cancel_right₀ hcNegOne_ne _
    have hM_ne : M κ ≠ 0 := hne
    rw [puiseuxInftyCoeffZero_def]
    change PowerSeries.coeff 1 P = (1 / (κ + 1 : ℂ)) * (M (κ + 1) / M κ)
    rw [← h1']
    field_simp [hk_ne, hM_ne]
  have hP2 : PowerSeries.coeff 2 P = puiseuxInftyCoeffOne A u v κ := by
    have h2 := congrArg (PowerSeries.coeff 2) hts_eq
    rw [TauCeti.taylorSeries_pow hΨ_an (κ + 1)] at h2
    simp only [map_add, PowerSeries.coeff_C, Nat.reduceEqDiff, ↓reduceIte, zero_add,
      powerSeries_coeff_two_mul, hG0, mul_zero, add_zero, pow_two, PowerSeries.coeff_X_pow,
      zero_mul] at h2
    rw [puiseuxInftyCoeffOne_def, puiseuxInftyCoeffOneWith_def]
    change PowerSeries.coeff 2 P = (1 / (κ + 1 : ℂ)) * (1 / (M κ * cNegOne)) *
      (M (κ + 2) - ((κ + 2 : ℂ) / (2 * (κ + 1 : ℂ))) * (M (κ + 1) ^ 2 / M κ))
    have hk_ne : (κ + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero κ
    have hM_ne : M κ ≠ 0 := hne
    have hcPow : cNegOne ^ (κ + 1) = M κ := puiseuxInftyCoeffNegOne_pow A u v κ
    rcases κ with _ | κ'
    · rw [pow_one, hG1, hG2, hP1, puiseuxInftyCoeffZero_def] at h2
      change PowerSeries.coeff 2 (TauCeti.taylorSeries Ψ 0) =
        M 1 * -(1 / ((0 : ℕ) + 1 : ℂ) * (M 1 / M 0) / cNegOne ^ 2) +
          M 2 * (cNegOne⁻¹ * cNegOne⁻¹) at h2
      simp only [zero_add, Nat.cast_zero, div_one, one_div] at h2 ⊢
      rw [h2, ← hcPow]
      field_simp [hM_ne, hcNegOne_ne]
      ring
    · rw [powerSeries_coeff_pow_two P κ', hP0, hG1, hG2, hP1, puiseuxInftyCoeffZero_def] at h2
      change ((κ' + 2 : ℕ) : ℂ) * cNegOne ^ (κ' + 1) * PowerSeries.coeff 2 P +
          (((κ' + 2).choose 2 : ℕ) : ℂ) * cNegOne ^ κ' *
            (1 / ((κ' + 1 : ℕ) + 1 : ℂ) * (M (κ' + 2) / M (κ' + 1))) ^ 2 =
        M (κ' + 2) * -(1 / ((κ' + 1 : ℕ) + 1 : ℂ) *
            (M (κ' + 2) / M (κ' + 1)) / cNegOne ^ 2) +
          M (κ' + 3) * (cNegOne⁻¹ * cNegOne⁻¹) at h2
      change PowerSeries.coeff 2 P =
        (1 / ((κ' + 1 : ℕ) + 1 : ℂ)) * (1 / (M (κ' + 1) * cNegOne)) *
          (M (κ' + 3) - (((κ' + 1 : ℕ) + 2 : ℂ) / (2 * ((κ' + 1 : ℕ) + 1 : ℂ))) *
            (M (κ' + 2) ^ 2 / M (κ' + 1)))
      have hchoose : (((κ' + 2).choose 2 : ℕ) : ℂ) =
          ((κ' + 2 : ℂ) * (κ' + 1 : ℂ)) / 2 := by
        have hnat : 2 * (κ' + 2).choose 2 = (κ' + 2) * (κ' + 1) := by
          have hsub1 : κ' + 2 - 1 = κ' + 1 := rfl
          rw [Nat.choose_two_right, hsub1]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (κ' + 2)).two_dvd
        have hcast : ((2 * (κ' + 2).choose 2 : ℕ) : ℂ) =
            (((κ' + 2) * (κ' + 1) : ℕ) : ℂ) := congrArg Nat.cast hnat
        push_cast at hcast
        rw [← hcast]
        ring
      have hc1 : cNegOne ^ (κ' + 1) = M (κ' + 1) * cNegOne⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hcNegOne_ne).mpr (by rw [← hcPow]; ring)
      have hc0 : cNegOne ^ κ' = M (κ' + 1) * cNegOne⁻¹ ^ 2 := by
        have h' : cNegOne ^ κ' = M (κ' + 1) * (cNegOne ^ 2)⁻¹ :=
          (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 2 hcNegOne_ne)).mpr (by rw [← hcPow]; ring)
        simpa [inv_pow] using h'
      rw [hchoose, hc1, hc0] at h2
      push_cast at h2 ⊢
      set k : ℂ := (κ' : ℂ) + 2
      have hk1 : (κ' : ℂ) + 1 + 1 = k := by ring
      have hk3 : (κ' : ℂ) + 1 = k - 1 := by ring
      have hk0 : (κ' : ℂ) + 1 + 2 = k + 1 := by ring
      rw [hk1, hk3] at h2
      rw [hk1, hk0]
      have hk_k : k ≠ 0 := by simpa [hk1] using hk_ne
      field_simp [hk_k, hM_ne, hcNegOne_ne] at h2 ⊢
      linear_combination h2
  -- Expand `Ψ` to order 3 around `0` and bound the remainder near `0`
  obtain ⟨R, hR_an, hΨ_exp⟩ := taylorSeries_three_term_remainder hΨ_an
  obtain ⟨r₄, hr₄_pos, hr₄_bd⟩ := Metric.continuousAt_iff.mp hR_an.continuousAt 1 zero_lt_one
  let r : ℝ := min r₃ r₄
  have hr_pos : 0 < r := lt_min hr₃_pos hr₄_pos
  let C : ℝ := ‖R 0‖ + 1
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨r, hr_pos, C, hC_nonneg, g, hg_an, hg0, ?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have hw₁_tgt : η * w₁ ∈ e.target :=
      hη_mem_tgt w₁ (Metric.ball_subset_ball (min_le_left _ _) hw₁)
    have hw₂_tgt : η * w₂ ∈ e.target :=
      hη_mem_tgt w₂ (Metric.ball_subset_ball (min_le_left _ _) hw₂)
    have hmul_eq : η * w₁ = η * w₂ := by
      calc η * w₁ = e (e.symm (η * w₁)) := (e.right_inv hw₁_tgt).symm
        _ = e (g w₁) := rfl
        _ = e (g w₂) := by rw [heq]
        _ = e (e.symm (η * w₂)) := rfl
        _ = η * w₂ := e.right_inv hw₂_tgt
    exact mul_left_cancel₀ hη_ne hmul_eq
  · have hcont_inv : ContinuousAt (fun μ : ℂ ↦ η⁻¹ * e μ) 0 :=
      continuousAt_const.mul (e.continuousAt h0_src)
    have hmem : Metric.ball (0 : ℂ) r ∈ 𝓝 (η⁻¹ * e 0) := by
      rw [he0, mul_zero]
      exact Metric.ball_mem_nhds 0 hr_pos
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (e.open_source.mem_nhds h0_src)
        (hcont_inv.eventually hmem))
    refine ⟨δ, hδ_pos, fun μ hμ ↦ ?_⟩
    obtain ⟨hμ_src, hw_ball⟩ := hδ_sub hμ
    refine ⟨η⁻¹ * e μ, hw_ball, ?_⟩
    change e.symm (η * (η⁻¹ * e μ)) = μ
    rw [← mul_assoc, mul_inv_cancel₀ hη_ne, one_mul, e.left_inv hμ_src]
  · intro w hw hw0
    have hw_r₃ : w ∈ Metric.ball (0 : ℂ) r₃ := Metric.ball_subset_ball (min_le_left _ _) hw
    have hw_r₂ : w ∈ Metric.ball (0 : ℂ) r₂ := Metric.ball_subset_ball (min_le_right _ _) hw_r₃
    have hw_r₄ : w ∈ Metric.ball (0 : ℂ) r₄ := Metric.ball_subset_ball (min_le_right _ _) hw
    have hhw_ne : h w ≠ 0 := hr₂_ne w hw_r₂
    have hgw_ne : g w ≠ 0 := by
      rw [hg_eq w]
      exact mul_ne_zero hw0 hhw_ne
    have hgw_src : g w ∈ e.source := e.map_target (hη_mem_tgt w hw_r₃)
    have hgw_norm : ‖g w‖ < (‖A‖ + 1)⁻¹ := by
      have hmem := he_sub hgw_src
      rwa [Metric.mem_ball, dist_zero_right] at hmem
    obtain ⟨hnot_spec, hres⟩ := resolventForm_inv_eq_of_small A u v κ hzero hΦ_sum hgw_ne hgw_norm
    rw [hΦg_eq w hw_r₃] at hres
    have hres_eq : resolventForm A u v (g w)⁻¹ = w ^ (κ + 1) := by
      rw [hres, ← mul_pow]
      have hmul : g w * Ψ w = w := by
        rw [hg_eq w, mul_assoc]
        simp [Ψ, hhw_ne]
      rw [hmul]
    refine ⟨hgw_ne, hnot_spec, hres_eq, fun τ hτ ↦ ?_, ?_⟩
    · have hsc : Matrix.scalar n (g w)⁻¹ = (g w)⁻¹ • (1 : Matrix n n ℂ) := by
        ext i j
        obtain rfl | hij := eq_or_ne i j <;> simp [*]
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
        Matrix.eval_charpoly, hsc, det_sub_perturbMatrix_eq A u v τ hnot_spec,
        hres_eq, hτ, sub_self, mul_zero]
    · have hgw_inv : (g w)⁻¹ = Ψ w * w⁻¹ := by
        rw [hg_eq w, mul_inv_rev, mul_comm]
      have hΨw := hΨ_exp w
      rw [hP0, hP1, hP2] at hΨw
      have hdiff : (g w)⁻¹ - (cNegOne * w⁻¹ + puiseuxInftyCoeffZero A u v κ +
          puiseuxInftyCoeffOne A u v κ * w) = w ^ 2 * R w := by
        rw [hgw_inv, hΨw]
        field_simp [hw0]
        ring
      have hR_norm : ‖R w‖ ≤ C := by
        have hlt : ‖R w - R 0‖ < 1 := by
          rw [← dist_eq_norm]
          exact hr₄_bd (Metric.mem_ball.mp hw_r₄)
        calc ‖R w‖ = ‖(R w - R 0) + R 0‖ := by ring_nf
          _ ≤ ‖R w - R 0‖ + ‖R 0‖ := norm_add_le _ _
          _ ≤ 1 + ‖R 0‖ := by linarith
          _ = C := add_comm 1 ‖R 0‖
      rw [hdiff, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hR_norm (sq_nonneg ‖w‖)

end BranchTheorem

end PuiseuxBranch

end Papers.arxiv_2203_07811

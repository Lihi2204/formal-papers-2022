module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Athanasiou, "On the boundedness of
   certain generalized Hilbert operators in $\ell^p$", arXiv:2206.05469 (v1),
   https://arxiv.org/abs/2206.05469. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.BKSpace
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Hilbert Matrices, $\ell^p$ Matrix Operators, and Endpoint Decomposition

This module formalizes the core definitions and foundational operator/measure-theoretic identities
for generalized Hilbert operators on $\ell^p$ (`lp (fun _ : ℕ ↦ ℝ) p`, $1 \le p \le \infty$)
induced by finite positive Borel measures $\mu$ on $[0, 1]$ (`unitInterval`).

## Main declarations

* **Generalized Hilbert matrix**: `generalizedHilbertMatrix`, `generalizedHilbertMatrix_def`,
  `generalizedHilbertMatrix_apply`, `generalizedHilbertMatrix_eq_integral_mul`,
  `generalizedHilbertMatrix_nonneg`, `continuous_one_sub_pow_mul_pow`,
  `integrable_one_sub_pow_mul_pow`, `integrable_choose_one_sub_pow_mul_pow`,
  `generalizedHilbertMatrix_zero`, `generalizedHilbertMatrix_add`,
  `generalizedHilbertMatrix_smul`, `generalizedHilbertMatrix_dirac_zero`,
  `generalizedHilbertMatrix_dirac_one`, and `generalizedHilbertMatrix_volume` (recovering the
  classical Hilbert matrix $(n + k + 1)^{-1}$ for Lebesgue measure on $[0, 1]$).
* **Bounded infinite-matrix operators on $\ell^p$**: `IsBoundedLpMatrixOp`, `lpMatrixOp`,
  `lpMatrixOp_unique`, `lpMatrixOp_tendsto`, `lpMatrixOp_eq_of_tendsto`,
  `lpMatrixOp_apply_of_summable`, `isBoundedLpMatrixOp_iff_memMatrixClass`,
  `isBoundedLpMatrixOp_iff_forall_maps_to`, `summable_row_mul_of_isBoundedLpMatrixOp`,
  `lpMatrixOp_apply`, `isBoundedLpMatrixOp_iff_summable_and_memℓp`, and
  `isBoundedLpMatrixOp_of_nonneg`.
* **Generalized Hilbert norm integral $\mathcal{N}_p^\mu$**: `generalizedHilbertWeight`,
  `measurable_generalizedHilbertWeight`, `generalizedHilbertNormENNReal`,
  `generalizedHilbertNorm`, and endpoint/interval evaluations on $(0, 1)$, $(0, 1]$, and $[0, 1)$.
* **Measure and matrix endpoint decomposition**: `diracMassZero`, `diracMassOne`,
  `integral_unitInterval_eq_setIntegral_Ioo_add`, `interiorHilbertMatrix`,
  `interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict`, `restrict_Ioo_singleton_zero`,
  `restrict_Ioo_singleton_one`, `endpointHilbertMatrix`,
  `generalizedHilbertMatrix_eq_interior_add_endpoint`, and row partial-sum / series evaluations of
  `endpointHilbertMatrix`.

## Source correspondence

* `main.tex`:
  - Lines 62–71: integral representation of the classical Hilbert matrix, definition of
    $\mathcal{C}^\mu_{n,k}$ (`generalizedHilbertMatrix`), and induced $\ell^p$ matrix action
    (`IsBoundedLpMatrixOp`, `lpMatrixOp`).
  - Lines 105–108, 243–247: norm quantity $\mathcal{N}_p^\mu$ (`generalizedHilbertWeight`,
    `generalizedHilbertNormENNReal`, `generalizedHilbertNorm`).
  - Lines 226–240, 259–260: endpoint Dirac masses $c_0 = \mu(\{0\})$ and $c_1 = \mu(\{1\})$
    (`diracMassZero`, `diracMassOne`; note line 236 briefly writes $c_1, c_2$ right after
    $c_0 f(0) + c_1 f(1)$), measure integral split, decomposition
    $\mathcal{C}^\mu = \tilde{\mathcal{C}}^\mu + \hat{\mathcal{C}}^\mu$
    (`generalizedHilbertMatrix_eq_interior_add_endpoint`), and row evaluation of
    $\hat{\mathcal{C}}^\mu$.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_05469

/-! ### Section 1: The generalized Hilbert matrix $\mathcal{C}^\mu$ -/

/-- For a Borel measure `μ` on `[0, 1]` (`unitInterval`), the `(n, k)` entry of the generalized
Hilbert matrix is `C(n + k, k) * ∫ t : unitInterval, (1 - t)^n * t^k ∂μ`. -/
noncomputable def generalizedHilbertMatrix
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) : ℝ :=
  ((n + k).choose k : ℝ) * ∫ t : unitInterval, (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k ∂μ

theorem generalizedHilbertMatrix_def (μ : MeasureTheory.Measure unitInterval) :
    generalizedHilbertMatrix μ =
      fun n k ↦ ((n + k).choose k : ℝ) *
        ∫ t : unitInterval, (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k ∂μ :=
  (rfl)

@[simp, grind =]
theorem generalizedHilbertMatrix_apply
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    generalizedHilbertMatrix μ n k =
      ((n + k).choose k : ℝ) * ∫ t : unitInterval, (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k ∂μ :=
  (rfl)

/-- Moving the binomial factor inside the Bochner integral in `generalizedHilbertMatrix`. -/
theorem generalizedHilbertMatrix_eq_integral_mul
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    generalizedHilbertMatrix μ n k =
      ∫ t : unitInterval, ((n + k).choose k : ℝ) * (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k ∂μ := by
  rw [generalizedHilbertMatrix_apply, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

/-- Every entry of `generalizedHilbertMatrix μ` is nonnegative. -/
theorem generalizedHilbertMatrix_nonneg
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    0 ≤ generalizedHilbertMatrix μ n k := by
  rw [generalizedHilbertMatrix_apply]
  refine mul_nonneg (Nat.cast_nonneg _) (MeasureTheory.integral_nonneg fun t ↦ ?_)
  exact mul_nonneg (pow_nonneg (unitInterval.one_sub_nonneg t) n)
    (pow_nonneg (unitInterval.nonneg t) k)

/-- Continuity of the Bernstein monomial `(1 - t)^n * t^k` on the compact space `unitInterval`. -/
@[fun_prop]
theorem continuous_one_sub_pow_mul_pow (n k : ℕ) :
    Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k) :=
  ((continuous_const.sub continuous_subtype_val).pow n).mul (continuous_subtype_val.pow k)

/-- On any finite Borel measure on `unitInterval`, `(1 - t)^n * t^k` is integrable. -/
theorem integrable_one_sub_pow_mul_pow
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] (n k : ℕ) :
    MeasureTheory.Integrable (fun t : unitInterval ↦ (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k) μ :=
  (continuous_one_sub_pow_mul_pow n k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- On any finite Borel measure on `unitInterval`, the Bernstein kernel
`C(n + k, k) * (1 - t)^n * t^k` is integrable. -/
theorem integrable_choose_one_sub_pow_mul_pow
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] (n k : ℕ) :
    MeasureTheory.Integrable
      (fun t : unitInterval ↦ ((n + k).choose k : ℝ) * (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k) μ := by
  have h := (integrable_one_sub_pow_mul_pow μ n k).const_mul ((n + k).choose k : ℝ)
  exact h.congr (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

/-- The zero measure yields the zero generalized Hilbert matrix. -/
theorem generalizedHilbertMatrix_zero (n k : ℕ) :
    generalizedHilbertMatrix 0 n k = 0 := by
  simp [generalizedHilbertMatrix_apply]

/-- Additivity of `generalizedHilbertMatrix` in finite measures `μ` and `ν`. -/
theorem generalizedHilbertMatrix_add
    (μ ν : MeasureTheory.Measure unitInterval)
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (n k : ℕ) :
    generalizedHilbertMatrix (μ + ν) n k =
      generalizedHilbertMatrix μ n k + generalizedHilbertMatrix ν n k := by
  rw [generalizedHilbertMatrix_apply, generalizedHilbertMatrix_apply,
    generalizedHilbertMatrix_apply,
    MeasureTheory.integral_add_measure (integrable_one_sub_pow_mul_pow μ n k)
      (integrable_one_sub_pow_mul_pow ν n k),
    mul_add]

/-- Nonnegative scalar homogeneity of `generalizedHilbertMatrix` in the measure. -/
theorem generalizedHilbertMatrix_smul
    (c : ℝ≥0) (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    generalizedHilbertMatrix (c • μ) n k = (c : ℝ) * generalizedHilbertMatrix μ n k := by
  rw [generalizedHilbertMatrix_apply, generalizedHilbertMatrix_apply,
    MeasureTheory.integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_left_comm]

/-- Evaluation of `generalizedHilbertMatrix` at the Dirac point mass `δ_0`: the `0`-th column is all
`1`s and all other columns vanish. -/
theorem generalizedHilbertMatrix_dirac_zero (n k : ℕ) :
    generalizedHilbertMatrix (MeasureTheory.Measure.dirac 0) n k = if k = 0 then 1 else 0 := by
  rw [generalizedHilbertMatrix_apply, MeasureTheory.integral_dirac]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk, zero_pow hk]

/-- Evaluation of `generalizedHilbertMatrix` at the Dirac point mass `δ_1`: the `0`-th row is all
`1`s and all other rows vanish. -/
theorem generalizedHilbertMatrix_dirac_one (n k : ℕ) :
    generalizedHilbertMatrix (MeasureTheory.Measure.dirac 1) n k = if n = 0 then 1 else 0 := by
  rw [generalizedHilbertMatrix_apply, MeasureTheory.integral_dirac]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, zero_pow hn]

/-- Canonical benchmark: for Lebesgue measure `volume` on `unitInterval`,
`generalizedHilbertMatrix volume n k = 1 / (n + k + 1)`, recovering the classical Hilbert matrix. -/
theorem generalizedHilbertMatrix_volume (n k : ℕ) :
    generalizedHilbertMatrix MeasureTheory.volume n k = 1 / ((n : ℝ) + (k : ℝ) + 1) := by
  have hvol : ∀ a b : ℕ,
      (∫ t : unitInterval, (1 - (t : ℝ)) ^ a * (t : ℝ) ^ b) =
        ∫ x in (0 : ℝ)..1, (1 - x) ^ a * x ^ b := fun a b ↦ by
    have hmp := unitInterval.measurePreserving_coe.integral_comp
      unitInterval.measurableEmbedding_coe (fun x : ℝ ↦ (1 - x) ^ a * x ^ b)
    rw [hmp, show (unitInterval : Set ℝ) = Set.Icc 0 1 from rfl,
      intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
  induction k generalizing n with
  | zero =>
    rw [generalizedHilbertMatrix_apply, hvol n 0]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
      Nat.cast_zero, add_zero]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ -(1 - y) ^ (n + 1) / ((n : ℝ) + 1)) ((1 - x) ^ n) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
        HasDerivAt.const_sub 1 (hasDerivAt_id x)
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (1 - x) ^ n * (-1)) x := HasDerivAt.fun_pow h1 (n + 1)
      have h3 : HasDerivAt (fun y : ℝ ↦ -(1 - y) ^ (n + 1) / ((n : ℝ) + 1))
          (-(((n + 1 : ℕ) : ℝ) * (1 - x) ^ n * (-1)) / ((n : ℝ) + 1)) x :=
        HasDerivAt.div_const (HasDerivAt.neg h2) ((n : ℝ) + 1)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      convert h3 using 1
      push_cast
      field_simp [hn1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 1)]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero, one_pow]
    field_simp [hn1]
    ring
  | succ k ih =>
    have hstep : generalizedHilbertMatrix MeasureTheory.volume n (k + 1) =
        generalizedHilbertMatrix MeasureTheory.volume (n + 1) k := by
      rw [generalizedHilbertMatrix_apply, generalizedHilbertMatrix_apply, hvol n (k + 1),
        hvol (n + 1) k]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (n + 1) * y ^ (k + 1))
            (-(((n : ℝ) + 1) * ((1 - x) ^ n * x ^ (k + 1))) +
              ((k : ℝ) + 1) * ((1 - x) ^ (n + 1) * x ^ k)) x := by
        intro x _
        have h1 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (1 - x) ^ n * (-1)) x :=
          HasDerivAt.fun_pow (HasDerivAt.const_sub 1 (hasDerivAt_id x)) (n + 1)
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * x ^ k * 1) x :=
          HasDerivAt.fun_pow (hasDerivAt_id x) (k + 1)
        have h12 := HasDerivAt.mul h1 h2
        convert h12 using 1
        push_cast
        ring
      have hint1 : IntervalIntegrable
          (fun x : ℝ ↦ ((n : ℝ) + 1) * ((1 - x) ^ n * x ^ (k + 1)))
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul
          (((continuous_const.sub continuous_id).pow n).mul
            (continuous_id.pow (k + 1)))).intervalIntegrable 0 1
      have hint1n : IntervalIntegrable
          (fun x : ℝ ↦ -(((n : ℝ) + 1) * ((1 - x) ^ n * x ^ (k + 1))))
          MeasureTheory.volume 0 1 := hint1.neg
      have hint2 : IntervalIntegrable
          (fun x : ℝ ↦ ((k : ℝ) + 1) * ((1 - x) ^ (n + 1) * x ^ k))
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul
          (((continuous_const.sub continuous_id).pow (n + 1)).mul
            (continuous_id.pow k))).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1n.add hint2)
      simp only [sub_self, zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero k),
        zero_mul, mul_zero, sub_zero] at hftc
      rw [intervalIntegral.integral_add hint1n hint2, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
      have hibp : ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, (1 - x) ^ n * x ^ (k + 1)) =
          ((k : ℝ) + 1) * (∫ x in (0 : ℝ)..1, (1 - x) ^ (n + 1) * x ^ k) := by linarith
      have hchoose_nat : (n + (k + 1)).choose (k + 1) * (k + 1) =
          (n + 1 + k).choose k * (n + 1) := by
        have h1 : (n + k + 1) * (n + k).choose k =
            (n + (k + 1)).choose (k + 1) * (k + 1) := by
          simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (n + k) k
        have h2 : (n + k + 1) * (n + k).choose n =
            (n + 1 + k).choose (n + 1) * (n + 1) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            Nat.add_one_mul_choose_eq (n + k) n
        have hsym1 : (n + 1 + k).choose k = (n + 1 + k).choose (n + 1) :=
          (Nat.choose_symm_add).symm
        have hsym2 : (n + k).choose k = (n + k).choose n :=
          (Nat.choose_symm_add).symm
        rw [hsym1]
        rw [hsym2] at h1
        omega
      have hchoose : (((n + (k + 1)).choose (k + 1) : ℝ)) * ((k : ℝ) + 1) =
          (((n + 1 + k).choose k : ℝ)) * ((n : ℝ) + 1) := by exact_mod_cast hchoose_nat
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      calc (((n + (k + 1)).choose (k + 1) : ℝ)) *
            (∫ x in (0 : ℝ)..1, (1 - x) ^ n * x ^ (k + 1))
          = ((((n + (k + 1)).choose (k + 1) : ℝ)) * ((k : ℝ) + 1)) *
              (((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, (1 - x) ^ n * x ^ (k + 1))) /
              (((k : ℝ) + 1) * ((n : ℝ) + 1)) := by field_simp [hn1, hk1]
        _ = ((((n + 1 + k).choose k : ℝ)) * ((n : ℝ) + 1)) *
              (((k : ℝ) + 1) * (∫ x in (0 : ℝ)..1, (1 - x) ^ (n + 1) * x ^ k)) /
              (((k : ℝ) + 1) * ((n : ℝ) + 1)) := by rw [hchoose, hibp]
        _ = (((n + 1 + k).choose k : ℝ)) *
              (∫ x in (0 : ℝ)..1, (1 - x) ^ (n + 1) * x ^ k) := by field_simp [hn1, hk1]
    rw [hstep, ih (n + 1)]
    push_cast
    ring

/-! ### Section 2: Bounded infinite-matrix operators on $\ell^p$ -/

/-- An infinite real matrix `A` acts as a bounded linear operator on `ℓ^p` (`lp (fun _ : ℕ ↦ ℝ) p`)
when there is a continuous linear map `T` on `ℓ^p` such that for every `c ∈ ℓ^p` and row `n`,
the partial sums `∑ k ∈ Finset.range N, A n k * c k` converge to `(T c) n` as `N → ∞`. -/
def IsBoundedLpMatrixOp (A : ℕ → ℕ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ T : lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p,
    ∀ (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ),
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)
        Filter.atTop (nhds (T c n))

theorem isBoundedLpMatrixOp_def (A : ℕ → ℕ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp A p ↔
      ∃ T : lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p,
        ∀ (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ),
          Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)
            Filter.atTop (nhds (T c n)) :=
  Iff.rfl

/-- Uniqueness of the continuous linear operator on `ℓ^p` induced by an infinite matrix `A`. -/
theorem lpMatrixOp_unique {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T₁ T₂ : lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p}
    (h₁ : ∀ (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ),
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)
        Filter.atTop (nhds (T₁ c n)))
    (h₂ : ∀ (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ),
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)
        Filter.atTop (nhds (T₂ c n))) :
    T₁ = T₂ := by
  ext c n
  exact tendsto_nhds_unique (h₁ c n) (h₂ c n)

/-- The canonical continuous linear operator on `ℓ^p` induced by a matrix `A` satisfying
`IsBoundedLpMatrixOp A p`. -/
noncomputable def lpMatrixOp (A : ℕ → ℕ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp A p) :
    lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p :=
  h.choose

/-- Row partial sums of `A` applied to `c ∈ ℓ^p` converge to `(lpMatrixOp A p h c) n`. -/
theorem lpMatrixOp_tendsto {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp A p) (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)
      Filter.atTop (nhds (lpMatrixOp A p h c n)) :=
  h.choose_spec c n

/-- Characterization of `lpMatrixOp A p h` by coordinatewise partial-sum limits. -/
theorem lpMatrixOp_eq_of_tendsto {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp A p)
    {T : lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p}
    (hT : ∀ (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ),
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)
        Filter.atTop (nhds (T c n))) :
    lpMatrixOp A p h = T :=
  lpMatrixOp_unique (lpMatrixOp_tendsto h) hT

/-- Whenever `k ↦ A n k * c k` is summable, `lpMatrixOp A p h c n` equals its `tsum`. -/
theorem lpMatrixOp_apply_of_summable {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp A p) {c : lp (fun _ : ℕ ↦ ℝ) p} {n : ℕ}
    (hs : Summable (fun k : ℕ ↦ A n k * c k)) :
    lpMatrixOp A p h c n = ∑' k : ℕ, A n k * c k :=
  tendsto_nhds_unique (lpMatrixOp_tendsto h c n) hs.hasSum.tendsto_sum_nat

private lemma memℓp_of_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ℕ → ℝ}
    (hg : Memℓp g p) (hfg : ∀ k : ℕ, ‖f k‖ ≤ ‖g k‖) : Memℓp f p := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [memℓp_infty_iff] at hg ⊢
    obtain ⟨M, hM⟩ := hg
    exact ⟨M, Set.forall_mem_range.2 fun k ↦ (hfg k).trans (hM ⟨k, rfl⟩)⟩
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [memℓp_gen_iff hp_pos] at hg ⊢
    exact Summable.of_nonneg_of_le (fun k ↦ by positivity)
      (fun k ↦ Real.rpow_le_rpow (norm_nonneg _) (hfg k) hp_pos.le) hg

/-- Automatic continuity (Closed-Graph equivalence): `A` induces a bounded linear operator on `ℓ^p`
if and only if `A` belongs to the sequence matrix class `(ℓ^p, ℓ^p)`. -/
theorem isBoundedLpMatrixOp_iff_memMatrixClass
    (A : ℕ → ℕ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp A p ↔
      SequenceSpace.MemMatrixClass A
        (Set.range (SequenceSpace.lpToSeqLM ℝ p))
        (Set.range (SequenceSpace.lpToSeqLM ℝ p)) := by
  constructor
  · rintro ⟨T, hT⟩
    rw [SequenceSpace.memMatrixClass_iff]
    refine ⟨fun n ↦ SequenceSpace.mem_betaDual_iff.2 ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩
      rw [SequenceSpace.memCSSeq_def]
      refine ⟨T c n, ?_⟩
      simpa only [Function.comp_def, SequenceSpace.lpToSeqLM_apply] using
        (hT c n).comp (tendsto_add_atTop_nat 1)
    · rintro _ ⟨c, rfl⟩
      refine ⟨T c, funext fun n ↦ ?_⟩
      rw [SequenceSpace.lpToSeqLM_apply, SequenceSpace.matrixTransform_apply]
      exact (SequenceSpace.seriesLim_eq_of_tendsto <| by
        simpa only [Function.comp_def, SequenceSpace.lpToSeqLM_apply] using
          (hT c n).comp (tendsto_add_atTop_nat 1)).symm
  · intro hA
    let T := SequenceSpace.matrixTransformCLM
      (SequenceSpace.isBKSpace_lp ℝ p) (SequenceSpace.isBKSpace_lp ℝ p) hA
    refine ⟨T, fun c n ↦ ?_⟩
    have hrow : SequenceSpace.MemCSSeq (fun k : ℕ ↦ A n k * c k) := by
      simpa only [SequenceSpace.lpToSeqLM_apply] using
        SequenceSpace.mem_betaDual_iff.1
          ((SequenceSpace.memMatrixClass_iff.1 hA).1 n)
          (SequenceSpace.lpToSeqLM ℝ p c) ⟨c, rfl⟩
    have hval : T c n = SequenceSpace.seriesLim (fun k : ℕ ↦ A n k * c k) := by
      have hseq := congrFun
        (SequenceSpace.matrixTransformCLM_apply
          (SequenceSpace.isBKSpace_lp ℝ p) (SequenceSpace.isBKSpace_lp ℝ p) hA c) n
      simpa only [SequenceSpace.lpToSeqLM_apply, SequenceSpace.matrixTransform_apply] using hseq
    rw [hval, ← tendsto_add_atTop_iff_nat 1]
    exact hrow.tendsto_sum_seriesLim

/-- Agreement of `lpMatrixOp` with `SequenceSpace.matrixTransformCLM` on `ℓ^p`. -/
theorem lpMatrixOp_eq_matrixTransformCLM
    {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : IsBoundedLpMatrixOp A p) :
    lpMatrixOp A p h =
      SequenceSpace.matrixTransformCLM
        (SequenceSpace.isBKSpace_lp ℝ p) (SequenceSpace.isBKSpace_lp ℝ p)
        ((isBoundedLpMatrixOp_iff_memMatrixClass A p).1 h) := by
  let hA := (isBoundedLpMatrixOp_iff_memMatrixClass A p).1 h
  refine lpMatrixOp_eq_of_tendsto h fun c n ↦ ?_
  have hrow : SequenceSpace.MemCSSeq (fun k : ℕ ↦ A n k * c k) := by
    simpa only [SequenceSpace.lpToSeqLM_apply] using
      SequenceSpace.mem_betaDual_iff.1
        ((SequenceSpace.memMatrixClass_iff.1 hA).1 n)
        (SequenceSpace.lpToSeqLM ℝ p c) ⟨c, rfl⟩
  have hseq := congrFun
    (SequenceSpace.matrixTransformCLM_apply
      (SequenceSpace.isBKSpace_lp ℝ p) (SequenceSpace.isBKSpace_lp ℝ p) hA c) n
  simp only [SequenceSpace.lpToSeqLM_apply, SequenceSpace.matrixTransform_apply] at hseq
  rw [hseq, ← tendsto_add_atTop_iff_nat 1]
  exact hrow.tendsto_sum_seriesLim

/-- Pointwise mapping characterization: `A` induces a bounded operator on `ℓ^p` if and only if for
every `c ∈ ℓ^p`, each row series converges and the sequence of row limits belongs to `ℓ^p`. -/
theorem isBoundedLpMatrixOp_iff_forall_maps_to
    (A : ℕ → ℕ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp A p ↔
      ∀ c : lp (fun _ : ℕ ↦ ℝ) p,
        (∀ n : ℕ, ∃ s : ℝ,
          Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)
            Filter.atTop (nhds s)) ∧
        Memℓp (fun n : ℕ ↦
          limUnder Filter.atTop (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)) p := by
  rw [isBoundedLpMatrixOp_iff_memMatrixClass, SequenceSpace.memMatrixClass_iff]
  constructor
  · rintro ⟨hbeta, hmap⟩ c
    have hconv : ∀ n : ℕ, ∃ s : ℝ,
        Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)
          Filter.atTop (nhds s) := fun n ↦ by
      have hcs : SequenceSpace.MemCSSeq (fun k : ℕ ↦ A n k * c k) := by
        simpa only [SequenceSpace.lpToSeqLM_apply] using
          SequenceSpace.mem_betaDual_iff.1 (hbeta n) (SequenceSpace.lpToSeqLM ℝ p c) ⟨c, rfl⟩
      obtain ⟨s, hs⟩ := (SequenceSpace.memCSSeq_def _).1 hcs
      exact ⟨s, (tendsto_add_atTop_iff_nat 1).1 hs⟩
    refine ⟨hconv, ?_⟩
    obtain ⟨d, hd⟩ := hmap (SequenceSpace.lpToSeqLM ℝ p c) ⟨c, rfl⟩
    have heq : (fun n : ℕ ↦
        limUnder Filter.atTop (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)) = ⇑d := by
      ext n
      obtain ⟨s, hs⟩ := hconv n
      have h1 : limUnder Filter.atTop (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k) = s :=
        hs.limUnder_eq
      have h2 : d n = s := by
        have hdn := congrFun hd n
        simp only [SequenceSpace.lpToSeqLM_apply, SequenceSpace.matrixTransform_apply] at hdn
        rw [hdn]
        exact SequenceSpace.seriesLim_eq_of_tendsto <| by
          simpa only [Function.comp_def] using hs.comp (tendsto_add_atTop_nat 1)
      rw [h1, h2]
    rw [heq]
    exact lp.memℓp d
  · intro hc
    refine ⟨fun n ↦ SequenceSpace.mem_betaDual_iff.2 ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩
      obtain ⟨s, hs⟩ := (hc c).1 n
      rw [SequenceSpace.memCSSeq_def]
      refine ⟨s, ?_⟩
      simpa only [Function.comp_def, SequenceSpace.lpToSeqLM_apply] using
        hs.comp (tendsto_add_atTop_nat 1)
    · rintro _ ⟨c, rfl⟩
      refine ⟨⟨fun n : ℕ ↦
        limUnder Filter.atTop (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k), (hc c).2⟩, ?_⟩
      ext n
      obtain ⟨s, hs⟩ := (hc c).1 n
      simp only [SequenceSpace.lpToSeqLM_apply, SequenceSpace.matrixTransform_apply]
      rw [hs.limUnder_eq]
      exact (SequenceSpace.seriesLim_eq_of_tendsto <| by
        simpa only [Function.comp_def, SequenceSpace.lpToSeqLM_apply] using
          hs.comp (tendsto_add_atTop_nat 1)).symm

/-- Every row series `k ↦ A n k * c k` of a bounded `ℓ^p` matrix operator converges absolutely
(and hence unconditionally), because `ℓ^p` is solid under coordinate sign changes. -/
theorem summable_norm_row_mul_of_isBoundedLpMatrixOp
    {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp A p) (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    Summable (fun k : ℕ ↦ |A n k * c k|) := by
  let x : ℕ → ℝ := fun k ↦ if 0 ≤ A n k * c k then c k else -c k
  have hx : Memℓp x p := memℓp_of_norm_le (lp.memℓp c) fun k ↦ by
    dsimp only [x]
    split_ifs <;> simp
  let c' : lp (fun _ : ℕ ↦ ℝ) p := ⟨x, hx⟩
  have hterm : ∀ k : ℕ, A n k * c' k = |A n k * c k| := fun k ↦ by
    change A n k * (if 0 ≤ A n k * c k then c k else -c k) = |A n k * c k|
    split_ifs with h0
    · exact (abs_of_nonneg h0).symm
    · rw [mul_neg, abs_of_neg (not_le.1 h0)]
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, |A n k * c k|)
      Filter.atTop (nhds (lpMatrixOp A p h c' n)) := by
    simpa only [hterm] using lpMatrixOp_tendsto h c' n
  refine summable_of_sum_range_le (c := lpMatrixOp A p h c' n) (fun k ↦ abs_nonneg _) fun N ↦ ?_
  refine ge_of_tendsto htend (Filter.eventually_atTop.2 ⟨N, fun M hNM ↦ ?_⟩)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun _ _ _ ↦ abs_nonneg _

/-- Unconditional summability of every row `k ↦ A n k * c k` when `IsBoundedLpMatrixOp A p`. -/
theorem summable_row_mul_of_isBoundedLpMatrixOp
    {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp A p) (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    Summable (fun k : ℕ ↦ A n k * c k) :=
  (summable_norm_row_mul_of_isBoundedLpMatrixOp h c n).of_abs

@[simp, grind =]
theorem lpMatrixOp_apply {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp A p) (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    lpMatrixOp A p h c n = ∑' k : ℕ, A n k * c k :=
  lpMatrixOp_apply_of_summable h (summable_row_mul_of_isBoundedLpMatrixOp h c n)

/-- Unconditional `HasSum` form of row evaluation for `lpMatrixOp`. -/
theorem hasSum_row_mul_of_isBoundedLpMatrixOp
    {A : ℕ → ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp A p) (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    HasSum (fun k : ℕ ↦ A n k * c k) (lpMatrixOp A p h c n) := by
  rw [lpMatrixOp_apply]
  exact (summable_row_mul_of_isBoundedLpMatrixOp h c n).hasSum

/-- Unconditional `Summable` and `tsum` characterization of bounded matrix operators on `ℓ^p` for
all `1 ≤ p ≤ ∞`. -/
theorem isBoundedLpMatrixOp_iff_summable_and_memℓp
    (A : ℕ → ℕ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp A p ↔
      ∀ c : lp (fun _ : ℕ ↦ ℝ) p,
        (∀ n : ℕ, Summable (fun k : ℕ ↦ A n k * c k)) ∧
        Memℓp (fun n : ℕ ↦ ∑' k : ℕ, A n k * c k) p := by
  constructor
  · intro h c
    refine ⟨summable_row_mul_of_isBoundedLpMatrixOp h c, ?_⟩
    have heq : (fun n : ℕ ↦ ∑' k : ℕ, A n k * c k) = ⇑(lpMatrixOp A p h c) :=
      funext fun n ↦ (lpMatrixOp_apply h c n).symm
    rw [heq]
    exact lp.memℓp (lpMatrixOp A p h c)
  · intro hc
    rw [isBoundedLpMatrixOp_iff_forall_maps_to]
    intro c
    refine ⟨fun n ↦ ⟨∑' k : ℕ, A n k * c k, ((hc c).1 n).hasSum.tendsto_sum_nat⟩, ?_⟩
    have heq : (fun n : ℕ ↦
        limUnder Filter.atTop (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A n k * c k)) =
        fun n : ℕ ↦ ∑' k : ℕ, A n k * c k :=
      funext fun n ↦ (((hc c).1 n).hasSum.tendsto_sum_nat).limUnder_eq
    rw [heq]
    exact (hc c).2

/-- Positivity reduction for nonnegative matrices: if `0 ≤ A n k` for all `n, k`, and for every
entrywise nonnegative `c ∈ ℓ^p` each row series `∑_k A_{n,k} c_k` is summable and the output
sequence belongs to `ℓ^p` with `ℓ^p` norm at most `C * ‖c‖` (`0 ≤ C`), then `A` induces a bounded
operator on all of `ℓ^p` with operator norm at most `C`. -/
theorem isBoundedLpMatrixOp_of_nonneg
    {A : ℕ → ℕ → ℝ} (hA : ∀ n k : ℕ, 0 ≤ A n k)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ c : lp (fun _ : ℕ ↦ ℝ) p, (∀ k : ℕ, 0 ≤ c k) →
      (∀ n : ℕ, Summable (fun k : ℕ ↦ A n k * c k)) ∧
      ∃ hc_out : Memℓp (fun n : ℕ ↦ ∑' k : ℕ, A n k * c k) p,
        ‖(⟨fun n : ℕ ↦ ∑' k : ℕ, A n k * c k, hc_out⟩ : lp (fun _ : ℕ ↦ ℝ) p)‖ ≤ C * ‖c‖) :
    ∃ h : IsBoundedLpMatrixOp A p, ‖lpMatrixOp A p h‖ ≤ C := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have habs_mem : ∀ c : lp (fun _ : ℕ ↦ ℝ) p, Memℓp (fun k : ℕ ↦ |c k|) p :=
    fun c ↦ memℓp_of_norm_le (lp.memℓp c) fun k ↦ by simp
  have habs_norm : ∀ c : lp (fun _ : ℕ ↦ ℝ) p,
      ‖(⟨fun k : ℕ ↦ |c k|, habs_mem c⟩ : lp (fun _ : ℕ ↦ ℝ) p)‖ ≤ ‖c‖ := by
    intro c
    let c_abs : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun k : ℕ ↦ |c k|, habs_mem c⟩
    rcases eq_or_ne p ⊤ with rfl | hptop
    · refine lp.norm_le_of_forall_le (norm_nonneg c) fun k ↦ ?_
      simpa [c_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero c k
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [show (⟨fun k : ℕ ↦ |c k|, habs_mem c⟩ : lp (fun _ : ℕ ↦ ℝ) p) = c_abs from rfl,
        lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
      refine Real.rpow_le_rpow (tsum_nonneg fun k ↦ by positivity) ?_ (by positivity)
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((lp.memℓp c_abs).summable hp_pos) ((lp.memℓp c).summable hp_pos)
      change ‖|c k|‖ ^ p.toReal ≤ ‖c k‖ ^ p.toReal
      simp
  have hBdd : IsBoundedLpMatrixOp A p := by
    rw [isBoundedLpMatrixOp_iff_summable_and_memℓp]
    intro c
    let c_abs : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun k : ℕ ↦ |c k|, habs_mem c⟩
    obtain ⟨hsum_abs, hc_out_abs, _⟩ := hpos c_abs (fun k ↦ abs_nonneg (c k))
    have hsum : ∀ n : ℕ, Summable (fun k : ℕ ↦ A n k * c k) := fun n ↦
      Summable.of_norm_bounded (hsum_abs n) fun k ↦ by
        change |A n k * c k| ≤ A n k * |c k|
        rw [abs_mul, abs_of_nonneg (hA n k)]
    refine ⟨hsum, memℓp_of_norm_le hc_out_abs fun n ↦ ?_⟩
    have hnonneg_out : 0 ≤ ∑' k : ℕ, A n k * c_abs k :=
      tsum_nonneg fun k ↦ mul_nonneg (hA n k) (abs_nonneg (c k))
    rw [Real.norm_of_nonneg hnonneg_out]
    calc ‖∑' k : ℕ, A n k * c k‖
        ≤ ∑' k : ℕ, ‖A n k * c k‖ := norm_tsum_le_tsum_norm (hsum n).norm
      _ = ∑' k : ℕ, A n k * c_abs k := by
          change _ = ∑' k : ℕ, A n k * |c k|
          congr 1; ext k
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA n k)]
  refine ⟨hBdd, ContinuousLinearMap.opNorm_le_bound _ hC fun c ↦ ?_⟩
  let c_abs : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun k : ℕ ↦ |c k|, habs_mem c⟩
  obtain ⟨_, hc_out_abs, hnorm_abs⟩ := hpos c_abs (fun k ↦ abs_nonneg (c k))
  let d_abs : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun n : ℕ ↦ ∑' k : ℕ, A n k * c_abs k, hc_out_abs⟩
  have hcoord_le : ∀ n : ℕ, ‖lpMatrixOp A p hBdd c n‖ ≤ d_abs n := fun n ↦ by
    rw [lpMatrixOp_apply]
    calc ‖∑' k : ℕ, A n k * c k‖
        ≤ ∑' k : ℕ, ‖A n k * c k‖ :=
          norm_tsum_le_tsum_norm (summable_row_mul_of_isBoundedLpMatrixOp hBdd c n).norm
      _ = d_abs n := by
          change _ = ∑' k : ℕ, A n k * |c k|
          congr 1; ext k
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA n k)]
  have hle_d : ‖lpMatrixOp A p hBdd c‖ ≤ ‖d_abs‖ := by
    rcases eq_or_ne p ⊤ with rfl | hptop
    · refine lp.norm_le_of_forall_le (norm_nonneg d_abs) fun n ↦ ?_
      refine (hcoord_le n).trans ?_
      exact (le_abs_self (d_abs n)).trans
        (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero d_abs n)
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
      have hd_nonneg : ∀ n : ℕ, 0 ≤ d_abs n := fun n ↦
        (norm_nonneg (lpMatrixOp A p hBdd c n)).trans (hcoord_le n)
      refine Real.rpow_le_rpow (tsum_nonneg fun n ↦ by positivity) ?_ (by positivity)
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        ((lp.memℓp (lpMatrixOp A p hBdd c)).summable hp_pos) ((lp.memℓp d_abs).summable hp_pos)
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
      rw [Real.norm_of_nonneg (hd_nonneg n)]
      exact hcoord_le n
  exact hle_d.trans (hnorm_abs.trans (mul_le_mul_of_nonneg_left (habs_norm c) hC))

/-! ### Section 3: The generalized Hilbert norm integral $\mathcal{N}_p^\mu$ -/

/-- Extended-real integrand `(1 - t)^{-(1 - 1/p)} * t^{-1/p}` on `unitInterval` for
`1 ≤ p ≤ ∞`, using `ℝ≥0∞` real powers so that `0 ^ 0 = 1` and `0 ^ (-r) = ⊤` for `r > 0`. -/
noncomputable def generalizedHilbertWeight (p : ℝ≥0∞) (t : unitInterval) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - (t : ℝ))) ^ (-(1 - p⁻¹.toReal)) *
    (ENNReal.ofReal (t : ℝ)) ^ (-p⁻¹.toReal)

theorem generalizedHilbertWeight_def (p : ℝ≥0∞) (t : unitInterval) :
    generalizedHilbertWeight p t =
      (ENNReal.ofReal (1 - (t : ℝ))) ^ (-(1 - p⁻¹.toReal)) *
        (ENNReal.ofReal (t : ℝ)) ^ (-p⁻¹.toReal) :=
  (rfl)

/-- Measurability of `generalizedHilbertWeight p` on `unitInterval`. -/
@[fun_prop]
theorem measurable_generalizedHilbertWeight (p : ℝ≥0∞) :
    Measurable (generalizedHilbertWeight p) := by
  rw [funext (generalizedHilbertWeight_def p)]
  refine Measurable.mul ?_ ?_
  · exact ((measurable_const.sub measurable_subtype_coe).ennreal_ofReal).pow_const _
  · exact (measurable_subtype_coe.ennreal_ofReal).pow_const _

/-- At `p = 1`, `generalizedHilbertWeight 1 t = (ENNReal.ofReal t)⁻¹` for all `t ∈ [0, 1]`. -/
@[simp, grind =]
theorem generalizedHilbertWeight_one (t : unitInterval) :
    generalizedHilbertWeight 1 t = (ENNReal.ofReal (t : ℝ))⁻¹ := by
  rw [generalizedHilbertWeight_def]
  simp [ENNReal.rpow_neg]

/-- At `p = ⊤`, `generalizedHilbertWeight ⊤ t = (ENNReal.ofReal (1 - t))⁻¹` for all `t ∈ [0, 1]`.
-/
@[simp, grind =]
theorem generalizedHilbertWeight_top (t : unitInterval) :
    generalizedHilbertWeight ⊤ t = (ENNReal.ofReal (1 - (t : ℝ)))⁻¹ := by
  rw [generalizedHilbertWeight_def]
  simp [ENNReal.rpow_neg]

/-- At `t = 0`, `generalizedHilbertWeight p 0 = ⊤` whenever `p ≠ ⊤` (`0 < p`, e.g. `1 ≤ p < ⊤`).
-/
theorem generalizedHilbertWeight_zero_of_pos {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) :
    generalizedHilbertWeight p 0 = ⊤ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_inv_neg : -p⁻¹.toReal < 0 := by
    rw [ENNReal.toReal_inv]
    exact neg_lt_zero.2 (inv_pos.2 hp_pos)
  rw [generalizedHilbertWeight_def, Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one,
    ENNReal.one_rpow, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hp_inv_neg, one_mul]

/-- At `t = 1`, `generalizedHilbertWeight p 1 = ⊤` whenever `1 < p`. -/
theorem generalizedHilbertWeight_one_of_one_lt {p : ℝ≥0∞} (hp : 1 < p) :
    generalizedHilbertWeight p 1 = ⊤ := by
  have hlt : p⁻¹.toReal < 1 := by
    rcases eq_or_ne p ⊤ with rfl | hptop
    · simp
    · have hinv : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.2 hp
      exact (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.2 (zero_lt_one.trans hp).ne')
        ENNReal.one_ne_top).2 hinv
  have hneg : -(1 - p⁻¹.toReal) < 0 := neg_lt_zero.2 (sub_pos.2 hlt)
  rw [generalizedHilbertWeight_def, Set.Icc.coe_one, sub_self, ENNReal.ofReal_zero,
    ENNReal.ofReal_one, ENNReal.one_rpow, mul_one, ENNReal.zero_rpow_of_neg hneg]

/-- On the open interval `Set.Ioo (0 : unitInterval) 1`, `generalizedHilbertWeight p t` agrees with
`ENNReal.ofReal (1 / ((1 - t) ^ (1 - p⁻¹.toReal) * t ^ p⁻¹.toReal))`. -/
theorem generalizedHilbertWeight_of_mem_Ioo {p : ℝ≥0∞} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    generalizedHilbertWeight p t =
      ENNReal.ofReal (1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)) := by
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : 0 < 1 - (t : ℝ) := sub_pos.2 ht.2
  rw [generalizedHilbertWeight_def, ENNReal.ofReal_rpow_of_pos ht1,
    ENNReal.ofReal_rpow_of_pos ht0, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht1.le _)]
  congr 1
  rw [Real.rpow_neg ht1.le, Real.rpow_neg ht0.le, one_div, mul_inv]

/-- For a finite real exponent `p ≥ 1`, on `Set.Ioo (0 : unitInterval) 1` the weight equals
`ENNReal.ofReal (1 / ((1 - t) ^ (1 - 1 / p) * t ^ (1 / p)))`. -/
theorem generalizedHilbertWeight_ofReal_of_mem_Ioo {p : ℝ} (hp : 1 ≤ p) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    generalizedHilbertWeight (ENNReal.ofReal p) t =
      ENNReal.ofReal (1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinv : (ENNReal.ofReal p)⁻¹.toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  rw [generalizedHilbertWeight_of_mem_Ioo ht, hinv]

/-- The extended-real norm integral
`𝒩_p^μ = ∫⁻ t : unitInterval, generalizedHilbertWeight p t ∂μ`. -/
noncomputable def generalizedHilbertNormENNReal
    (μ : MeasureTheory.Measure unitInterval) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t : unitInterval, generalizedHilbertWeight p t ∂μ

theorem generalizedHilbertNormENNReal_def
    (μ : MeasureTheory.Measure unitInterval) (p : ℝ≥0∞) :
    generalizedHilbertNormENNReal μ p =
      ∫⁻ t : unitInterval, generalizedHilbertWeight p t ∂μ :=
  (rfl)

/-- Real-valued norm quantity `(generalizedHilbertNormENNReal μ p).toReal`. -/
noncomputable def generalizedHilbertNorm
    (μ : MeasureTheory.Measure unitInterval) (p : ℝ≥0∞) : ℝ :=
  (generalizedHilbertNormENNReal μ p).toReal

theorem generalizedHilbertNorm_def
    (μ : MeasureTheory.Measure unitInterval) (p : ℝ≥0∞) :
    generalizedHilbertNorm μ p = (generalizedHilbertNormENNReal μ p).toReal :=
  (rfl)

/-- The real-valued norm functional `generalizedHilbertNorm μ p` is nonnegative. -/
theorem generalizedHilbertNorm_nonneg
    (μ : MeasureTheory.Measure unitInterval) (p : ℝ≥0∞) :
    0 ≤ generalizedHilbertNorm μ p :=
  ENNReal.toReal_nonneg

/-- When `generalizedHilbertNormENNReal μ p` is finite, `ENNReal.ofReal` of `generalizedHilbertNorm`
recovers `generalizedHilbertNormENNReal`. -/
theorem ofReal_generalizedHilbertNorm
    {μ : MeasureTheory.Measure unitInterval} {p : ℝ≥0∞}
    (h : generalizedHilbertNormENNReal μ p ≠ ⊤) :
    ENNReal.ofReal (generalizedHilbertNorm μ p) = generalizedHilbertNormENNReal μ p :=
  ENNReal.ofReal_toReal h

private lemma unitInterval_univ_eq_Ioo_union :
    (Set.univ : Set unitInterval) =
      Set.Ioo (0 : unitInterval) 1 ∪ {(0 : unitInterval)} ∪ {(1 : unitInterval)} := by
  ext t
  simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, true_iff]
  rcases eq_or_lt_of_le (show (0 : unitInterval) ≤ t from t.2.1) with rfl | ht0
  · exact Or.inl (Or.inr rfl)
  · rcases eq_or_lt_of_le (show t ≤ (1 : unitInterval) from t.2.2) with rfl | ht1
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨ht0, ht1⟩)

private lemma unitInterval_Ioc_eq_Ioo_union :
    Set.Ioc (0 : unitInterval) 1 = Set.Ioo (0 : unitInterval) 1 ∪ {(1 : unitInterval)} := by
  ext t
  simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · exact Or.inr rfl
    · exact Or.inl ⟨ht0, ht1'⟩
  · rintro (⟨ht0, ht1⟩ | rfl)
    · exact ⟨ht0, ht1.le⟩
    · exact ⟨zero_lt_one, le_rfl⟩

private lemma unitInterval_Ico_eq_Ioo_union :
    Set.Ico (0 : unitInterval) 1 = Set.Ioo (0 : unitInterval) 1 ∪ {(0 : unitInterval)} := by
  ext t
  simp only [Set.mem_Ico, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · exact Or.inr rfl
    · exact Or.inl ⟨ht0', ht1⟩
  · rintro (⟨ht0, ht1⟩ | rfl)
    · exact ⟨ht0.le, ht1⟩
    · exact ⟨le_rfl, zero_lt_one⟩

/-- Decomposition of any `ℝ≥0∞`-valued Lebesgue integral on `unitInterval` into `(0, 1)` and the
two endpoints `0` and `1`. -/
theorem lintegral_unitInterval_eq_setLIntegral_Ioo_add
    (μ : MeasureTheory.Measure unitInterval) (g : unitInterval → ℝ≥0∞) :
    (∫⁻ t : unitInterval, g t ∂μ) =
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1, g t ∂μ) +
        g 0 * μ {(0 : unitInterval)} + g 1 * μ {(1 : unitInterval)} := by
  have hd1 : Disjoint (Set.Ioo (0 : unitInterval) 1) {(0 : unitInterval)} := by
    simp
  have hd2 : Disjoint (Set.Ioo (0 : unitInterval) 1 ∪ {(0 : unitInterval)})
      {(1 : unitInterval)} := by
    simp
  rw [← MeasureTheory.setLIntegral_univ, unitInterval_univ_eq_Ioo_union,
    MeasureTheory.lintegral_union (measurableSet_singleton _) hd2,
    MeasureTheory.lintegral_union (measurableSet_singleton _) hd1,
    MeasureTheory.lintegral_singleton, MeasureTheory.lintegral_singleton]

/-- Full decomposition of `generalizedHilbertNormENNReal μ p` into `(0, 1)` and endpoint
contributions. -/
theorem generalizedHilbertNormENNReal_eq_setLIntegral_Ioo_add
    (μ : MeasureTheory.Measure unitInterval) (p : ℝ≥0∞) :
    generalizedHilbertNormENNReal μ p =
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
        ENNReal.ofReal (1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)) ∂μ) +
        generalizedHilbertWeight p 0 * μ {(0 : unitInterval)} +
        generalizedHilbertWeight p 1 * μ {(1 : unitInterval)} := by
  rw [generalizedHilbertNormENNReal_def,
    lintegral_unitInterval_eq_setLIntegral_Ioo_add μ (generalizedHilbertWeight p)]
  congr 2
  exact MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo
    fun _ ht ↦ generalizedHilbertWeight_of_mem_Ioo ht

/-- When `μ` has no Dirac masses at `0` or `1`, `generalizedHilbertNormENNReal μ p` reduces to the
open-interval integral over `Set.Ioo 0 1`. -/
theorem generalizedHilbertNormENNReal_of_no_atoms
    {μ : MeasureTheory.Measure unitInterval}
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0) (p : ℝ≥0∞) :
    generalizedHilbertNormENNReal μ p =
      ∫⁻ t in Set.Ioo (0 : unitInterval) 1,
        ENNReal.ofReal (1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)) ∂μ := by
  rw [generalizedHilbertNormENNReal_eq_setLIntegral_Ioo_add, h0, h1, mul_zero, mul_zero,
    add_zero, add_zero]

/-- On `p = 1` with `μ {0} = 0`, `generalizedHilbertNormENNReal μ 1` equals the integral over
`Set.Ioc 0 1` and splits as `(∫⁻ t in Set.Ioo 0 1, t⁻¹ ∂μ) + μ {1}`. -/
theorem generalizedHilbertNormENNReal_one_of_measure_zero
    {μ : MeasureTheory.Measure unitInterval} (h0 : μ {(0 : unitInterval)} = 0) :
    generalizedHilbertNormENNReal μ 1 =
      ∫⁻ t in Set.Ioc (0 : unitInterval) 1, (ENNReal.ofReal (t : ℝ))⁻¹ ∂μ := by
  have hd : Disjoint (Set.Ioo (0 : unitInterval) 1) {(1 : unitInterval)} := by simp
  rw [generalizedHilbertNormENNReal_def,
    lintegral_unitInterval_eq_setLIntegral_Ioo_add μ (generalizedHilbertWeight 1),
    h0, mul_zero, add_zero, generalizedHilbertWeight_one, Set.Icc.coe_one, ENNReal.ofReal_one,
    inv_one, one_mul, unitInterval_Ioc_eq_Ioo_union,
    MeasureTheory.lintegral_union (measurableSet_singleton _) hd,
    MeasureTheory.lintegral_singleton, Set.Icc.coe_one, ENNReal.ofReal_one, inv_one, one_mul]
  congr 1
  exact MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo
    fun t _ ↦ generalizedHilbertWeight_one t

/-- Explicit split `(∫⁻ t in (0, 1), t⁻¹ ∂μ) + μ {1}` of the `(0, 1]` integral at `p = 1`. -/
theorem setLIntegral_Ioc_inv_eq_Ioo_add
    (μ : MeasureTheory.Measure unitInterval) :
    (∫⁻ t in Set.Ioc (0 : unitInterval) 1, (ENNReal.ofReal (t : ℝ))⁻¹ ∂μ) =
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1, ENNReal.ofReal ((t : ℝ)⁻¹) ∂μ) +
        μ {(1 : unitInterval)} := by
  have hd : Disjoint (Set.Ioo (0 : unitInterval) 1) {(1 : unitInterval)} := by simp
  rw [unitInterval_Ioc_eq_Ioo_union,
    MeasureTheory.lintegral_union (measurableSet_singleton _) hd,
    MeasureTheory.lintegral_singleton, Set.Icc.coe_one, ENNReal.ofReal_one, inv_one, one_mul]
  congr 1
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < (t : ℝ) := ht.1
  rw [ENNReal.ofReal_inv_of_pos ht0]

/-- On `p = ⊤` with `μ {1} = 0`, `generalizedHilbertNormENNReal μ ⊤` equals the integral over
`Set.Ico 0 1` and splits as `(∫⁻ t in Set.Ioo 0 1, (1 - t)⁻¹ ∂μ) + μ {0}`. -/
theorem generalizedHilbertNormENNReal_top_of_measure_one
    {μ : MeasureTheory.Measure unitInterval} (h1 : μ {(1 : unitInterval)} = 0) :
    generalizedHilbertNormENNReal μ ⊤ =
      ∫⁻ t in Set.Ico (0 : unitInterval) 1, (ENNReal.ofReal (1 - (t : ℝ)))⁻¹ ∂μ := by
  have hd : Disjoint (Set.Ioo (0 : unitInterval) 1) {(0 : unitInterval)} := by simp
  rw [generalizedHilbertNormENNReal_def,
    lintegral_unitInterval_eq_setLIntegral_Ioo_add μ (generalizedHilbertWeight ⊤),
    h1, mul_zero, add_zero, generalizedHilbertWeight_top, Set.Icc.coe_zero, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul, unitInterval_Ico_eq_Ioo_union,
    MeasureTheory.lintegral_union (measurableSet_singleton _) hd,
    MeasureTheory.lintegral_singleton, Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one,
    inv_one, one_mul]
  congr 1
  exact MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo
    fun t _ ↦ generalizedHilbertWeight_top t

/-- Explicit split `(∫⁻ t in (0, 1), (1 - t)⁻¹ ∂μ) + μ {0}` of the `[0, 1)` integral at `p = ⊤`. -/
theorem setLIntegral_Ico_one_sub_inv_eq_Ioo_add
    (μ : MeasureTheory.Measure unitInterval) :
    (∫⁻ t in Set.Ico (0 : unitInterval) 1, (ENNReal.ofReal (1 - (t : ℝ)))⁻¹ ∂μ) =
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1, ENNReal.ofReal ((1 - (t : ℝ))⁻¹) ∂μ) +
        μ {(0 : unitInterval)} := by
  have hd : Disjoint (Set.Ioo (0 : unitInterval) 1) {(0 : unitInterval)} := by simp
  rw [unitInterval_Ico_eq_Ioo_union,
    MeasureTheory.lintegral_union (measurableSet_singleton _) hd,
    MeasureTheory.lintegral_singleton, Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one,
    inv_one, one_mul]
  congr 1
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht1 : 0 < 1 - (t : ℝ) := sub_pos.2 ht.2
  rw [ENNReal.ofReal_inv_of_pos ht1]

/-- Unified finiteness characterization of `generalizedHilbertNormENNReal μ p` for any finite Borel
measure `μ` on `[0, 1]` and any `1 ≤ p ≤ ∞`: finiteness forces `μ {0} = 0` whenever `p ≠ ⊤`,
forces `μ {1} = 0` whenever `1 < p`, and requires the open-interval integral over `(0, 1)` to be
finite. -/
theorem generalizedHilbertNormENNReal_lt_top_iff
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    generalizedHilbertNormENNReal μ p < ⊤ ↔
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
        ENNReal.ofReal (1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)) ∂μ) < ⊤ ∧
      (p ≠ ⊤ → μ {(0 : unitInterval)} = 0) ∧
      (1 < p → μ {(1 : unitInterval)} = 0) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  rw [generalizedHilbertNormENNReal_eq_setLIntegral_Ioo_add, ENNReal.add_lt_top, ENNReal.add_lt_top]
  refine ⟨fun ⟨⟨hIoo, h0⟩, h1⟩ ↦ ⟨hIoo, fun hptop ↦ ?_, fun hp_gt1 ↦ ?_⟩,
    fun ⟨hIoo, h0, h1⟩ ↦ ⟨⟨hIoo, ?_⟩, ?_⟩⟩
  · rw [generalizedHilbertWeight_zero_of_pos hp0 hptop] at h0
    by_contra hμ0
    exact (ENNReal.top_mul hμ0 ▸ h0.ne) rfl
  · rw [generalizedHilbertWeight_one_of_one_lt hp_gt1] at h1
    by_contra hμ1
    exact (ENNReal.top_mul hμ1 ▸ h1.ne) rfl
  · rcases eq_or_ne p ⊤ with rfl | hptop
    · simp only [generalizedHilbertWeight_top, Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one,
        inv_one, one_mul]
      exact measure_lt_top μ _
    · simp [h0 hptop]
  · rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
    · simp only [generalizedHilbertWeight_one, Set.Icc.coe_one, ENNReal.ofReal_one, inv_one,
        one_mul]
      exact measure_lt_top μ _
    · simp [h1 hp_gt1]

/-! ### Section 4: Endpoint Dirac masses and matrix decomposition -/

/-- The Dirac mass `c₀ = μ.real {0}` of a Borel measure `μ` on `[0, 1]` at `0`. -/
noncomputable def diracMassZero (μ : MeasureTheory.Measure unitInterval) : ℝ :=
  μ.real {(0 : unitInterval)}

theorem diracMassZero_def (μ : MeasureTheory.Measure unitInterval) :
    diracMassZero μ = μ.real {(0 : unitInterval)} :=
  (rfl)

/-- The Dirac mass `c₁ = μ.real {1}` of a Borel measure `μ` on `[0, 1]` at `1`. -/
noncomputable def diracMassOne (μ : MeasureTheory.Measure unitInterval) : ℝ :=
  μ.real {(1 : unitInterval)}

theorem diracMassOne_def (μ : MeasureTheory.Measure unitInterval) :
    diracMassOne μ = μ.real {(1 : unitInterval)} :=
  (rfl)

/-- The endpoint Dirac mass `diracMassZero μ` at `0` is nonnegative. -/
theorem diracMassZero_nonneg (μ : MeasureTheory.Measure unitInterval) :
    0 ≤ diracMassZero μ :=
  MeasureTheory.measureReal_nonneg

/-- The endpoint Dirac mass `diracMassOne μ` at `1` is nonnegative. -/
theorem diracMassOne_nonneg (μ : MeasureTheory.Measure unitInterval) :
    0 ≤ diracMassOne μ :=
  MeasureTheory.measureReal_nonneg

theorem diracMassZero_eq_zero_iff
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] :
    diracMassZero μ = 0 ↔ μ {(0 : unitInterval)} = 0 :=
  MeasureTheory.measureReal_eq_zero_iff

theorem diracMassOne_eq_zero_iff
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] :
    diracMassOne μ = 0 ↔ μ {(1 : unitInterval)} = 0 :=
  MeasureTheory.measureReal_eq_zero_iff

/-- For a finite Borel measure `μ` on `[0, 1]`, `ENNReal.ofReal (diracMassZero μ) = μ {0}`. -/
theorem ofReal_diracMassZero
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] :
    ENNReal.ofReal (diracMassZero μ) = μ {(0 : unitInterval)} :=
  MeasureTheory.ofReal_measureReal

/-- For a finite Borel measure `μ` on `[0, 1]`, `ENNReal.ofReal (diracMassOne μ) = μ {1}`. -/
theorem ofReal_diracMassOne
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] :
    ENNReal.ofReal (diracMassOne μ) = μ {(1 : unitInterval)} :=
  MeasureTheory.ofReal_measureReal

/-- Decomposition of the Bochner integral on `[0, 1]` into `(0, 1)` plus endpoint Dirac terms
`c₀ * f 0 + c₁ * f 1`. -/
theorem integral_unitInterval_eq_setIntegral_Ioo_add
    (μ : MeasureTheory.Measure unitInterval)
    {f : unitInterval → ℝ} (hf : MeasureTheory.Integrable f μ) :
    (∫ t : unitInterval, f t ∂μ) =
      (∫ t in Set.Ioo (0 : unitInterval) 1, f t ∂μ) +
        diracMassZero μ * f 0 + diracMassOne μ * f 1 := by
  have hd1 : Disjoint (Set.Ioo (0 : unitInterval) 1) {(0 : unitInterval)} := by simp
  have hd2 : Disjoint (Set.Ioo (0 : unitInterval) 1 ∪ {(0 : unitInterval)})
      {(1 : unitInterval)} := by simp
  have hsing : ∀ a : unitInterval, (∫ t in {a}, f t ∂μ) = μ.real {a} * f a := fun a ↦ by
    have hcongr : (∫ t in {a}, f t ∂μ) = ∫ _ in {a}, f a ∂μ :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_singleton a) fun t ht ↦
        congrArg f (Set.mem_singleton_iff.1 ht)
    rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [← MeasureTheory.setIntegral_univ, unitInterval_univ_eq_Ioo_union,
    MeasureTheory.setIntegral_union hd2 (measurableSet_singleton _) hf.integrableOn hf.integrableOn,
    MeasureTheory.setIntegral_union hd1 (measurableSet_singleton _) hf.integrableOn hf.integrableOn,
    hsing 0, hsing 1, diracMassZero_def, diracMassOne_def]

/-- The interior generalized Hilbert matrix `C̃^μ`, obtained by integrating over `(0, 1)`. -/
noncomputable def interiorHilbertMatrix
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) : ℝ :=
  ((n + k).choose k : ℝ) *
    ∫ t in Set.Ioo (0 : unitInterval) 1, (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k ∂μ

theorem interiorHilbertMatrix_def (μ : MeasureTheory.Measure unitInterval) :
    interiorHilbertMatrix μ =
      fun n k ↦ ((n + k).choose k : ℝ) *
        ∫ t in Set.Ioo (0 : unitInterval) 1, (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k ∂μ :=
  (rfl)

@[simp, grind =]
theorem interiorHilbertMatrix_apply
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    interiorHilbertMatrix μ n k =
      ((n + k).choose k : ℝ) *
        ∫ t in Set.Ioo (0 : unitInterval) 1, (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k ∂μ :=
  (rfl)

/-- `interiorHilbertMatrix μ` is literally `generalizedHilbertMatrix` for the restricted measure
`μ.restrict (Set.Ioo 0 1)`. -/
theorem interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict
    (μ : MeasureTheory.Measure unitInterval) :
    interiorHilbertMatrix μ =
      generalizedHilbertMatrix (μ.restrict (Set.Ioo (0 : unitInterval) 1)) :=
  (rfl)

/-- The restricted measure `μ.restrict (Set.Ioo 0 1)` has zero mass at `0`. -/
theorem restrict_Ioo_singleton_zero (μ : MeasureTheory.Measure unitInterval) :
    (μ.restrict (Set.Ioo (0 : unitInterval) 1)) {(0 : unitInterval)} = 0 := by
  rw [MeasureTheory.Measure.restrict_apply (measurableSet_singleton _)]
  simp

/-- The restricted measure `μ.restrict (Set.Ioo 0 1)` has zero mass at `1`. -/
theorem restrict_Ioo_singleton_one (μ : MeasureTheory.Measure unitInterval) :
    (μ.restrict (Set.Ioo (0 : unitInterval) 1)) {(1 : unitInterval)} = 0 := by
  rw [MeasureTheory.Measure.restrict_apply (measurableSet_singleton _)]
  simp

/-- Every entry of `interiorHilbertMatrix μ` is nonnegative. -/
theorem interiorHilbertMatrix_nonneg
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    0 ≤ interiorHilbertMatrix μ n k :=
  generalizedHilbertMatrix_nonneg (μ.restrict (Set.Ioo (0 : unitInterval) 1)) n k

/-- The endpoint generalized Hilbert matrix `Ĉ^μ` capturing the Dirac masses `c₀` at `0` and `c₁`
at `1`. -/
noncomputable def endpointHilbertMatrix
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) : ℝ :=
  if n = 0 then
    if k = 0 then diracMassZero μ + diracMassOne μ else diracMassOne μ
  else
    if k = 0 then diracMassZero μ else 0

theorem endpointHilbertMatrix_def (μ : MeasureTheory.Measure unitInterval) :
    endpointHilbertMatrix μ =
      fun n k ↦
        if n = 0 then
          if k = 0 then diracMassZero μ + diracMassOne μ else diracMassOne μ
        else
          if k = 0 then diracMassZero μ else 0 :=
  (rfl)

theorem endpointHilbertMatrix_apply
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    endpointHilbertMatrix μ n k =
      if n = 0 then
        if k = 0 then diracMassZero μ + diracMassOne μ else diracMassOne μ
      else
        if k = 0 then diracMassZero μ else 0 :=
  (rfl)

@[simp, grind =]
theorem endpointHilbertMatrix_zero_zero (μ : MeasureTheory.Measure unitInterval) :
    endpointHilbertMatrix μ 0 0 = diracMassZero μ + diracMassOne μ :=
  (rfl)

@[simp, grind =]
theorem endpointHilbertMatrix_zero_succ (μ : MeasureTheory.Measure unitInterval) (k : ℕ) :
    endpointHilbertMatrix μ 0 (k + 1) = diracMassOne μ :=
  (rfl)

@[simp, grind =]
theorem endpointHilbertMatrix_succ_zero (μ : MeasureTheory.Measure unitInterval) (n : ℕ) :
    endpointHilbertMatrix μ (n + 1) 0 = diracMassZero μ :=
  (rfl)

@[simp, grind =]
theorem endpointHilbertMatrix_succ_succ (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    endpointHilbertMatrix μ (n + 1) (k + 1) = 0 :=
  (rfl)

/-- Every entry of `endpointHilbertMatrix μ` is nonnegative. -/
theorem endpointHilbertMatrix_nonneg
    (μ : MeasureTheory.Measure unitInterval) (n k : ℕ) :
    0 ≤ endpointHilbertMatrix μ n k := by
  rw [endpointHilbertMatrix_apply]
  split_ifs
  · exact add_nonneg (diracMassZero_nonneg μ) (diracMassOne_nonneg μ)
  · exact diracMassOne_nonneg μ
  · exact diracMassZero_nonneg μ
  · exact le_rfl

/-- Matrix decomposition `C^μ = C̃^μ + Ĉ^μ` into interior and endpoint parts. -/
theorem generalizedHilbertMatrix_eq_interior_add_endpoint
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] (n k : ℕ) :
    generalizedHilbertMatrix μ n k =
      interiorHilbertMatrix μ n k + endpointHilbertMatrix μ n k := by
  rw [generalizedHilbertMatrix_apply,
    integral_unitInterval_eq_setIntegral_Ioo_add μ (integrable_one_sub_pow_mul_pow μ n k),
    interiorHilbertMatrix_apply, endpointHilbertMatrix_apply]
  rcases eq_or_ne n 0 with rfl | hn <;> rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
      mul_one]
    ring
  · simp only [hk, ↓reduceIte, Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
      Set.Icc.coe_zero, zero_pow hk, mul_zero, Set.Icc.coe_one, one_pow]
    ring
  · simp only [hn, ↓reduceIte, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      pow_zero, mul_one, Set.Icc.coe_zero, sub_zero, one_pow, Set.Icc.coe_one, sub_self,
      zero_pow hn]
    ring
  · simp only [hn, hk, ↓reduceIte, Set.Icc.coe_zero, zero_pow hk, mul_zero, Set.Icc.coe_one,
      sub_self, zero_pow hn, zero_mul, add_zero]

/-- For `n ≠ 0` (`n ≥ 1`), every partial sum of row `n` of `endpointHilbertMatrix μ` applied to `a`
equals `c₀ * a 0`. -/
theorem sum_range_succ_endpointHilbertMatrix_mul_of_ne_zero
    (μ : MeasureTheory.Measure unitInterval) {n : ℕ} (hn : n ≠ 0) (a : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), endpointHilbertMatrix μ n k * a k) =
      diracMassZero μ * a 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction N with
  | zero => simp
  | succ N ih => simp [Finset.sum_range_succ, ih]

/-- For `n ≠ 0` (`n ≥ 1`), row `n` of `endpointHilbertMatrix μ` applied to any sequence `a` has sum
`c₀ * a 0`. -/
theorem hasSum_endpointHilbertMatrix_mul_of_ne_zero
    (μ : MeasureTheory.Measure unitInterval) {n : ℕ} (hn : n ≠ 0) (a : ℕ → ℝ) :
    HasSum (fun k : ℕ ↦ endpointHilbertMatrix μ n k * a k) (diracMassZero μ * a 0) := by
  refine hasSum_ite_eq 0 (diracMassZero μ * a 0) |>.congr_fun fun k ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rcases k with _ | k <;> simp

/-- For `n = 0`, the `(N + 1)`-st partial sum of row `0` of `endpointHilbertMatrix μ` applied to `a`
equals `c₀ * a 0 + c₁ * ∑ k ∈ range (N + 1), a k`. -/
theorem sum_range_succ_endpointHilbertMatrix_zero_mul
    (μ : MeasureTheory.Measure unitInterval) (a : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), endpointHilbertMatrix μ 0 k * a k) =
      diracMassZero μ * a 0 + diracMassOne μ * ∑ k ∈ Finset.range (N + 1), a k := by
  induction N with
  | zero =>
    simp
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ (n := N + 1), ih, endpointHilbertMatrix_zero_succ,
      Finset.sum_range_succ (n := N + 1)]
    ring

/-- Split-tail form of row `0` partial sums of `endpointHilbertMatrix μ`:
`(c₀ + c₁) * a 0 + c₁ * ∑ k ∈ range N, a (k + 1)`. -/
theorem sum_range_succ_endpointHilbertMatrix_zero_mul_eq_add_tail
    (μ : MeasureTheory.Measure unitInterval) (a : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), endpointHilbertMatrix μ 0 k * a k) =
      (diracMassZero μ + diracMassOne μ) * a 0 +
        diracMassOne μ * ∑ k ∈ Finset.range N, a (k + 1) := by
  rw [sum_range_succ_endpointHilbertMatrix_zero_mul, Finset.sum_range_succ']
  ring

/-- For any summable sequence `a`, row `0` of `endpointHilbertMatrix μ` applied to `a` has sum
`c₀ * a 0 + c₁ * ∑' k, a k`. -/
theorem hasSum_endpointHilbertMatrix_zero_mul
    (μ : MeasureTheory.Measure unitInterval) {a : ℕ → ℝ} (ha : Summable a) :
    HasSum (fun k : ℕ ↦ endpointHilbertMatrix μ 0 k * a k)
      (diracMassZero μ * a 0 + diracMassOne μ * ∑' k : ℕ, a k) := by
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then diracMassZero μ * a 0 else 0)
      (diracMassZero μ * a 0) := hasSum_ite_eq 0 (diracMassZero μ * a 0)
  have h1 : HasSum (fun k : ℕ ↦ diracMassOne μ * a k)
      (diracMassOne μ * ∑' k : ℕ, a k) := ha.hasSum.mul_left (diracMassOne μ)
  refine (h0.add h1).congr_fun fun k ↦ ?_
  rcases k with _ | k <;> simp [add_mul]

/-- Split-tail `HasSum` form of row `0` of `endpointHilbertMatrix μ`:
`(c₀ + c₁) * a 0 + c₁ * ∑' k, a (k + 1)`. -/
theorem hasSum_endpointHilbertMatrix_zero_mul_eq_add_tail
    (μ : MeasureTheory.Measure unitInterval) {a : ℕ → ℝ} (ha : Summable a) :
    HasSum (fun k : ℕ ↦ endpointHilbertMatrix μ 0 k * a k)
      ((diracMassZero μ + diracMassOne μ) * a 0 + diracMassOne μ * ∑' k : ℕ, a (k + 1)) := by
  have hsplit : (∑' k : ℕ, a k) = a 0 + ∑' k : ℕ, a (k + 1) := ha.tsum_eq_zero_add
  convert hasSum_endpointHilbertMatrix_zero_mul μ ha using 1
  rw [hsplit]
  ring

/-- When `c₁ = diracMassOne μ ≠ 0`, row `0` of `endpointHilbertMatrix μ` applied to `a` is summable
if and only if `a` is summable. -/
theorem summable_endpointHilbertMatrix_zero_mul_iff
    {μ : MeasureTheory.Measure unitInterval} (hc₁ : diracMassOne μ ≠ 0) (a : ℕ → ℝ) :
    Summable (fun k : ℕ ↦ endpointHilbertMatrix μ 0 k * a k) ↔ Summable a := by
  rw [← summable_nat_add_iff 1 (f := fun k ↦ endpointHilbertMatrix μ 0 k * a k),
    ← summable_nat_add_iff 1 (f := a)]
  simp only [endpointHilbertMatrix_zero_succ]
  exact summable_mul_left_iff hc₁

end Papers.arxiv_2206_05469

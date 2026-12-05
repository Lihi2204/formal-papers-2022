module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "Analyzing XOR-Forrelation Through
   Stochastic Calculus", lipics-stacs-2022-60, DOI: https://doi.org/10.4230/LIPIcs.STACS.2022.60.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.lipics_stacs_2022_60.Dynkin
public import Papers.lipics_stacs_2022_60.Multilinear
public import Papers.lipics_stacs_2022_60.ProductBound
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Process.HittingTime

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Forrelation Covariance, Proposition 5, Equation (7), Equation (8), and Lemma 6

This module formalizes the single-block Forrelation results in Section 4 of `lipics-stacs-2022-60`:

1. **Sylvester–Hadamard matrix & Forrelation functional**: constructs the normalized `2^m × 2^m`
   orthogonal symmetric Hadamard matrix `sylvesterHadamard m`, its `2n × 2n` block covariance
   `forrelationCov H = [[I, H], [Hᵀ, I]]`, the coupled Brownian process `(X_t, H X_t)`, and the
   Forrelation bilinear form `forrelation H x y`.
2. **Proposition 5 & Equation (8)**: proves exact non-asymptotic Hoeffding concentration for
   randomized rounding of `forrelation H x y` (`4 * exp(-N ε^2 / 256)`) and for the uniform
   distribution `U_N` (`exp(-N ε^2 / 64)`).
3. **Lemma 6, Equation (7), and literal-`ε` disproof witness**: constructs the exit stopping time
   `forrelationExitTime H X ε`, proves the Brownian running-maximum union bound
   `4 n exp(-1 / (8 ε))` via exponential martingales and Doob's continuous-time maximal inequality,
   proves the `χ²_n` lower and two-sided concentration bounds via `TauCeti`'s chi-squared MGF,
   combines them into Lemma 6 (both exact non-asymptotic and at `ε = 1 / (56 k^2 log N)` and
   `ε = 1 / (28 k^2 log N)`), and provides a compiling witness showing that the source paper's
   Equation (6) bound `2 / N^(7k^2 - 1)` fails at the literal parameter `ε = 1 / (28 k^2 log N)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Cslib.BitString TauCeti.Probability
open scoped NNReal ENNReal BigOperators Matrix

namespace Papers.lipics_stacs_2022_60

/-! ### Sylvester–Hadamard matrix, block covariance, and Forrelation functional -/

/-- Normalized `2^m × 2^m` Sylvester–Hadamard matrix `H_m` with entries `± 2^(-m/2)`. -/
def sylvesterHadamard (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) ℝ :=
  Matrix.of fun x y ↦
    (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * chi ℝ (Finset.univ.filter fun j : Fin m ↦ x j = true) y

theorem sylvesterHadamard_apply (m : ℕ) (x y : Fin m → Bool) :
    sylvesterHadamard m x y =
      (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * chi ℝ (Finset.univ.filter fun j : Fin m ↦ x j = true) y := by
  rfl

/-- `chi ℝ {j | x j = true} y` is symmetric in `x` and `y`. -/
private theorem chi_filter_symm {m : ℕ} (x y : Fin m → Bool) :
    chi ℝ (Finset.univ.filter fun j : Fin m ↦ x j = true) y =
      chi ℝ (Finset.univ.filter fun j : Fin m ↦ y j = true) x := by
  have h1 : ∀ a b : Fin m → Bool,
      chi ℝ (Finset.univ.filter fun j : Fin m ↦ a j = true) b =
        ∏ j : Fin m, if a j = true ∧ b j = true then (-1 : ℝ) else 1 := fun a b ↦ by
    rw [chi_eq_prod_signVal, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases a j <;> cases b j <;> simp [signVal]
  rw [h1 x y, h1 y x]
  refine Finset.prod_congr rfl fun j _ ↦ by
    cases x j <;> cases y j <;> simp

/-- The Sylvester–Hadamard matrix is symmetric. -/
theorem sylvesterHadamard_symmetric (m : ℕ) :
    (sylvesterHadamard m)ᵀ = sylvesterHadamard m := by
  ext x y
  simp [Matrix.transpose_apply, sylvesterHadamard_apply, chi_filter_symm]

/-- The Sylvester–Hadamard matrix is orthogonal (`H * H = 1`). -/
theorem sylvesterHadamard_mul_self (m : ℕ) :
    sylvesterHadamard m * sylvesterHadamard m = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  let Sx := Finset.univ.filter fun j : Fin m ↦ x j = true
  let Sz := Finset.univ.filter fun j : Fin m ↦ z j = true
  have hrew :
      ∑ y : Fin m → Bool, sylvesterHadamard m x y * sylvesterHadamard m y z =
        ((2 : ℝ) ^ m)⁻¹ * ∑ y : Fin m → Bool, chi ℝ Sx y * chi ℝ Sz y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sylvesterHadamard_apply, sylvesterHadamard_apply, chi_filter_symm y z]
    have hsq : (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * chi ℝ Sx y *
            ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * chi ℝ Sz y)
        = ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) *
            (chi ℝ Sx y * chi ℝ Sz y) := by ring
      _ = ((2 : ℝ) ^ m)⁻¹ * (chi ℝ Sx y * chi ℝ Sz y) := by rw [hsq]
  rw [hrew]
  have hf := fourierCoeff_eq_sum (chi ℝ Sx) Sz
  rw [Fintype.card_fin, fourierCoeff_chi] at hf
  have hsum_eq : ((2 : ℝ) ^ m)⁻¹ * ∑ y : Fin m → Bool, chi ℝ Sx y * chi ℝ Sz y =
      if Sz = Sx then 1 else 0 := by
    rw [div_eq_inv_mul] at hf
    simpa only [eq_comm] using hf.symm
  rw [hsum_eq]
  have hiff : Sz = Sx ↔ x = z := by
    constructor
    · intro h
      funext j
      have hj := Finset.ext_iff.1 h j
      simp only [Sx, Sz, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases hx : x j <;> cases hz : z j <;> simp [hx, hz] at hj ⊢
    · rintro rfl; rfl
  by_cases hxz : x = z
  · simp [hxz, hiff.2 hxz]
  · have hne : Sz ≠ Sx := fun h ↦ hxz (hiff.1 h)
    simp [hxz, hne]

/-- Every entry of `sylvesterHadamard m` has magnitude `2^(-m/2) = 1 / √n`. -/
theorem abs_sylvesterHadamard_apply (m : ℕ) (x y : Fin m → Bool) :
    |sylvesterHadamard m x y| = (Real.sqrt ((2 : ℝ) ^ m))⁻¹ := by
  rw [sylvesterHadamard_apply, abs_mul, abs_of_nonneg (by positivity)]
  have hchi : |chi ℝ (Finset.univ.filter fun j : Fin m ↦ x j = true) y| = 1 := by
    rw [chi_eq_prod_signVal, Finset.abs_prod]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    cases y j <;> simp [signVal]
  rw [hchi, mul_one]

/-- The `2n × 2n` Forrelation covariance matrix `Σ = [[I, H], [Hᵀ, I]]`. -/
def forrelationCov {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 1 H Hᵀ 1

/-- When `Hᵀ * H = 1`, `forrelationCov H` is positive semidefinite. -/
theorem forrelationCov_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : Hᵀ * H = 1) :
    (forrelationCov H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, forrelationCov,
      Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_transpose]
  · let a : ι → ℝ := v ∘ Sum.inl
    let b : ι → ℝ := v ∘ Sum.inr
    have hquad : star v ⬝ᵥ (forrelationCov H) *ᵥ v = (a + H *ᵥ b) ⬝ᵥ (a + H *ᵥ b) := by
      have hv : v = Sum.elim a b := by ext p; cases p <;> rfl
      rw [star_trivial, hv, forrelationCov, Matrix.fromBlocks_mulVec, Matrix.one_mulVec,
        Matrix.one_mulVec]
      have hdot_elim : ∀ f₁ f₂ g₁ g₂ : ι → ℝ,
          Sum.elim f₁ f₂ ⬝ᵥ Sum.elim g₁ g₂ = f₁ ⬝ᵥ g₁ + f₂ ⬝ᵥ g₂ := fun _ _ _ _ ↦ by
        simp [dotProduct, Fintype.sum_sum_type]
      rw [hdot_elim]
      have hcross : b ⬝ᵥ (Hᵀ *ᵥ a) = (H *ᵥ b) ⬝ᵥ a := by
        rw [Matrix.mulVec_transpose, dotProduct_comm b, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      have hHb : (H *ᵥ b) ⬝ᵥ (H *ᵥ b) = b ⬝ᵥ b := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, add_dotProduct]
      rw [hcross, hHb]
      ring
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Off-diagonal entries of `forrelationCov H` are bounded by `γ` whenever all entries of `H` are
bounded by `γ ≥ 0`. -/
theorem abs_forrelationCov_offDiag {ι : Type*} [DecidableEq ι] {H : Matrix ι ι ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hH : ∀ i j, |H i j| ≤ γ) {p q : ι ⊕ ι} (hpq : p ≠ q) :
    |forrelationCov H p q| ≤ γ := by
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inl h)
      simpa [forrelationCov, Matrix.one_apply, hij] using hγ
    | inr j => simpa [forrelationCov] using hH i j
  | inr i =>
    cases q with
    | inl j => simpa [forrelationCov, Matrix.transpose_apply] using hH j i
    | inr j =>
      have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inr h)
      simpa [forrelationCov, Matrix.one_apply, hij] using hγ

/-- The Forrelation bilinear functional `φ(x, y) = (1 / n) ∑_{i, j} x_i H_{ij} y_j`. -/
def forrelation {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, x i * H i j * y j

/-- Sign vector `{false ↦ 1, true ↦ -1}` corresponding to a Boolean string `b : ι → Bool`. -/
def signVec {ι : Type*} (b : ι → Bool) : ι → ℝ := fun i ↦ signVal (b i)

/-- The coupled `2n`-dimensional Forrelation vector `(x, H x)` as a function on `ι ⊕ ι`. -/
def forrelationPair {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim x.ofLp (H *ᵥ x.ofLp))

theorem forrelationPair_inl {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) : forrelationPair H x (Sum.inl i) = x i := by
  rfl

theorem forrelationPair_inr {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) : forrelationPair H x (Sum.inr i) = (H *ᵥ x.ofLp) i := by
  rfl

/-- If `X` is a standard `n`-dimensional filtered Brownian motion (`cov = 1`) and `H` is symmetric
orthogonal (`Hᵀ = H`, `H * H = 1`), then `(X_t, H X_t)` is a `2n`-dimensional filtered Brownian
motion with covariance `forrelationCov H`. -/
theorem isFilteredBrownian_forrelationPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : Matrix ι ι ℝ} (hH_symm : Hᵀ = H) (hH_mul : H * H = 1)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ (1 : Matrix ι ι ℝ) X P) :
    IsFilteredBrownian ℱ (forrelationCov H) (fun t ω ↦ forrelationPair H (X t ω)) P := by
  let A : Matrix (ι ⊕ ι) ι ℝ := Matrix.of fun p j ↦
    match p with
    | Sum.inl i => (1 : Matrix ι ι ℝ) i j
    | Sum.inr i => H i j
  have hmap : ∀ t ω, matrixToEuclideanCLM A (X t ω) = forrelationPair H (X t ω) := fun t ω ↦ by
    ext p
    cases p with
    | inl i =>
      simp only [matrixToEuclideanCLM_apply, forrelationPair_inl, Matrix.mulVec, dotProduct, A,
        Matrix.of_apply, Matrix.one_apply]
      simp
    | inr i =>
      simp only [matrixToEuclideanCLM_apply, forrelationPair_inr, Matrix.mulVec, dotProduct, A,
        Matrix.of_apply]
  have hcov : A * (1 : Matrix ι ι ℝ) * Aᵀ = forrelationCov H := by
    rw [Matrix.mul_one]
    ext p q
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        simp [Matrix.mul_apply, A, forrelationCov, Matrix.one_apply]
      | inr j =>
        have hji : H j i = H i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hH_symm i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply, Matrix.one_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          forrelationCov, Matrix.fromBlocks_apply₁₂]
        exact hji
    | inr i =>
      cases q with
      | inl j =>
        simp [Matrix.mul_apply, A, forrelationCov, Matrix.one_apply, hH_symm]
      | inr j =>
        have hmul_ij : (H * Hᵀ) i j = (1 : Matrix ι ι ℝ) i j := by rw [hH_symm, hH_mul]
        simpa [Matrix.mul_apply, Matrix.transpose_apply, A, forrelationCov] using hmul_ij
  have hY := hX.map_matrix A
  rw [hcov] at hY
  have hfun : (fun t ω ↦ matrixToEuclideanCLM A (X t ω)) =
      (fun t ω ↦ forrelationPair H (X t ω)) := by
    ext t ω p; exact congrArg (fun v : EuclideanSpace ℝ (ι ⊕ ι) ↦ v p) (hmap t ω)
  rwa [hfun] at hY

/-- For symmetric orthogonal `H` (`H * H = 1`),
`forrelation H x (H *ᵥ x) = (1 / n) ∑_i x_i^2`. -/
theorem forrelation_mulVec_self_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH_mul : H * H = 1) (x : ι → ℝ) :
    forrelation H x (H *ᵥ x) = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i) ^ 2 := by
  unfold forrelation
  congr 1
  have h1 : ∑ i : ι, ∑ j : ι, x i * H i j * (H *ᵥ x) j = x ⬝ᵥ (H *ᵥ (H *ᵥ x)) := by
    calc ∑ i : ι, ∑ j : ι, x i * H i j * (H *ᵥ x) j
        = ∑ i : ι, x i * ∑ j : ι, H i j * (H *ᵥ x) j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = x ⬝ᵥ (H *ᵥ (H *ᵥ x)) := rfl
  rw [h1, Matrix.mulVec_mulVec, hH_mul, Matrix.one_mulVec]
  simp [dotProduct, sq]

/-! ### Proposition 5 and Equation (8): Randomized Rounding Concentration -/

/-- Single-coordinate Hoeffding MGF bound for randomized rounding:
`E[exp(t * (x̃ - a))] ≤ exp(t^2 / 2)` for `a ∈ [-1, 1]`. -/
private theorem coordRounding_mgf_le {a : ℝ} (ha : |a| ≤ 1) (t : ℝ) :
    ∑ b : Bool, coordRoundingWeight a b * Real.exp (t * (signVal b - a)) ≤
      Real.exp (t ^ 2 / 2) := by
  let p : PMF Bool := PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (coordRoundingWeight a b)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ coordRoundingWeight_nonneg ha b),
      sum_coordRoundingWeight, ENNReal.ofReal_one]
  let μ : Measure Bool := p.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  have hmean : μ[fun b : Bool ↦ signVal b - a] = 0 := by
    rw [integral_fintype Integrable.of_finite]
    have hwt : ∀ b : Bool, μ.real {b} = coordRoundingWeight a b := fun b ↦ by
      simp [Measure.real, μ, p, ENNReal.toReal_ofReal (coordRoundingWeight_nonneg ha b)]
    simp_rw [smul_eq_mul, hwt]
    rw [Fintype.sum_bool]
    simp [coordRoundingWeight_false, coordRoundingWeight_true, signVal]
    ring
  have hmem : ∀ᵐ b ∂μ, signVal b - a ∈ Set.Icc (-1 - a) (1 - a) :=
    Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [signVal]
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
    (X := fun b : Bool ↦ signVal b - a) (a := -1 - a) (b := 1 - a)
    (by fun_prop) hmem hmean
  have hmgf := hsg.mgf_le t
  have hwidth : (‖(1 - a) - (-1 - a)‖₊ / 2 : ℝ≥0) ^ 2 = 1 := by
    ext
    simp [show (1 - a) - (-1 - a) = (2 : ℝ) by ring]
  rw [hwidth, NNReal.coe_one, one_mul] at hmgf
  have hmgf_eq : mgf (fun b : Bool ↦ signVal b - a) μ t =
      ∑ b : Bool, coordRoundingWeight a b * Real.exp (t * (signVal b - a)) := by
    rw [mgf, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Measure.real, μ, p, ENNReal.toReal_ofReal (coordRoundingWeight_nonneg ha b)]
  rwa [← hmgf_eq]

/-- Product Hoeffding MGF bound for weighted sums of rounded coordinates. -/
private theorem roundingWeight_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) (w : ι → ℝ) (t : ℝ) :
    ∑ b : ι → Bool, roundingWeight z b * Real.exp (t * ∑ i : ι, w i * (signVal (b i) - z i)) ≤
      Real.exp (t ^ 2 * (∑ i : ι, (w i) ^ 2) / 2) := by
  have hfac :
      ∑ b : ι → Bool, roundingWeight z b *
          Real.exp (t * ∑ i : ι, w i * (signVal (b i) - z i)) =
        ∏ i : ι, ∑ o : Bool,
          coordRoundingWeight (z i) o * Real.exp ((t * w i) * (signVal o - z i)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [roundingWeight_def, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by ring_nf
  rw [hfac]
  calc ∏ i : ι, ∑ o : Bool, coordRoundingWeight (z i) o * Real.exp ((t * w i) * (signVal o - z i))
      ≤ ∏ i : ι, Real.exp ((t * w i) ^ 2 / 2) := by
        have hnn : ∀ i ∈ (Finset.univ : Finset ι),
            0 ≤ ∑ o : Bool, coordRoundingWeight (z i) o *
              Real.exp ((t * w i) * (signVal o - z i)) := fun i _ ↦
          Finset.sum_nonneg fun o _ ↦
            mul_nonneg (coordRoundingWeight_nonneg (hz i) o) (Real.exp_pos _).le
        exact Finset.prod_le_prod₀ hnn fun i _ ↦ coordRounding_mgf_le (hz i) (t * w i)
    _ = Real.exp (∑ i : ι, (t * w i) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * (∑ i : ι, (w i) ^ 2) / 2) := by
        congr 1; rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- One-sided Hoeffding tail bound for weighted sums of independently rounded coordinates. -/
theorem sum_roundingWeight_weighted_gt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) (w : ι → ℝ) {δ v : ℝ}
    (hδ : 0 ≤ δ) (hv : 0 < v) (hw : ∑ i : ι, (w i) ^ 2 ≤ v) :
    ∑ b : ι → Bool with δ < ∑ i : ι, w i * (signVal (b i) - z i), roundingWeight z b ≤
      Real.exp (-δ ^ 2 / (2 * v)) := by
  let t : ℝ := δ / v
  have ht : 0 ≤ t := div_nonneg hδ hv.le
  have hmarkov :
      Real.exp (t * δ) *
          ∑ b : ι → Bool with δ < ∑ i : ι, w i * (signVal (b i) - z i), roundingWeight z b ≤
        ∑ b : ι → Bool, roundingWeight z b *
          Real.exp (t * ∑ i : ι, w i * (signVal (b i) - z i)) := by
    rw [Finset.mul_sum]
    calc ∑ b with δ < ∑ i : ι, w i * (signVal (b i) - z i),
            Real.exp (t * δ) * roundingWeight z b
        ≤ ∑ b with δ < ∑ i : ι, w i * (signVal (b i) - z i),
            roundingWeight z b * Real.exp (t * ∑ i : ι, w i * (signVal (b i) - z i)) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          rw [Finset.mem_filter] at hb
          rw [mul_comm (Real.exp (t * δ))]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hb.2.le ht)) (roundingWeight_nonneg hz b)
      _ ≤ ∑ b : ι → Bool, roundingWeight z b *
            Real.exp (t * ∑ i : ι, w i * (signVal (b i) - z i)) :=
          Finset.sum_le_univ_sum_of_nonneg fun b ↦
            mul_nonneg (roundingWeight_nonneg hz b) (Real.exp_pos _).le
  have hmgf : ∑ b : ι → Bool, roundingWeight z b *
        Real.exp (t * ∑ i : ι, w i * (signVal (b i) - z i)) ≤ Real.exp (t ^ 2 * v / 2) :=
    (roundingWeight_mgf_le hz w t).trans (Real.exp_le_exp.2 (by
      have : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith))
  have hcomb := hmarkov.trans hmgf
  have hpos : 0 < Real.exp (t * δ) := Real.exp_pos _
  have hdiv : ∑ b : ι → Bool with δ < ∑ i : ι, w i * (signVal (b i) - z i), roundingWeight z b ≤
      Real.exp (t ^ 2 * v / 2) / Real.exp (t * δ) := (le_div_iff₀' hpos).2 hcomb
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  dsimp only [t]
  have hv0 : v ≠ 0 := hv.ne'
  field_simp
  ring

/-- Two-sided Hoeffding tail bound for weighted sums of independently rounded coordinates. -/
theorem sum_roundingWeight_weighted_abs_gt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) (w : ι → ℝ) {δ v : ℝ}
    (hδ : 0 ≤ δ) (hv : 0 < v) (hw : ∑ i : ι, (w i) ^ 2 ≤ v) :
    ∑ b : ι → Bool with δ < |∑ i : ι, w i * (signVal (b i) - z i)|, roundingWeight z b ≤
      2 * Real.exp (-δ ^ 2 / (2 * v)) := by
  let S1 := Finset.univ.filter fun b : ι → Bool ↦ δ < ∑ i : ι, w i * (signVal (b i) - z i)
  let S2 := Finset.univ.filter fun b : ι → Bool ↦ δ < ∑ i : ι, (-w i) * (signVal (b i) - z i)
  have hsub :
      (Finset.univ.filter fun b : ι → Bool ↦ δ < |∑ i : ι, w i * (signVal (b i) - z i)|) ⊆
        S1 ∪ S2 := by
    intro b hb
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [lt_abs] at hb
    rcases hb with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have hneg : ∑ i : ι, (-w i) * (signVal (b i) - z i) =
          -(∑ i : ι, w i * (signVal (b i) - z i)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
  have hunion : ∑ b ∈ S1 ∪ S2, roundingWeight z b ≤
      (∑ b ∈ S1, roundingWeight z b) + ∑ b ∈ S2, roundingWeight z b := by
    have h := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := roundingWeight z)
    have hnn : 0 ≤ ∑ b ∈ S1 ∩ S2, roundingWeight z b :=
      Finset.sum_nonneg fun b _ ↦ roundingWeight_nonneg hz b
    linarith
  have hle1 :
      ∑ b with δ < |∑ i : ι, w i * (signVal (b i) - z i)|, roundingWeight z b ≤
        (∑ b ∈ S1, roundingWeight z b) + ∑ b ∈ S2, roundingWeight z b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ roundingWeight_nonneg hz b).trans hunion
  have h1 := sum_roundingWeight_weighted_gt_le hz w hδ hv hw
  have h2 := sum_roundingWeight_weighted_gt_le hz (fun i ↦ -w i) hδ hv
    (by simpa [neg_sq] using hw)
  linarith

/-- Product factorization of `roundingWeight` across `ι ⊕ ι`. -/
private theorem roundingWeight_sum_elim {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (b : ι ⊕ ι → Bool) :
    roundingWeight (Sum.elim x y) b =
      roundingWeight x (b ∘ Sum.inl) * roundingWeight y (b ∘ Sum.inr) := by
  simp [roundingWeight_def, Fintype.prod_sum_type]

/-- Norm preservation `∑ i, (H *ᵥ v) i ^ 2 = ∑ j, v j ^ 2` for orthogonal `H` (`Hᵀ * H = 1`). -/
private theorem sum_sq_mulVec_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : Hᵀ * H = 1) (v : ι → ℝ) :
    ∑ i : ι, (H *ᵥ v) i ^ 2 = ∑ j : ι, (v j) ^ 2 := by
  have h1 : (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hH, Matrix.one_mulVec]
  simpa [dotProduct, sq] using h1

/-- **Proposition 5 (exact non-asymptotic version)**:
For any orthogonal `n × n` matrix `H` (`Hᵀ * H = 1`, `H * Hᵀ = 1`), any `x, y ∈ [-1, 1]^n`,
and any `ε ≥ 0`, randomized rounding `(x̃, ỹ) ~ (x, y)` satisfies
`Pr[|φ(x̃, ỹ) - φ(x, y)| > ε / 4] ≤ 4 * exp(-N * ε^2 / 256)` where `N = 2n`. -/
theorem proposition5_rounding_concentration {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH1 : Hᵀ * H = 1) (hH2 : H * Hᵀ = 1)
    {x y : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ b : ι ⊕ ι → Bool with
        ε / 4 < |forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) -
          forrelation H x y|,
        roundingWeight (Sum.elim x y) b ≤
      4 * Real.exp (-(2 * (Fintype.card ι : ℝ)) * ε ^ 2 / 256) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hv_pos : 0 < n⁻¹ := inv_pos.2 hn_pos
  -- Algebraic decomposition: `φ(x̃, ỹ) - φ(x, y) = T₁(x̃, ỹ) + T₂(ỹ)`.
  let T1 : (ι → Bool) → (ι → Bool) → ℝ := fun bx by_ ↦
    ∑ i : ι, (n⁻¹ * (H *ᵥ signVec by_) i) * (signVal (bx i) - x i)
  let T2 : (ι → Bool) → ℝ := fun by_ ↦
    ∑ j : ι, (n⁻¹ * (Hᵀ *ᵥ x) j) * (signVal (by_ j) - y j)
  have hsplit : ∀ (bx by_ : ι → Bool),
      forrelation H (signVec bx) (signVec by_) - forrelation H x y = T1 bx by_ + T2 by_ := by
    intro bx by_
    dsimp only [forrelation, T1, T2, n]
    have hA : ∑ i : ι, ((Fintype.card ι : ℝ)⁻¹ * (H *ᵥ signVec by_) i) *
          (signVal (bx i) - x i) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι,
          (signVal (bx i) - x i) * H i j * signVec by_ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hB : ∑ j : ι, ((Fintype.card ι : ℝ)⁻¹ * (Hᵀ *ᵥ x) j) * (signVal (by_ j) - y j) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι,
          x i * H i j * (signVec by_ j - y j) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [signVec]; ring
    rw [hA, hB, ← mul_add, ← Finset.sum_add_distrib, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [signVec]; ring
  -- Reindex `ι ⊕ ι → Bool` as `(ι → Bool) × (ι → Bool)`.
  let e : (ι ⊕ ι → Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun b ↦ (b ∘ Sum.inl, b ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun b ↦ by ext q; cases q <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum_eq :
      ∑ b : ι ⊕ ι → Bool with
          ε / 4 < |forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) -
            forrelation H x y|,
          roundingWeight (Sum.elim x y) b =
        ∑ by_ : ι → Bool, roundingWeight y by_ *
          ∑ bx : ι → Bool,
            if ε / 4 < |T1 bx by_ + T2 by_| then roundingWeight x bx else 0 := by
    rw [Finset.sum_filter]
    have hre := Fintype.sum_equiv e
      (fun b ↦ if ε / 4 < |forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) -
          forrelation H x y| then roundingWeight (Sum.elim x y) b else 0)
      (fun p ↦ if ε / 4 < |T1 p.1 p.2 + T2 p.2| then
          roundingWeight x p.1 * roundingWeight y p.2 else 0)
      (fun b ↦ by simp [e, hsplit, roundingWeight_sum_elim])
    rw [hre, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun by_ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun bx _ ↦ by split_ifs <;> ring
  rw [hsum_eq]
  -- Split the event `|T1 + T2| > ε / 4` into `|T1| > ε / 8` or `|T2| > ε / 8`.
  have hle_split :
      ∑ by_ : ι → Bool, roundingWeight y by_ *
          ∑ bx : ι → Bool, (if ε / 4 < |T1 bx by_ + T2 by_| then roundingWeight x bx else 0) ≤
        (∑ by_ : ι → Bool, roundingWeight y by_ *
          ∑ bx : ι → Bool with ε / 8 < |T1 bx by_|, roundingWeight x bx) +
        ∑ by_ : ι → Bool with ε / 8 < |T2 by_|, roundingWeight y by_ := by
    have h2eq : ∑ by_ : ι → Bool with ε / 8 < |T2 by_|, roundingWeight y by_ =
        ∑ by_ : ι → Bool, roundingWeight y by_ *
          ∑ bx : ι → Bool, (if ε / 8 < |T2 by_| then roundingWeight x bx else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun by_ _ ↦ ?_
      by_cases h2 : ε / 8 < |T2 by_|
      · simp [h2, sum_roundingWeight]
      · simp [h2]
    rw [h2eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun by_ _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (roundingWeight_nonneg hy by_)
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun bx _ ↦ ?_
    have hwx : 0 ≤ roundingWeight x bx := roundingWeight_nonneg hx bx
    by_cases h12 : ε / 4 < |T1 bx by_ + T2 by_|
    · have hor : ε / 8 < |T1 bx by_| ∨ ε / 8 < |T2 by_| := by
        by_contra hnot
        push Not at hnot
        have htri := abs_add_le (T1 bx by_) (T2 by_)
        linarith
      rcases hor with h1 | h2
      · rw [ite_eq_left h12, ite_eq_left h1]; split_ifs <;> linarith
      · rw [ite_eq_left h12, ite_eq_left h2]; split_ifs <;> linarith
    · rw [ite_eq_right h12]; split_ifs <;> linarith
  -- Bound the first sum (conditioned on `by_`) and the second sum.
  have hT1_bound : ∀ by_ : ι → Bool,
      ∑ bx : ι → Bool with ε / 8 < |T1 bx by_|, roundingWeight x bx ≤
        2 * Real.exp (-(2 * n) * ε ^ 2 / 256) := fun by_ ↦ by
    have hw1 : ∑ i : ι, (n⁻¹ * (H *ᵥ signVec by_) i) ^ 2 ≤ n⁻¹ := by
      have hsq : ∑ i : ι, (n⁻¹ * (H *ᵥ signVec by_) i) ^ 2 =
          n⁻¹ ^ 2 * ∑ i : ι, (H *ᵥ signVec by_) i ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hsq, sum_sq_mulVec_of_orth hH1]
      have hsign : ∑ j : ι, (signVec by_ j) ^ 2 = n := by
        have h1 : ∀ j : ι, (signVec by_ j) ^ 2 = 1 := fun j ↦ by
          cases by_ j <;> simp [signVec, signVal]
        simp [h1, n]
      rw [hsign]
      have hn0 : n ≠ 0 := hn_pos.ne'
      field_simp
      exact le_rfl
    have h := sum_roundingWeight_weighted_abs_gt_le hx (fun i ↦ n⁻¹ * (H *ᵥ signVec by_) i)
      (by linarith : 0 ≤ ε / 8) hv_pos hw1
    refine h.trans_eq ?_
    congr 2
    have hn0 : n ≠ 0 := hn_pos.ne'
    field_simp
    ring
  have hT2_bound :
      ∑ by_ : ι → Bool with ε / 8 < |T2 by_|, roundingWeight y by_ ≤
        2 * Real.exp (-(2 * n) * ε ^ 2 / 256) := by
    have hw2 : ∑ j : ι, (n⁻¹ * (Hᵀ *ᵥ x) j) ^ 2 ≤ n⁻¹ := by
      have hsq : ∑ j : ι, (n⁻¹ * (Hᵀ *ᵥ x) j) ^ 2 =
          n⁻¹ ^ 2 * ∑ j : ι, (Hᵀ *ᵥ x) j ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hsq, sum_sq_mulVec_of_orth (by simpa [Matrix.transpose_transpose] using hH2)]
      have hx2 : ∑ i : ι, (x i) ^ 2 ≤ n := by
        calc ∑ i : ι, (x i) ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]
              have := hx i
              nlinarith [abs_nonneg (x i)]
          _ = n := by simp [n]
      calc n⁻¹ ^ 2 * ∑ i : ι, (x i) ^ 2 ≤ n⁻¹ ^ 2 * n :=
            mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
        _ = n⁻¹ := by have hn0 : n ≠ 0 := hn_pos.ne'; field_simp
    have h := sum_roundingWeight_weighted_abs_gt_le hy (fun j ↦ n⁻¹ * (Hᵀ *ᵥ x) j)
      (by linarith : 0 ≤ ε / 8) hv_pos hw2
    refine h.trans_eq ?_
    congr 2
    have hn0 : n ≠ 0 := hn_pos.ne'
    field_simp
    ring
  have hfirst :
      ∑ by_ : ι → Bool, roundingWeight y by_ *
          ∑ bx : ι → Bool with ε / 8 < |T1 bx by_|, roundingWeight x bx ≤
        2 * Real.exp (-(2 * n) * ε ^ 2 / 256) := by
    calc ∑ by_ : ι → Bool, roundingWeight y by_ *
            ∑ bx : ι → Bool with ε / 8 < |T1 bx by_|, roundingWeight x bx
        ≤ ∑ by_ : ι → Bool, roundingWeight y by_ * (2 * Real.exp (-(2 * n) * ε ^ 2 / 256)) :=
          Finset.sum_le_sum fun by_ _ ↦
            mul_le_mul_of_nonneg_left (hT1_bound by_) (roundingWeight_nonneg hy by_)
      _ = (∑ by_ : ι → Bool, roundingWeight y by_) * (2 * Real.exp (-(2 * n) * ε ^ 2 / 256)) := by
          rw [Finset.sum_mul]
      _ = 2 * Real.exp (-(2 * n) * ε ^ 2 / 256) := by rw [sum_roundingWeight, one_mul]
  linarith

/-- **Equation (8) (uniform distribution `U_N` tail bound)**:
For any orthogonal `n × n` matrix `H` (`Hᵀ * H = 1`) and `ε ≥ 0`, under the uniform distribution
`roundingWeight 0` on `{±1}^{2n}` (`N = 2n`),
`Pr[φ(x̃, ỹ) > ε / 4] ≤ exp(-N * ε^2 / 64)`. -/
theorem equation8_uniform_tail {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH1 : Hᵀ * H = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ b : ι ⊕ ι → Bool with
        ε / 4 < forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)),
        roundingWeight (0 : ι ⊕ ι → ℝ) b ≤
      Real.exp (-(2 * (Fintype.card ι : ℝ)) * ε ^ 2 / 64) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hv_pos : 0 < n⁻¹ := inv_pos.2 hn_pos
  have h0 : ∀ i : ι, |(0 : ι → ℝ) i| ≤ 1 := fun _ ↦ by norm_num
  have hsum0 : (0 : ι ⊕ ι → ℝ) = Sum.elim (0 : ι → ℝ) (0 : ι → ℝ) := by
    ext p; cases p <;> rfl
  let e : (ι ⊕ ι → Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun b ↦ (b ∘ Sum.inl, b ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun b ↦ by ext q; cases q <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hrew :
      ∑ b : ι ⊕ ι → Bool with
          ε / 4 < forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)),
          roundingWeight (0 : ι ⊕ ι → ℝ) b =
        ∑ by_ : ι → Bool, roundingWeight (0 : ι → ℝ) by_ *
          ∑ bx : ι → Bool with
              ε / 4 < ∑ i : ι, (n⁻¹ * (H *ᵥ signVec by_) i) * (signVal (bx i) - 0),
            roundingWeight (0 : ι → ℝ) bx := by
    rw [hsum0, Finset.sum_filter]
    have hre := Fintype.sum_equiv e
      (fun b ↦ if ε / 4 < forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr))
          then roundingWeight (Sum.elim (0 : ι → ℝ) 0) b else 0)
      (fun p ↦ if ε / 4 < ∑ i : ι, (n⁻¹ * (H *ᵥ signVec p.2) i) * (signVal (p.1 i) - 0)
          then roundingWeight (0 : ι → ℝ) p.1 * roundingWeight (0 : ι → ℝ) p.2 else 0)
      (fun b ↦ by
        have hphi : forrelation H (signVec (b ∘ Sum.inl)) (signVec (b ∘ Sum.inr)) =
            ∑ i : ι, (n⁻¹ * (H *ᵥ signVec (b ∘ Sum.inr)) i) * (signVal ((b ∘ Sum.inl) i) - 0) := by
          dsimp only [forrelation, n]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, sub_zero]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [signVec]; ring
        rw [hphi, roundingWeight_sum_elim]
        rfl)
    rw [hre, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun by_ _ ↦ ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bx _ ↦ by split_ifs <;> ring
  rw [hrew]
  have hcond : ∀ by_ : ι → Bool,
      ∑ bx : ι → Bool with
          ε / 4 < ∑ i : ι, (n⁻¹ * (H *ᵥ signVec by_) i) * (signVal (bx i) - 0),
          roundingWeight (0 : ι → ℝ) bx ≤
        Real.exp (-(2 * n) * ε ^ 2 / 64) := fun by_ ↦ by
    have hw : ∑ i : ι, (n⁻¹ * (H *ᵥ signVec by_) i) ^ 2 ≤ n⁻¹ := by
      have hsq : ∑ i : ι, (n⁻¹ * (H *ᵥ signVec by_) i) ^ 2 =
          n⁻¹ ^ 2 * ∑ i : ι, (H *ᵥ signVec by_) i ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hsq, sum_sq_mulVec_of_orth hH1]
      have hsign : ∑ j : ι, (signVec by_ j) ^ 2 = n := by
        have h1 : ∀ j : ι, (signVec by_ j) ^ 2 = 1 := fun j ↦ by
          cases by_ j <;> simp [signVec, signVal]
        simp [h1, n]
      rw [hsign]
      have hn0 : n ≠ 0 := hn_pos.ne'
      field_simp
      exact le_rfl
    have h := sum_roundingWeight_weighted_gt_le h0 (fun i ↦ n⁻¹ * (H *ᵥ signVec by_) i)
      (by linarith : 0 ≤ ε / 4) hv_pos hw
    refine h.trans_eq ?_
    congr 1
    have hn0 : n ≠ 0 := hn_pos.ne'
    field_simp
    ring
  calc ∑ by_ : ι → Bool, roundingWeight (0 : ι → ℝ) by_ *
          ∑ bx : ι → Bool with
            ε / 4 < ∑ i : ι, (n⁻¹ * (H *ᵥ signVec by_) i) * (signVal (bx i) - 0),
          roundingWeight (0 : ι → ℝ) bx
      ≤ ∑ by_ : ι → Bool, roundingWeight (0 : ι → ℝ) by_ * Real.exp (-(2 * n) * ε ^ 2 / 64) :=
        Finset.sum_le_sum fun by_ _ ↦
          mul_le_mul_of_nonneg_left (hcond by_) (roundingWeight_nonneg h0 by_)
    _ = (∑ by_ : ι → Bool, roundingWeight (0 : ι → ℝ) by_) * Real.exp (-(2 * n) * ε ^ 2 / 64) := by
        rw [Finset.sum_mul]
    _ = Real.exp (-(2 * n) * ε ^ 2 / 64) := by rw [sum_roundingWeight, one_mul]

/-! ### 1D Brownian Running-Maximum Bound, Exit Stopping Time, and `χ²` Concentration -/

/-- A 1D coordinate projection `W t ω = u ⬝ᵥ (X t ω).ofLp` of a filtered Brownian motion with
`u ⬝ᵥ S *ᵥ u = 1` has `exp(θ W_t - θ^2 t / 2)` as a martingale with expectation `1`. -/
private theorem martingale_exp_proj_brownian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) {u : ι → ℝ} (hu : u ⬝ᵥ S *ᵥ u = 1) (θ : ℝ) :
    Martingale (fun t ω ↦ Real.exp (θ * (u ⬝ᵥ (X t ω).ofLp) - θ ^ 2 * (t : ℝ) / 2)) ℱ P ∧
      ∀ t : ℝ≥0, ∫ ω, Real.exp (θ * (u ⬝ᵥ (X t ω).ofLp) - θ ^ 2 * (t : ℝ) / 2) ∂P = 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let A : Matrix (Fin 1) ι ℝ := Matrix.of fun _ j ↦ u j
  have hY := hX.map_matrix A
  have hcov1 : A * S * Aᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, A, Matrix.of_apply]
    rw [← hu]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ u ⬝ᵥ (X t ω).ofLp
  have hW_eq : ∀ t ω, W t ω = matrixToEuclideanCLM A (X t ω) 0 := fun t ω ↦ by
    simp [W, matrixToEuclideanCLM_apply, A, dotProduct, Matrix.mulVec]
  have hW_adapt : ∀ t, Measurable[ℱ t] (W t) := fun t ↦ by
    have hfun : W t = (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
        (fun ω ↦ matrixToEuclideanCLM A (X t ω)) := funext (hW_eq t)
    rw [hfun]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable.comp (hY.adapted t)
  have hlaw_sub : ∀ {s t : ℝ≥0}, s ≤ t →
      HasLaw (fun ω ↦ W t ω - W s ω) (gaussianReal 0 (t - s)) P := fun {s t} hst ↦ by
    have hlawY := hY.hasLaw_sub hst
    have hsub_meas : Measurable (fun ω ↦
        matrixToEuclideanCLM A (X t ω) - matrixToEuclideanCLM A (X s ω)) :=
      ((hY.adapted t).mono (ℱ.le t) le_rfl).sub ((hY.adapted s).mono (ℱ.le s) le_rfl)
    have hproj_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable
    have hpos : (((t : ℝ) - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hpos (i := (0 : Fin 1))
    have hvar : ((((t : ℝ) - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0).toNNReal = t - s := by
      ext
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)),
        NNReal.coe_sub hst]
    have hfun : (fun ω ↦ W t ω - W s ω) =
        (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
          (fun ω ↦ matrixToEuclideanCLM A (X t ω) - matrixToEuclideanCLM A (X s ω)) := by
      ext ω; simp [hW_eq]
    rw [hfun]
    refine ⟨(hproj_meas.comp hsub_meas).aemeasurable, ?_⟩
    rw [← Measure.map_map hproj_meas hsub_meas, hlawY.map_eq, hcov1, hmp.map_eq, hvar]
    simp
  have hW0 : ∀ ω, W 0 ω = 0 := fun ω ↦ by
    simp [W, hX.zero ω]
  -- Exponential integrability and mean 1 for `Z t`.
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (θ * W t ω - θ ^ 2 * (t : ℝ) / 2)
  have hZ_int_exp : ∀ {s t : ℝ≥0}, s ≤ t →
      Integrable (fun ω ↦ Real.exp (θ * (W t ω - W s ω) - θ ^ 2 * ((t : ℝ) - s) / 2)) P ∧
      ∫ ω, Real.exp (θ * (W t ω - W s ω) - θ ^ 2 * ((t : ℝ) - s) / 2) ∂P = 1 := fun {s t} hst ↦ by
    have hlaw := hlaw_sub hst
    have hrew : (fun ω ↦ Real.exp (θ * (W t ω - W s ω) - θ ^ 2 * ((t : ℝ) - s) / 2)) =
        fun ω ↦ Real.exp (-(θ ^ 2 * ((t : ℝ) - s) / 2)) * Real.exp (θ * (W t ω - W s ω)) := by
      ext ω; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    have hexp_int : Integrable (fun ω ↦ Real.exp (θ * (W t ω - W s ω))) P := by
      have h1 : Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (gaussianReal 0 (t - s)) :=
        integrable_exp_mul_gaussianReal θ
      rw [← hlaw.map_eq] at h1
      exact (integrable_map_measure h1.aestronglyMeasurable hlaw.aemeasurable).1 h1
    refine ⟨hexp_int.const_mul _, ?_⟩
    rw [integral_const_mul]
    have hmgf : ∫ ω, Real.exp (θ * (W t ω - W s ω)) ∂P =
        Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) := by
      have h := mgf_gaussianReal hlaw θ
      rw [mgf] at h
      simpa [NNReal.coe_sub hst, mul_comm] using h
    rw [hmgf, ← Real.exp_add]
    simp
  have hZ_int : ∀ t : ℝ≥0, Integrable (Z t) P ∧ ∫ ω, Z t ω ∂P = 1 := fun t ↦ by
    simpa [Z, hW0] using hZ_int_exp (s := 0) (t := t) zero_le
  refine ⟨⟨fun t ↦ ((((hW_adapt t).const_mul θ).sub measurable_const).exp).stronglyMeasurable,
      fun s t hst ↦ ?_⟩, fun t ↦ (hZ_int t).2⟩
  -- Factor `Z t = Z s * inc` where `inc` is independent of `ℱ s` and has expectation `1`.
  let inc : Ω → ℝ := fun ω ↦ Real.exp (θ * (W t ω - W s ω) - θ ^ 2 * ((t : ℝ) - s) / 2)
  have hZ_split : Z t = Z s * inc := by
    ext ω
    simp only [Pi.mul_apply, Z, inc, ← Real.exp_add]
    congr 1; ring
  have hZs_sm : StronglyMeasurable[ℱ s] (Z s) :=
    ((((hW_adapt s).const_mul θ).sub measurable_const).exp).stronglyMeasurable
  have hinc_int : Integrable inc P := (hZ_int_exp hst).1
  have hinc_mean : ∫ ω, inc ω ∂P = 1 := (hZ_int_exp hst).2
  have hZt_int : Integrable (Z t) P := (hZ_int t).1
  have hpull : P[Z t | ℱ s] =ᵐ[P] Z s * P[inc | ℱ s] := by
    rw [hZ_split]
    exact condExp_mul_of_stronglyMeasurable_left hZs_sm (hZ_split ▸ hZt_int) hinc_int
  have hinc_indep : Indep (MeasurableSpace.comap inc inferInstance) (ℱ s) P := by
    have hXind : Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (ℱ s) P :=
      hX.indep_sub hst
    let g : EuclideanSpace ℝ ι → ℝ := fun v ↦
      Real.exp (θ * (u ⬝ᵥ v.ofLp) - θ ^ 2 * ((t : ℝ) - s) / 2)
    have hg_meas : Measurable g := by
      have hlin : Measurable (fun v : EuclideanSpace ℝ ι ↦ u ⬝ᵥ v.ofLp) := by
        have hsum : (fun v : EuclideanSpace ℝ ι ↦ u ⬝ᵥ v.ofLp) =
            fun v ↦ ∑ i : ι, u i * v i := by
          ext v; rfl
        rw [hsum]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
      exact ((hlin.const_mul θ).sub measurable_const).exp
    have hcomp : inc = g ∘ (fun ω ↦ X t ω - X s ω) := by
      ext ω
      dsimp only [Function.comp_apply, inc, g, W]
      have hsub : u ⬝ᵥ (X t ω - X s ω).ofLp = u ⬝ᵥ (X t ω).ofLp - u ⬝ᵥ (X s ω).ofLp := by
        rw [← dotProduct_sub]; rfl
      rw [hsub]
    have hle : MeasurableSpace.comap inc inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance := by
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hg_meas.comap_le
    exact indep_of_indep_of_le_left hXind hle
  have hinc_meas : Measurable inc := by
    have h1 := ((hW_adapt t).mono (ℱ.le t) le_rfl).sub ((hW_adapt s).mono (ℱ.le s) le_rfl)
    exact ((h1.const_mul θ).sub measurable_const).exp
  have hinc_sm : StronglyMeasurable[MeasurableSpace.comap inc inferInstance] inc :=
    (comap_measurable inc).stronglyMeasurable
  have hcond_inc : P[inc | ℱ s] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    have h := condExp_indep_eq hinc_meas.comap_le (ℱ.le s) hinc_sm hinc_indep
    simpa [hinc_mean] using h
  filter_upwards [hpull, hcond_inc] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, mul_one]

/-- **1D Brownian running-maximum tail bound**:
For a filtered Brownian motion `X` with covariance `S` and any direction `u` with `u ⬝ᵥ S *ᵥ u = 1`,
`P(∃ t ≤ ε, a ≤ |u ⬝ᵥ X_t|) ≤ 2 exp(-a^2 / (2 ε))` for all `ε > 0`, `a > 0`. -/
theorem prob_exists_le_abs_ge_of_brownian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) {u : ι → ℝ} (hu : u ⬝ᵥ S *ᵥ u = 1)
    {ε : ℝ≥0} (hε : 0 < ε) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ t ≤ ε, a ≤ |u ⬝ᵥ (X t ω).ofLp|} ≤
      ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * (ε : ℝ)))) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  -- One-sided strict bound: for any `b > 0` and unit-variance `v`,
  -- `P(∃ t ≤ ε, b < v ⬝ᵥ X_t) ≤ exp(-b^2 / (2 ε))`.
  have honesided : ∀ {v : ι → ℝ}, v ⬝ᵥ S *ᵥ v = 1 → ∀ {b : ℝ}, 0 < b →
      P {ω | ∃ t ≤ ε, b < v ⬝ᵥ (X t ω).ofLp} ≤
        ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * (ε : ℝ)))) := fun {v} hv {b} hb ↦ by
    let θ : ℝ := b / (ε : ℝ)
    have hθ_pos : 0 < θ := div_pos hb hε_pos
    obtain ⟨hM, hE⟩ := martingale_exp_proj_brownian hX hv θ
    let f : ℝ≥0 → Ω → ℝ := fun t ω ↦
      Real.exp (θ * (v ⬝ᵥ (X t ω).ofLp) - θ ^ 2 * (t : ℝ) / 2)
    have hf_sub : Submartingale f ℱ P := hM.submartingale
    have hf_nonneg : 0 ≤ f := fun t ω ↦ (Real.exp_pos _).le
    have hf_cont : ∀ᵐ ω ∂P, ∀ t < ε, ContinuousWithinAt (fun s ↦ f s ω) (Set.Ioi t) t := by
      refine Filter.Eventually.of_forall fun ω t _ ↦ ?_
      have hcont_all : Continuous (fun s : ℝ≥0 ↦ f s ω) := by
        have hdot : Continuous (fun s : ℝ≥0 ↦ v ⬝ᵥ (X s ω).ofLp) := by
          have hcoord : ∀ i : ι, Continuous (fun s : ℝ≥0 ↦ X s ω i) := fun i ↦
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hX.continuous ω)
          have hsum : ∀ (s : Finset ι), Continuous (fun t : ℝ≥0 ↦ ∑ i ∈ s, v i * X t ω i) := by
            intro s; classical
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert i s hi ih =>
              simp_rw [Finset.sum_insert hi]
              exact (continuous_const.mul (hcoord i)).add ih
          exact hsum Finset.univ
        exact Real.continuous_exp.comp ((continuous_const.mul hdot).sub
          ((continuous_const.mul NNReal.continuous_coe).div_const 2))
      exact hcont_all.continuousAt.continuousWithinAt
    let c : ℝ≥0 := ⟨Real.exp (b ^ 2 / (2 * (ε : ℝ))), (Real.exp_pos _).le⟩
    have hc_pos : (0 : ℝ≥0∞) < (c : ℝ≥0∞) := by
      rw [ENNReal.coe_pos]
      exact Real.exp_pos _
    have hdoob := hf_sub.mul_measure_exists_le_lt_le hf_nonneg hf_cont c
    rw [hE ε, ENNReal.ofReal_one] at hdoob
    have hsub_ev : {ω | ∃ t ≤ ε, b < v ⬝ᵥ (X t ω).ofLp} ⊆
        {ω | ∃ t ≤ ε, (c : ℝ) < f t ω} := by
      rintro ω ⟨t, htε, hbt⟩
      refine ⟨t, htε, ?_⟩
      change Real.exp (b ^ 2 / (2 * (ε : ℝ))) <
        Real.exp (θ * (v ⬝ᵥ (X t ω).ofLp) - θ ^ 2 * (t : ℝ) / 2)
      rw [Real.exp_lt_exp]
      have ht_le : (t : ℝ) ≤ (ε : ℝ) := NNReal.coe_le_coe.2 htε
      have h1 : θ * b < θ * (v ⬝ᵥ (X t ω).ofLp) := mul_lt_mul_of_pos_left hbt hθ_pos
      have h2 : θ ^ 2 * (t : ℝ) / 2 ≤ θ ^ 2 * (ε : ℝ) / 2 := by
        have : 0 ≤ θ ^ 2 := sq_nonneg θ
        nlinarith
      have h3 : θ * b - θ ^ 2 * (ε : ℝ) / 2 = b ^ 2 / (2 * (ε : ℝ)) := by
        dsimp only [θ]
        have hε0 : (ε : ℝ) ≠ 0 := hε_pos.ne'
        field_simp
        ring
      linarith
    have hle1 : (c : ℝ≥0∞) * P {ω | ∃ t ≤ ε, b < v ⬝ᵥ (X t ω).ofLp} ≤ 1 :=
      (mul_le_mul_right (measure_mono hsub_ev) _).trans hdoob
    have hdiv : P {ω | ∃ t ≤ ε, b < v ⬝ᵥ (X t ω).ofLp} ≤ (c : ℝ≥0∞)⁻¹ := by
      rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl ENNReal.coe_ne_top),
        mul_comm]
      exact hle1
    refine hdiv.trans_eq ?_
    have hc_val : (c : ℝ≥0∞) = ENNReal.ofReal (Real.exp (b ^ 2 / (2 * (ε : ℝ)))) := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rw [hc_val, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    congr 1
    rw [← Real.exp_neg]
    congr 1; ring
  -- Two-sided strict bound for every `0 < b < a`.
  have htwo_strict : ∀ {b : ℝ}, 0 < b → b < a →
      P {ω | ∃ t ≤ ε, a ≤ |u ⬝ᵥ (X t ω).ofLp|} ≤
        ENNReal.ofReal (2 * Real.exp (-b ^ 2 / (2 * (ε : ℝ)))) := fun {b} hb hba ↦ by
    have hsub : {ω | ∃ t ≤ ε, a ≤ |u ⬝ᵥ (X t ω).ofLp|} ⊆
        {ω | ∃ t ≤ ε, b < u ⬝ᵥ (X t ω).ofLp} ∪ {ω | ∃ t ≤ ε, b < (-u) ⬝ᵥ (X t ω).ofLp} := by
      rintro ω ⟨t, htε, hta⟩
      have htb : b < |u ⬝ᵥ (X t ω).ofLp| := hba.trans_le hta
      rw [lt_abs] at htb
      rcases htb with h | h
      · exact Or.inl ⟨t, htε, h⟩
      · exact Or.inr ⟨t, htε, by simpa [neg_dotProduct] using h⟩
    have hneg_u : (-u) ⬝ᵥ S *ᵥ (-u) = 1 := by
      simpa [neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg] using hu
    calc P {ω | ∃ t ≤ ε, a ≤ |u ⬝ᵥ (X t ω).ofLp|}
        ≤ P {ω | ∃ t ≤ ε, b < u ⬝ᵥ (X t ω).ofLp} +
            P {ω | ∃ t ≤ ε, b < (-u) ⬝ᵥ (X t ω).ofLp} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * (ε : ℝ)))) +
            ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * (ε : ℝ)))) :=
          add_le_add (honesided hu hb) (honesided hneg_u hb)
      _ = ENNReal.ofReal (2 * Real.exp (-b ^ 2 / (2 * (ε : ℝ)))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
  -- Take the limit `b → a⁻`.
  have htend : Filter.Tendsto (fun b : ℝ ↦ ENNReal.ofReal (2 * Real.exp (-b ^ 2 / (2 * (ε : ℝ)))))
      (nhdsWithin a (Set.Iio a))
      (nhds (ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * (ε : ℝ)))))) := by
    have hcont : Continuous (fun b : ℝ ↦ ENNReal.ofReal (2 * Real.exp (-b ^ 2 / (2 * (ε : ℝ))))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
        (((continuous_pow 2 : Continuous fun b : ℝ ↦ b ^ 2).neg).div_const (2 * (ε : ℝ)))))
    exact hcont.continuousAt.continuousWithinAt
  have hev : ∀ᶠ b in nhdsWithin a (Set.Iio a),
      P {ω | ∃ t ≤ ε, a ≤ |u ⬝ᵥ (X t ω).ofLp|} ≤
        ENNReal.ofReal (2 * Real.exp (-b ^ 2 / (2 * (ε : ℝ)))) := by
    have hmem : Set.Ioo (0 : ℝ) a ∈ nhdsWithin a (Set.Iio a) :=
      Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ha))
        self_mem_nhdsWithin) fun _ hb ↦ hb
    exact Filter.eventually_of_mem hmem fun b hb ↦ htwo_strict hb.1 hb.2
  exact ge_of_tendsto htend hev

/-- Maximum absolute coordinate across `x` and `H *ᵥ x`. -/
def maxCoord {ι : Type*} [Fintype ι] [Nonempty ι] (H : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ max |x i| |(H *ᵥ x.ofLp) i|

private theorem continuous_maxCoord {ι : Type*} [Fintype ι] [Nonempty ι] (H : Matrix ι ι ℝ) :
    Continuous (maxCoord H) := by
  classical
  have hcoord : ∀ i : ι, Continuous (fun x : EuclideanSpace ℝ ι ↦ max |x i| |(H *ᵥ x.ofLp) i|) :=
    fun i ↦ by
      have h1 : Continuous (fun x : EuclideanSpace ℝ ι ↦ |x i|) :=
        continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      have h2 : Continuous (fun x : EuclideanSpace ℝ ι ↦ (H *ᵥ x.ofLp) i) := by
        have hsum : ∀ (s : Finset ι),
            Continuous (fun x : EuclideanSpace ℝ ι ↦ ∑ j ∈ s, H i j * x j) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert j s hj ih =>
            simp_rw [Finset.sum_insert hj]
            exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).add ih
        exact hsum Finset.univ
      exact h1.max (continuous_abs.comp h2)
  have hsup : ∀ (s : Finset ι) (hs : s.Nonempty),
      Continuous (fun x : EuclideanSpace ℝ ι ↦
        s.sup' hs fun i ↦ max |x i| |(H *ᵥ x.ofLp) i|) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simp_rw [Finset.sup'_singleton]
      exact hcoord i
    | cons i s hi hs ih =>
      have hfun : (fun x : EuclideanSpace ℝ ι ↦
          (s.cons i hi).sup' (Finset.cons_nonempty _)
            fun j ↦ max |x j| |(H *ᵥ x.ofLp) j|) =
          fun x ↦ max (max |x i| |(H *ᵥ x.ofLp) i|)
            (s.sup' hs fun j ↦ max |x j| |(H *ᵥ x.ofLp) j|) :=
        funext fun x ↦ Finset.sup'_cons hs _
      rw [hfun]
      exact (hcoord i).max ih
  exact hsup Finset.univ Finset.univ_nonempty

/-- Stopping time `τ = min(ε, inf {t ≥ 0 | max_i max(|X_t i|, |(H X_t) i|) ≥ 1/2})` from
Section 4 of `lipics-stacs-2022-60`. -/
def forrelationExitTime {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*}
    (H : Matrix ι ι ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (ε : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  min (ε : WithTop ℝ≥0)
    (MeasureTheory.hittingAfter (fun t ω ↦ maxCoord H (X t ω)) (Set.Ici (1 / 2 : ℝ)) 0 ω)

theorem forrelationExitTime_le {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*}
    (H : Matrix ι ι ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (ε : ℝ≥0) (ω : Ω) :
    forrelationExitTime H X ε ω ≤ ε :=
  min_le_left _ _

/-- `forrelationExitTime H X ε` is a stopping time for any filtered Brownian motion `X`. -/
theorem isStoppingTime_forrelationExitTime {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) (H : Matrix ι ι ℝ) (ε : ℝ≥0) :
    IsStoppingTime ℱ (forrelationExitTime H X ε) := by
  have hadapt : Adapted ℱ (fun t ω ↦ maxCoord H (X t ω)) := fun t ↦
    (continuous_maxCoord H).measurable.comp (hX.adapted t)
  have hcont : ∀ ω, Continuous (fun t ↦ maxCoord H (X t ω)) := fun ω ↦
    (continuous_maxCoord H).comp (hX.continuous ω)
  have hhit : IsStoppingTime ℱ
      (MeasureTheory.hittingAfter (fun t ω ↦ maxCoord H (X t ω)) (Set.Ici (1 / 2 : ℝ)) 0) :=
    hadapt.isStoppingTime_hittingAfter_of_isClosed hcont isClosed_Ici 0
  exact (isStoppingTime_const ℱ ε).min hhit

/-- Up to `forrelationExitTime H X ε`, every coordinate of `forrelationPair H (X s ω)` stays in
`[-1/2, 1/2]`. -/
theorem abs_forrelationPair_le_half_of_le_exitTime {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) (H : Matrix ι ι ℝ) (ε : ℝ≥0)
    (ω : Ω) (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) ≤ forrelationExitTime H X ε ω) (p : ι ⊕ ι) :
    |forrelationPair H (X s ω) p| ≤ 1 / 2 := by
  have hcont : Continuous (fun t ↦ maxCoord H (X t ω)) :=
    (continuous_maxCoord H).comp (hX.continuous ω)
  have hstart : maxCoord H (X 0 ω) ≤ 1 / 2 := by
    have h0 : maxCoord H (X 0 ω) = 0 := by
      unfold maxCoord
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [hX.zero ω]) ?_
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact le_trans (le_max_of_le_left (abs_nonneg _))
        (Finset.le_sup' (fun j ↦ max |X 0 ω j| |(H *ᵥ (X 0 ω).ofLp) j|) (Finset.mem_univ i))
    linarith
  have hmax := hcont.le_of_le_hittingAfter_Ici (zero_le (a := s)) hstart
    (hs.trans (min_le_right _ _))
  cases p with
  | inl i =>
    exact ((le_max_left _ _).trans
      (Finset.le_sup' (fun j ↦ max |X s ω j| |(H *ᵥ (X s ω).ofLp) j|) (Finset.mem_univ i))).trans
      hmax
  | inr i =>
    exact ((le_max_right _ _).trans
      (Finset.le_sup' (fun j ↦ max |X s ω j| |(H *ᵥ (X s ω).ofLp) j|) (Finset.mem_univ i))).trans
      hmax

/-- **Brownian exit-time union bound**:
For standard Brownian motion `X` (`cov = 1`) and orthogonal `H` (`H * Hᵀ = 1`),
`P(forrelationExitTime H X ε < ε) ≤ 4 n exp(-1 / (8 ε))`. -/
theorem prob_forrelationExitTime_lt {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : Matrix ι ι ℝ} (hH : H * Hᵀ = 1)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ (1 : Matrix ι ι ℝ) X P) {ε : ℝ≥0} (hε : 0 < ε) :
    P {ω | forrelationExitTime H X ε ω < ε} ≤
      ENNReal.ofReal (4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ)))) := by
  have hsub : {ω | forrelationExitTime H X ε ω < ε} ⊆
      (⋃ i : ι, {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |X t ω i|}) ∪
      (⋃ i : ι, {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |(H *ᵥ (X t ω).ofLp) i|}) := by
    intro ω hlt
    have hhit_le : MeasureTheory.hittingAfter (fun t ω ↦ maxCoord H (X t ω))
        (Set.Ici (1 / 2 : ℝ)) 0 ω ≤ ε :=
      (min_lt_iff.1 hlt).elim (fun h ↦ absurd h (lt_irrefl _)) le_of_lt
    have hcont : Continuous (fun t ↦ maxCoord H (X t ω)) :=
      (continuous_maxCoord H).comp (hX.continuous ω)
    obtain ⟨t, htIcc, htmem⟩ := (isClosed_Ici.hittingAfter_le_iff hcont).1 hhit_le
    change (1 / 2 : ℝ) ≤ maxCoord H (X t ω) at htmem
    unfold maxCoord at htmem
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : ι ↦ max |X t ω j| |(H *ᵥ (X t ω).ofLp) j|)
    rw [hi] at htmem
    rcases le_max_iff.1 htmem with h1 | h2
    · exact Or.inl (Set.mem_iUnion.2 ⟨i, t, htIcc.2, h1⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨i, t, htIcc.2, h2⟩)
  have hbound_x : ∀ i : ι, P {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |X t ω i|} ≤
      ENNReal.ofReal (2 * Real.exp (-1 / (8 * (ε : ℝ)))) := fun i ↦ by
    let e : ι → ℝ := fun j ↦ if j = i then 1 else 0
    have he : e ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ e = 1 := by simp [e, Matrix.one_mulVec, dotProduct]
    have h := prob_exists_le_abs_ge_of_brownian hX he hε (by norm_num : (0 : ℝ) < 1 / 2)
    have hset : {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |e ⬝ᵥ (X t ω).ofLp|} =
        {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |X t ω i|} := by ext ω; simp [e, dotProduct]
    rw [hset] at h; refine h.trans_eq ?_; congr 3; ring
  have hbound_Hx : ∀ i : ι, P {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |(H *ᵥ (X t ω).ofLp) i|} ≤
      ENNReal.ofReal (2 * Real.exp (-1 / (8 * (ε : ℝ)))) := fun i ↦ by
    let r : ι → ℝ := fun j ↦ H i j
    have hr : r ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ r = 1 := by
      have hij : (H * Hᵀ) i i = 1 := by rw [hH, Matrix.one_apply_eq]
      simpa [r, Matrix.one_mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using hij
    have h := prob_exists_le_abs_ge_of_brownian hX hr hε (by norm_num : (0 : ℝ) < 1 / 2)
    have hset : {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |r ⬝ᵥ (X t ω).ofLp|} =
        {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |(H *ᵥ (X t ω).ofLp) i|} := by
      ext ω; simp [r, Matrix.mulVec, dotProduct]
    rw [hset] at h; refine h.trans_eq ?_; congr 3; ring
  have hunion1 : P (⋃ i : ι, {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |X t ω i|}) ≤
      ∑ _i : ι, ENNReal.ofReal (2 * Real.exp (-1 / (8 * (ε : ℝ)))) :=
    (measure_iUnion_fintype_le P _).trans (Finset.sum_le_sum fun i _ ↦ hbound_x i)
  have hunion2 : P (⋃ i : ι, {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |(H *ᵥ (X t ω).ofLp) i|}) ≤
      ∑ _i : ι, ENNReal.ofReal (2 * Real.exp (-1 / (8 * (ε : ℝ)))) :=
    (measure_iUnion_fintype_le P _).trans (Finset.sum_le_sum fun i _ ↦ hbound_Hx i)
  calc P {ω | forrelationExitTime H X ε ω < ε}
      ≤ P (⋃ i : ι, {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |X t ω i|}) +
          P (⋃ i : ι, {ω | ∃ t ≤ ε, (1 / 2 : ℝ) ≤ |(H *ᵥ (X t ω).ofLp) i|}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (∑ _i : ι, ENNReal.ofReal (2 * Real.exp (-1 / (8 * (ε : ℝ))))) +
          (∑ _i : ι, ENNReal.ofReal (2 * Real.exp (-1 / (8 * (ε : ℝ))))) :=
        add_le_add hunion1 hunion2
    _ = ENNReal.ofReal (4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ)))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← two_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### Equation (7): Chi-Squared Concentration for `‖X_ε‖₂² / n` -/

/-- The squared Euclidean norm `∑_i (X_ε i)^2` of standard Brownian motion at time `ε` has the
scaled chi-squared law `ε * χ²_n`. -/
theorem hasLaw_sum_sq_brownian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ (1 : Matrix ι ι ℝ) X P) (ε : ℝ≥0) :
    HasLaw (fun ω ↦ ∑ i : ι, (X ε ω i) ^ 2)
      ((chiSquaredMeasure (Fintype.card ι)).map ((ε : ℝ) * ·)) P := by
  have hlaw_X : HasLaw (X ε) (multivariateGaussian 0 ((ε : ℝ) • (1 : Matrix ι ι ℝ))) P := by
    simpa [hX.zero] using hX.hasLaw_sub (s := 0) (t := ε) zero_le
  have hpi_eq : (Measure.pi fun _ : ι ↦ gaussianReal 0 ε).map (WithLp.toLp 2) =
      multivariateGaussian 0 ((ε : ℝ) • (1 : Matrix ι ι ℝ)) := by
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
    ext t
    rw [charFun_multivariateGaussian (Matrix.PosSemidef.one.smul ε.coe_nonneg), charFun_pi]
    simp_rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, inner_zero_right,
      ← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
    congr 1
    have hdot : t.ofLp ⬝ᵥ ((ε : ℝ) • (1 : Matrix ι ι ℝ)) *ᵥ t.ofLp =
        (ε : ℝ) * ∑ i : ι, (t i) ^ 2 := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot]; push_cast; rw [Finset.mul_sum]
  have hX_meas : Measurable (X ε) := (hX.adapted ε).mono (ℱ.le ε) le_rfl
  have hsq_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, (x i) ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable).pow_const 2
  refine ⟨(hsq_meas.comp hX_meas).aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ ∑ i : ι, (X ε ω i) ^ 2) =
      (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, (x i) ^ 2) ∘ (X ε) := rfl
  rw [hcomp, ← Measure.map_map hsq_meas hX_meas, hlaw_X.map_eq, ← hpi_eq,
    Measure.map_map hsq_meas (by fun_prop)]
  simpa [Function.comp_def] using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := ι) ε

/-- **Equation (7), lower tail**:
`P((1 / n) ∑_i (X_ε i)^2 < (3 / 4) ε) ≤ exp(-n / 64)`. -/
theorem prob_norm_sq_div_lt_three_fourths {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ (1 : Matrix ι ι ℝ) X P) {ε : ℝ≥0} (hε : 0 < ε) :
    P {ω | (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2 < (3 / 4 : ℝ) * (ε : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 64)) := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    simp only [hcard, Nat.cast_zero, inv_zero, zero_mul, neg_zero, zero_div, Real.exp_zero,
      ENNReal.ofReal_one]
    exact prob_le_one
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hcard)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  let n : ℝ := (Fintype.card ι : ℝ)
  let Z : Ω → ℝ := fun ω ↦ ∑ i : ι, (X ε ω i) ^ 2
  have hlaw := hasLaw_sum_sq_brownian hX ε
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable).comp
        ((hX.adapted ε).mono (ℱ.le ε) le_rfl)).pow_const 2
  have hev_eq : {ω | n⁻¹ * Z ω < (3 / 4 : ℝ) * (ε : ℝ)} =
      Z ⁻¹' Set.Iio ((ε : ℝ) * ((3 / 4 : ℝ) * n)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    constructor <;> intro h
    · have h1 := mul_lt_mul_of_pos_left h hn_pos
      dsimp only [n] at h1 ⊢
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1; linarith
    · have h2 := mul_lt_mul_of_pos_left (by linarith : Z ω < n * ((3 / 4 : ℝ) * (ε : ℝ)))
        (inv_pos.2 hn_pos)
      rwa [inv_mul_cancel_left₀ hn_pos.ne'] at h2
  have hmeas_push : P {ω | n⁻¹ * Z ω < (3 / 4 : ℝ) * (ε : ℝ)} =
      chiSquaredMeasure n (Set.Iio ((3 / 4 : ℝ) * n)) := by
    rw [hev_eq, ← Measure.map_apply hZ_meas measurableSet_Iio, hlaw.map_eq,
      Measure.map_apply (measurable_const_mul (ε : ℝ)) measurableSet_Iio]
    congr 1; ext u; simp only [Set.mem_preimage, Set.mem_Iio]; exact mul_lt_mul_iff_right₀ hε_pos
  rw [hmeas_push]
  let μ : Measure ℝ := chiSquaredMeasure n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hint : Integrable (fun u : ℝ ↦ Real.exp ((-1 / 6 : ℝ) * u)) μ := by
    have ht_mem : (-1 / 6 : ℝ) ∈ integrableExpSet id μ := by
      rw [integrableExpSet_id_chiSquaredMeasure hn_pos]; norm_num
    simpa [integrableExpSet] using ht_mem
  have hmgf : ∫ u : ℝ, Real.exp ((-1 / 6 : ℝ) * u) ∂μ = (4 / 3 : ℝ) ^ (-(n / 2)) := by
    have h := mgf_id_chiSquaredMeasure hn_pos.le (t := (-1 / 6 : ℝ)) (by norm_num)
    rw [mgf] at h; dsimp only [μ, n]
    simpa [show (1 : ℝ) - 2 * (-1 / 6) = 4 / 3 by norm_num] using h
  have hmarkov : ENNReal.ofReal (Real.exp (-n / 8)) * μ (Set.Iio ((3 / 4 : ℝ) * n)) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) ^ (-(n / 2))) := by
    rw [← hmgf]
    have hset_le : Set.Iio ((3 / 4 : ℝ) * n) ⊆
        {u : ℝ | ENNReal.ofReal (Real.exp (-n / 8)) ≤
          ENNReal.ofReal (Real.exp ((-1 / 6 : ℝ) * u))} := fun u hu ↦ by
      rw [Set.mem_Iio] at hu
      rw [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]
      linarith
    calc ENNReal.ofReal (Real.exp (-n / 8)) * μ (Set.Iio ((3 / 4 : ℝ) * n))
        ≤ ENNReal.ofReal (Real.exp (-n / 8)) *
            μ {u : ℝ | ENNReal.ofReal (Real.exp (-n / 8)) ≤
              ENNReal.ofReal (Real.exp ((-1 / 6 : ℝ) * u))} :=
          mul_le_mul_right (measure_mono hset_le) _
      _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((-1 / 6 : ℝ) * u)) ∂μ :=
          mul_meas_ge_le_lintegral₀ (Measurable.aemeasurable (by fun_prop)) _
      _ = ENNReal.ofReal (∫ u : ℝ, Real.exp ((-1 / 6 : ℝ) * u) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  have hdiv : μ (Set.Iio ((3 / 4 : ℝ) * n)) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) ^ (-(n / 2)) / Real.exp (-n / 8)) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-n / 8)) :=
      ENNReal.ofReal_pos.2 (Real.exp_pos _)
    rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _),
      ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmarkov
  refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp_lt : Real.exp (9 / 32 : ℝ) ≤ 4 / 3 := by
    have hb := Real.exp_bound' (x := (9 / 32 : ℝ)) (by norm_num) (by norm_num) (n := 3)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb ⊢; linarith
  have hlog : (9 / 32 : ℝ) ≤ Real.log (4 / 3) := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]; exact hexp_lt
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3), ← Real.exp_sub, Real.exp_le_exp]
  nlinarith

/-- **Equation (7), upper tail**:
`P((5 / 4) ε < (1 / n) ∑_i (X_ε i)^2) ≤ exp(-n / 100)`. -/
theorem prob_norm_sq_div_gt_five_fourths {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ (1 : Matrix ι ι ℝ) X P) {ε : ℝ≥0} (hε : 0 < ε) :
    P {ω | (5 / 4 : ℝ) * (ε : ℝ) < (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 100)) := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    simp only [hcard, Nat.cast_zero, inv_zero, zero_mul, neg_zero, zero_div, Real.exp_zero,
      ENNReal.ofReal_one]
    exact prob_le_one
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hcard)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  let n : ℝ := (Fintype.card ι : ℝ)
  let Z : Ω → ℝ := fun ω ↦ ∑ i : ι, (X ε ω i) ^ 2
  have hlaw := hasLaw_sum_sq_brownian hX ε
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable).comp
        ((hX.adapted ε).mono (ℱ.le ε) le_rfl)).pow_const 2
  have hev_eq : {ω | (5 / 4 : ℝ) * (ε : ℝ) < n⁻¹ * Z ω} =
      Z ⁻¹' Set.Ioi ((ε : ℝ) * ((5 / 4 : ℝ) * n)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h
    · have h1 := mul_lt_mul_of_pos_left h hn_pos
      dsimp only [n] at h1 ⊢
      rw [mul_inv_cancel_left₀ hn_pos.ne'] at h1; linarith
    · have h2 := mul_lt_mul_of_pos_left (by linarith : n * ((5 / 4 : ℝ) * (ε : ℝ)) < Z ω)
        (inv_pos.2 hn_pos)
      rwa [inv_mul_cancel_left₀ hn_pos.ne'] at h2
  have hmeas_push : P {ω | (5 / 4 : ℝ) * (ε : ℝ) < n⁻¹ * Z ω} =
      chiSquaredMeasure n (Set.Ioi ((5 / 4 : ℝ) * n)) := by
    rw [hev_eq, ← Measure.map_apply hZ_meas measurableSet_Ioi, hlaw.map_eq,
      Measure.map_apply (measurable_const_mul (ε : ℝ)) measurableSet_Ioi]
    congr 1; ext u; simp only [Set.mem_preimage, Set.mem_Ioi]; exact mul_lt_mul_iff_right₀ hε_pos
  rw [hmeas_push]
  let μ : Measure ℝ := chiSquaredMeasure n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hint : Integrable (fun u : ℝ ↦ Real.exp ((1 / 10 : ℝ) * u)) μ := by
    have ht_mem : (1 / 10 : ℝ) ∈ integrableExpSet id μ := by
      rw [integrableExpSet_id_chiSquaredMeasure hn_pos]; norm_num
    simpa [integrableExpSet] using ht_mem
  have hmgf : ∫ u : ℝ, Real.exp ((1 / 10 : ℝ) * u) ∂μ = (4 / 5 : ℝ) ^ (-(n / 2)) := by
    have h := mgf_id_chiSquaredMeasure hn_pos.le (t := (1 / 10 : ℝ)) (by norm_num)
    rw [mgf, show (1 : ℝ) - 2 * (1 / 10) = 4 / 5 by norm_num] at h
    simpa [μ, n] using h
  have hmarkov : ENNReal.ofReal (Real.exp (n / 8)) * μ (Set.Ioi ((5 / 4 : ℝ) * n)) ≤
      ENNReal.ofReal ((4 / 5 : ℝ) ^ (-(n / 2))) := by
    rw [← hmgf]
    have hset_le : Set.Ioi ((5 / 4 : ℝ) * n) ⊆
        {u : ℝ | ENNReal.ofReal (Real.exp (n / 8)) ≤
          ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * u))} := fun u hu ↦ by
      rw [Set.mem_Ioi] at hu
      rw [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]
      linarith
    calc ENNReal.ofReal (Real.exp (n / 8)) * μ (Set.Ioi ((5 / 4 : ℝ) * n))
        ≤ ENNReal.ofReal (Real.exp (n / 8)) *
            μ {u : ℝ | ENNReal.ofReal (Real.exp (n / 8)) ≤
              ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * u))} :=
          mul_le_mul_right (measure_mono hset_le) _
      _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * u)) ∂μ :=
          mul_meas_ge_le_lintegral₀ (Measurable.aemeasurable (by fun_prop)) _
      _ = ENNReal.ofReal (∫ u : ℝ, Real.exp ((1 / 10 : ℝ) * u) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  have hdiv : μ (Set.Ioi ((5 / 4 : ℝ) * n)) ≤
      ENNReal.ofReal ((4 / 5 : ℝ) ^ (-(n / 2)) / Real.exp (n / 8)) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (n / 8)) :=
      ENNReal.ofReal_pos.2 (Real.exp_pos _)
    rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _),
      ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmarkov
  refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp_ge : (5 / 4 : ℝ) ≤ Real.exp (23 / 100 : ℝ) := by
    have hb := Real.sum_le_exp_of_nonneg (x := (23 / 100 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb ⊢; linarith
  have hlog : Real.log (5 / 4) ≤ (23 / 100 : ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]; exact hexp_ge
  have hlog_neg : -Real.log (4 / 5) = Real.log (5 / 4) := by rw [← Real.log_inv]; norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 5), ← Real.exp_sub, Real.exp_le_exp]
  have : Real.log (4 / 5) * -(n / 2) = (n / 2) * Real.log (5 / 4) := by rw [← hlog_neg]; ring
  rw [this]; nlinarith

/-- **Equation (7) (two-sided `χ²` concentration)**:
`P(|(1/n) ∑_i (X_ε i)^2 - ε| > ε / 4) ≤ 2 exp(-n / 100)`. -/
theorem equation7_chi_squared_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ (1 : Matrix ι ι ℝ) X P) {ε : ℝ≥0} (hε : 0 < ε) :
    P {ω | (ε : ℝ) / 4 < |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2 - (ε : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(Fintype.card ι : ℝ) / 100)) := by
  have hsub : {ω | (ε : ℝ) / 4 < |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2 - (ε : ℝ)|} ⊆
      {ω | (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2 < (3 / 4 : ℝ) * (ε : ℝ)} ∪
      {ω | (5 / 4 : ℝ) * (ε : ℝ) < (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2} := by
    intro ω h
    simp only [Set.mem_union, Set.mem_ofPred_eq] at h ⊢
    rw [lt_abs] at h
    rcases h with h1 | h2
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hlow := prob_norm_sq_div_lt_three_fourths hX hε
  have hup := prob_norm_sq_div_gt_five_fourths hX hε
  have hexp_le : Real.exp (-(Fintype.card ι : ℝ) / 64) ≤
      Real.exp (-(Fintype.card ι : ℝ) / 100) := by
    rw [Real.exp_le_exp]
    have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    linarith
  calc P {ω | (ε : ℝ) / 4 < |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2 - (ε : ℝ)|}
      ≤ P {ω | (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2 < (3 / 4 : ℝ) * (ε : ℝ)} +
        P {ω | (5 / 4 : ℝ) * (ε : ℝ) < (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 100)) +
          ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 100)) :=
        add_le_add (hlow.trans (ENNReal.ofReal_le_ofReal hexp_le)) hup
    _ = ENNReal.ofReal (2 * Real.exp (-(Fintype.card ι : ℝ) / 100)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-! ### Lemma 6 and Equation (6) Parameter Analysis -/

/-- **Lemma 6 (exact non-asymptotic bound)**:
For symmetric orthogonal `H` (`Hᵀ = H`, `H * H = 1`), standard Brownian motion `X` (`cov = 1`),
and exit time `τ = forrelationExitTime H X ε`,
`P(φ(X_τ, H X_τ) < (3 / 4) ε) ≤ 4 n exp(-1 / (8 ε)) + exp(-n / 64)`. -/
theorem lemma6_forrelation_lower_tail {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : Matrix ι ι ℝ} (hH_symm : Hᵀ = H) (hH_mul : H * H = 1)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ (1 : Matrix ι ι ℝ) X P) {ε : ℝ≥0} (hε : 0 < ε) :
    P {ω | forrelation H (X (forrelationExitTime H X ε ω).untopA ω).ofLp
        (H *ᵥ (X (forrelationExitTime H X ε ω).untopA ω).ofLp) < (3 / 4 : ℝ) * (ε : ℝ)} ≤
      ENNReal.ofReal (4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
        Real.exp (-(Fintype.card ι : ℝ) / 64)) := by
  have hsub : {ω | forrelation H (X (forrelationExitTime H X ε ω).untopA ω).ofLp
        (H *ᵥ (X (forrelationExitTime H X ε ω).untopA ω).ofLp) < (3 / 4 : ℝ) * (ε : ℝ)} ⊆
      {ω | forrelationExitTime H X ε ω < ε} ∪
      {ω | (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2 < (3 / 4 : ℝ) * (ε : ℝ)} := by
    intro ω hlt
    by_cases hτ : forrelationExitTime H X ε ω < ε
    · exact Or.inl hτ
    · refine Or.inr ?_
      have heq : forrelationExitTime H X ε ω = ε :=
        le_antisymm (forrelationExitTime_le H X ε ω) (not_lt.1 hτ)
      have huntop : (forrelationExitTime H X ε ω).untopA = ε := by rw [heq]; rfl
      rw [Set.mem_ofPred_eq, huntop, forrelation_mulVec_self_of_symm hH_mul] at hlt
      exact hlt
  have hH_orth : H * Hᵀ = 1 := by rw [hH_symm, hH_mul]
  calc P {ω | forrelation H (X (forrelationExitTime H X ε ω).untopA ω).ofLp
          (H *ᵥ (X (forrelationExitTime H X ε ω).untopA ω).ofLp) < (3 / 4 : ℝ) * (ε : ℝ)}
      ≤ P {ω | forrelationExitTime H X ε ω < ε} +
        P {ω | (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X ε ω i) ^ 2 < (3 / 4 : ℝ) * (ε : ℝ)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ)))) +
          ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 64)) :=
        add_le_add (prob_forrelationExitTime_lt hH_orth hX hε)
          (prob_norm_sq_div_lt_three_fourths hX hε)
    _ = ENNReal.ofReal (4 * (Fintype.card ι : ℝ) * Real.exp (-1 / (8 * (ε : ℝ))) +
          Real.exp (-(Fintype.card ι : ℝ) / 64)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- **Lemma 6 at corrected `ε = 1 / (56 k^2 log N)`** (`N = 2 n ≥ 2`, `k ≥ 1`):
the Brownian exit term `4 n exp(-1 / (8 ε))` equals `2 / N^(7 k^2 - 1)` exactly, recovering
Equation (6) of `lipics-stacs-2022-60`. -/
theorem eq6_at_corrected_eps {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let N : ℝ := 2 * (n : ℝ)
    let ε : ℝ := (56 * (k : ℝ) ^ 2 * Real.log N)⁻¹
    4 * (n : ℝ) * Real.exp (-1 / (8 * ε)) = 2 / N ^ (7 * k ^ 2 - 1) := by
  intro N ε
  have hN_ge2 : (2 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hexp_arg : -1 / (8 * ε) = -(7 * (k : ℝ) ^ 2) * Real.log N := by
    dsimp only [ε]
    field_simp
    ring
  have hpow : Real.exp (-(7 * (k : ℝ) ^ 2) * Real.log N) = (N ^ (7 * k ^ 2))⁻¹ := by
    rw [show -(7 * (k : ℝ) ^ 2) * Real.log N = -((7 * k ^ 2 : ℕ) : ℝ) * Real.log N by
      push_cast; ring, neg_mul, Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hN_pos,
      Real.rpow_natCast]
  rw [hexp_arg, hpow]
  have hsub1 : 1 ≤ 7 * k ^ 2 := by nlinarith
  have hNpow : N ^ (7 * k ^ 2) = N * N ^ (7 * k ^ 2 - 1) := by
    conv_lhs => rw [show 7 * k ^ 2 = (7 * k ^ 2 - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hNpow]
  have hN0 : N ≠ 0 := hN_pos.ne'
  have hP0 : N ^ (7 * k ^ 2 - 1) ≠ 0 := pow_ne_zero _ hN0
  dsimp only [N] at hN0 hP0 ⊢
  field_simp
  ring

/-- **Compiling witness for Equation (6) at the source paper's literal `ε = 1 / (28 k^2 log N)`**:
for every `N ≥ 2` and `k ≥ 1`, substituting `ε = 1 / (28 k^2 log N)` into the exact Doob bound
`2 N exp(-1 / (8 ε))` gives `2 N^(1 - (7/2) k^2)`, which is strictly larger than the source
paper's Equation (6) claim `2 / N^(7 k^2 - 1)`. -/
theorem eq6_literal_eps_disproof {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) :
    let ε : ℝ := (28 * (k : ℝ) ^ 2 * Real.log (N : ℝ))⁻¹
    2 / (N : ℝ) ^ (7 * k ^ 2 - 1) < 2 * (N : ℝ) * Real.exp (-1 / (8 * ε)) := by
  intro ε
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hexp_arg : -1 / (8 * ε) = -((7 / 2 : ℝ) * (k : ℝ) ^ 2) * Real.log (N : ℝ) := by
    dsimp only [ε]
    field_simp
    ring
  rw [hexp_arg]
  have hlhs : 2 / (N : ℝ) ^ (7 * k ^ 2 - 1) =
      2 * (N : ℝ) * Real.exp (-(7 * (k : ℝ) ^ 2) * Real.log (N : ℝ)) := by
    have hpow : Real.exp (-(7 * (k : ℝ) ^ 2) * Real.log (N : ℝ)) = ((N : ℝ) ^ (7 * k ^ 2))⁻¹ := by
      rw [show -(7 * (k : ℝ) ^ 2) * Real.log (N : ℝ) = -((7 * k ^ 2 : ℕ) : ℝ) * Real.log (N : ℝ)
        by push_cast; ring, neg_mul, Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hN_pos,
        Real.rpow_natCast]
    rw [hpow]
    have hsub1 : 1 ≤ 7 * k ^ 2 := by nlinarith
    have hNpow : (N : ℝ) ^ (7 * k ^ 2) = (N : ℝ) * (N : ℝ) ^ (7 * k ^ 2 - 1) := by
      conv_lhs => rw [show 7 * k ^ 2 = (7 * k ^ 2 - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hNpow]
    have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hP0 : (N : ℝ) ^ (7 * k ^ 2 - 1) ≠ 0 := pow_ne_zero _ hN0
    field_simp
  rw [hlhs]
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) h2N
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    positivity
  nlinarith

end Papers.lipics_stacs_2022_60

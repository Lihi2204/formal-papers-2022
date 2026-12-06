module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTheta
public import Papers.arxiv_2208_05405.Defs
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.Scaling
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Estimating the Distance to a Lattice Containing `ℤⁿ`

This module formalizes Section 2.3 and Section 6 of Alexander Barvinok, *Computing the theta
function* (`arXiv:2208.05405`):

* **Lemma 6.3** (`lemma_6_3`): two-sided Gaussian theta ratio bounds on `ℤⁿ`, proved via
  nearest-integer translation, coordinate factorization, one-dimensional theta reciprocity,
  Jacobi's triple product identity, Jordan's inequality, and logarithmic tail estimates.
* **Theorem 6.1** (`theorem_6_1`): two-sided distance bounds
  `13 e^{-π²/τ} dist²(v, Λ) + ln det Λ ≤ ln (Θ(τ I) / Θ_Λ(τ, v)) ≤ 41 e^{-π²/τ} dist²(v, Λ)`
  for any lattice `Λ ⊂ ℝⁿ` containing `ℤⁿ` and `0 < τ ≤ 1`, via Section 6.4 coset sums.
* **Section 2.3** (`dual_stdZLattice`, `stdZLattice_le_dual_of_le_stdZLattice`,
  `stdZLattice_le_inv_smul_of_smul_le`, `theorem_6_1_dual`, `theorem_6_1_qary`): applications to
  dual lattices of sublattices of `ℤⁿ` and scaled `q`-ary lattices `q⁻¹ Λ`.
* **Example 6.2** (`superLatticeOfBasis`, `covolume_superLatticeOfBasis`,
  `example_6_2_negligible_covolume`, `example_6_2_inSimpleReciprocalThetaRange`,
  `example_6_2_nonsmooth_necessity`): superlattices `uᵢ = λᵢ⁻¹ wᵢ`, unimodular `A ∈ GL(n, ℤ)`
  instances satisfying `(2.1.4)`, asymptotic negligibility of `ln det Λ`, and smooth-range
  breakdown.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2208_05405

open Asymptotics Filter Matrix MeasureTheory Module
open scoped Pointwise Real InnerProductSpace Matrix.Norms.L2Operator Topology

public section

/-! ## Nearest-Integer Translation and Bridges on `ℤⁿ` -/

/-- For `τ : ℝ`, `ZLattice.shiftedTheta (stdZLattice n) τ y` equals
`Matrix.posDefThetaShift (τ • 1) y`. -/
theorem shiftedTheta_stdZLattice_eq_posDefThetaShift (n : ℕ) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ZLattice.shiftedTheta (stdZLattice n) τ y =
      Matrix.posDefThetaShift (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
  rw [ZLattice.shiftedTheta_def, Matrix.posDefThetaShift_def, ← (zVecEquivStdZLattice n).tsum_eq]
  refine tsum_congr fun x ↦ congrArg Real.exp ?_
  have hnorm :
      ‖((zVecEquivStdZLattice n x : stdZLattice n) : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2 =
        ∑ i : Fin n, ((x i : ℝ) - y i) ^ 2 := by
    rw [coe_zVecEquivStdZLattice, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [zVec_apply, Real.norm_eq_abs, sq_abs]
  have hdot :
      (fun i : Fin n ↦ (x i : ℝ) - y i) ⬝ᵥ
          ((τ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ fun i ↦ (x i : ℝ) - y i) =
        τ * ∑ i : Fin n, ((x i : ℝ) - y i) ^ 2 := by
    simp only [smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, sq]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnorm, hdot, neg_mul]

/-- `ZLattice.shiftedTheta (stdZLattice n) τ 0` equals `Matrix.posDefTheta (τ • 1)`. -/
theorem shiftedTheta_stdZLattice_zero_eq_posDefTheta (n : ℕ) (τ : ℝ) :
    ZLattice.shiftedTheta (stdZLattice n) τ 0 =
      Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [shiftedTheta_stdZLattice_eq_posDefThetaShift, Matrix.posDefThetaShift_zero]

private lemma abs_sub_round_le_abs_sub_int (r : ℝ) (m : ℤ) :
    |r - (round r : ℝ)| ≤ |r - (m : ℝ)| := by
  by_cases hm : m = round r
  · rw [hm]
  · have hround : |r - (round r : ℝ)| ≤ 1 / 2 := abs_sub_round r
    have hdiff : (1 : ℝ) ≤ |(round r : ℝ) - (m : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hm))
    have htri : |(round r : ℝ) - (m : ℝ)| ≤ |r - (round r : ℝ)| + |r - (m : ℝ)| := by
      calc |(round r : ℝ) - (m : ℝ)|
          = |-(r - (round r : ℝ)) + (r - (m : ℝ))| := by ring_nf
        _ ≤ |-(r - (round r : ℝ))| + |r - (m : ℝ)| := abs_add_le _ _
        _ = |r - (round r : ℝ)| + |r - (m : ℝ)| := by rw [abs_neg]
    linarith

/-- The distance from `y` to `stdZLattice n` is realized by rounding each coordinate. -/
theorem infDist_stdZLattice_eq_norm_sub_round {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist y (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) =
      ‖y - zVec (fun i ↦ round (y i))‖ := by
  refine le_antisymm ?_ ?_
  · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem
      (zVec_mem_stdZLattice (fun i ↦ round (y i)) :
        zVec _ ∈ (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))))
  · refine (Metric.le_infDist ⟨0, SetLike.mem_coe.mpr (stdZLattice n).zero_mem⟩).mpr
        fun u hu ↦ ?_
    obtain ⟨x, rfl⟩ := mem_stdZLattice_iff.mp hu
    rw [dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, zVec_apply, Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (y i - _), ← sq_abs (y i - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round_le_abs_sub_int (y i) (x i)) 2

/-- Every point `y : EuclideanSpace ℝ (Fin n)` differs by a vector of `stdZLattice n` from a
point `η` with `|η i| ≤ 1 / 2` for all `i` and `infDist y (stdZLattice n) ^ 2 = ∑ i, (η i) ^ 2`. -/
theorem exists_sub_stdZLattice_abs_le_half {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∃ (x₀ : Fin n → ℤ) (η : EuclideanSpace ℝ (Fin n)),
      η = y - zVec x₀ ∧ (∀ i : Fin n, |η i| ≤ 1 / 2) ∧
      Metric.infDist y (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) ^ 2 =
        ∑ i : Fin n, (η i) ^ 2 := by
  refine ⟨fun i ↦ round (y i), y - zVec (fun i ↦ round (y i)), rfl, fun i ↦ ?_, ?_⟩
  · simpa [zVec_apply] using abs_sub_round (y i)
  · rw [infDist_stdZLattice_eq_norm_sub_round y, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Every point in `EuclideanSpace ℝ (Fin n)` lies at squared distance at most `n / 4` from
`stdZLattice n`. -/
theorem infDist_stdZLattice_sq_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist y (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤ (n : ℝ) / 4 := by
  obtain ⟨_, η, _, hη, hdist⟩ := exists_sub_stdZLattice_abs_le_half y
  rw [hdist]
  calc ∑ i : Fin n, (η i) ^ 2
      ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (η i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hη i) 2
    _ = (n : ℝ) / 4 := by simp [Finset.sum_const]; ring

/-! ## Proof of Lemma 6.3: Factorization, Jacobi Triple Product, and Analytic Bounds -/

private lemma summable_odd_pow {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable fun k : ℕ ↦ q ^ (2 * k + 1) := by
  refine ((summable_geometric_of_lt_one (sq_nonneg q)
    (pow_lt_one₀ hq₀ hq₁ two_ne_zero)).mul_left q).congr fun k ↦ ?_
  rw [← pow_mul, mul_comm q, ← pow_succ, mul_comm 2 k]

private lemma tsum_odd_pow {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (∑' k : ℕ, q ^ (2 * k + 1)) = q / (1 - q ^ 2) := by
  have heq : (fun k : ℕ ↦ q ^ (2 * k + 1)) = fun k : ℕ ↦ q * (q ^ 2) ^ k :=
    funext fun k ↦ by rw [← pow_mul, mul_comm q, ← pow_succ, mul_comm 2 k]
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) (pow_lt_one₀ hq₀ hq₁ two_ne_zero),
    div_eq_mul_inv]

private lemma summable_norm_jacobi_cos_sub {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (c : ℝ)
    (hc : |c| ≤ 1) :
    Summable fun k : ℕ ↦ ‖2 * q ^ (2 * k + 1) * c + q ^ (4 * k + 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_odd_pow hq₀ hq₁).mul_left 3)
  have hpow4 : q ^ (4 * k + 2) ≤ q ^ (2 * k + 1) := by
    rw [show 4 * k + 2 = (2 * k + 1) + (2 * k + 1) by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hq₀ _) (pow_le_one₀ hq₀ hq₁.le)
  rw [Real.norm_eq_abs]
  calc |2 * q ^ (2 * k + 1) * c + q ^ (4 * k + 2)|
      ≤ |2 * q ^ (2 * k + 1) * c| + |q ^ (4 * k + 2)| := abs_add_le _ _
    _ = 2 * q ^ (2 * k + 1) * |c| + q ^ (4 * k + 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le, abs_of_nonneg (pow_nonneg hq₀ _),
          abs_of_nonneg (pow_nonneg hq₀ _)]
    _ ≤ 2 * q ^ (2 * k + 1) * 1 + q ^ (2 * k + 1) := by gcongr
    _ = 3 * q ^ (2 * k + 1) := by ring

private lemma multipliable_jacobi_cos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (c : ℝ) (hc : |c| ≤ 1) :
    Multipliable fun k : ℕ ↦ 1 + 2 * q ^ (2 * k + 1) * c + q ^ (4 * k + 2) :=
  (multipliable_one_add_of_summable (summable_norm_jacobi_cos_sub hq₀ hq₁ c hc)).congr
    fun _ ↦ (add_assoc _ _ _).symm

private lemma summable_exp_neg_tau_sub_sq {τ : ℝ} (hτ : 0 < τ) (η : ℝ) :
    Summable fun ξ : ℤ ↦ Real.exp (-τ * ((ξ : ℝ) - η) ^ 2) := by
  have hs := (Matrix.PosDef.one.smul hτ).summable_posDefThetaShift (WithLp.toLp 2 fun _ : Fin 1 ↦ η)
  refine ((Equiv.funUnique (Fin 1) ℤ).symm.summable_iff.mpr hs).congr fun ξ ↦ ?_
  have hξ : (Equiv.funUnique (Fin 1) ℤ).symm ξ default = ξ := rfl
  simp only [Function.comp_apply, smul_mulVec, one_mulVec, dotProduct, Fintype.sum_unique,
    Pi.smul_apply, smul_eq_mul, hξ, neg_mul]
  congr 1; ring

private lemma posDefThetaShift_smul_one_eq_prod {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Matrix.posDefThetaShift (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
      ∏ i : Fin n, ∑' ξ : ℤ, Real.exp (-τ * ((ξ : ℝ) - y i) ^ 2) := by
  rw [Matrix.posDefThetaShift_def]
  have hprod := (TauCeti.prod_tsum_of_summable_norm (R := ℝ) (ι := Fin n) (β := ℤ)
    (f := fun i ξ ↦ Real.exp (-τ * ((ξ : ℝ) - y i) ^ 2)) fun i ↦ by
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using summable_exp_neg_tau_sub_sq hτ (y i))
  have hfun :
      (fun x : Fin n → ℤ ↦ Real.exp (-((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ
          ((τ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ fun i ↦ (x i : ℝ) - y i)))) =
        fun x : Fin n → ℤ ↦ ∏ i : Fin n, Real.exp (-τ * ((x i : ℝ) - y i) ^ 2) := by
    ext x
    rw [← Real.exp_sum]
    congr 1
    simp only [smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, ← hprod]

private lemma posDefTheta_smul_one_eq_prod {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      ∏ _i : Fin n, ∑' ξ : ℤ, Real.exp (-τ * (ξ : ℝ) ^ 2) := by
  simpa using posDefThetaShift_smul_one_eq_prod hτ (0 : EuclideanSpace ℝ (Fin n))

private lemma oneD_theta_reciprocity {τ : ℝ} (hτ : 0 < τ) (η : ℝ) :
    (∑' ξ : ℤ, Real.exp (-τ * ((ξ : ℝ) - η) ^ 2)) =
      Real.pi ^ ((1 : ℝ) / 2) / Real.sqrt τ *
        (∑' m : ℤ, Complex.exp (-(((Real.pi ^ 2 / τ * (m : ℝ) ^ 2 : ℝ) : ℂ)) +
          Complex.I * ((2 * Real.pi * η * (m : ℝ) : ℝ) : ℂ))).re := by
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := τ • 1
  let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ η
  have hrec := Matrix.posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar
    (Matrix.PosDef.one.smul hτ) y₁
  have hlhs : B₁.posDefThetaShift y₁ = ∑' ξ : ℤ, Real.exp (-τ * ((ξ : ℝ) - η) ^ 2) := by
    rw [Matrix.posDefThetaShift_def, ← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
    refine tsum_congr fun ξ ↦ congrArg Real.exp ?_
    have hξ : Equiv.funUnique (Fin 1) ℤ ξ = ξ default := rfl
    simp only [B₁, y₁, smul_mulVec, one_mulVec, dotProduct, Fintype.sum_unique,
      Pi.smul_apply, smul_eq_mul, hξ, neg_mul]
    congr 1; ring
  have hB₁_inv : Real.pi ^ 2 • B₁⁻¹ = (Real.pi ^ 2 / τ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have heq : B₁⁻¹ = τ⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      apply inv_eq_left_inv; simp [B₁, hτ.ne']
    rw [heq, smul_smul, div_eq_mul_inv]
  have hchar :
      Matrix.posDefThetaChar (Real.pi ^ 2 • B₁⁻¹) ((2 * Real.pi) • y₁) =
        ∑' m : ℤ, Complex.exp (-(((Real.pi ^ 2 / τ * (m : ℝ) ^ 2 : ℝ) : ℂ)) +
          Complex.I * ((2 * Real.pi * η * (m : ℝ) : ℝ) : ℂ)) := by
    rw [hB₁_inv, Matrix.posDefThetaChar_def, ← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
    refine tsum_congr fun m ↦ congrArg Complex.exp ?_
    have hm : Equiv.funUnique (Fin 1) ℤ m = m default := rfl
    simp [y₁, dotProduct, mulVec, smul_eq_mul, hm, sq]
    ring
  rw [hlhs, show B₁.det = τ by simp [B₁], hchar] at hrec
  simpa using hrec

private lemma multipliable_one_add_odd_mul {q : ℂ} (hq : ‖q ^ 2‖ < 1) (hq₀ : q ≠ 0) (z : ℂ) :
    Multipliable fun k : ℕ ↦ 1 + q ^ (2 * k + 1) * z := by
  refine (TauCeti.multipliable_one_sub_pow_mul hq (-(q⁻¹ * z))).congr fun k ↦ ?_
  rw [← pow_mul, mul_neg, sub_neg_eq_add]
  congr 1
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
  field_simp [hq₀]

private lemma tsum_jacobi_oneD_cosine {τ : ℝ} (hτ : 0 < τ) (η : ℝ) :
    let q := Real.exp (-Real.pi ^ 2 / τ)
    (∑' m : ℤ, Complex.exp (-(((Real.pi ^ 2 / τ * (m : ℝ) ^ 2 : ℝ) : ℂ)) +
        Complex.I * ((2 * Real.pi * η * (m : ℝ) : ℝ) : ℂ))).re =
      (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) *
        ∏' k : ℕ, (1 + 2 * q ^ (2 * k + 1) * Real.cos (2 * Real.pi * η) + q ^ (4 * k + 2)) := by
  intro q
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) hτ)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hq2_norm : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
    exact pow_lt_one₀ hq_pos.le hq_lt two_ne_zero
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * η)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2_norm (mul_ne_zero hq_ne hw_ne)
  have hlhs :
      (∑' m : ℤ, ((q : ℂ) ^ 2) ^ (m * (m - 1) / 2) * ((q : ℂ) * w) ^ m) =
        ∑' m : ℤ, Complex.exp (-(((Real.pi ^ 2 / τ * (m : ℝ) ^ 2 : ℝ) : ℂ)) +
          Complex.I * ((2 * Real.pi * η * (m : ℝ) : ℝ) : ℂ)) := by
    refine tsum_congr fun m ↦ ?_
    have hpow2 : (2 : ℤ) * (m * (m - 1) / 2) = m * (m - 1) := Int.mul_ediv_cancel' <| by
      rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
    have h1 : ((q : ℂ) ^ 2) ^ (m * (m - 1) / 2) = (q : ℂ) ^ (m * (m - 1)) := by
      rw [← zpow_natCast (q : ℂ) 2, ← _root_.zpow_mul, Nat.cast_ofNat, hpow2]
    have hq_c : ((q : ℂ) ^ 2) ^ (m * (m - 1) / 2) * ((q : ℂ) * w) ^ m =
        (q : ℂ) ^ (m ^ 2) * w ^ m := by
      rw [h1, mul_zpow (q : ℂ) w m, ← mul_assoc, ← zpow_add₀ hq_ne]; congr 2; ring
    have hq_exp : (q : ℂ) ^ (m ^ 2) =
        Complex.exp (-(((Real.pi ^ 2 / τ * (m : ℝ) ^ 2 : ℝ) : ℂ))) := by
      rw [show (q : ℂ) = Complex.exp (-Real.pi ^ 2 / τ) by simp [q], ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    have hw_exp : w ^ m = Complex.exp (Complex.I * ((2 * Real.pi * η * (m : ℝ) : ℝ) : ℂ)) := by
      dsimp only [w]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [hq_c, hq_exp, hw_exp, ← Complex.exp_add]
  have hneg_div : -((q : ℂ) ^ 2) / ((q : ℂ) * w) = -((q : ℂ) * w⁻¹) := by field_simp [hq_ne, hw_ne]
  rw [hlhs, hneg_div] at hjtp
  have hqp0 : TauCeti.qPochhammerInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) =
      ∏' k : ℕ, (1 - (q : ℂ) ^ (2 * (k + 1))) := by
    rw [QSeries.qPochhammerInf_self_eq_tprod hq2_norm]
    exact tprod_congr fun k ↦ by rw [← pow_mul]
  have hqp1 : TauCeti.qPochhammerInf (-((q : ℂ) * w)) ((q : ℂ) ^ 2) =
      ∏' k : ℕ, (1 + (q : ℂ) ^ (2 * k + 1) * w) := by
    rw [QSeries.qPochhammerInf_eq_tprod _ hq2_norm]
    exact tprod_congr fun k ↦ by rw [neg_mul, sub_neg_eq_add, ← pow_mul, pow_succ']; ring
  have hqp2 : TauCeti.qPochhammerInf (-((q : ℂ) * w⁻¹)) ((q : ℂ) ^ 2) =
      ∏' k : ℕ, (1 + (q : ℂ) ^ (2 * k + 1) * w⁻¹) := by
    rw [QSeries.qPochhammerInf_eq_tprod _ hq2_norm]
    exact tprod_congr fun k ↦ by rw [neg_mul, sub_neg_eq_add, ← pow_mul, pow_succ']; ring
  have hw_cos : w + w⁻¹ = ((2 * Real.cos (2 * Real.pi * η) : ℝ) : ℂ) := by
    have harg : ((2 * Real.pi * η : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I * η := by
      push_cast; ring
    rw [show w = Complex.exp (((2 * Real.pi * η : ℝ) : ℂ) * Complex.I) by rw [harg],
      show (Complex.exp (((2 * Real.pi * η : ℝ) : ℂ) * Complex.I))⁻¹ =
        Complex.exp (-(((2 * Real.pi * η : ℝ) : ℂ) * Complex.I)) from (Complex.exp_neg _).symm,
      ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos]
    push_cast; ring
  have hprod_cos :
      (∏' k : ℕ, (1 + (q : ℂ) ^ (2 * k + 1) * w)) *
          (∏' k : ℕ, (1 + (q : ℂ) ^ (2 * k + 1) * w⁻¹)) =
        ∏' k : ℕ, ((1 + 2 * q ^ (2 * k + 1) * Real.cos (2 * Real.pi * η) +
          q ^ (4 * k + 2) : ℝ) : ℂ) := by
    rw [← (multipliable_one_add_odd_mul hq2_norm hq_ne w).tprod_mul
      (multipliable_one_add_odd_mul hq2_norm hq_ne w⁻¹)]
    refine tprod_congr fun k ↦ ?_
    rw [show (1 + (q : ℂ) ^ (2 * k + 1) * w) * (1 + (q : ℂ) ^ (2 * k + 1) * w⁻¹) =
        1 + (q : ℂ) ^ (2 * k + 1) * (w + w⁻¹) + (q : ℂ) ^ (4 * k + 2) * (w * w⁻¹) by
      rw [show 4 * k + 2 = (2 * k + 1) + (2 * k + 1) by omega, pow_add]; ring]
    rw [mul_inv_cancel₀ hw_ne, hw_cos, mul_one]; push_cast; ring
  have hreal0 : Multipliable fun k : ℕ ↦ 1 - q ^ (2 * (k + 1)) := by
    have hq2_r : ‖q ^ 2‖ < 1 := by
      rw [Real.norm_of_nonneg (sq_nonneg q)]; exact pow_lt_one₀ hq_pos.le hq_lt two_ne_zero
    simpa [← pow_mul] using TauCeti.multipliable_one_sub_pow_mul hq2_r (1 : ℝ)
  have hreal1 := multipliable_jacobi_cos hq_pos.le hq_lt (Real.cos (2 * Real.pi * η))
    (Real.abs_cos_le_one _)
  have hc0 : (∏' k : ℕ, (1 - (q : ℂ) ^ (2 * (k + 1)))) =
      ((∏' k : ℕ, (1 - q ^ (2 * (k + 1))) : ℝ) : ℂ) := by
    simpa using (hreal0.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  have hc1 :
      (∏' k : ℕ, ((1 + 2 * q ^ (2 * k + 1) * Real.cos (2 * Real.pi * η) +
          q ^ (4 * k + 2) : ℝ) : ℂ)) =
        ((∏' k : ℕ, (1 + 2 * q ^ (2 * k + 1) * Real.cos (2 * Real.pi * η) +
          q ^ (4 * k + 2)) : ℝ) : ℂ) := by
    simpa using (hreal1.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  rw [hjtp, hqp0, hqp1, hqp2, mul_assoc, hprod_cos, hc0, hc1, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Exact Jacobi product ratio formula for `Θ(τ I, y) / Θ(τ I)` (`0 < τ`). -/
theorem posDefThetaShift_smul_one_div_posDefTheta_smul_one_eq {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (y : EuclideanSpace ℝ (Fin n)) :
    let q := Real.exp (-Real.pi ^ 2 / τ)
    Matrix.posDefThetaShift (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
        Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      ∏ i : Fin n, ∏' k : ℕ,
        (1 - 2 * q ^ (2 * k + 1) * (1 - Real.cos (2 * Real.pi * y i)) /
          (1 + q ^ (2 * k + 1)) ^ 2) := by
  intro q
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) hτ)
  have hpref_ne : Real.pi ^ ((1 : ℝ) / 2) / Real.sqrt τ ≠ 0 := by positivity
  have ht0_ne : (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) ≠ 0 := by
    have hq2_norm : ‖q ^ 2‖ < 1 := by
      rw [Real.norm_of_nonneg (sq_nonneg q)]; exact pow_lt_one₀ hq_pos.le hq_lt two_ne_zero
    simpa [← pow_mul] using TauCeti.tprod_one_sub_pow_ne_zero hq2_norm
  have hden_eq : (fun k : ℕ ↦ (1 + q ^ (2 * k + 1)) ^ 2) =
      fun k ↦ 1 + (2 * q ^ (2 * k + 1) + q ^ (4 * k + 2)) :=
    funext fun k ↦ by rw [show 4 * k + 2 = (2 * k + 1) + (2 * k + 1) by omega, pow_add]; ring
  have hden_multi : Multipliable fun k : ℕ ↦ (1 + q ^ (2 * k + 1)) ^ 2 := by
    simpa [hden_eq, add_assoc] using multipliable_jacobi_cos hq_pos.le hq_lt 1 (by norm_num)
  have hden_tprod_ne : (∏' k : ℕ, (1 + q ^ (2 * k + 1)) ^ 2) ≠ 0 := by
    rw [hden_eq]
    refine tprod_one_add_ne_zero_of_summable (fun k ↦ ?_) ?_
    · rw [← congrFun hden_eq k]; positivity
    · simpa only [mul_one] using summable_norm_jacobi_cos_sub hq_pos.le hq_lt 1 (by norm_num)
  rw [posDefThetaShift_smul_one_eq_prod hτ y, posDefTheta_smul_one_eq_prod hτ,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hnum := oneD_theta_reciprocity hτ (y i)
  have hnum_j := tsum_jacobi_oneD_cosine hτ (y i)
  have hden := oneD_theta_reciprocity hτ 0
  have hden_j := tsum_jacobi_oneD_cosine hτ 0
  simp only [sub_zero, mul_zero, Real.cos_zero, mul_one] at hden hden_j
  have hden_prod : (∏' k : ℕ, (1 + 2 * q ^ (2 * k + 1) + q ^ (4 * k + 2))) =
      ∏' k : ℕ, (1 + q ^ (2 * k + 1)) ^ 2 :=
    tprod_congr fun k ↦ by
      rw [show 4 * k + 2 = (2 * k + 1) + (2 * k + 1) by omega, pow_add]; ring
  have hcancel (A B C D : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
      (A * (B * C)) / (A * (B * D)) = C / D := by field_simp [hA, hB]
  rw [hnum, hnum_j, hden, hden_j, hden_prod, hcancel _ _ _ _ hpref_ne ht0_ne]
  have hnum_multi := multipliable_jacobi_cos hq_pos.le hq_lt (Real.cos (2 * Real.pi * y i))
    (Real.abs_cos_le_one _)
  rw [← hnum_multi.tprod_div₀ hden_multi hden_tprod_ne]
  refine tprod_congr fun k ↦ ?_
  have hdk : (1 + q ^ (2 * k + 1)) ^ 2 ≠ 0 := by positivity
  rw [show q ^ (4 * k + 2) = (q ^ (2 * k + 1)) ^ 2 by
    rw [show 4 * k + 2 = (2 * k + 1) + (2 * k + 1) by omega, pow_add, sq]]
  field_simp [hdk]; ring

private lemma seven_sq_le_one_sub_cos_le_twenty_sq {η : ℝ} (hη : |η| ≤ 1 / 2) :
    7 * η ^ 2 ≤ 1 - Real.cos (2 * Real.pi * η) ∧
      1 - Real.cos (2 * Real.pi * η) ≤ 20 * η ^ 2 := by
  have hid : 1 - Real.cos (2 * Real.pi * η) = 2 * Real.sin (Real.pi * η) ^ 2 := by
    have hc := Real.cos_two_mul (Real.pi * η)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * η)
    rw [show 2 * (Real.pi * η) = 2 * Real.pi * η by ring] at hc; linarith
  rw [hid]
  have hpi_η : |Real.pi * η| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg Real.pi_pos.le]; nlinarith [Real.pi_pos]
  have hlo : 2 * |η| ≤ |Real.sin (Real.pi * η)| := by
    have hj := Real.mul_abs_le_abs_sin hpi_η
    rw [abs_mul, abs_of_nonneg Real.pi_pos.le] at hj
    rwa [show 2 / Real.pi * (Real.pi * |η|) = 2 * |η| by field_simp [Real.pi_ne_zero]] at hj
  have hhi : |Real.sin (Real.pi * η)| ≤ Real.pi * |η| := by
    simpa [abs_mul, abs_of_nonneg Real.pi_pos.le] using Real.abs_sin_le_abs (x := Real.pi * η)
  constructor
  · have hsq := pow_le_pow_left₀ (by positivity) hlo 2
    rw [mul_pow, sq_abs, sq_abs] at hsq; nlinarith [sq_nonneg η]
  · have hsq := pow_le_pow_left₀ (abs_nonneg _) hhi 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    have hpi_sq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d4]
    nlinarith [sq_nonneg η]

private lemma exp_neg_pi_sq_lt : Real.exp (-Real.pi ^ 2) < 1 / 10000 := by
  have hpi2 : (9.869 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_pos, Real.pi_gt_d4]
  have hexp9 : (2.718 : ℝ) ^ 9 ≤ Real.exp 9 := by
    calc (2.718 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_gt : (10000 : ℝ) < Real.exp (Real.pi ^ 2) := by
    calc (10000 : ℝ) < (2.718 : ℝ) ^ 9 * 1.869 := by norm_num
      _ ≤ Real.exp 9 * Real.exp 0.869 :=
          mul_le_mul hexp9 (by linarith [Real.add_one_le_exp (0.869 : ℝ)])
            (by norm_num) (by positivity)
      _ = Real.exp 9.869 := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp (Real.pi ^ 2) := Real.exp_le_exp.mpr hpi2
  rw [Real.exp_neg, one_div]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hexp_gt)

private lemma neg_mul_le_log_one_sub {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 0.001) :
    -1.01 * α ≤ Real.log (1 - α) := by
  have hpos : 0 < 1 - α := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv, show (1 - α)⁻¹ - 1 = α / (1 - α) by field_simp [hpos.ne']; ring] at h
  have hle : α / (1 - α) ≤ 1.01 * α := by
    calc α / (1 - α) ≤ α / 0.999 := div_le_div_of_nonneg_left hα₀ (by norm_num) (by linarith)
      _ = (0.999 : ℝ)⁻¹ * α := by ring
      _ ≤ 1.01 * α := mul_le_mul_of_nonneg_right (by norm_num) hα₀
  linarith

private lemma oneD_jacobi_ratio_bounds {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {η : ℝ} (hη : |η| ≤ 1 / 2) :
    let q := Real.exp (-Real.pi ^ 2 / τ)
    Real.exp (-41 * η ^ 2 * q) ≤
        (∏' k : ℕ, (1 - 2 * q ^ (2 * k + 1) * (1 - Real.cos (2 * Real.pi * η)) /
          (1 + q ^ (2 * k + 1)) ^ 2)) ∧
      (∏' k : ℕ, (1 - 2 * q ^ (2 * k + 1) * (1 - Real.cos (2 * Real.pi * η)) /
          (1 + q ^ (2 * k + 1)) ^ 2)) ≤
        Real.exp (-13 * η ^ 2 * q) := by
  intro q
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 / 10000 :=
    (Real.exp_le_exp.mpr ((div_le_iff₀ hτ₀).mpr (by nlinarith [sq_nonneg Real.pi]))).trans_lt
      exp_neg_pi_sq_lt
  have hq_lt1 : q < 1 := lt_trans hq_lt (by norm_num)
  have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ hq_pos.le hq_lt1 two_ne_zero
  have hsum_odd := summable_odd_pow hq_pos.le hq_lt1
  have htsum_odd := tsum_odd_pow hq_pos.le hq_lt1
  have hη_sq : η ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg η) hη 2; rw [sq_abs] at h; linarith
  have htrig := seven_sq_le_one_sub_cos_le_twenty_sq hη
  let u : ℕ → ℝ := fun k ↦
    2 * q ^ (2 * k + 1) * (1 - Real.cos (2 * Real.pi * η)) / (1 + q ^ (2 * k + 1)) ^ 2
  have hq_pow_le : ∀ k : ℕ, q ^ (2 * k + 1) ≤ q := fun k ↦ by
    rw [pow_add, pow_one]; exact mul_le_of_le_one_left hq_pos.le (pow_le_one₀ hq_pos.le hq_lt1.le)
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦ by
    have : 0 ≤ 1 - Real.cos (2 * Real.pi * η) := sub_nonneg.mpr (Real.cos_le_one _)
    dsimp [u]; positivity
  have hu_le : ∀ k : ℕ, u k ≤ 40 * η ^ 2 * q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1)) ^ 2 :=
    fun k ↦ div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left htrig.2 (by positivity)).trans_eq (by ring)) (by positivity)
  have hge_u : ∀ k : ℕ, 14 * η ^ 2 * q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1)) ^ 2 ≤ u k :=
    fun k ↦ div_le_div_of_nonneg_right
      ((by ring : 14 * η ^ 2 * q ^ (2 * k + 1) = 2 * q ^ (2 * k + 1) * (7 * η ^ 2)).symm ▸
        mul_le_mul_of_nonneg_left htrig.1 (by positivity)) (by positivity)
  have hden_ge : ∀ k : ℕ, (1 : ℝ) ≤ (1 + q ^ (2 * k + 1)) ^ 2 := fun k ↦ by
    have : 0 ≤ q ^ (2 * k + 1) := pow_nonneg hq_pos.le _; nlinarith
  have hu_le_num : ∀ k : ℕ, u k ≤ 40 * η ^ 2 * q ^ (2 * k + 1) := fun k ↦
    (hu_le k).trans (div_le_self (by positivity) (hden_ge k))
  have hu_small : ∀ k : ℕ, u k ≤ 0.001 := fun k ↦ by
    have h1 : 40 * η ^ 2 * q ^ (2 * k + 1) ≤ 40 * (1 / 4) * (1 / 10000) := by
      gcongr; exact (hq_pow_le k).trans hq_lt.le
    linarith [hu_le_num k]
  have hu_summable : Summable u :=
    Summable.of_nonneg_of_le hu_nonneg hu_le_num (hsum_odd.mul_left (40 * η ^ 2))
  have hlog_summable : Summable fun k : ℕ ↦ Real.log (1 - u k) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hu_summable.neg
  rw [(Real.rexp_tsum_eq_tprod (fun k ↦ by linarith [hu_small k]) hlog_summable).symm]
  constructor
  · apply Real.exp_le_exp.mpr
    have hterm : ∀ k : ℕ, -41 * (1 - q ^ 2) * η ^ 2 * q ^ (2 * k + 1) ≤ Real.log (1 - u k) := by
      intro k
      have hlog := neg_mul_le_log_one_sub (hu_nonneg k) (hu_small k)
      have hq_sq_lt : q ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hq_pos.le hq_lt.le 2
      have hcoeff : 1.01 * 40 ≤ 41 * (1 - q ^ 2) := by linarith
      have hmul : 1.01 * u k ≤ 41 * (1 - q ^ 2) * η ^ 2 * q ^ (2 * k + 1) := by
        calc 1.01 * u k ≤ (1.01 * 40) * (η ^ 2 * q ^ (2 * k + 1)) := by linarith [hu_le_num k]
          _ ≤ (41 * (1 - q ^ 2)) * (η ^ 2 * q ^ (2 * k + 1)) :=
              mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = 41 * (1 - q ^ 2) * η ^ 2 * q ^ (2 * k + 1) := by ring
      linarith
    calc -41 * η ^ 2 * q
        = -41 * (1 - q ^ 2) * η ^ 2 * (q / (1 - q ^ 2)) := by
          field_simp [sub_ne_zero.mpr hq2_lt.ne']
      _ = ∑' k : ℕ, (-41 * (1 - q ^ 2) * η ^ 2 * q ^ (2 * k + 1)) := by
          rw [← htsum_odd, ← tsum_mul_left]
      _ ≤ ∑' k : ℕ, Real.log (1 - u k) :=
          (hsum_odd.mul_left _).tsum_le_tsum hterm hlog_summable
  · apply Real.exp_le_exp.mpr
    have hterm : ∀ k : ℕ, Real.log (1 - u k) ≤ -13 * η ^ 2 * q ^ (2 * k + 1) := fun k ↦ by
      have hlog : Real.log (1 - u k) ≤ -u k := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - u k by linarith [hu_small k])]
      have hden : (1 + q ^ (2 * k + 1)) ^ 2 ≤ (1 + 1 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [(hq_pow_le k).trans hq_lt.le]) 2
      have h13 : 13 ≤ 14 / (1 + q ^ (2 * k + 1)) ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have huk : 13 * η ^ 2 * q ^ (2 * k + 1) ≤ u k := by
        calc 13 * η ^ 2 * q ^ (2 * k + 1)
            = 13 * (η ^ 2 * q ^ (2 * k + 1)) := by ring
          _ ≤ (14 / (1 + q ^ (2 * k + 1)) ^ 2) * (η ^ 2 * q ^ (2 * k + 1)) :=
              mul_le_mul_of_nonneg_right h13 (by positivity)
          _ = 14 * η ^ 2 * q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1)) ^ 2 := by ring
          _ ≤ u k := hge_u k
      linarith
    have htsum_le := hlog_summable.tsum_le_tsum hterm (hsum_odd.mul_left (-13 * η ^ 2))
    rw [tsum_mul_left, htsum_odd] at htsum_le
    have hdiv : q ≤ q / (1 - q ^ 2) :=
      le_div_self hq_pos.le (by linarith) (by linarith [sq_nonneg q])
    nlinarith [sq_nonneg η]

/-- **Lemma 6.3 (`arXiv:2208.05405`)**: For `y ∈ ℝⁿ` and `0 < τ ≤ 1`,
`exp(-41 e^{-π²/τ} dist²(y, ℤⁿ)) ≤ Θ(τ I, y) / Θ(τ I) ≤ exp(-13 e^{-π²/τ} dist²(y, ℤⁿ))`. -/
theorem lemma_6_3 {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    Real.exp (-41 * Real.exp (-Real.pi ^ 2 / τ) *
        Metric.infDist y (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) ^ 2) ≤
      Matrix.posDefThetaShift (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
        Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    Matrix.posDefThetaShift (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
        Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
      Real.exp (-13 * Real.exp (-Real.pi ^ 2 / τ) *
        Metric.infDist y (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) ^ 2) := by
  obtain ⟨x₀, η, hη_eq, hη_le, hdist⟩ := exists_sub_stdZLattice_abs_le_half y
  have hshift :
      Matrix.posDefThetaShift (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) η =
        Matrix.posDefThetaShift (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
    rw [← shiftedTheta_stdZLattice_eq_posDefThetaShift,
      ← shiftedTheta_stdZLattice_eq_posDefThetaShift, hη_eq,
      ZLattice.shiftedTheta_sub_mem _ _ _ (zVec_mem_stdZLattice x₀)]
  rw [← hshift, posDefThetaShift_smul_one_div_posDefTheta_smul_one_eq hτ₀ η, hdist]
  let q := Real.exp (-Real.pi ^ 2 / τ)
  have h1d := fun i : Fin n ↦ oneD_jacobi_ratio_bounds hτ₀ hτ₁ (hη_le i)
  constructor
  · calc Real.exp (-41 * q * ∑ i : Fin n, (η i) ^ 2)
        = ∏ i : Fin n, Real.exp (-41 * (η i) ^ 2 * q) := by
          rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∏ i : Fin n, ∏' k : ℕ, (1 - 2 * q ^ (2 * k + 1) *
            (1 - Real.cos (2 * Real.pi * η i)) / (1 + q ^ (2 * k + 1)) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ (h1d i).1
  · calc (∏ i : Fin n, ∏' k : ℕ, (1 - 2 * q ^ (2 * k + 1) *
            (1 - Real.cos (2 * Real.pi * η i)) / (1 + q ^ (2 * k + 1)) ^ 2))
        ≤ ∏ i : Fin n, Real.exp (-13 * (η i) ^ 2 * q) :=
          Finset.prod_le_prod₀ (fun i _ ↦ le_trans (Real.exp_pos _).le (h1d i).1)
            fun i _ ↦ (h1d i).2
      _ = Real.exp (-13 * q * ∑ i : Fin n, (η i) ^ 2) := by
          rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ## Theorem 6.1 and Section 6.4: Distance Estimates for Superlattices of `ℤⁿ` -/

/-- Upper bound `(6.4.3)` on the superlattice theta ratio `Θ_Λ(τ, v) / Θ(τ I)`. -/
theorem shiftedTheta_div_posDefTheta_le {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : stdZLattice n ≤ Λ) (v : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) :
    ZLattice.shiftedTheta Λ τ v /
        Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
      (ZLattice.covolume Λ)⁻¹ *
        Real.exp (-13 * Real.exp (-Real.pi ^ 2 / τ) *
          Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2) := by
  have : Finite (Λ.toAddSubgroup ⧸ (stdZLattice n).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
    ZLattice.finite_quotient_subgroupOf hΛ
  let : Fintype
      (Λ.toAddSubgroup ⧸ (stdZLattice n).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
    Fintype.ofFinite _
  have hθ_pos : 0 < Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Matrix.PosDef.one.smul hτ₀).posDefTheta_pos
  have hcoset := ZLattice.shiftedTheta_eq_sum_quotient_out hΛ hτ₀ v
  have hdist_le : ∀ q : Λ.toAddSubgroup ⧸
      (stdZLattice n).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup,
      Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ≤
        Metric.infDist (v - ((Quotient.out q : Λ.toAddSubgroup) : EuclideanSpace ℝ (Fin n)))
          (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) := fun q ↦
    (Metric.le_infDist ⟨0, SetLike.mem_coe.mpr (stdZLattice n).zero_mem⟩).mpr fun x hx ↦ by
      simpa [dist_eq_norm, sub_sub] using Metric.infDist_le_dist_of_mem
        (Λ.add_mem (Quotient.out q).2 (hΛ hx)) (x := v)
  have hterm : ∀ q : Λ.toAddSubgroup ⧸
      (stdZLattice n).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup,
      ZLattice.shiftedTheta (stdZLattice n) τ
          (v - ((Quotient.out q : Λ.toAddSubgroup) : EuclideanSpace ℝ (Fin n))) ≤
        Real.exp (-13 * Real.exp (-Real.pi ^ 2 / τ) *
            Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2) *
          Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) := fun q ↦ by
    let uq : EuclideanSpace ℝ (Fin n) := (Quotient.out q : Λ.toAddSubgroup)
    have hlem := (lemma_6_3 (v - uq) hτ₀ hτ₁).2
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg (hdist_le q) 2
    have hc : 0 ≤ 13 * Real.exp (-Real.pi ^ 2 / τ) := by positivity
    have hexp : Real.exp (-13 * Real.exp (-Real.pi ^ 2 / τ) *
          Metric.infDist (v - uq) (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) ^ 2) ≤
        Real.exp (-13 * Real.exp (-Real.pi ^ 2 / τ) *
          Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [shiftedTheta_stdZLattice_eq_posDefThetaShift]
    exact (div_le_iff₀ hθ_pos).mp (hlem.trans hexp)
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun q _ ↦ hterm q
  rw [← hcoset, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
  have hcard : (Fintype.card (Λ.toAddSubgroup ⧸
      (stdZLattice n).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) : ℝ) =
        (ZLattice.covolume Λ)⁻¹ := by
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex' (stdZLattice n) Λ hΛ
    rw [covolume_stdZLattice n, one_div] at hcov
    rw [hcov, ← Nat.card_eq_fintype_card]; rfl
  rw [hcard] at hsum_le
  exact (div_le_iff₀ hθ_pos).mpr (by simpa only [mul_assoc] using hsum_le)

/-- Lower bound `(6.4.4)` on the superlattice theta ratio `Θ_Λ(τ, v) / Θ(τ I)`. -/
theorem exp_le_shiftedTheta_div_posDefTheta {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : stdZLattice n ≤ Λ) (v : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) :
    Real.exp (-41 * Real.exp (-Real.pi ^ 2 / τ) *
        Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2) ≤
      ZLattice.shiftedTheta Λ τ v /
        Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have : Finite (Λ.toAddSubgroup ⧸ (stdZLattice n).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
    ZLattice.finite_quotient_subgroupOf hΛ
  let : Fintype
      (Λ.toAddSubgroup ⧸ (stdZLattice n).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
    Fintype.ofFinite _
  have hθ_pos : 0 < Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Matrix.PosDef.one.smul hτ₀).posDefTheta_pos
  obtain ⟨u₀, hu₀, hnorm⟩ := ZLattice.exists_norm_sub_eq_infDist Λ v
  let q₀ : Λ.toAddSubgroup ⧸ (stdZLattice n).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup :=
    QuotientAddGroup.mk ⟨u₀, hu₀⟩
  let urep : EuclideanSpace ℝ (Fin n) := (Quotient.out q₀ : Λ.toAddSubgroup)
  have hdiff : u₀ - urep ∈ stdZLattice n := by
    have hsub := QuotientAddGroup.eq.mp (Quotient.out_eq q₀)
    rw [AddSubgroup.mem_addSubgroupOf] at hsub
    change -urep + u₀ ∈ stdZLattice n at hsub
    rwa [add_comm, ← sub_eq_add_neg] at hsub
  have hdist_eq :
      Metric.infDist (v - urep) (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) =
        Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) := by
    refine le_antisymm ?_ ?_
    · have hle := Metric.infDist_le_dist_of_mem hdiff (x := v - urep)
      have heq : dist (v - urep) (u₀ - urep) = ‖v - u₀‖ := by rw [dist_eq_norm]; congr 1; abel
      rwa [heq, hnorm] at hle
    · refine (Metric.le_infDist ⟨0, SetLike.mem_coe.mpr (stdZLattice n).zero_mem⟩).mpr
          fun x hx ↦ ?_
      simpa [dist_eq_norm, sub_sub] using Metric.infDist_le_dist_of_mem
        (Λ.add_mem (Quotient.out q₀).2 (hΛ hx)) (x := v)
  have hlem := (lemma_6_3 (v - urep) hτ₀ hτ₁).1
  rw [hdist_eq, ← shiftedTheta_stdZLattice_eq_posDefThetaShift] at hlem
  have hle_sum :
      ZLattice.shiftedTheta (stdZLattice n) τ (v - urep) ≤ ZLattice.shiftedTheta Λ τ v := by
    rw [ZLattice.shiftedTheta_eq_sum_quotient_out hΛ hτ₀ v]
    exact Finset.single_le_sum (f := fun q ↦ ZLattice.shiftedTheta (stdZLattice n) τ
      (v - ((Quotient.out q : Λ.toAddSubgroup) : EuclideanSpace ℝ (Fin n))))
      (fun q _ ↦ (ZLattice.shiftedTheta_pos _ hτ₀ _).le) (Finset.mem_univ q₀)
  exact hlem.trans (div_le_div_of_nonneg_right hle_sum hθ_pos.le)

/-- **Theorem 6.1 (`arXiv:2208.05405`)**: For any lattice `Λ ⊂ ℝⁿ` containing `ℤⁿ`, any `v ∈ ℝⁿ`,
and any `0 < τ ≤ 1`,
`13 e^{-π²/τ} dist²(v, Λ) + ln det Λ ≤ ln (Θ(τ I) / Θ_Λ(τ, v)) ≤ 41 e^{-π²/τ} dist²(v, Λ)`. -/
theorem theorem_6_1 {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hΛ : stdZLattice n ≤ Λ)
    (v : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    13 * Real.exp (-Real.pi ^ 2 / τ) *
          Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2 +
        Real.log (ZLattice.covolume Λ) ≤
      Real.log (Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) /
        ZLattice.shiftedTheta Λ τ v) ∧
    Real.log (Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) /
        ZLattice.shiftedTheta Λ τ v) ≤
      41 * Real.exp (-Real.pi ^ 2 / τ) *
        Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  have hθ_pos : 0 < Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Matrix.PosDef.one.smul hτ₀).posDefTheta_pos
  have hΛ_pos : 0 < ZLattice.shiftedTheta Λ τ v := ZLattice.shiftedTheta_pos Λ hτ₀ v
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  have hup := shiftedTheta_div_posDefTheta_le Λ hΛ v hτ₀ hτ₁
  have hlo := exp_le_shiftedTheta_div_posDefTheta Λ hΛ v hτ₀ hτ₁
  constructor
  · have hinv :
        ZLattice.covolume Λ * Real.exp (13 * Real.exp (-Real.pi ^ 2 / τ) *
            Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2) ≤
          Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) /
            ZLattice.shiftedTheta Λ τ v := by
      have h1 := inv_anti₀ (div_pos hΛ_pos hθ_pos) hup
      rw [mul_inv, inv_inv, inv_div, ← Real.exp_neg] at h1
      simpa [neg_mul] using h1
    have hlog := Real.log_le_log (mul_pos hcov_pos (Real.exp_pos _)) hinv
    rw [Real.log_mul hcov_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith
  · have hinv :
        Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) /
            ZLattice.shiftedTheta Λ τ v ≤
          Real.exp (41 * Real.exp (-Real.pi ^ 2 / τ) *
            Metric.infDist v (Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2) := by
      have h1 := inv_anti₀ (Real.exp_pos _) hlo
      rw [inv_div, ← Real.exp_neg] at h1
      simpa [neg_mul] using h1
    have hlog := Real.log_le_log (div_pos hθ_pos hΛ_pos) hinv
    rwa [Real.log_exp] at hlog

/-! ## Section 2.3: Dual Lattices and Scaled `q`-ary Lattices -/

/-- The standard lattice `ℤⁿ` is self-dual: `ZLattice.dual (stdZLattice n) = stdZLattice n`. -/
theorem dual_stdZLattice (n : ℕ) : ZLattice.dual (stdZLattice n) = stdZLattice n := by
  rw [stdZLattice_def]
  have hrange : Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis =
      Set.range (EuclideanSpace.basisFun (Fin n) ℝ) := rfl
  rw [hrange]
  exact ZLattice.dual_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- If `Λ₀ ≤ stdZLattice n`, then its dual lattice `ZLattice.dual Λ₀` contains `stdZLattice n`. -/
theorem stdZLattice_le_dual_of_le_stdZLattice {n : ℕ}
    {Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hΛ₀ : Λ₀ ≤ stdZLattice n) :
    stdZLattice n ≤ ZLattice.dual Λ₀ := by
  simpa [dual_stdZLattice n] using ZLattice.dual_anti hΛ₀

/-- Theorem 6.1 specialized to the dual lattice `ZLattice.dual Λ₀` of `Λ₀ ≤ stdZLattice n`. -/
theorem theorem_6_1_dual {n : ℕ} (Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀] (hΛ₀ : Λ₀ ≤ stdZLattice n)
    (v : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    13 * Real.exp (-Real.pi ^ 2 / τ) *
          Metric.infDist v (ZLattice.dual Λ₀ : Set (EuclideanSpace ℝ (Fin n))) ^ 2 -
        Real.log (ZLattice.covolume Λ₀) ≤
      Real.log (Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) /
        ZLattice.shiftedTheta (ZLattice.dual Λ₀) τ v) ∧
    Real.log (Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) /
        ZLattice.shiftedTheta (ZLattice.dual Λ₀) τ v) ≤
      41 * Real.exp (-Real.pi ^ 2 / τ) *
        Metric.infDist v (ZLattice.dual Λ₀ : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  have h := theorem_6_1 (ZLattice.dual Λ₀) (stdZLattice_le_dual_of_le_stdZLattice hΛ₀) v hτ₀ hτ₁
  rw [ZLattice.covolume_dual Λ₀, Real.log_inv, ← sub_eq_add_neg] at h
  exact h

/-- Any submodule of `stdZLattice n` inherits the discrete topology. -/
theorem discreteTopology_of_le_stdZLattice {n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hΛ : Λ ≤ stdZLattice n) :
    DiscreteTopology Λ := by
  let ι : Λ → stdZLattice n := fun x ↦ ⟨x.1, hΛ x.2⟩
  have hinj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : stdZLattice n → EuclideanSpace ℝ (Fin n)) h)
  have hcont : Continuous ι := continuous_subtype_val.subtype_mk _
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hpre : ι ⁻¹' {ι x} = {x} := by ext y; simp [hinj.eq_iff]
  rw [← hpre]
  exact (isOpen_discrete {ι x}).preimage hcont

/-- If `(q : ℝ) • stdZLattice n ≤ Λ` for `q ≠ 0`, then `Λ` spans `ℝⁿ` as an `ℝ`-lattice. -/
theorem isZLattice_of_smul_stdZLattice_le {n q : ℕ} (hq : q ≠ 0)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
    (hΛ : (q : ℝ) • stdZLattice n ≤ Λ) :
    IsZLattice ℝ Λ where
  span_top := by
    have : NeZero (q : ℝ) := ⟨Nat.cast_ne_zero.mpr hq⟩
    have htop := IsZLattice.span_top (K := ℝ) (L := ((q : ℝ) • stdZLattice n))
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono hΛ)

/-- If `(q : ℝ) • stdZLattice n ≤ Λ` (`0 < q`), then `stdZLattice n ≤ (q : ℝ)⁻¹ • Λ`. -/
theorem stdZLattice_le_inv_smul_of_smul_le {n q : ℕ} (hq : 0 < q)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hΛ : (q : ℝ) • stdZLattice n ≤ Λ) :
    stdZLattice n ≤ (q : ℝ)⁻¹ • Λ := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  intro x hx
  have hx' : (q : ℝ) • x ∈ Λ := hΛ (Submodule.smul_mem_pointwise_smul x (q : ℝ) (stdZLattice n) hx)
  refine (Submodule.mem_smul_pointwise_iff_exists x (q : ℝ)⁻¹ Λ).mpr ⟨(q : ℝ) • x, hx', ?_⟩
  rw [smul_smul, inv_mul_cancel₀ hq0, one_smul]

/-- Theorem 6.1 specialized to the scaled `q`-ary lattice `(q : ℝ)⁻¹ • Λ` when
`(q : ℝ) • stdZLattice n ≤ Λ ≤ stdZLattice n` (`1 < q`). -/
theorem theorem_6_1_qary {n q : ℕ} (hq : 1 < q)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hlo : (q : ℝ) • stdZLattice n ≤ Λ)
    (hhi : Λ ≤ stdZLattice n) (v : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ₀ : 0 < τ)
    (hτ₁ : τ ≤ 1) :
    13 * Real.exp (-Real.pi ^ 2 / τ) *
          Metric.infDist v ((q : ℝ)⁻¹ • Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2 +
        (Real.log (ZLattice.covolume Λ) - (n : ℝ) * Real.log (q : ℝ)) ≤
      Real.log (Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) /
        ZLattice.shiftedTheta ((q : ℝ)⁻¹ • Λ) τ v) ∧
    Real.log (Matrix.posDefTheta (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) /
        ZLattice.shiftedTheta ((q : ℝ)⁻¹ • Λ) τ v) ≤
      41 * Real.exp (-Real.pi ^ 2 / τ) *
        Metric.infDist v ((q : ℝ)⁻¹ • Λ : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  let _ : DiscreteTopology Λ := discreteTopology_of_le_stdZLattice hhi
  let _ : IsZLattice ℝ Λ := isZLattice_of_smul_stdZLattice_le (by omega) hlo
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have : NeZero (q : ℝ)⁻¹ := ⟨inv_ne_zero hq0⟩
  have h := theorem_6_1 ((q : ℝ)⁻¹ • Λ)
    (stdZLattice_le_inv_smul_of_smul_le (by omega) hlo) v hτ₀ hτ₁
  have hcov : ZLattice.covolume ((q : ℝ)⁻¹ • Λ) = (q : ℝ)⁻¹ ^ n * ZLattice.covolume Λ := by
    rw [ZLattice.covolume_smul Λ (c := (q : ℝ)⁻¹) volume, abs_of_pos (inv_pos.mpr hq_pos),
      finrank_euclideanSpace_fin]
  have hlog_cov :
      Real.log (ZLattice.covolume ((q : ℝ)⁻¹ • Λ)) =
        Real.log (ZLattice.covolume Λ) - (n : ℝ) * Real.log (q : ℝ) := by
    rw [hcov, Real.log_mul (pow_ne_zero n (inv_ne_zero hq0)) (ZLattice.covolume_pos Λ volume).ne',
      Real.log_pow, Real.log_inv]
    ring
  rwa [hlog_cov] at h

/-! ## Example 6.2: Scaled Unimodular Superlattices and Spectral Range `(2.1.4)` -/

/-- The superlattice `Λ = span_ℤ { λᵢ⁻¹ wᵢ }` generated by scaling a `ℤ`-basis `w` of `ℤⁿ`
by reciprocals of positive integers `lam : Fin n → ℕ+`. -/
@[nolint defsWithUnderscore]
noncomputable def superLatticeOfBasis {n : ℕ} (w : Basis (Fin n) ℤ (stdZLattice n))
    (lam : Fin n → ℕ+) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range fun i ↦ ((lam i : ℝ)⁻¹ • (w i : EuclideanSpace ℝ (Fin n))))

theorem superLatticeOfBasis_def {n : ℕ} (w : Basis (Fin n) ℤ (stdZLattice n))
    (lam : Fin n → ℕ+) :
    superLatticeOfBasis w lam =
      Submodule.span ℤ (Set.range fun i ↦ ((lam i : ℝ)⁻¹ • (w i : EuclideanSpace ℝ (Fin n)))) := by
  rfl

/-- The `ℝ`-basis `uᵢ = λᵢ⁻¹ wᵢ` of `EuclideanSpace ℝ (Fin n)` associated with `w` and `lam`. -/
@[nolint defsWithUnderscore]
noncomputable def superLatticeRealBasis {n : ℕ} (w : Basis (Fin n) ℤ (stdZLattice n))
    (lam : Fin n → ℕ+) : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (w.ofZLatticeBasis ℝ (stdZLattice n)).unitsSMul fun i ↦
    Units.mk0 (lam i : ℝ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr (lam i).ne_zero))

@[simp, grind =]
theorem superLatticeRealBasis_apply {n : ℕ} (w : Basis (Fin n) ℤ (stdZLattice n))
    (lam : Fin n → ℕ+) (i : Fin n) :
    superLatticeRealBasis w lam i = (lam i : ℝ)⁻¹ • (w i : EuclideanSpace ℝ (Fin n)) := by
  simp [superLatticeRealBasis, Basis.unitsSMul_apply, Basis.ofZLatticeBasis_apply]

theorem span_superLatticeRealBasis_eq {n : ℕ} (w : Basis (Fin n) ℤ (stdZLattice n))
    (lam : Fin n → ℕ+) :
    Submodule.span ℤ (Set.range (superLatticeRealBasis w lam)) = superLatticeOfBasis w lam := by
  rw [superLatticeOfBasis_def]
  congr 1; ext v; simp

instance instDiscreteTopologySuperLatticeOfBasis {n : ℕ}
    (w : Basis (Fin n) ℤ (stdZLattice n)) (lam : Fin n → ℕ+) :
    DiscreteTopology (superLatticeOfBasis w lam) := by
  rw [← span_superLatticeRealBasis_eq w lam]; infer_instance

instance instIsZLatticeSuperLatticeOfBasis {n : ℕ}
    (w : Basis (Fin n) ℤ (stdZLattice n)) (lam : Fin n → ℕ+) :
    IsZLattice ℝ (superLatticeOfBasis w lam) where
  span_top := by
    rw [← span_superLatticeRealBasis_eq w lam]
    exact IsZLattice.span_top

/-- Every superlattice `superLatticeOfBasis w lam` contains `stdZLattice n`. -/
theorem stdZLattice_le_superLatticeOfBasis {n : ℕ} (w : Basis (Fin n) ℤ (stdZLattice n))
    (lam : Fin n → ℕ+) : stdZLattice n ≤ superLatticeOfBasis w lam := by
  intro x hx
  have hrep : x = ∑ i : Fin n, w.repr ⟨x, hx⟩ i • (w i : EuclideanSpace ℝ (Fin n)) := by
    have h0 := congrArg (Subtype.val : stdZLattice n → EuclideanSpace ℝ (Fin n))
      (w.sum_repr ⟨x, hx⟩).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h0
  have hx_eq : x = ∑ i : Fin n,
      (w.repr ⟨x, hx⟩ i * (lam i : ℤ)) • ((lam i : ℝ)⁻¹ • (w i : EuclideanSpace ℝ (Fin n))) := by
    calc x = ∑ i : Fin n, w.repr ⟨x, hx⟩ i • (w i : EuclideanSpace ℝ (Fin n)) := hrep
      _ = ∑ i : Fin n, (w.repr ⟨x, hx⟩ i * (lam i : ℤ)) •
            ((lam i : ℝ)⁻¹ • (w i : EuclideanSpace ℝ (Fin n))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul,
            Int.cast_natCast, smul_smul, mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (lam i).ne_zero), mul_one]
  rw [hx_eq, superLatticeOfBasis_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Covolume formula for `superLatticeOfBasis`: `det Λ = ∏ i, λᵢ⁻¹`. -/
theorem covolume_superLatticeOfBasis {n : ℕ} (w : Basis (Fin n) ℤ (stdZLattice n))
    (lam : Fin n → ℕ+) :
    ZLattice.covolume (superLatticeOfBasis w lam) = ∏ i : Fin n, (lam i : ℝ)⁻¹ := by
  let b₀ := w.ofZLatticeBasis ℝ (stdZLattice n)
  let b := superLatticeRealBasis w lam
  have hfund0 : IsAddFundamentalDomain (stdZLattice n) (ZSpan.fundamentalDomain b₀) volume := by
    have h := ZSpan.isAddFundamentalDomain b₀ volume
    rwa [w.ofZLatticeBasis_span ℝ (stdZLattice n)] at h
  have hcov0 : volume.real (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [← ZLattice.covolume_eq_measure_fundamentalDomain (stdZLattice n) volume hfund0,
      covolume_stdZLattice n]
  have hdet : b₀.det b = ∏ i : Fin n, (lam i : ℝ)⁻¹ := by
    rw [Basis.det_apply]
    have hmat : b₀.toMatrix b = Matrix.diagonal fun i : Fin n ↦ (lam i : ℝ)⁻¹ := by
      ext i j
      rw [Basis.toMatrix_apply]
      change b₀.repr (superLatticeRealBasis w lam j) i = _
      rw [superLatticeRealBasis_apply, ← w.ofZLatticeBasis_apply ℝ (stdZLattice n) j,
        map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
        Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [hmat, Matrix.det_diagonal]
  rw [← span_superLatticeRealBasis_eq w lam,
    ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume b₀, hcov0, mul_one, hdet, abs_of_pos]
  exact Finset.prod_pos fun i _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (lam i).pos)

/-- Logarithmic covolume formula for `superLatticeOfBasis`: `ln det Λ = -∑ i, ln λᵢ`. -/
theorem log_covolume_superLatticeOfBasis {n : ℕ} (w : Basis (Fin n) ℤ (stdZLattice n))
    (lam : Fin n → ℕ+) :
    Real.log (ZLattice.covolume (superLatticeOfBasis w lam)) =
      -∑ i : Fin n, Real.log (lam i : ℝ) := by
  rw [covolume_superLatticeOfBasis w lam,
    Real.log_prod fun i _ ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (lam i).ne_zero)]
  simp [Real.log_inv]

/-- Asymptotic negligibility of `ln det Λ` and lower bound on `e^{-π²/τ} dist²(v, Λ)` in
Example 6.2 when at most `n^{0.8 α}` factors `λᵢ > 1` are at most `γ`. -/
theorem example_6_2_negligible_covolume {α γ : ℝ} (hα₀ : 0 < α) (hγ : 1 < γ)
    (w : ∀ n : ℕ, Basis (Fin n) ℤ (stdZLattice n)) (lam : ∀ n : ℕ, Fin n → ℕ+)
    (hlam_le : ∀ n i, ((lam n i : ℕ) : ℝ) ≤ γ)
    (hlam_card : ∀ n : ℕ,
      ((Finset.univ.filter fun i : Fin n ↦ 1 < (lam n i : ℕ)).card : ℝ) ≤
        (n : ℝ) ^ (0.8 * α)) :
    (∀ n : ℕ,
      |Real.log (ZLattice.covolume (superLatticeOfBasis (w n) (lam n)))| ≤
        (n : ℝ) ^ (0.8 * α) * Real.log γ) ∧
    ((fun n : ℕ ↦ Real.log (ZLattice.covolume (superLatticeOfBasis (w n) (lam n)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (0.9 * α)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ v : EuclideanSpace ℝ (Fin n),
      (n : ℝ) ^ α ≤
          Metric.infDist v
            (superLatticeOfBasis (w n) (lam n) : Set (EuclideanSpace ℝ (Fin n))) ^ 2 →
        (n : ℝ) ^ (0.9 * α) ≤
          Real.exp (-Real.pi ^ 2 / (10 * Real.pi ^ 2 / (α * Real.log n))) *
            Metric.infDist v
              (superLatticeOfBasis (w n) (lam n) : Set (EuclideanSpace ℝ (Fin n))) ^ 2) := by
  have hlogγ_nonneg : 0 ≤ Real.log γ := (Real.log_pos hγ).le
  have hbound : ∀ n : ℕ,
      |Real.log (ZLattice.covolume (superLatticeOfBasis (w n) (lam n)))| ≤
        (n : ℝ) ^ (0.8 * α) * Real.log γ := fun n ↦ by
    rw [log_covolume_superLatticeOfBasis, abs_neg,
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by exact_mod_cast (lam n i).pos))]
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 < (lam n i : ℕ)
    have hsplit : (∑ i : Fin n, Real.log ((lam n i : ℕ) : ℝ)) =
        ∑ i ∈ S, Real.log ((lam n i : ℕ) : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 1 < (lam n i : ℕ))]
      have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ 1 < (lam n i : ℕ)),
          Real.log ((lam n i : ℕ) : ℝ)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hnot : ¬ 1 < (lam n i : ℕ) := (Finset.mem_filter.mp hi).2
        have hpos : 0 < (lam n i : ℕ) := (lam n i).pos
        simp [show (lam n i : ℕ) = 1 by omega]
      rw [hzero, add_zero]
    rw [hsplit]
    calc ∑ i ∈ S, Real.log ((lam n i : ℕ) : ℝ)
        ≤ ∑ _i ∈ S, Real.log γ := Finset.sum_le_sum fun i _ ↦
          Real.log_le_log (by exact_mod_cast (lam n i).pos) (hlam_le n i)
      _ = (S.card : ℝ) * Real.log γ := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (0.8 * α) * Real.log γ :=
          mul_le_mul_of_nonneg_right (hlam_card n) hlogγ_nonneg
  refine ⟨hbound, ?_, ?_⟩
  · have hO : (fun n : ℕ ↦
          Real.log (ZLattice.covolume (superLatticeOfBasis (w n) (lam n)))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (0.8 * α) :=
      IsBigO.of_bound (Real.log γ) (Eventually.of_forall fun n ↦ by
        simpa [Real.norm_eq_abs, mul_comm, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)]
          using hbound n)
    have ho : (fun n : ℕ ↦ (n : ℝ) ^ (0.8 * α)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (0.9 * α) := by
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [eventually_ge_atTop 1] with n hn h0
        exact absurd h0 (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')]
      have heq : (fun n : ℕ ↦ (n : ℝ) ^ (0.8 * α) / (n : ℝ) ^ (0.9 * α)) =ᶠ[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(0.1 * α)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [← Real.rpow_sub (by exact_mod_cast hn : (0 : ℝ) < n)]; congr 1; ring
      exact Tendsto.congr' heq.symm
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 0.1 * α)).comp tendsto_natCast_atTop_atTop)
    exact hO.trans_isLittleO ho
  · intro n hn v hdist
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hexp_eq :
        Real.exp (-Real.pi ^ 2 / (10 * Real.pi ^ 2 / (α * Real.log n))) = (n : ℝ) ^ (-0.1 * α) := by
      have harg : -Real.pi ^ 2 / (10 * Real.pi ^ 2 / (α * Real.log n)) =
          (-0.1 * α) * Real.log n := by
        field_simp [Real.pi_ne_zero]; ring
      rw [harg, mul_comm, Real.exp_mul, Real.exp_log (by linarith)]
    rw [hexp_eq]
    calc (n : ℝ) ^ (0.9 * α) = (n : ℝ) ^ (-0.1 * α) * (n : ℝ) ^ α := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-0.1 * α) * Metric.infDist v
            (superLatticeOfBasis (w n) (lam n) : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
          mul_le_mul_of_nonneg_left hdist (Real.rpow_nonneg (by linarith) _)

private lemma isUnit_det_of_abs_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1) :
    IsUnit A.det := by
  rcases (abs_eq zero_le_one).mp hA with h | h <;> rw [h]
  · exact isUnit_one
  · exact isUnit_neg_one

/-- The `ℤ`-basis of `stdZLattice n` formed by the columns of a unimodular integer matrix
`A : Matrix (Fin n) (Fin n) ℤ` (`|A.det| = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def basisOfUnimodularMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : |A.det| = 1) : Basis (Fin n) ℤ (stdZLattice n) :=
  let hunit := isUnit_det_of_abs_eq_one hA
  let e : (Fin n → ℤ) ≃ₗ[ℤ] stdZLattice n :=
    { toFun := fun x ↦ ⟨zVec (A *ᵥ x), zVec_mem_stdZLattice _⟩
      map_add' := fun x y ↦ by apply Subtype.ext; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        apply Subtype.ext; simp only [RingHom.id_apply, SetLike.val_smul]
        rw [← zVec_zsmul, Matrix.mulVec_smul]
      invFun := fun u ↦ A⁻¹ *ᵥ ((zVecEquivStdZLattice n).symm u)
      left_inv := fun x ↦ by
        dsimp only
        have hcoe : (zVecEquivStdZLattice n).symm ⟨zVec (A *ᵥ x), zVec_mem_stdZLattice _⟩ =
            A *ᵥ x := by apply (zVecEquivStdZLattice n).injective; apply Subtype.ext; simp
        rw [hcoe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
      right_inv := fun u ↦ by
        apply Subtype.ext; dsimp only
        have hz : zVec (A *ᵥ (A⁻¹ *ᵥ (zVecEquivStdZLattice n).symm u)) =
            zVec ((zVecEquivStdZLattice n).symm u) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
        rw [hz, ← coe_zVecEquivStdZLattice]
        exact congrArg Subtype.val ((zVecEquivStdZLattice n).apply_symm_apply u) }
  (Pi.basisFun ℤ (Fin n)).map e

@[simp, grind =]
theorem coe_basisOfUnimodularMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : |A.det| = 1) (i : Fin n) :
    (basisOfUnimodularMatrix A hA i : EuclideanSpace ℝ (Fin n)) = zVec (fun j ↦ A j i) := by
  dsimp [basisOfUnimodularMatrix]
  ext j
  simp [Pi.basisFun_apply]

private lemma quadForm_gram_unimodular_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : |A.det| = 1) (lam : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
      (lam i : ℝ)⁻¹ • (basisOfUnimodularMatrix A hA i : EuclideanSpace ℝ (Fin n))
    let Aℝ : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (lam i : ℝ)⁻¹ * x i
    quadForm (Matrix.gram ℝ u) x = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ^ 2 := by
  intro u Aℝ y
  rw [quadForm_eq_dotProduct]
  have hgram := Matrix.star_dotProduct_gram_mulVec u x.ofLp x.ofLp
  rw [star_trivial, real_inner_self_eq_norm_sq] at hgram
  rw [hgram]
  congr 2; ext j
  rw [Matrix.toEuclideanCLM_apply_apply]
  have hsum : (∑ i : Fin n, x.ofLp i • u i) j =
      ∑ i : Fin n, x i * ((lam i : ℝ)⁻¹ * (A j i : ℝ)) := by
    simp [u, coe_basisOfUnimodularMatrix_apply, smul_eq_mul]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Aℝ, Matrix.map_apply, y]; ring

private lemma example_6_2_inSimpleReciprocalThetaRange_at {n : ℕ} (hn : 2 ≤ n)
    {α γ : ℝ} (hα₀ : 0 < α) (hγ : 1 < γ)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : |A.det| = 1) (lam : Fin n → ℕ+)
    (hlam_le : ∀ i, (lam i : ℝ) ≤ γ) (hA_norm : ‖A.map (Int.cast : ℤ → ℝ)‖ ≤ γ)
    (hAinv_norm : ‖(A.map (Int.cast : ℤ → ℝ))⁻¹‖ ≤ (n : ℝ) ^ (α / (21 * γ ^ 2)))
    (hs3 : 3 ≤ (α / (10 * γ ^ 2)) * Real.log n)
    (hgrowth : 5 * γ ^ 4 * ((α / (10 * γ ^ 2)) * Real.log n) ≤
      Real.exp (((α / (10 * γ ^ 2)) * Real.log n) / 21)) :
    let τ := 10 * Real.pi ^ 2 / (α * Real.log n)
    let s := (α / (10 * γ ^ 2)) * Real.log n
    let B := Matrix.gram ℝ fun i : Fin n ↦
      (lam i : ℝ)⁻¹ • (basisOfUnimodularMatrix A hA i : EuclideanSpace ℝ (Fin n))
    InSimpleReciprocalThetaRange s (τ • B) := by
  intro τ s B
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hs_pos : 0 < s := by linarith
  have hγ_pos : 0 < γ := by linarith
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    (lam i : ℝ)⁻¹ • (basisOfUnimodularMatrix A hA i : EuclideanSpace ℝ (Fin n))
  have hu_eq : u = ⇑(superLatticeRealBasis (basisOfUnimodularMatrix A hA) lam) :=
    funext fun i ↦ (superLatticeRealBasis_apply _ _ i).symm
  have hli : LinearIndependent ℝ u := by
    rw [hu_eq]; exact (superLatticeRealBasis (basisOfUnimodularMatrix A hA) lam).linearIndependent
  have hτB_pos : (τ • B).PosDef := (Matrix.posDef_gram_of_linearIndependent hli).smul hτ_pos
  let Aℝ : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hAℝ_det : Aℝ.det ≠ 0 := by
    rw [show Aℝ.det = (A.det : ℝ) from ((Int.castRingHom ℝ).map_det A).symm]
    exact Int.cast_ne_zero.mpr (isUnit_det_of_abs_eq_one hA).ne_zero
  refine inSimpleReciprocalThetaRange_iff.mpr ⟨hs3, hτB_pos, ?_, ?_⟩
  · rw [loewnerLE_iff_forall_quadForm_le (by simp [Matrix.IsHermitian]) hτB_pos.isHermitian]
    intro x
    rw [quadForm_smul, quadForm_one, quadForm_smul, quadForm_gram_unimodular_eq]
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (lam i : ℝ)⁻¹ * x i
    have hy_norm : γ⁻¹ * ‖x‖ ≤ ‖y‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [y, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ (Nat.cast_pos.mpr (lam i).pos) (hlam_le i)) 2)
        (sq_nonneg _)
    have hy_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y) = y := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        Matrix.nonsing_inv_mul Aℝ (isUnit_iff_ne_zero.mpr hAℝ_det), map_one,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    have hy_ub : ‖y‖ ≤ (n : ℝ) ^ (α / (21 * γ ^ 2)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ := by
      calc ‖y‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y)‖ := by
            rw [hy_eq]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ⁻¹‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖Aℝ⁻¹‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ := by
            rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ (n : ℝ) ^ (α / (21 * γ ^ 2)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ :=
            mul_le_mul_of_nonneg_right hAinv_norm (norm_nonneg _)
    have hnorm_sq : γ⁻¹ ^ 2 * ‖x‖ ^ 2 ≤
        Real.exp (20 / 21 * s) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) (hy_norm.trans hy_ub) 2
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (α / (21 * γ ^ 2))) 2,
        ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos] at h2
      have hexp_arg : Real.log (n : ℝ) * (α / (21 * γ ^ 2) * ((2 : ℕ) : ℝ)) = 20 / 21 * s := by
        dsimp [s]; ring
      rw [hexp_arg] at h2
      simpa only [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using h2
    have hquad_lo : Real.exp (-(20 / 21 * s)) * γ⁻¹ ^ 2 * ‖x‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_sq (Real.exp_pos (-(20 / 21 * s))).le
      have hcancel : Real.exp (-(20 / 21 * s)) *
          (Real.exp (20 / 21 * s) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ^ 2) =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    have hτ_eq : τ = Real.pi ^ 2 / (s * γ ^ 2) := by
      dsimp [τ, s]; field_simp [hα₀.ne', hlogn_pos.ne', hγ_pos.ne']
    have hprod_le : s * γ ^ 4 * Real.exp (20 / 21 * s) ≤ simpleDirectThetaUpper s := by
      calc s * γ ^ 4 * Real.exp (20 / 21 * s)
          = (5 * γ ^ 4 * s) * Real.exp (20 / 21 * s) / 5 := by ring
        _ ≤ Real.exp (s / 21) * Real.exp (20 / 21 * s) / 5 := by gcongr
        _ = Real.exp s / 5 := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ simpleDirectThetaUpper s := by rw [simpleDirectThetaUpper_apply]; linarith
    have hcoeff_eq : Real.pi ^ 2 * (s * γ ^ 4 * Real.exp (20 / 21 * s))⁻¹ =
        τ * (Real.exp (-(20 / 21 * s)) * γ⁻¹ ^ 2) := by
      rw [hτ_eq, Real.exp_neg]; field_simp [hs_pos.ne', hγ_pos.ne']
    calc Real.pi ^ 2 * (simpleDirectThetaUpper s)⁻¹ * ‖x‖ ^ 2
        ≤ Real.pi ^ 2 * (s * γ ^ 4 * Real.exp (20 / 21 * s))⁻¹ * ‖x‖ ^ 2 := by
          gcongr
      _ = τ * (Real.exp (-(20 / 21 * s)) * γ⁻¹ ^ 2 * ‖x‖ ^ 2) := by rw [hcoeff_eq]; ring
      _ ≤ τ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hquad_lo hτ_pos.le
  · rw [loewnerLE_iff_forall_quadForm_le hτB_pos.isHermitian (by simp [Matrix.IsHermitian])]
    intro x
    rw [quadForm_smul, quadForm_smul, quadForm_one, quadForm_gram_unimodular_eq]
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (lam i : ℝ)⁻¹ * x i
    have hy_le : ‖y‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [y, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (lam i).pos)))
    have hnorm_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ≤ γ * ‖x‖ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖Aℝ‖ * ‖y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ γ * ‖x‖ := mul_le_mul hA_norm hy_le (norm_nonneg _) hγ_pos.le
    have hsq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ^ 2 ≤ γ ^ 2 * ‖x‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hτ_eq : τ * γ ^ 2 = Real.pi ^ 2 * s⁻¹ := by
      dsimp [τ, s]; field_simp [hα₀.ne', hlogn_pos.ne', hγ_pos.ne']
    calc τ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aℝ y‖ ^ 2 ≤ τ * (γ ^ 2 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le hτ_pos.le
      _ = Real.pi ^ 2 * s⁻¹ * ‖x‖ ^ 2 := by rw [← mul_assoc, hτ_eq]

/-- In Example 6.2, for sufficiently large `n`, any unimodular integer matrix `A ∈ GL(n, ℤ)` with
`‖A‖_op ≤ γ` and `‖A⁻¹‖_op ≤ n^{α / (21 γ²)}` and any `1 ≤ λᵢ ≤ γ` puts `τ • B` in the
simplified reciprocal spectral range `(2.1.4)` (`InSimpleReciprocalThetaRange s (τ • B)`) with
`τ = 10 π² / (α ln n) ≤ 1` and `s = (α / (10 γ²)) ln n ≥ 3`. -/
theorem example_6_2_inSimpleReciprocalThetaRange {α γ : ℝ} (hα₀ : 0 < α) (hγ : 1 < γ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (A : Matrix (Fin n) (Fin n) ℤ) (hA : |A.det| = 1)
      (lam : Fin n → ℕ+),
      (∀ i, (lam i : ℝ) ≤ γ) →
      ‖A.map (Int.cast : ℤ → ℝ)‖ ≤ γ →
      ‖(A.map (Int.cast : ℤ → ℝ))⁻¹‖ ≤ (n : ℝ) ^ (α / (21 * γ ^ 2)) →
      let τ := 10 * Real.pi ^ 2 / (α * Real.log n)
      let s := (α / (10 * γ ^ 2)) * Real.log n
      let B := Matrix.gram ℝ fun i : Fin n ↦
        (lam i : ℝ)⁻¹ • (basisOfUnimodularMatrix A hA i : EuclideanSpace ℝ (Fin n))
      0 < τ ∧ τ ≤ 1 ∧ 3 ≤ s ∧ InSimpleReciprocalThetaRange s (τ • B) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs_atTop : Tendsto (fun n : ℕ ↦ (α / (10 * γ ^ 2)) * Real.log (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by positivity) hlog_atTop
  have h_tau : ∀ᶠ n : ℕ in atTop, 10 * Real.pi ^ 2 / α ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually_ge_atTop (10 * Real.pi ^ 2 / α)
  have h_s3 : ∀ᶠ n : ℕ in atTop, 3 ≤ (α / (10 * γ ^ 2)) * Real.log (n : ℝ) :=
    hs_atTop.eventually_ge_atTop 3
  have hexp_atTop : Tendsto (fun s : ℝ ↦ Real.exp (s / 21) / s) atTop atTop := by
    refine (tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 21 : ℝ) (by norm_num)).congr'
      (Eventually.of_forall fun s ↦ by simp [div_eq_mul_inv, mul_comm])
  have h_growth : ∀ᶠ n : ℕ in atTop,
      5 * γ ^ 4 * ((α / (10 * γ ^ 2)) * Real.log n) ≤
        Real.exp (((α / (10 * γ ^ 2)) * Real.log n) / 21) := by
    filter_upwards [(hexp_atTop.comp hs_atTop).eventually_ge_atTop (5 * γ ^ 4), h_s3] with n hn hs3
    exact (le_div_iff₀ (by linarith)).mp hn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and (h_tau.and (h_s3.and h_growth)))
  refine ⟨N₀, fun n hn A hA lam hlam_le hA_norm hAinv_norm ↦ ?_⟩
  obtain ⟨hn2, htau_le, hs3, hgr⟩ := hN₀ n hn
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hτ_le_one : 10 * Real.pi ^ 2 / (α * Real.log n) ≤ 1 :=
    (div_le_one (by positivity)).mpr ((div_le_iff₀' hα₀).mp htau_le)
  exact ⟨by positivity, hτ_le_one, hs3, example_6_2_inSimpleReciprocalThetaRange_at hn2 hα₀ hγ
    A hA lam hlam_le hA_norm hAinv_norm hs3 hgr⟩

/-- Breakdown in the smooth regime (lines 474–477 of `arXiv:2208.05405`): if `ℤⁿ ⊂ Λ` and
`0 < τ_n ≤ π² / (γ ln n)` for fixed `γ > 1`, then `e^{-π²/τ_n} dist²(v_n, Λ_n) = o(1)` as
`n → ∞`. -/
theorem example_6_2_nonsmooth_necessity {γ : ℝ} (hγ : 1 < γ)
    (Λ : ∀ n : ℕ, Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hΛ : ∀ n, stdZLattice n ≤ Λ n) (v : ∀ n : ℕ, EuclideanSpace ℝ (Fin n))
    (τ : ℕ → ℝ) (hτ_pos : ∀ n, 2 ≤ n → 0 < τ n)
    (hτ_le : ∀ n, 2 ≤ n → τ n ≤ Real.pi ^ 2 / (γ * Real.log n)) :
    Tendsto (fun n : ℕ ↦ Real.exp (-Real.pi ^ 2 / τ n) *
        Metric.infDist (v n) (Λ n : Set (EuclideanSpace ℝ (Fin n))) ^ 2)
      atTop (𝓝 0) := by
  have hupper : ∀ n, 2 ≤ n →
      Real.exp (-Real.pi ^ 2 / τ n) *
          Metric.infDist (v n) (Λ n : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
        (n : ℝ) ^ (1 - γ) / 4 := fun n hn ↦ by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlogn_pos : 0 < Real.log n := Real.log_pos hn1
    have hτn_pos : 0 < τ n := hτ_pos n hn
    have hdist_le : Metric.infDist (v n) (Λ n : Set (EuclideanSpace ℝ (Fin n))) ≤
        Metric.infDist (v n) (stdZLattice n : Set (EuclideanSpace ℝ (Fin n))) :=
      Metric.infDist_le_infDist_of_subset (hΛ n)
        ⟨0, SetLike.mem_coe.mpr (stdZLattice n).zero_mem⟩
    have hdist_sq : Metric.infDist (v n) (Λ n : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤ (n : ℝ) / 4 :=
      (pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2).trans (infDist_stdZLattice_sq_le (v n))
    have hexp_le : Real.exp (-Real.pi ^ 2 / τ n) ≤ (n : ℝ) ^ (-γ) := by
      have h1 : γ * Real.log n ≤ Real.pi ^ 2 / τ n :=
        (le_div_iff₀ hτn_pos).mpr (by
          have := (le_div_iff₀ (by positivity)).mp (hτ_le n hn); linarith)
      have harg : -Real.pi ^ 2 / τ n ≤ -γ * Real.log n := by
        rw [neg_div, neg_mul]; exact neg_le_neg h1
      calc Real.exp (-Real.pi ^ 2 / τ n) ≤ Real.exp (-γ * Real.log n) := Real.exp_le_exp.mpr harg
        _ = (n : ℝ) ^ (-γ) := by rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    calc Real.exp (-Real.pi ^ 2 / τ n) *
          Metric.infDist (v n) (Λ n : Set (EuclideanSpace ℝ (Fin n))) ^ 2
        ≤ (n : ℝ) ^ (-γ) * ((n : ℝ) / 4) :=
          mul_le_mul hexp_le hdist_sq (sq_nonneg _) (Real.rpow_nonneg (by linarith) _)
      _ = (n : ℝ) ^ (1 - γ) / 4 := by
          have h1 : (n : ℝ) ^ (-γ) * (n : ℝ) = (n : ℝ) ^ (1 - γ) := by
            conv_rhs => rw [show (1 - γ : ℝ) = -γ + 1 by ring, Real.rpow_add (by linarith),
              Real.rpow_one]
          linarith
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - γ) / 4) atTop (𝓝 0) := by
    simpa [neg_sub, zero_div] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1)).comp
        tendsto_natCast_atTop_atTop).div_const (4 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (eventually_atTop.mpr ⟨2, hupper⟩)

end

end Papers.arxiv_2208_05405

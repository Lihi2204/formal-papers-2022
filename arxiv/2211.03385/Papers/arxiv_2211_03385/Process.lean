module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Badreau, Frédéric Proïa, "Consistency
   and asymptotic normality in a class of nearly unstable processes", arXiv:2211.03385,
   https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Triangular-Array Vector Autoregressive Dynamics and Empirical Covariance Decomposition

This module formalizes the stochastic-process infrastructure for time-varying triangular-array
vector autoregressive models of order `1` (covering univariate autoregressive models of order `p`
in companion form) from Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in
a class of nearly unstable processes* (`arXiv:2211.03385v2`). Matrix sequences are parameterized
over general `p × p` real transition matrices `A : ℕ → Matrix (Fin p) (Fin p) ℝ` and equipped with
the Frobenius norm (`Matrix.Norms.Frobenius`).

## Main declarations

* `arNoiseVec`, `varStateArray`,
  `varStateArray_eq_pow_add_sum`: `p`-vectorial innovation
  `E_k = (ε_k, 0, …, 0)ᵀ`, row-wise triangular-array state recursion
  `Φ_{n, k} = A_n Φ_{n, k-1} + E_k`, and Duhamel moving-average expansion.
* `varEmpCov`, `varEmpCovPre`,
  `varIsolTerm`, `varMartTerm`,
  `varNoiseCov`: empirical Gram matrices `S_{n, m}` and `S_{n, n-1}`, boundary
  isolated term `T_n`, cross-product martingale term `Z_n`, and noise Gram matrix `L_n`.
* `varEmpCovPre_eq_sylvester`,
  `one_sub_kronecker_mulVec_vec_varEmpCovPre`,
  `vec_inv_smul_varEmpCovPre_eq`: pointwise discrete Sylvester identity and
  Kronecker-vectorized variance decomposition for `S_{n, n-1} / n`.
* `IsNearlyUnstableNoise`, `IsNearlyUnstableNoise.of_bdd_init`,
  `isNearlyUnstableNoise_gaussianInfinitePi`,
  `arFiltration`,
  `IsNearlyUnstableNoise.stronglyMeasurable_varStateArray`,
  `IsNearlyUnstableNoise.indepFun_init_prefix_noise_succ`,
  `IsNearlyUnstableNoise.condExp_noise_arFiltration_ae_eq`,
  `IsNearlyUnstableNoise.condExp_sq_noise_arFiltration_ae_eq`: standing i.i.d.
  centered `L²` innovation and initial-condition bundle, Gaussian infinite-product model witness,
  canonical row filtration `ℱ_{n, k} = σ(Φ_{n, 0}, ε_1, …, ε_k)`, adaptedness of `Φ_{n, k}`, and
  conditional first and second innovation moments.

## Source correspondence

* Section 1 (`\label{Intro_NearlyUnstableAR}`, `\label{Intro_ModVAR}`, `\label{Intro_OLSMulti}`):
  `arNoiseVec`, `varStateArray`, `varEmpCov`,
  `varEmpCovPre`, `IsNearlyUnstableNoise`.
* Section 3.2 (`\label{Lem_DecompVar}`, `\label{DecompVar}`, `\label{DefTZL}`):
  `varIsolTerm`, `varMartTerm`,
  `varNoiseCov`, `varEmpCovPre_eq_sylvester`,
  `one_sub_kronecker_mulVec_vec_varEmpCovPre`,
  `vec_inv_smul_varEmpCovPre_eq`.
* Section 3.4 (`\label{Sec_ProofNorm}`, natural filtration `ℱ_{n, k}` and martingale differences):
  `arFiltration`,
  `IsNearlyUnstableNoise.stronglyMeasurable_varStateArray`,
  `IsNearlyUnstableNoise.condExp_noise_arFiltration_ae_eq`,
  `IsNearlyUnstableNoise.condExp_sq_noise_arFiltration_ae_eq`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Function Kronecker Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

/-! ### 1. Frobenius Norm Helpers, Triangular-Array Recursion, and Empirical Matrices -/

section FrobeniusHelpers

lemma norm_toLp_single_zero (p : ℕ) [NeZero p] (c : ℝ) :
    ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin p ↦ ℝ) 0 c)‖ = |c| := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : (∑ i : Fin p, ‖Pi.single (M := fun _ : Fin p ↦ ℝ) 0 c i‖ ^ 2) = c ^ 2 := by
    rw [Finset.sum_eq_single (0 : Fin p)]
    · simp [Real.norm_eq_abs, sq_abs]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro h
      exact (h (Finset.mem_univ 0)).elim
  rw [hsum, Real.sqrt_sq_eq_abs]

lemma frobenius_norm_single_zero (p : ℕ) [NeZero p] :
    ‖Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)‖ = 1 := by
  rw [Matrix.frobenius_norm_def]
  have hsum :
      (∑ i : Fin p, ∑ j : Fin p,
        ‖Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ) i j‖ ^ (2 : ℝ)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin p)]
    · rw [Finset.sum_eq_single (0 : Fin p)]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · intro h
        exact (h (Finset.mem_univ 0)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi.symm]
    · intro h
      exact (h (Finset.mem_univ 0)).elim
  rw [hsum, Real.one_rpow]

lemma frobenius_norm_vecMulVec {p : ℕ} (u v : Fin p → ℝ) :
    ‖Matrix.vecMulVec u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, ← Real.sqrt_eq_rpow]
  have hsum :
      (∑ i : Fin p, ∑ j : Fin p, ‖Matrix.vecMulVec u v i j‖ ^ (2 : ℝ)) =
        (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ j : Fin p, ‖v j‖ ^ 2) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.vecMulVec_apply, Real.rpow_two, norm_mul, mul_pow]
  rw [hsum, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

lemma norm_toLp_mulVec_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) :
    ‖WithLp.toLp 2 (M.mulVec u)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 u‖ := by
  have hcol : M * Matrix.replicateCol (Fin 1) u = Matrix.replicateCol (Fin 1) (M.mulVec u) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hu : ‖Matrix.replicateCol (Fin 1) u‖ = ‖WithLp.toLp 2 u‖ :=
    Matrix.frobenius_norm_replicateCol u
  have hMu : ‖Matrix.replicateCol (Fin 1) (M.mulVec u)‖ = ‖WithLp.toLp 2 (M.mulVec u)‖ :=
    Matrix.frobenius_norm_replicateCol (M.mulVec u)
  calc
    ‖WithLp.toLp 2 (M.mulVec u)‖ = ‖Matrix.replicateCol (Fin 1) (M.mulVec u)‖ := hMu.symm
    _ = ‖M * Matrix.replicateCol (Fin 1) u‖ := by rw [hcol]
    _ ≤ ‖M‖ * ‖Matrix.replicateCol (Fin 1) u‖ := Matrix.frobenius_norm_mul M _
    _ = ‖M‖ * ‖WithLp.toLp 2 u‖ := by rw [hu]

lemma sum_range_pow_sq_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, (r ^ 2) ^ j) ≤ (1 - r)⁻¹ := by
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hgeom : (∑ j ∈ Finset.range m, (r ^ 2) ^ j) ≤ (1 - r ^ 2)⁻¹ :=
    sum_le_hasSum (Finset.range m) (fun j _ ↦ pow_nonneg (sq_nonneg r) j)
      (hasSum_geometric_of_lt_one (sq_nonneg r) hr2_lt)
  have hsub_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hsub_le : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  exact hgeom.trans (inv_anti₀ hsub_pos hsub_le)

end FrobeniusHelpers

section ProcessDefs

/-- The `p`-dimensional companion innovation vector `E_k(ω) = (ε_k(ω), 0, …, 0)ᵀ` placing the
scalar innovation `ε k ω` in coordinate `0 : Fin p` and `0` elsewhere. -/
def arNoiseVec (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    Fin p → ℝ :=
  Pi.single 0 (ε k ω)

/-- Definitional expansion of `arNoiseVec`. -/
theorem arNoiseVec_def (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    arNoiseVec p ε k ω = Pi.single 0 (ε k ω) := by rfl

@[simp, grind =]
theorem arNoiseVec_apply (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω)
    (i : Fin p) :
    arNoiseVec p ε k ω i = if i = 0 then ε k ω else 0 := by
  simp [arNoiseVec_def, Pi.single_apply]

/-- The Euclidean `L²` norm of `arNoiseVec p ε k ω` equals `|ε k ω|`. -/
@[simp, grind =]
theorem norm_toLp_arNoiseVec (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ‖WithLp.toLp 2 (arNoiseVec p ε k ω)‖ = |ε k ω| :=
  norm_toLp_single_zero p (ε k ω)

/-- The outer product `E_k E_kᵀ` equals `ε_k² • K_p`, where `K_p = Matrix.single 0 0 1`. -/
@[simp, grind =]
theorem vecMulVec_arNoiseVec_self (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (k : ℕ)
    (ω : Ω) :
    Matrix.vecMulVec (arNoiseVec p ε k ω) (arNoiseVec p ε k ω) =
      (ε k ω) ^ 2 • Matrix.single 0 0 (1 : ℝ) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, arNoiseVec_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, sq]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Ne.symm]

/-- The triangular-array vector autoregressive state process `Φ_{n, k}` at row `n` and time `k`,
generated from initial state `Φ₀ n` and transition matrix `A n` by
`Φ_{n, 0} = Φ₀ n` and `Φ_{n, k+1} = A_n Φ_{n, k} + E_{k+1}`. -/
def varStateArray {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) : ℕ → Ω → Fin p → ℝ :=
  Nat.rec (Φ₀ n) fun m prev ω ↦ (A n).mulVec (prev ω) + arNoiseVec p ε (m + 1) ω

/-- Definitional expansion of `varStateArray`. -/
theorem varStateArray_def {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) :
    varStateArray A Φ₀ ε n k =
      Nat.rec (Φ₀ n) (fun m prev ω ↦ (A n).mulVec (prev ω) + arNoiseVec p ε (m + 1) ω) k := by
  rfl

@[simp, grind =]
theorem varStateArray_zero {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    varStateArray A Φ₀ ε n 0 ω = Φ₀ n ω := by rfl

@[simp, grind =]
theorem varStateArray_succ {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    varStateArray A Φ₀ ε n (k + 1) ω =
      (A n).mulVec (varStateArray A Φ₀ ε n k ω) + arNoiseVec p ε (k + 1) ω := by rfl

/-- **Duhamel moving-average expansion of `varStateArray`**: for every row `n`, step `k`, and
sample point `ω`, `Φ_{n, k} = A_n^k Φ_{n, 0} + ∑_{j=0}^{k-1} A_n^j E_{k - j}`. -/
theorem varStateArray_eq_pow_add_sum {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n k : ℕ) (ω : Ω) :
    varStateArray A Φ₀ ε n k ω =
      (A n ^ k).mulVec (Φ₀ n ω) +
        ∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [varStateArray_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, Nat.sub_zero, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_mulVec, ← pow_succ', Nat.succ_sub_succ_eq_sub, add_assoc]

/-- The unnormalized empirical Gram matrix `S_{n, m}(ω) = ∑_{k=0}^m Φ_{n, k}(ω) Φ_{n, k}(ω)ᵀ`. -/
def varEmpCov {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (varStateArray A Φ₀ ε n k ω)

/-- Definitional expansion of `varEmpCov`. -/
theorem varEmpCov_def {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    varEmpCov A Φ₀ ε n m ω =
      ∑ k ∈ Finset.range (m + 1),
        Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (varStateArray A Φ₀ ε n k ω) := by rfl

@[simp, grind =]
theorem varEmpCov_zero {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    varEmpCov A Φ₀ ε n 0 ω = Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω) := by
  simp [varEmpCov_def]

/-- The pre-terminal empirical Gram matrix
`S_{n, n-1}(ω) = ∑_{k=0}^{n-1} Φ_{n, k}(ω) Φ_{n, k}(ω)ᵀ`, equal to `0` at `n = 0` and to
`varEmpCov A Φ₀ ε n (n - 1) ω` for `n ≥ 1`. -/
def varEmpCovPre {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ k ∈ Finset.range n,
    Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (varStateArray A Φ₀ ε n k ω)

/-- Definitional expansion of `varEmpCovPre`. -/
theorem varEmpCovPre_def {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    varEmpCovPre A Φ₀ ε n ω =
      ∑ k ∈ Finset.range n,
        Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (varStateArray A Φ₀ ε n k ω) := by rfl

@[simp, grind =]
theorem varEmpCovPre_zero {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    varEmpCovPre A Φ₀ ε 0 ω = 0 := by
  simp [varEmpCovPre_def]

/-- For `n ≥ 1`, `varEmpCovPre A Φ₀ ε n ω` agrees with `varEmpCov A Φ₀ ε n (n - 1) ω`. -/
theorem varEmpCovPre_eq_varEmpCov_sub_one {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    varEmpCovPre A Φ₀ ε n ω = varEmpCov A Φ₀ ε n (n - 1) ω := by
  rw [varEmpCovPre_def, varEmpCov_def, Nat.sub_add_cancel hn]

/-- Relation `S_{n, n} = S_{n, n-1} + Φ_{n, n} Φ_{n, n}ᵀ` between the full and pre-terminal
empirical Gram matrices. -/
theorem varEmpCov_self_eq_varEmpCovPre_add {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    varEmpCov A Φ₀ ε n n ω =
      varEmpCovPre A Φ₀ ε n ω +
        Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω) := by
  rw [varEmpCov_def, varEmpCovPre_def, Finset.sum_range_succ]

/-- The boundary isolated matrix term `T_n(ω) = Φ_{n, 0}(ω) Φ_{n, 0}(ω)ᵀ - Φ_{n, n}(ω) Φ_{n, n}(ω)ᵀ`
in the empirical covariance telescoping identity. -/
def varIsolTerm {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω) -
    Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)

/-- Definitional expansion of `varIsolTerm`. -/
theorem varIsolTerm_def {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    varIsolTerm A Φ₀ ε n ω =
      Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω) -
        Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω) := by rfl

@[simp, grind =]
theorem varIsolTerm_zero {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    varIsolTerm A Φ₀ ε 0 ω = 0 := by
  simp [varIsolTerm_def]

/-- The cross-product martingale matrix term `Z_n(ω) = ∑_{k=1}^n Φ_{n, k-1}(ω) E_k(ω)ᵀ`. -/
def varMartTerm {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    Matrix.vecMulVec (varStateArray A Φ₀ ε n (k - 1) ω) (arNoiseVec p ε k ω)

/-- Definitional expansion of `varMartTerm`. -/
theorem varMartTerm_def {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    varMartTerm A Φ₀ ε n ω =
      ∑ k ∈ Finset.Icc 1 n,
        Matrix.vecMulVec (varStateArray A Φ₀ ε n (k - 1) ω) (arNoiseVec p ε k ω) := by rfl

@[simp, grind =]
theorem varMartTerm_zero {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    varMartTerm A Φ₀ ε 0 ω = 0 := by
  simp [varMartTerm_def]

/-- Reindexing of `varMartTerm` over `Finset.range n`. -/
theorem varMartTerm_eq_sum_range {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    varMartTerm A Φ₀ ε n ω =
      ∑ k ∈ Finset.range n,
        Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (arNoiseVec p ε (k + 1) ω) := by
  rw [varMartTerm_def]
  refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro k _; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]

/-- The empirical innovation Gram matrix `L_n(ω) = ∑_{k=1}^n E_k(ω) E_k(ω)ᵀ`. -/
def varNoiseCov (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec (arNoiseVec p ε k ω) (arNoiseVec p ε k ω)

/-- Definitional expansion of `varNoiseCov`. -/
theorem varNoiseCov_def (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    varNoiseCov p ε n ω =
      ∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec (arNoiseVec p ε k ω) (arNoiseVec p ε k ω) := by rfl

@[simp, grind =]
theorem varNoiseCov_zero (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (ω : Ω) :
    varNoiseCov p ε 0 ω = 0 := by
  simp [varNoiseCov_def]

/-- Reindexing of `varNoiseCov` over `Finset.range n`. -/
theorem varNoiseCov_eq_sum_range (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    varNoiseCov p ε n ω =
      ∑ k ∈ Finset.range n,
        Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω) (arNoiseVec p ε (k + 1) ω) := by
  rw [varNoiseCov_def]
  refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro k _; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]

/-- Rank-one factorization `L_n(ω) = (∑_{k=0}^{n-1} ε_{k+1}(ω)²) • Matrix.single 0 0 1`. -/
theorem varNoiseCov_eq_sum_sq_smul_single (p : ℕ) [NeZero p] {Ω : Type*} (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    varNoiseCov p ε n ω =
      (∑ k ∈ Finset.range n, (ε (k + 1) ω) ^ 2) • Matrix.single 0 0 (1 : ℝ) := by
  rw [varNoiseCov_eq_sum_range, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ vecMulVec_arNoiseVec_self p ε (k + 1) ω

end ProcessDefs

/-! ### 2. Pointwise Sylvester Equation and Vectorized Variance Decomposition -/

section VarianceDecomposition

private lemma vecMulVec_mulVec_add_self {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (u v : Fin p → ℝ) :
    Matrix.vecMulVec (M.mulVec u + v) (M.mulVec u + v) =
      M * Matrix.vecMulVec u u * Mᵀ + M * Matrix.vecMulVec u v +
        (Matrix.vecMulVec u v)ᵀ * Mᵀ + Matrix.vecMulVec v v := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.add_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  have h1 :
      (∑ x : Fin p, ∑ y : Fin p, M i y * (u y * u x) * M j x) =
        (∑ y : Fin p, M i y * u y) * ∑ x : Fin p, M j x * u x := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 :
      (∑ x : Fin p, M i x * (u x * v j)) = (∑ x : Fin p, M i x * u x) * v j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h3 :
      (∑ x : Fin p, u x * v i * M j x) = v i * ∑ x : Fin p, M j x * u x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2, h3]
  ring

/-- **Pointwise discrete Sylvester decomposition of the empirical Gram matrix**: for all `n : ℕ`
and `ω : Ω`,
`S_{n, n-1} = T_n + A_n S_{n, n-1} A_nᵀ + A_n Z_n + Z_nᵀ A_nᵀ + L_n`. -/
theorem varEmpCovPre_eq_sylvester {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    varEmpCovPre A Φ₀ ε n ω =
      varIsolTerm A Φ₀ ε n ω +
        A n * varEmpCovPre A Φ₀ ε n ω * (A n)ᵀ +
        A n * varMartTerm A Φ₀ ε n ω +
        (varMartTerm A Φ₀ ε n ω)ᵀ * (A n)ᵀ +
        varNoiseCov p ε n ω := by
  let g : ℕ → Matrix (Fin p) (Fin p) ℝ := fun k ↦
    Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (varStateArray A Φ₀ ε n k ω)
  have htel :
      varEmpCovPre A Φ₀ ε n ω = varIsolTerm A Φ₀ ε n ω + ∑ k ∈ Finset.range n, g (k + 1) := by
    have h1 : (∑ k ∈ Finset.range (n + 1), g k) = (∑ k ∈ Finset.range n, g k) + g n :=
      Finset.sum_range_succ g n
    have h2 : (∑ k ∈ Finset.range (n + 1), g k) = (∑ k ∈ Finset.range n, g (k + 1)) + g 0 :=
      Finset.sum_range_succ' g n
    have h12 : ∑ k ∈ Finset.range n, g k + g n = (g 0 + ∑ k ∈ Finset.range n, g (k + 1)) := by
      rw [← h1, h2, add_comm]
    calc
      varEmpCovPre A Φ₀ ε n ω = ∑ k ∈ Finset.range n, g k := rfl
      _ = (g 0 + ∑ k ∈ Finset.range n, g (k + 1)) - g n := eq_sub_of_add_eq h12
      _ = (g 0 - g n) + ∑ k ∈ Finset.range n, g (k + 1) := by abel
      _ = varIsolTerm A Φ₀ ε n ω + ∑ k ∈ Finset.range n, g (k + 1) := by
        simp [varIsolTerm_def, g]
  have hstep :
      (∑ k ∈ Finset.range n, g (k + 1)) =
        A n * varEmpCovPre A Φ₀ ε n ω * (A n)ᵀ +
          A n * varMartTerm A Φ₀ ε n ω +
          (varMartTerm A Φ₀ ε n ω)ᵀ * (A n)ᵀ +
          varNoiseCov p ε n ω := by
    have hexp : ∀ k ∈ Finset.range n,
        g (k + 1) =
          A n * g k * (A n)ᵀ +
            A n * Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (arNoiseVec p ε (k + 1) ω) +
            (Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (arNoiseVec p ε (k + 1) ω))ᵀ *
              (A n)ᵀ +
            Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω) (arNoiseVec p ε (k + 1) ω) := fun k _ ↦
      vecMulVec_mulVec_add_self (A n) (varStateArray A Φ₀ ε n k ω) (arNoiseVec p ε (k + 1) ω)
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, varEmpCovPre_def, varMartTerm_eq_sum_range, varNoiseCov_eq_sum_range,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul]
  nth_rw 1 [htel]
  rw [hstep]
  abel

/-- **Kronecker-vectorized Sylvester equation**: for all `n : ℕ` and `ω : Ω`,
`(1 - A_n ⊗ₖ A_n) vec(S_{n, n-1}) = vec(T_n) + (1 ⊗ₖ A_n) vec(Z_n) + (A_n ⊗ₖ 1) vec(Z_nᵀ) +
vec(L_n)`. -/
theorem one_sub_kronecker_mulVec_vec_varEmpCovPre {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    (1 - A n ⊗ₖ A n).mulVec (varEmpCovPre A Φ₀ ε n ω).vec =
      (varIsolTerm A Φ₀ ε n ω).vec +
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A n).mulVec (varMartTerm A Φ₀ ε n ω).vec +
        (A n ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec (varMartTerm A Φ₀ ε n ω)ᵀ.vec +
        (varNoiseCov p ε n ω).vec := by
  have hS := congrArg Matrix.vec (varEmpCovPre_eq_sylvester A Φ₀ ε n ω)
  simp only [Matrix.vec_add] at hS
  have h1 : (A n ⊗ₖ A n).mulVec (varEmpCovPre A Φ₀ ε n ω).vec =
      (A n * varEmpCovPre A Φ₀ ε n ω * (A n)ᵀ).vec :=
    Matrix.kronecker_mulVec_vec (A n) (varEmpCovPre A Φ₀ ε n ω) (A n)
  have h2 : ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A n).mulVec (varMartTerm A Φ₀ ε n ω).vec =
      (A n * varMartTerm A Φ₀ ε n ω).vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]
  have h3 : (A n ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec (varMartTerm A Φ₀ ε n ω)ᵀ.vec =
      ((varMartTerm A Φ₀ ε n ω)ᵀ * (A n)ᵀ).vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, h2, h3, hS]
  abel

/-- Unscaled inverse Kronecker decomposition of `vec(S_{n, n-1})` when `1 - A_n ⊗ₖ A_n` is
invertible. -/
theorem vec_varEmpCovPre_eq_inv_mulVec {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    {n : ℕ} (hB : IsUnit (1 - A n ⊗ₖ A n)) (ω : Ω) :
    (varEmpCovPre A Φ₀ ε n ω).vec =
      (1 - A n ⊗ₖ A n)⁻¹.mulVec (varIsolTerm A Φ₀ ε n ω).vec +
        ((1 - A n ⊗ₖ A n)⁻¹ * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A n)).mulVec
          (varMartTerm A Φ₀ ε n ω).vec +
        ((1 - A n ⊗ₖ A n)⁻¹ * (A n ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))).mulVec
          (varMartTerm A Φ₀ ε n ω)ᵀ.vec +
        (1 - A n ⊗ₖ A n)⁻¹.mulVec (varNoiseCov p ε n ω).vec := by
  let B : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ := 1 - A n ⊗ₖ A n
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hlin := congrArg B⁻¹.mulVec (one_sub_kronecker_mulVec_vec_varEmpCovPre A Φ₀ ε n ω)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add] at hlin
  simpa only [B, Matrix.mulVec_mulVec] using hlin

/-- **Normalized vectorized variance decomposition**: for `n ≥ 1` with `1 - A_n ⊗ₖ A_n` invertible,
`vec(S_{n, n-1} / n)` decomposes into isolated, cross-martingale, transposed cross-martingale, and
innovation-covariance terms pre-multiplied by `(1 - A_n ⊗ₖ A_n)⁻¹`. -/
theorem vec_inv_smul_varEmpCovPre_eq {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    {n : ℕ} (_hn : 1 ≤ n) (hB : IsUnit (1 - A n ⊗ₖ A n)) (ω : Ω) :
    ((n : ℝ)⁻¹ • varEmpCovPre A Φ₀ ε n ω).vec =
      (1 - A n ⊗ₖ A n)⁻¹.mulVec ((n : ℝ)⁻¹ • varIsolTerm A Φ₀ ε n ω).vec +
        ((1 - A n ⊗ₖ A n)⁻¹ * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A n)).mulVec
          ((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).vec +
        ((1 - A n ⊗ₖ A n)⁻¹ * (A n ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))).mulVec
          ((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω)ᵀ.vec +
        (1 - A n ⊗ₖ A n)⁻¹.mulVec ((n : ℝ)⁻¹ • varNoiseCov p ε n ω).vec := by
  rw [Matrix.vec_smul, vec_varEmpCovPre_eq_inv_mulVec A Φ₀ ε hB ω,
    smul_add, smul_add, smul_add, Matrix.transpose_smul,
    Matrix.vec_smul, Matrix.vec_smul, Matrix.vec_smul, Matrix.vec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]

end VarianceDecomposition

/-! ### 3. Standing Noise Bundle, Canonical Row Filtration, and Martingale Structure -/

section NoiseAndFiltration

/-- Standing probabilistic hypotheses on the initial vectors `Φ₀ : ℕ → Ω → Fin p → ℝ` and scalar
innovations `ε : ℕ → Ω → ℝ` (active at positive indices `k + 1`) with positive innovation variance
`σSq > 0`: i.i.d. centered `L²` innovations `(ε_{k+1})_{k ≥ 0}`, square-integrable row initial
vectors `Φ_{n, 0}` independent of `(ε_{k+1})_{k ≥ 0}`, and `𝔼[‖Φ_{n, 0}‖²] / n → 0`. -/
structure IsNearlyUnstableNoise (p : ℕ) [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (σSq : ℝ) : Prop where
  /-- Every row initial vector `Φ₀ n` is measurable. -/
  measurable_init : ∀ n, Measurable (Φ₀ n)
  /-- Every active scalar innovation `ε (k + 1)` is measurable. -/
  measurable_noise : ∀ k, Measurable (ε (k + 1))
  /-- The sequence `(ε (k + 1))_{k : ℕ}` is mutually independent under `P`. -/
  indep_noise : iIndepFun (fun k : ℕ ↦ ε (k + 1)) P
  /-- Every `ε (k + 1)` has the same distribution as `ε 1` under `P`. -/
  ident_noise : ∀ k : ℕ, IdentDistrib (ε (k + 1)) (ε 1) P P
  /-- The innovation `ε 1` belongs to `L²(P)`. -/
  memLp_noise : MemLp (ε 1) 2 P
  /-- The innovation `ε 1` has mean zero. -/
  mean_zero : ∫ ω, ε 1 ω ∂P = 0
  /-- The innovation `ε 1` has second moment `σSq`. -/
  var_eq : ∫ ω, (ε 1 ω) ^ 2 ∂P = σSq
  /-- The innovation variance `σSq` is strictly positive. -/
  σSq_pos : 0 < σSq
  /-- Every row initial state `Φ₀ n` belongs to `L²(P)` in `EuclideanSpace ℝ (Fin p)`. -/
  memLp_init : ∀ n, MemLp (fun ω ↦ WithLp.toLp 2 (Φ₀ n ω)) 2 P
  /-- Every row initial state `Φ₀ n` is independent of the innovation sequence `(ε_{k+1})_{k ≥ 0}`.
  -/
  indep_init : ∀ n, IndepFun (Φ₀ n) (fun ω (k : ℕ) ↦ ε (k + 1) ω) P
  /-- The second moment of `Φ₀ n` grows slower than `n`: `𝔼[‖Φ₀ n‖²] / n → 0`. -/
  init_second_moment_o_n :
    Tendsto (fun n : ℕ ↦ (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 0)

@[simp, grind =]
theorem isNearlyUnstableNoise_iff {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ} :
    IsNearlyUnstableNoise p P Φ₀ ε σSq ↔
      (∀ n, Measurable (Φ₀ n)) ∧
      (∀ k, Measurable (ε (k + 1))) ∧
      iIndepFun (fun k : ℕ ↦ ε (k + 1)) P ∧
      (∀ k : ℕ, IdentDistrib (ε (k + 1)) (ε 1) P P) ∧
      MemLp (ε 1) 2 P ∧
      (∫ ω, ε 1 ω ∂P = 0) ∧
      (∫ ω, (ε 1 ω) ^ 2 ∂P = σSq) ∧
      0 < σSq ∧
      (∀ n, MemLp (fun ω ↦ WithLp.toLp 2 (Φ₀ n ω)) 2 P) ∧
      (∀ n, IndepFun (Φ₀ n) (fun ω (k : ℕ) ↦ ε (k + 1) ω) P) ∧
      Tendsto (fun n : ℕ ↦ (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- Every active innovation `ε (k + 1)` belongs to `L²(P)`. -/
theorem IsNearlyUnstableNoise.memLp_noise_succ {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (k : ℕ) :
    MemLp (ε (k + 1)) 2 P :=
  (h.ident_noise k).symm.memLp_snd h.memLp_noise

/-- Every active innovation `ε (k + 1)` is integrable on a finite measure space. -/
theorem IsNearlyUnstableNoise.integrable_noise_succ {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (k : ℕ) :
    Integrable (ε (k + 1)) P :=
  (h.memLp_noise_succ k).integrable one_le_two

/-- Every squared innovation `(ε (k + 1))²` is integrable under `P`. -/
theorem IsNearlyUnstableNoise.integrable_sq_noise_succ {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (k : ℕ) :
    Integrable (fun ω ↦ (ε (k + 1) ω) ^ 2) P :=
  (h.memLp_noise_succ k).integrable_sq

/-- Every active innovation `ε (k + 1)` has mean zero. -/
theorem IsNearlyUnstableNoise.integral_noise_succ {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (k : ℕ) :
    ∫ ω, ε (k + 1) ω ∂P = 0 := by
  rw [(h.ident_noise k).integral_eq, h.mean_zero]

/-- Every active innovation `ε (k + 1)` has second moment `σSq`. -/
theorem IsNearlyUnstableNoise.integral_sq_noise_succ {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (k : ℕ) :
    ∫ ω, (ε (k + 1) ω) ^ 2 ∂P = σSq := by
  have hid := (h.ident_noise k).comp (measurable_id.pow_const 2)
  exact hid.integral_eq.trans h.var_eq

/-- Convenience constructor for `IsNearlyUnstableNoise` when the initial second moments
`∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P` are uniformly bounded in `n` (covering zero, constant, and
identically distributed `L²` initial vectors). -/
theorem IsNearlyUnstableNoise.of_bdd_init {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hmeas_init : ∀ n, Measurable (Φ₀ n))
    (hmeas_noise : ∀ k, Measurable (ε (k + 1)))
    (hindep_noise : iIndepFun (fun k : ℕ ↦ ε (k + 1)) P)
    (hident_noise : ∀ k : ℕ, IdentDistrib (ε (k + 1)) (ε 1) P P)
    (hmemLp_noise : MemLp (ε 1) 2 P)
    (hmean_zero : ∫ ω, ε 1 ω ∂P = 0)
    (hvar_eq : ∫ ω, (ε 1 ω) ^ 2 ∂P = σSq)
    (hσSq_pos : 0 < σSq)
    (hmemLp_init : ∀ n, MemLp (fun ω ↦ WithLp.toLp 2 (Φ₀ n ω)) 2 P)
    (hindep_init : ∀ n, IndepFun (Φ₀ n) (fun ω (k : ℕ) ↦ ε (k + 1) ω) P)
    (hbdd : ∃ M : ℝ, ∀ n, ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P ≤ M) :
    IsNearlyUnstableNoise p P Φ₀ ε σSq := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨hmeas_init, hmeas_noise, hindep_noise, hident_noise, hmemLp_noise, hmean_zero,
    hvar_eq, hσSq_pos, hmemLp_init, hindep_init, ?_⟩
  let K : ℝ := max M 0
  have hK_lim : Tendsto (fun n : ℕ ↦ K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero ?_ ?_ hK_lim
  · intro n
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
  · intro n
    exact div_le_div_of_nonneg_right ((hM n).trans (le_max_left M 0)) (Nat.cast_nonneg n)

/-- Concrete non-degenerate model of `IsNearlyUnstableNoise` on `(ℕ → ℝ)` under the countable
product of standard Gaussian measures `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)`, with
random initial vector `Φ₀ n ω = Pi.single 0 (ω 0)` and innovations `ε k ω = ω k`. -/
theorem isNearlyUnstableNoise_gaussianInfinitePi (p : ℕ) [NeZero p] :
    IsNearlyUnstableNoise p (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)
      (fun _ ω ↦ Pi.single 0 (ω 0)) (fun k ω ↦ ω k) 1 := by
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  have heval (k : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k
  have hmem_coord (k : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω k) 2 P :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (heval k)
  have hsq_coord (k : ℕ) : ∫ ω : ℕ → ℝ, (ω k) ^ 2 ∂P = 1 := by
    have hmap : P.map (fun ω : ℕ → ℝ ↦ ω k) = gaussianReal 0 1 := (heval k).map_eq
    have hint : ∫ ω : ℕ → ℝ, (ω k) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(P.map (fun ω : ℕ → ℝ ↦ ω k)) :=
      (integral_map (φ := fun ω : ℕ → ℝ ↦ ω k) (measurable_pi_apply k).aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
    rw [hint, hmap, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  refine IsNearlyUnstableNoise.of_bdd_init
    (hmeas_init := fun _ ↦ measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simpa using measurable_pi_apply 0
      · simp [Pi.single_eq_of_ne hi])
    (hmeas_noise := fun k ↦ measurable_pi_apply (k + 1))
    (hindep_noise := (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ gaussianReal 0 1)).precomp Nat.succ_injective)
    (hident_noise := fun k ↦ Measure.identDistrib_eval_infinitePi (gaussianReal 0 1) (k + 1) 1)
    (hmemLp_noise := hmem_coord 1)
    (hmean_zero := by
      have hmap : P.map (fun ω : ℕ → ℝ ↦ ω 1) = gaussianReal 0 1 := (heval 1).map_eq
      have hint : ∫ ω : ℕ → ℝ, ω 1 ∂P = ∫ x : ℝ, x ∂(P.map (fun ω : ℕ → ℝ ↦ ω 1)) :=
        (integral_map (φ := fun ω : ℕ → ℝ ↦ ω 1) (measurable_pi_apply 1).aemeasurable
          continuous_id'.aestronglyMeasurable).symm
      rw [hint, hmap, integral_id_gaussianReal])
    (hvar_eq := hsq_coord 1)
    (hσSq_pos := zero_lt_one)
    (hmemLp_init := fun _ ↦ by
      have hcont : Continuous (fun x : ℝ ↦ (WithLp.toLp 2 (Pi.single (0 : Fin p) x) :
          EuclideanSpace ℝ (Fin p))) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          by_cases hi : i = 0
          · subst hi; simpa using continuous_id'
          · simpa [Pi.single_eq_of_ne hi] using continuous_const)
      refine (memLp_two_iff_integrable_sq_norm
        (hcont.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable).mpr ?_
      simpa [norm_toLp_single_zero, sq_abs] using (hmem_coord 0).integrable_sq)
    (hindep_init := fun _ ↦ by
      have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
        rw [Set.disjoint_singleton_left, Set.mem_Ici]
        omega
      have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℕ ↦ gaussianReal 0 1) hdisj
      have hφ : Measurable (fun z : ({0} : Set ℕ) → ℝ ↦
          (Pi.single (M := fun _ : Fin p ↦ ℝ) 0 (z ⟨0, rfl⟩))) :=
        measurable_pi_iff.mpr fun i ↦ by
          by_cases hi : i = 0
          · subst hi; simpa using measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ))
          · simp [Pi.single_eq_of_ne hi]
      have hψ : Measurable (fun z : Set.Ici 1 → ℝ ↦
          fun k : ℕ ↦ z ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k)⟩) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply
          (⟨k + 1, Nat.succ_le_succ (Nat.zero_le k)⟩ : Set.Ici 1)
      exact hdom.comp hφ hψ)
    (hbdd := ⟨1, fun _ ↦ by
      simp [sq_abs, hsq_coord 0]⟩)

/-- Intended-domain inhabitation check: for every dimension `p ≥ 1`, there exist a probability
space, a non-zero initial process `Φ₀`, and i.i.d. innovations `ε` satisfying
`IsNearlyUnstableNoise`. -/
theorem exists_isNearlyUnstableNoise_witness (p : ℕ) [NeZero p] :
    ∃ (P : Measure (ℕ → ℝ)) (Φ₀ : ℕ → (ℕ → ℝ) → Fin p → ℝ) (ε : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ IsNearlyUnstableNoise p P Φ₀ ε 1 ∧
        (∃ ω₁ ω₂ : ℕ → ℝ, Φ₀ 0 ω₁ ≠ Φ₀ 0 ω₂) := by
  refine ⟨Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1,
    fun _ ω ↦ Pi.single 0 (ω 0), fun k ω ↦ ω k, inferInstance,
    isNearlyUnstableNoise_gaussianInfinitePi p, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The canonical row filtration `ℱ_{n, k} = σ(Φ_{n, 0}, ε_1, …, ε_k)` intersected with the
ambient measurable space `mΩ` so that `arFiltration Φ₀ ε n` is a genuine `Filtration ℕ mΩ` without
carrying measurability proofs as parameters. Whenever `Φ₀ n` and `ε 1, …, ε k` are measurable,
`arFiltration Φ₀ ε n k` equals
`MeasurableSpace.comap (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i + 1) ω)) inferInstance`. -/
noncomputable def arFiltration {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) : Filtration ℕ mΩ where
  seq k :=
    MeasurableSpace.comap (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance ⊓ mΩ
  mono' j k hjk := by
    refine inf_le_inf_right mΩ ?_
    let proj : ((Fin p → ℝ) × (Fin k → ℝ)) → ((Fin p → ℝ) × (Fin j → ℝ)) :=
      fun q ↦ (q.1, fun i : Fin j ↦ q.2 ⟨i.val, i.isLt.trans_le hjk⟩)
    have hproj : Measurable proj :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun (i : Fin j) ↦
        (measurable_pi_apply (⟨i.val, i.isLt.trans_le hjk⟩ : Fin k)).comp measurable_snd)
    have hcomp : (fun ω ↦ (Φ₀ n ω, fun i : Fin j ↦ ε (i.val + 1) ω)) =
        proj ∘ (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' _ := inf_le_right

/-- Definitional formula for `arFiltration Φ₀ ε n k`. -/
theorem arFiltration_def {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) :
    arFiltration Φ₀ ε n k =
      (MeasurableSpace.comap (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance ⊓
        mΩ) := by
  rfl

/-- Whenever `Φ₀ n` and `ε 1, …, ε k` are measurable, `arFiltration Φ₀ ε n k` is the exact
pullback σ-algebra `σ(Φ_{n, 0}, ε_1, …, ε_k)`. -/
theorem arFiltration_apply_of_measurable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {n k : ℕ}
    (hΦ₀ : Measurable (Φ₀ n)) (hε : ∀ j < k, Measurable (ε (j + 1))) :
    arFiltration Φ₀ ε n k =
      MeasurableSpace.comap (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance := by
  rw [arFiltration_def, inf_eq_left]
  exact (hΦ₀.prodMk (measurable_pi_iff.mpr fun (i : Fin k) ↦ hε i.val i.isLt)).comap_le

private lemma varStateArray_measurable_in_tuple {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) :
    ∃ F : ((Fin p → ℝ) × (Fin k → ℝ)) → (Fin p → ℝ),
      Continuous F ∧
      ∀ ω, varStateArray A Φ₀ ε n k ω = F (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω) := by
  induction k with
  | zero =>
    exact ⟨Prod.fst, continuous_fst, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨F, hF_cont, hF_eq⟩ := ih
    let G : ((Fin p → ℝ) × (Fin (k + 1) → ℝ)) → (Fin p → ℝ) := fun q ↦
      (A n).mulVec (F (q.1, fun i : Fin k ↦ q.2 i.castSucc)) +
        Pi.single 0 (q.2 (Fin.last k))
    have hpre : Continuous (fun q : (Fin p → ℝ) × (Fin (k + 1) → ℝ) ↦
        (q.1, fun i : Fin k ↦ q.2 i.castSucc)) :=
      continuous_fst.prodMk
        (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_snd)
    have hmul : Continuous (fun v : Fin p → ℝ ↦ (A n).mulVec v) :=
      continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    have hsing : Continuous (fun q : (Fin p → ℝ) × (Fin (k + 1) → ℝ) ↦
        (Pi.single (M := fun _ : Fin p ↦ ℝ) 0 (q.2 (Fin.last k)))) :=
      continuous_pi fun i ↦ by
        by_cases hi : i = 0
        · subst hi
          have hlast : Continuous (fun q : (Fin p → ℝ) × (Fin (k + 1) → ℝ) ↦ q.2 (Fin.last k)) :=
            (continuous_apply (Fin.last k)).comp continuous_snd
          simpa using hlast
        · simpa [Pi.single_eq_of_ne hi] using continuous_const
    refine ⟨G, (hmul.comp (hF_cont.comp hpre)).add hsing, fun ω ↦ ?_⟩
    simp [G, varStateArray_succ, hF_eq ω, arNoiseVec_def]

/-- When `Φ₀ n` and `ε 1, …, ε k` are measurable, `varStateArray A Φ₀ ε n k` is strongly
measurable with respect to `arFiltration Φ₀ ε n k`. -/
theorem stronglyMeasurable_varStateArray_of_measurable {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] (A : ℕ → Matrix (Fin p) (Fin p) ℝ) {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {n k : ℕ} (hΦ₀ : Measurable (Φ₀ n))
    (hε : ∀ j < k, Measurable (ε (j + 1))) :
    StronglyMeasurable[arFiltration Φ₀ ε n k] (varStateArray A Φ₀ ε n k) := by
  obtain ⟨F, hF_cont, hF_eq⟩ := varStateArray_measurable_in_tuple A Φ₀ ε n k
  rw [arFiltration_apply_of_measurable hΦ₀ hε]
  have hsm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance]
      (fun ω ↦ F (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) :=
    hF_cont.stronglyMeasurable.comp_measurable (comap_measurable _)
  have heq : (varStateArray A Φ₀ ε n k) =
      fun ω ↦ F (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω) := funext hF_eq
  rw [heq]
  exact hsm

/-- Under `IsNearlyUnstableNoise`, `varStateArray A Φ₀ ε n k` is strongly measurable with respect
to `arFiltration Φ₀ ε n k`. -/
theorem IsNearlyUnstableNoise.stronglyMeasurable_varStateArray {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (n k : ℕ) :
    StronglyMeasurable[arFiltration Φ₀ ε n k] (varStateArray A Φ₀ ε n k) :=
  stronglyMeasurable_varStateArray_of_measurable A (h.measurable_init n)
    fun j _ ↦ h.measurable_noise j

/-- Under `IsNearlyUnstableNoise`, the `EuclideanSpace ℝ (Fin p)` state vector
`fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n k ω)` is strongly `arFiltration Φ₀ ε n k`-measurable.
-/
theorem IsNearlyUnstableNoise.stronglyMeasurable_toLp_varStateArray {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ}
    {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (n k : ℕ) :
    StronglyMeasurable[arFiltration Φ₀ ε n k]
      (fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n k ω)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp_stronglyMeasurable
    (h.stronglyMeasurable_varStateArray A n k)

/-- **Past-future independence along row `n`**: under a probability measure `P` and
`IsNearlyUnstableNoise`, the tuple `(Φ_{n, 0}, (ε_1, …, ε_k))` generating `arFiltration Φ₀ ε n k`
is independent of the next innovation `ε (k + 1)`. -/
theorem IsNearlyUnstableNoise.indepFun_init_prefix_noise_succ {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (n k : ℕ) :
    IndepFun (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) (ε (k + 1)) P := by
  let X : Ω → Fin p → ℝ := Φ₀ n
  let Y : Ω → Fin k → ℝ := fun ω i ↦ ε (i.val + 1) ω
  let Z : Ω → ℝ := ε (k + 1)
  have hX : Measurable X := h.measurable_init n
  have hY : Measurable Y := measurable_pi_iff.mpr fun (i : Fin k) ↦ h.measurable_noise i.val
  have hZ : Measurable Z := h.measurable_noise k
  have hYZ : IndepFun Y Z P := h.indep_noise.indepFun_prefix h.measurable_noise k
  have hproj : Measurable (fun s : ℕ → ℝ ↦ ((fun i : Fin k ↦ s i.val), s k)) :=
    (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply i.val).prodMk
      (measurable_pi_apply k)
  have hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P :=
    (h.indep_init n).comp measurable_id hproj
  have hXY : IndepFun X Y P := hX_YZ.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable]
  have hmap1 := hX_YZ.map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable
  have hmap2 := hYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable
  have hmap3 := hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hassoc : (fun ω ↦ (X ω, (Y ω, Z ω))) =
      MeasurableEquiv.prodAssoc ∘ (fun ω ↦ ((X ω, Y ω), Z ω)) := rfl
  have heq_assoc :
      (Measure.map (fun ω ↦ ((X ω, Y ω), Z ω)) P).map MeasurableEquiv.prodAssoc =
        ((Measure.map (fun a ↦ (X a, Y a)) P).prod (Measure.map Z P)).map
          MeasurableEquiv.prodAssoc := by
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hX.prodMk hY).prodMk hZ),
      ← hassoc, hmap1, hmap2, hmap3, ← Measure.prodAssoc_prod]
  exact MeasurableEquiv.prodAssoc.map_measurableEquiv_injective heq_assoc

/-- For any strongly measurable function `g : ℝ → E` into a Banach space `E`, the conditional
expectation of `g (ε (k + 1) ω)` given `arFiltration Φ₀ ε n k` is almost surely the constant
`∫ ω, g (ε (k + 1) ω) ∂P`. -/
theorem IsNearlyUnstableNoise.condExp_comp_noise_arFiltration_ae_eq {p : ℕ} [NeZero p]
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (n k : ℕ) {g : ℝ → E} (hg : StronglyMeasurable g) :
    P[fun ω ↦ g (ε (k + 1) ω) | arFiltration Φ₀ ε n k] =ᵐ[P]
      fun _ ↦ ∫ ω, g (ε (k + 1) ω) ∂P := by
  have hind : Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance) (arFiltration Φ₀ ε n k) P :=
    indep_of_indep_of_le_right (h.indepFun_init_prefix_noise_succ n k).symm inf_le_left
  exact condExp_indep_eq (h.measurable_noise k).comap_le ((arFiltration Φ₀ ε n).le k)
    (hg.comp_measurable (comap_measurable (ε (k + 1)))) hind

/-- **Martingale difference property of `ε (k + 1)`**: under `[IsProbabilityMeasure P]` and
`IsNearlyUnstableNoise`, `P[ε (k + 1) | arFiltration Φ₀ ε n k] =ᵐ[P] 0`. -/
theorem IsNearlyUnstableNoise.condExp_noise_arFiltration_ae_eq {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (n k : ℕ) :
    P[ε (k + 1) | arFiltration Φ₀ ε n k] =ᵐ[P] 0 := by
  refine (h.condExp_comp_noise_arFiltration_ae_eq n k stronglyMeasurable_id).trans ?_
  simp only [id_eq, h.integral_noise_succ k]
  rfl

/-- **Conditional homoscedasticity of `ε (k + 1)`**: under `[IsProbabilityMeasure P]` and
`IsNearlyUnstableNoise`, `P[(ε (k + 1))² | arFiltration Φ₀ ε n k] =ᵐ[P] fun _ ↦ σSq`. -/
theorem IsNearlyUnstableNoise.condExp_sq_noise_arFiltration_ae_eq {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (n k : ℕ) :
    P[fun ω ↦ (ε (k + 1) ω) ^ 2 | arFiltration Φ₀ ε n k] =ᵐ[P] fun _ ↦ σSq := by
  have hsm : StronglyMeasurable (fun x : ℝ ↦ x ^ 2) :=
    (continuous_pow 2).stronglyMeasurable
  refine (h.condExp_comp_noise_arFiltration_ae_eq n k hsm).trans ?_
  simp only [h.integral_sq_noise_succ k]
  rfl

end NoiseAndFiltration

/-! ### 4. Law of Large Numbers for `L_n` and Geometric-Decay Convergence in Probability -/

section HelpersForConvergence

lemma tendsto_measureReal_norm_ge_of_tendsto_integral_norm {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    {X : ℕ → Ω → E} (hmeas : ∀ n, Measurable (fun ω ↦ ‖X n ω‖))
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, ‖X n ω‖ ∂P) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ ‖X n ω‖}) atTop (𝓝 0) := by
  have hmarkov : ∀ᶠ n in atTop, P.real {ω | δ ≤ ‖X n ω‖} ≤ (∫ ω, ‖X n ω‖ ∂P) / δ := by
    filter_upwards [hint] with n hn
    let S : Set Ω := {ω | δ ≤ ‖X n ω‖}
    have hS : MeasurableSet S := measurableSet_Ici.preimage (hmeas n)
    have hind_int : Integrable (S.indicator fun _ ↦ δ) P :=
      (integrable_const δ).indicator hS
    have hle : ∀ ω, S.indicator (fun _ ↦ δ) ω ≤ ‖X n ω‖ := fun ω ↦ by
      by_cases hω : ω ∈ S
      · simp only [S, Set.indicator_of_mem hω]
        exact hω
      · simp [hω, norm_nonneg]
    have hint_le : ∫ ω, S.indicator (fun _ ↦ δ) ω ∂P ≤ ∫ ω, ‖X n ω‖ ∂P :=
      integral_mono hind_int hn hle
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at hint_le
    exact (le_div_iff₀ hδ).mpr (by simpa only [S] using hint_le)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hmarkov
    (by simpa [zero_div] using hlim.div_const δ)

lemma tendsto_measureReal_norm_ge_of_tendsto_integral_norm_sq {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    {X : ℕ → Ω → E} (hmeas : ∀ n, Measurable (fun ω ↦ ‖X n ω‖))
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖ ^ 2) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, ‖X n ω‖ ^ 2 ∂P) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ ‖X n ω‖}) atTop (𝓝 0) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hsq := tendsto_measureReal_norm_ge_of_tendsto_integral_norm
    (X := fun n ω ↦ ‖X n ω‖ ^ 2)
    (fun n ↦ ((hmeas n).pow_const 2).norm)
    (hint.mono fun n hn ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hn)
    (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hlim) hδ2
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hsq
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg (sq_nonneg _)] at hω ⊢
  exact pow_le_pow_left₀ hδ.le hω 2

private noncomputable def toLpMulVecCLM {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (M.mulVec v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }
    ‖M‖ (fun v ↦ norm_toLp_mulVec_le M v.ofLp)

private noncomputable def toLpMulVecSingleCLM (p : ℕ) [NeZero p]
    (M : Matrix (Fin p) (Fin p) ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (M.mulVec (Pi.single 0 x))
      map_add' := fun x y ↦ by ext i; simp [Pi.single_add, Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        ext i
        change (M.mulVec (Pi.single 0 (c * x))) i = c * (M.mulVec (Pi.single 0 x)) i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring }
    ‖M‖ (fun x ↦ by
      refine (norm_toLp_mulVec_le M _).trans ?_
      rw [norm_toLp_single_zero, Real.norm_eq_abs])

lemma memLp_toLp_mulVec_of_memLp {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : Matrix (Fin p) (Fin p) ℝ) {f : Ω → Fin p → ℝ}
    (hf : MemLp (fun ω ↦ WithLp.toLp 2 (f ω)) 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (M.mulVec (f ω))) 2 P :=
  (toLpMulVecCLM M).comp_memLp' hf

lemma memLp_toLp_mulVec_single_of_memLp {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (M : Matrix (Fin p) (Fin p) ℝ) {g : Ω → ℝ} (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (M.mulVec (Pi.single 0 (g ω)))) 2 P :=
  (toLpMulVecSingleCLM p M).comp_memLp' hg

private lemma integrable_sq_norm_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  simpa using hf.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)

lemma integrable_inner_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) P :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm (f ω) (g ω))

lemma norm_toLp_vec_eq_frobenius {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    ‖WithLp.toLp 2 M.vec‖ = ‖M‖ := by
  rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.vec]

end HelpersForConvergence

end Papers.arxiv_2211_03385

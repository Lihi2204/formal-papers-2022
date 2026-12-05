module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Taghibakhshi, Nicolas Nytko,
Tareq Zaman, Scott MacLachlan, Luke Olson, Matthew West, "Learning Interface Conditions
in Domain Decomposition Solvers", arXiv:2205.09833 (v1), https://arxiv.org/abs/2205.09833.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import PaperLib.Probability.Moments.UniformSphere

/-!
# Stochastic Spectral Loss and Optimality Guarantee for MLORAS

This module formalizes the mathematical theory of the Gelfand-relaxed stochastic spectral loss
from Section 3.1, Section 3.2, Section 4.2, and Appendix A of
*Learning Interface Conditions in Domain Decomposition Solvers* (`arXiv:2205.09833v1`), using
standard Lean axioms.

Given an error propagation matrix $T = I - M_{\mathrm{ORAS}} A \in \mathbb{R}^{n \times n}$,
its asymptotic convergence factor is governed by the complex eigenvalue spectral radius
$\rho(T) = \sup_{\lambda \in \sigma_{\mathbb{C}}(T)} |\lambda|$, expressed via Gelfand's
formula as $\rho(T) = \lim_{K \to \infty} \|T^K\|^{1/K}$. For any finite iteration count
$K \ge 1$, the $\ell^2$ operator norm power satisfies the upper bound
$$
  \rho(T) \le \|T^K\|^{1/K}
  = \sup_{x \neq 0} \left(\frac{\|T^K x\|}{\|x\|}\right)^{1/K}
  = \sup_{\|x\| = 1} \|T^K x\|^{1/K}.
$$
To evaluate this objective without computing an eigendecomposition of $(T^K)^T T^K$, the method
draws $m$ independent uniform samples $x_1, \dots, x_m$ on the unit Euclidean sphere
$S^{n-1} = \{x \in \mathbb{R}^n : \|x\| = 1\}$, computes the $K$-step stationary iteration norms
$Y = \{\|T^K x_1\|, \dots, \|T^K x_m\|\}$, and forms the maximum sample loss
$\mathcal{L} = \max(Y)$. We prove the subadditivity inequality for $K$-th roots
($x^{1/K} - y^{1/K} \le (x - y)^{1/K}$ for $0 \le y \le x$), establish the identity between the
complex spectral radius `realSpectralRadius` and `gelfandRadius` in the $\ell^2$ operator norm,
prove the Frobenius norm comparison and non-monotonicity with respect to `realSpectralRadius`,
and prove the probabilistic convergence theorem showing that $\max(Y)^{1/K}$ approximates
$\rho(T)$ within $\varepsilon$ with probability exceeding $1 - \delta$ for sufficiently large
$K$ and sample size $m > M$.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2205_09833`:

* `le_add_rpow_one_div_pow`: the binomial upper bound
  $x \le (y^{1/K} + (x - y)^{1/K})^K$ for $0 \le y \le x$ and $K > 0$.
* `rpow_one_div_sub_le_of_pos`, `rpow_one_div_sub_le`,
  `abs_rpow_one_div_sub_rpow_one_div_le`: subadditivity and Hölder continuity of
  $t \mapsto t^{1/K}$ on $[0, \infty)$.
* `norm_toEuclideanLin_pow_rpow_sub_le`, `abs_norm_toEuclideanLin_pow_rpow_sub_le`:
  the $K$-th root operator-power perturbation bound
  $\|T^K u\|^{1/K} - \|T^K v\|^{1/K} \le \|T^K\|^{1/K} \|u - v\|^{1/K}$.
* `realSpectralRadius`, `l2_opNorm_map_ofReal`, `realSpectralRadius_eq_gelfandRadius`:
  the complex eigenvalue spectral radius
  $\rho(T) = \sup_{\lambda \in \sigma_{\mathbb{C}}(T)} |\lambda|$ and its equality with the
  Gelfand radius in the real $\ell^2$ operator norm.
* `tendsto_pow_l2_opNorm_rpow_one_div`, `realSpectralRadius_le_pow_l2_opNorm_rpow`,
  `exists_mem_sphere_norm_toEuclideanLin_pow_eq`, `pow_l2_opNorm_rpow_eq_iSup_sphere`,
  `pow_l2_opNorm_rpow_eq_iSup_ne_zero`: Gelfand's limit formula, the finite-$K$ spectral radius
  relaxation, and its variational characterizations over the unit sphere and nonzero vectors.
* `frobeniusNorm`, `frobeniusNorm_eq_frobenius_norm`, `l2_opNorm_le_frobeniusNorm`,
  `realSpectralRadius_le_frobeniusNorm`,
  `exists_frobeniusNorm_lt_and_realSpectralRadius_gt_fin_two`: the Frobenius norm upper bound on
  the spectral radius and the $2 \times 2$ counterexample showing non-monotonicity.
* `stochasticSampleNorms`, `stochasticMaxLoss`, `stochasticMaxLoss_eq_max'`:
  the $K$-step sphere sample norms $Y_j = \|T^K x_j\|$ and the finite maximum loss
  $\mathcal{L} = \max(Y)$.
* `exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt`,
  `exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt_fin`:
  probabilistic convergence of $\max(Y)^{1/K}$ to $\rho(T)$ under independent uniform sphere
  sampling.

## Source correspondence

* Appendix A, Lemma 3 (, lines 535–545): `le_add_rpow_one_div_pow`,
  `rpow_one_div_sub_le_of_pos`, `rpow_one_div_sub_le`,
  `abs_rpow_one_div_sub_rpow_one_div_le`.
* Section 3.1, Equation (5) (, lines 318–324): `realSpectralRadius`,
  `realSpectralRadius_eq_gelfandRadius`, `tendsto_pow_l2_opNorm_rpow_one_div`,
  `realSpectralRadius_le_pow_l2_opNorm_rpow`, `pow_l2_opNorm_rpow_eq_iSup_ne_zero`,
  `pow_l2_opNorm_rpow_eq_iSup_sphere`.
* Section 3.1, Equation (6) (, lines 325–328):
  `l2_opNorm_eq_iSup_sphere`, `exists_mem_sphere_norm_toEuclideanLin_pow_eq`.
* Section 3.1 (line 318) & Section 4.2 (line 500): `frobeniusNorm`,
  `frobeniusNorm_eq_frobenius_norm`, `l2_opNorm_le_frobeniusNorm`,
  `realSpectralRadius_le_frobeniusNorm`,
  `exists_frobeniusNorm_lt_and_realSpectralRadius_gt_fin_two`.
* Section 3.2, Equations (8)–(10) (, lines 341–355):
  `stochasticSampleNorms`, `stochasticMaxLoss`, `stochasticMaxLoss_eq_max'`,
  `stochasticSampleNorms_le_pow_l2_opNorm`, `stochasticMaxLoss_le_pow_l2_opNorm`.
* Section 3.2, Theorem 1 (, lines 359–384):
  `norm_toEuclideanLin_pow_rpow_sub_le`, `abs_norm_toEuclideanLin_pow_rpow_sub_le`,
  `exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt`,
  `exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt_fin`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti.Probability
open scoped Topology ENNReal NNReal Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2205_09833

/-! ### Subadditivity of $K$-th roots (Appendix A, Lemma 3) -/

/-- For nonnegative real numbers $a, b \ge 0$ and a positive integer $K \ge 1$, the sum of $K$-th
powers is bounded above by the $K$-th power of the sum: $a^K + b^K \le (a + b)^K$. -/
private theorem add_pow_le_pow_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ {K : ℕ}, 0 < K → a ^ K + b ^ K ≤ (a + b) ^ K
  | 0, hK => absurd hK (lt_irrefl 0)
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := add_pow_le_pow_add ha hb (Nat.succ_pos m)
    have ham : 0 ≤ a ^ (m + 1) := pow_nonneg ha (m + 1)
    have hbm : 0 ≤ b ^ (m + 1) := pow_nonneg hb (m + 1)
    calc
      a ^ (m + 2) + b ^ (m + 2)
        ≤ (a ^ (m + 1) + b ^ (m + 1)) * (a + b) := by
          rw [pow_succ a (m + 1), pow_succ b (m + 1)]
          nlinarith [mul_nonneg ham hb, mul_nonneg hbm ha]
      _ ≤ (a + b) ^ (m + 1) * (a + b) :=
          mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = (a + b) ^ (m + 2) := (pow_succ (a + b) (m + 1)).symm

/-- For $0 \le y \le x$ and any positive integer $K > 0$,
$x \le (y^{1/K} + (x - y)^{1/K})^K$. -/
theorem le_add_rpow_one_div_pow {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) {K : ℕ} (hK : 0 < K) :
    x ≤ (y ^ (1 / (K : ℝ)) + (x - y) ^ (1 / (K : ℝ))) ^ K := by
  have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
  have hK₀ : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hyK : (y ^ (1 / (K : ℝ))) ^ K = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, one_div_mul_cancel hK₀, Real.rpow_one]
  have hxyK : ((x - y) ^ (1 / (K : ℝ))) ^ K = x - y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxy, one_div_mul_cancel hK₀, Real.rpow_one]
  calc
    x = y + (x - y) := (add_sub_cancel y x).symm
    _ = (y ^ (1 / (K : ℝ))) ^ K + ((x - y) ^ (1 / (K : ℝ))) ^ K := by rw [hyK, hxyK]
    _ ≤ (y ^ (1 / (K : ℝ)) + (x - y) ^ (1 / (K : ℝ))) ^ K :=
      add_pow_le_pow_add (Real.rpow_nonneg hy _) (Real.rpow_nonneg hxy _) hK

/-- For $0 \le y \le x$ and any positive integer $K > 0$,
$x^{1/K} - y^{1/K} \le (x - y)^{1/K}$. -/
theorem rpow_one_div_sub_le_of_pos {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) {K : ℕ} (hK : 0 < K) :
    x ^ (1 / (K : ℝ)) - y ^ (1 / (K : ℝ)) ≤ (x - y) ^ (1 / (K : ℝ)) := by
  have hx : 0 ≤ x := hy.trans hyx
  have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
  have hK₀ : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum_nonneg : 0 ≤ y ^ (1 / (K : ℝ)) + (x - y) ^ (1 / (K : ℝ)) :=
    add_nonneg (Real.rpow_nonneg hy _) (Real.rpow_nonneg hxy _)
  have hle := Real.rpow_le_rpow hx (le_add_rpow_one_div_pow hy hyx hK)
    (one_div_nonneg.mpr (Nat.cast_nonneg K))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg, mul_one_div_cancel hK₀,
    Real.rpow_one] at hle
  linarith

/-- Subadditivity of the $K$-th root on nonnegative reals: for $0 \le y \le x$ and any
$K \in \mathbb{N}$, $x^{1/K} - y^{1/K} \le (x - y)^{1/K}$. -/
theorem rpow_one_div_sub_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (K : ℕ) :
    x ^ (1 / (K : ℝ)) - y ^ (1 / (K : ℝ)) ≤ (x - y) ^ (1 / (K : ℝ)) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · exact rpow_one_div_sub_le_of_pos hy hyx (Nat.pos_of_ne_zero hK)

/-- Hölder continuity of the $K$-th root on $[0, \infty)$: for $x, y \ge 0$ and any
$K \in \mathbb{N}$, $|x^{1/K} - y^{1/K}| \le |x - y|^{1/K}$. -/
theorem abs_rpow_one_div_sub_rpow_one_div_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (K : ℕ) :
    |x ^ (1 / (K : ℝ)) - y ^ (1 / (K : ℝ))| ≤ |x - y| ^ (1 / (K : ℝ)) := by
  rcases le_total y x with hyx | hxy
  · have hpow : y ^ (1 / (K : ℝ)) ≤ x ^ (1 / (K : ℝ)) :=
      Real.rpow_le_rpow hy hyx (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact rpow_one_div_sub_le hy hyx K
  · have hpow : x ^ (1 / (K : ℝ)) ≤ y ^ (1 / (K : ℝ)) :=
      Real.rpow_le_rpow hx hxy (by positivity)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpow),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact rpow_one_div_sub_le hx hxy K

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For any square matrix $T$, vectors $u, v$ in Euclidean space, and $K \in \mathbb{N}$,
$\bigl|\|T^K u\|^{1/K} - \|T^K v\|^{1/K}\bigr| \le \|T^K\|^{1/K} \|u - v\|^{1/K}$. -/
theorem abs_norm_toEuclideanLin_pow_rpow_sub_le (T : Matrix I I ℝ)
    (u v : EuclideanSpace ℝ I) (K : ℕ) :
    |‖(T ^ K).toEuclideanLin u‖ ^ (1 / (K : ℝ)) - ‖(T ^ K).toEuclideanLin v‖ ^ (1 / (K : ℝ))| ≤
      ‖T ^ K‖ ^ (1 / (K : ℝ)) * ‖u - v‖ ^ (1 / (K : ℝ)) := by
  have h1 := abs_rpow_one_div_sub_rpow_one_div_le
    (norm_nonneg ((T ^ K).toEuclideanLin u)) (norm_nonneg ((T ^ K).toEuclideanLin v)) K
  have h2 : |‖(T ^ K).toEuclideanLin u‖ - ‖(T ^ K).toEuclideanLin v‖| ≤
      ‖T ^ K‖ * ‖u - v‖ := by
    calc
      |‖(T ^ K).toEuclideanLin u‖ - ‖(T ^ K).toEuclideanLin v‖|
        ≤ ‖(T ^ K).toEuclideanLin u - (T ^ K).toEuclideanLin v‖ := abs_norm_sub_norm_le _ _
      _ = ‖(T ^ K).toEuclideanLin (u - v)‖ := by rw [← map_sub]
      _ ≤ ‖T ^ K‖ * ‖u - v‖ := (T ^ K).l2_opNorm_mulVec (u - v)
  calc
    |‖(T ^ K).toEuclideanLin u‖ ^ (1 / (K : ℝ)) - ‖(T ^ K).toEuclideanLin v‖ ^ (1 / (K : ℝ))|
      ≤ |‖(T ^ K).toEuclideanLin u‖ - ‖(T ^ K).toEuclideanLin v‖| ^ (1 / (K : ℝ)) := h1
    _ ≤ (‖T ^ K‖ * ‖u - v‖) ^ (1 / (K : ℝ)) :=
      Real.rpow_le_rpow (abs_nonneg _) h2 (by positivity)
    _ = ‖T ^ K‖ ^ (1 / (K : ℝ)) * ‖u - v‖ ^ (1 / (K : ℝ)) :=
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

/-- For any square matrix $T$, vectors $u, v$ in Euclidean space, and $K \in \mathbb{N}$,
$\|T^K u\|^{1/K} - \|T^K v\|^{1/K} \le \|T^K\|^{1/K} \|u - v\|^{1/K}$. -/
theorem norm_toEuclideanLin_pow_rpow_sub_le (T : Matrix I I ℝ)
    (u v : EuclideanSpace ℝ I) (K : ℕ) :
    ‖(T ^ K).toEuclideanLin u‖ ^ (1 / (K : ℝ)) - ‖(T ^ K).toEuclideanLin v‖ ^ (1 / (K : ℝ)) ≤
      ‖T ^ K‖ ^ (1 / (K : ℝ)) * ‖u - v‖ ^ (1 / (K : ℝ)) :=
  (le_abs_self _).trans (abs_norm_toEuclideanLin_pow_rpow_sub_le T u v K)

/-! ### True complex spectral radius and Gelfand's formula -/

/-- The complex eigenvalue spectral radius
$\rho(T) = \sup_{\lambda \in \sigma_{\mathbb{C}}(T)} |\lambda|$ of a real square matrix $T$,
defined as the spectral radius of its complexification
$T_{\mathbb{C}} = \mathrm{map}(\mathbb{R} \hookrightarrow \mathbb{C}, T)$. -/
def realSpectralRadius (T : Matrix I I ℝ) : ℝ :=
  (spectralRadius ℂ (T.map Complex.ofReal)).toReal

omit [DecidableEq I] in
/-- Explicit formula for `realSpectralRadius`. -/
theorem realSpectralRadius_def (T : Matrix I I ℝ) :
    realSpectralRadius T = (spectralRadius ℂ (T.map Complex.ofReal)).toReal := by
  rw [realSpectralRadius]

omit [DecidableEq I] in
/-- The spectral radius of a real square matrix is nonnegative. -/
@[simp]
theorem realSpectralRadius_nonneg (T : Matrix I I ℝ) :
    0 ≤ realSpectralRadius T :=
  ENNReal.toReal_nonneg

/-- Complexification preserves the $\ell^2$ operator norm of a real square matrix:
$\|T_{\mathbb{C}}\| = \|T\|$. -/
theorem l2_opNorm_map_ofReal (T : Matrix I I ℝ) :
    ‖T.map Complex.ofReal‖ = ‖T‖ := by
  apply le_antisymm
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z ↦ ?_
    let x : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
    let y : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
    have hre (i : I) :
        ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (T.map Complex.ofReal) z).ofLp i).re =
          (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x).ofLp i := by
      simp [x, Matrix.mulVec, dotProduct]
    have him (i : I) :
        ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (T.map Complex.ofReal) z).ofLp i).im =
          (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T y).ofLp i := by
      simp [y, Matrix.mulVec, dotProduct]
    have hnorm_z : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      simp [x, y, sq]
    have hnorm_Tz :
        ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (T.map Complex.ofReal) z‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x‖ ^ 2 +
            ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply, hre i, him i,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hx_le : ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x‖ ≤ ‖T‖ * ‖x‖ := by
      rw [Matrix.cstar_norm_def]
      exact ContinuousLinearMap.le_opNorm _ x
    have hy_le : ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T y‖ ≤ ‖T‖ * ‖y‖ := by
      rw [Matrix.cstar_norm_def]
      exact ContinuousLinearMap.le_opNorm _ y
    have hsq :
        ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (T.map Complex.ofReal) z‖ ^ 2 ≤
          (‖T‖ * ‖z‖) ^ 2 := by
      rw [hnorm_Tz]
      have hx_sq : ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hx_le
      have hy_sq : ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T y‖ ^ 2 ≤ (‖T‖ * ‖y‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hy_le
      calc
        ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x‖ ^ 2 +
            ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T y‖ ^ 2
          ≤ (‖T‖ * ‖x‖) ^ 2 + (‖T‖ * ‖y‖) ^ 2 := add_le_add hx_sq hy_sq
        _ = ‖T‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
        _ = ‖T‖ ^ 2 * ‖z‖ ^ 2 := by rw [hnorm_z]
        _ = (‖T‖ * ‖z‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T.map Complex.ofReal)) fun x ↦ ?_
    let z : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
    have hz_norm : ‖z‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [z]
    have hTz_norm :
        ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (T.map Complex.ofReal) z‖ =
          ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord :
          (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (T.map Complex.ofReal) z).ofLp i =
            (((Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x).ofLp i : ℝ) : ℂ) := by
        simp [z, Matrix.mulVec, dotProduct]
      rw [hcoord, Complex.norm_real]
    calc
      ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x‖
        = ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (T.map Complex.ofReal) z‖ := hTz_norm.symm
      _ ≤ ‖T.map Complex.ofReal‖ * ‖z‖ := by
          rw [Matrix.cstar_norm_def]
          exact ContinuousLinearMap.le_opNorm _ z
      _ = ‖T.map Complex.ofReal‖ * ‖x‖ := by rw [hz_norm]

/-- The complex eigenvalue spectral radius `realSpectralRadius T` equals the Gelfand radius
`gelfandRadius T` in the real $\ell^2$ operator norm. -/
theorem realSpectralRadius_eq_gelfandRadius (T : Matrix I I ℝ) :
    realSpectralRadius T = gelfandRadius T := by
  have hpow (n : ℕ) : (T.map Complex.ofReal) ^ n = (T ^ n).map Complex.ofReal := by
    change Complex.ofRealHom.mapMatrix T ^ n = Complex.ofRealHom.mapMatrix (T ^ n)
    exact (map_pow Complex.ofRealHom.mapMatrix T n).symm
  have hnorm_pow (n : ℕ) : ‖(T.map Complex.ofReal) ^ n‖ = ‖T ^ n‖ := by
    rw [hpow n, l2_opNorm_map_ofReal]
  rw [realSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  exact gelfandRadius_eq_of_norm_pow_eq hnorm_pow

omit [DecidableEq I] in
/-- The spectral radius of the zero matrix is zero. -/
@[simp, grind =]
theorem realSpectralRadius_zero :
    realSpectralRadius (0 : Matrix I I ℝ) = 0 := by
  classical
  rw [realSpectralRadius_eq_gelfandRadius, gelfandRadius_zero]

/-- **Gelfand's formula** for a real square matrix in the $\ell^2$ operator norm:
$\lim_{K \to \infty} \|T^K\|^{1/K} = \rho(T)$. -/
theorem tendsto_pow_l2_opNorm_rpow_one_div (T : Matrix I I ℝ) :
    Tendsto (fun K : ℕ ↦ ‖T ^ K‖ ^ (1 / (K : ℝ))) atTop (𝓝 (realSpectralRadius T)) := by
  rw [realSpectralRadius_eq_gelfandRadius]
  simpa only [one_div] using tendsto_gelfandRadius T

/-- For any $K \neq 0$, the spectral radius $\rho(T)$ is bounded above by $\|T^K\|^{1/K}$ in the
$\ell^2$ operator norm. -/
theorem realSpectralRadius_le_pow_l2_opNorm_rpow (T : Matrix I I ℝ) {K : ℕ} (hK : K ≠ 0) :
    realSpectralRadius T ≤ ‖T ^ K‖ ^ (1 / (K : ℝ)) := by
  rw [realSpectralRadius_eq_gelfandRadius]
  simpa only [one_div] using gelfandRadius_le_norm_pow T hK

/-- On a nonempty finite index type, the $\ell^2$ operator norm of a matrix $A$ is attained at a
point on the unit Euclidean sphere. -/
theorem exists_mem_sphere_norm_toEuclideanLin_eq [Nonempty I] (A : Matrix I I ℝ) :
    ∃ x : sphere (0 : EuclideanSpace ℝ I) 1, ‖A.toEuclideanLin x.1‖ = ‖A‖ := by
  obtain ⟨v, hv, _, hnorm⟩ := A.exists_unit_eigenvector_conjTranspose_mul_self
  exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv⟩, hnorm⟩

/-- On a nonempty finite index type, the $\ell^2$ operator norm of $T^K$ is attained at a point on
the unit Euclidean sphere: $\exists x^* \in S^{n-1}, \|T^K x^*\| = \|T^K\|$. -/
theorem exists_mem_sphere_norm_toEuclideanLin_pow_eq [Nonempty I] (T : Matrix I I ℝ) (K : ℕ) :
    ∃ x : sphere (0 : EuclideanSpace ℝ I) 1, ‖(T ^ K).toEuclideanLin x.1‖ = ‖T ^ K‖ :=
  exists_mem_sphere_norm_toEuclideanLin_eq (T ^ K)

/-- For any point $x$ on the unit Euclidean sphere, $\|A x\| \le \|A\|$. -/
theorem norm_toEuclideanLin_le_l2_opNorm_of_mem_sphere (A : Matrix I I ℝ)
    (x : sphere (0 : EuclideanSpace ℝ I) 1) :
    ‖A.toEuclideanLin x.1‖ ≤ ‖A‖ := by
  have hx : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  have hle : ‖A.toEuclideanLin x.1‖ ≤ ‖A‖ * ‖x.1‖ := A.l2_opNorm_mulVec x.1
  simpa only [hx, mul_one] using hle

/-- On a nonempty index type, the $\ell^2$ operator norm of $A$ equals the supremum of $\|A x\|$
over the unit Euclidean sphere. -/
theorem l2_opNorm_eq_iSup_sphere [Nonempty I] (A : Matrix I I ℝ) :
    ‖A‖ = ⨆ x : sphere (0 : EuclideanSpace ℝ I) 1, ‖A.toEuclideanLin x.1‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_mem_sphere_norm_toEuclideanLin_eq A
  have : Nonempty (sphere (0 : EuclideanSpace ℝ I) 1) := ⟨x₀⟩
  have hbdd : BddAbove (range fun x : sphere (0 : EuclideanSpace ℝ I) 1 ↦
      ‖A.toEuclideanLin x.1‖) :=
    ⟨‖A‖, forall_mem_range.mpr (norm_toEuclideanLin_le_l2_opNorm_of_mem_sphere A)⟩
  apply le_antisymm
  · rw [← hx₀]
    exact le_ciSup hbdd x₀
  · exact ciSup_le (norm_toEuclideanLin_le_l2_opNorm_of_mem_sphere A)

/-- Variational characterization of $\|T^K\|^{1/K}$ over the unit Euclidean sphere:
$\|T^K\|^{1/K} = \sup_{\|x\| = 1} \|T^K x\|^{1/K}$. -/
theorem pow_l2_opNorm_rpow_eq_iSup_sphere [Nonempty I] (T : Matrix I I ℝ) (K : ℕ) :
    ‖T ^ K‖ ^ (1 / (K : ℝ)) =
      ⨆ x : sphere (0 : EuclideanSpace ℝ I) 1, ‖(T ^ K).toEuclideanLin x.1‖ ^ (1 / (K : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := exists_mem_sphere_norm_toEuclideanLin_pow_eq T K
  have : Nonempty (sphere (0 : EuclideanSpace ℝ I) 1) := ⟨x₀⟩
  have hle (x : sphere (0 : EuclideanSpace ℝ I) 1) :
      ‖(T ^ K).toEuclideanLin x.1‖ ^ (1 / (K : ℝ)) ≤ ‖T ^ K‖ ^ (1 / (K : ℝ)) :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_toEuclideanLin_le_l2_opNorm_of_mem_sphere (T ^ K) x) (by positivity)
  have hbdd : BddAbove (range fun x : sphere (0 : EuclideanSpace ℝ I) 1 ↦
      ‖(T ^ K).toEuclideanLin x.1‖ ^ (1 / (K : ℝ))) :=
    ⟨‖T ^ K‖ ^ (1 / (K : ℝ)), forall_mem_range.mpr hle⟩
  apply le_antisymm
  · calc
      ‖T ^ K‖ ^ (1 / (K : ℝ)) = ‖(T ^ K).toEuclideanLin x₀.1‖ ^ (1 / (K : ℝ)) := by rw [hx₀]
      _ ≤ ⨆ x : sphere (0 : EuclideanSpace ℝ I) 1,
          ‖(T ^ K).toEuclideanLin x.1‖ ^ (1 / (K : ℝ)) := le_ciSup hbdd x₀
  · exact ciSup_le hle

/-- Variational characterization of $\|T^K\|^{1/K}$ over nonzero Euclidean vectors:
$\|T^K\|^{1/K} = \sup_{x \neq 0} (\|T^K x\| / \|x\|)^{1/K}$. -/
theorem pow_l2_opNorm_rpow_eq_iSup_ne_zero [Nonempty I] (T : Matrix I I ℝ) (K : ℕ) :
    ‖T ^ K‖ ^ (1 / (K : ℝ)) =
      ⨆ x : {v : EuclideanSpace ℝ I // v ≠ 0},
        (‖(T ^ K).toEuclideanLin x.1‖ / ‖x.1‖) ^ (1 / (K : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := exists_mem_sphere_norm_toEuclideanLin_pow_eq T K
  have hx₀_norm : ‖x₀.1‖ = 1 := norm_eq_of_mem_sphere x₀
  have hx₀_ne : x₀.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₀_norm]; exact one_ne_zero)
  let y₀ : {v : EuclideanSpace ℝ I // v ≠ 0} := ⟨x₀.1, hx₀_ne⟩
  have : Nonempty {v : EuclideanSpace ℝ I // v ≠ 0} := ⟨y₀⟩
  have hle (x : {v : EuclideanSpace ℝ I // v ≠ 0}) :
      (‖(T ^ K).toEuclideanLin x.1‖ / ‖x.1‖) ^ (1 / (K : ℝ)) ≤ ‖T ^ K‖ ^ (1 / (K : ℝ)) := by
    have hdiv : ‖(T ^ K).toEuclideanLin x.1‖ / ‖x.1‖ ≤ ‖T ^ K‖ :=
      (div_le_iff₀ (norm_pos_iff.mpr x.2)).mpr ((T ^ K).l2_opNorm_mulVec x.1)
    exact Real.rpow_le_rpow (by positivity) hdiv (by positivity)
  have hbdd : BddAbove (range fun x : {v : EuclideanSpace ℝ I // v ≠ 0} ↦
      (‖(T ^ K).toEuclideanLin x.1‖ / ‖x.1‖) ^ (1 / (K : ℝ))) :=
    ⟨‖T ^ K‖ ^ (1 / (K : ℝ)), forall_mem_range.mpr hle⟩
  apply le_antisymm
  · calc
      ‖T ^ K‖ ^ (1 / (K : ℝ))
        = (‖(T ^ K).toEuclideanLin y₀.1‖ / ‖y₀.1‖) ^ (1 / (K : ℝ)) := by
          rw [show y₀.1 = x₀.1 from rfl, hx₀, hx₀_norm, div_one]
      _ ≤ ⨆ x : {v : EuclideanSpace ℝ I // v ≠ 0},
          (‖(T ^ K).toEuclideanLin x.1‖ / ‖x.1‖) ^ (1 / (K : ℝ)) := le_ciSup hbdd y₀
  · exact ciSup_le hle

/-! ### Frobenius norm bounds and non-monotonicity with respect to the spectral radius -/

/-- The Frobenius norm $\|A\|_F = \sqrt{\sum_{i, j} A_{i j}^2}$ of a real matrix. -/
def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2)

/-- Explicit formula for `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
  rw [frobeniusNorm]

/-- The Frobenius norm of a real matrix is nonnegative. -/
@[simp]
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp, grind =]
theorem frobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusNorm]

/-- The square of the Frobenius norm equals the sum of squared entries. -/
@[simp, grind =]
theorem sq_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `frobeniusNorm` agrees with Mathlib's scoped `Matrix.Norms.Frobenius` norm. -/
theorem frobeniusNorm_eq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    frobeniusNorm A =
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  rw [Matrix.frobenius_norm_def, frobeniusNorm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The $\ell^2$ operator norm of a real square matrix is bounded above by its Frobenius norm:
$\|T\| \le \|T\|_F$. -/
theorem l2_opNorm_le_frobeniusNorm (T : Matrix I I ℝ) :
    ‖T‖ ≤ frobeniusNorm T := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg T) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) T x‖ ^ 2 ≤
      (frobeniusNorm T * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, sq_frobeniusNorm, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanCLM_apply_apply]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (T i) x
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg T) (norm_nonneg _))).mp hsq

omit [DecidableEq I] in
/-- The spectral radius $\rho(T)$ is bounded above by the Frobenius norm $\|T\|_F$. -/
theorem realSpectralRadius_le_frobeniusNorm (T : Matrix I I ℝ) :
    realSpectralRadius T ≤ frobeniusNorm T := by
  classical
  rw [realSpectralRadius_eq_gelfandRadius]
  exact (gelfandRadius_le_norm T).trans (l2_opNorm_le_frobeniusNorm T)

/-- Minimizing the Frobenius norm does not minimize the spectral radius: there exist $2 \times 2$
real matrices $T_1, T_2$ such that $\|T_1\|_F < \|T_2\|_F$ while $\rho(T_2) < \rho(T_1)$. -/
theorem exists_frobeniusNorm_lt_and_realSpectralRadius_gt_fin_two :
    ∃ T₁ T₂ : Matrix (Fin 2) (Fin 2) ℝ,
      frobeniusNorm T₁ < frobeniusNorm T₂ ∧ realSpectralRadius T₂ < realSpectralRadius T₁ := by
  let T₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let T₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  refine ⟨T₁, T₂, ?_, ?_⟩
  · have hF₁ : frobeniusNorm T₁ = Real.sqrt (1 / 2) := by
      simp [T₁, frobeniusNorm, Fin.sum_univ_two]
      norm_num
    have hF₂ : frobeniusNorm T₂ = Real.sqrt 1 := by
      simp [T₂, frobeniusNorm, Fin.sum_univ_two]
    rw [hF₁, hF₂]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [realSpectralRadius_eq_gelfandRadius, realSpectralRadius_eq_gelfandRadius]
    have hρ₁ : gelfandRadius T₁ = 1 / 2 := by
      rw [gelfandRadius_smul, gelfandRadius_one, Real.norm_of_nonneg (by norm_num)]
      ring
    have hT₂_sq : T₂ ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [T₂, sq, Matrix.mul_apply, Fin.sum_univ_two]
    have hρ₂ : gelfandRadius T₂ = 0 := by
      have hsq : gelfandRadius T₂ ^ 2 = 0 := by
        rw [← gelfandRadius_pow T₂ 2, hT₂_sq, gelfandRadius_zero]
      exact sq_eq_zero_iff.mp hsq
    rw [hρ₁, hρ₂]
    norm_num

/-! ### Stochastic sample norms, maximum loss, and Theorem 1 -/

/-- The $j$-th $K$-step stationary iteration sample norm $Y_j = \|T^K x_j\|$ for a sample
$x = (x_1, \dots, x_m)$ of points on the unit Euclidean sphere. -/
def stochasticSampleNorms (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) (j : Fin m) : ℝ :=
  ‖(T ^ K).toEuclideanLin (x j).1‖

/-- Explicit function-level formula for `stochasticSampleNorms`. -/
theorem stochasticSampleNorms_def (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) :
    stochasticSampleNorms T K x = fun j ↦ ‖(T ^ K).toEuclideanLin (x j).1‖ := by
  funext j
  rw [stochasticSampleNorms]

/-- Evaluation simp lemma for `stochasticSampleNorms`. -/
@[simp, grind =]
theorem stochasticSampleNorms_apply (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) (j : Fin m) :
    stochasticSampleNorms T K x j = ‖(T ^ K).toEuclideanLin (x j).1‖ := by
  rw [stochasticSampleNorms]

/-- Each sample norm $\|T^K x_j\|$ is nonnegative. -/
theorem stochasticSampleNorms_nonneg (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) (j : Fin m) :
    0 ≤ stochasticSampleNorms T K x j :=
  norm_nonneg _

/-- Since $\|x_j\| = 1$, each sample norm $\|T^K x_j\|$ is a lower bound for $\|T^K\|$. -/
theorem stochasticSampleNorms_le_pow_l2_opNorm (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) (j : Fin m) :
    stochasticSampleNorms T K x j ≤ ‖T ^ K‖ :=
  norm_toEuclideanLin_le_l2_opNorm_of_mem_sphere (T ^ K) (x j)

/-- The stochastic maximum loss $\mathcal{L} = \max_{1 \le j \le m} \|T^K x_j\|$ over $m$ unit
sphere samples. -/
def stochasticMaxLoss (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) : ℝ :=
  ⨆ j : Fin m, stochasticSampleNorms T K x j

/-- Explicit formula for `stochasticMaxLoss`. -/
theorem stochasticMaxLoss_def (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) :
    stochasticMaxLoss T K x = ⨆ j : Fin m, stochasticSampleNorms T K x j := by
  rw [stochasticMaxLoss]

/-- Each sample norm $Y_j = \|T^K x_j\|$ is bounded above by the maximum loss $\max(Y)$. -/
theorem stochasticSampleNorms_le_stochasticMaxLoss (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) (j : Fin m) :
    stochasticSampleNorms T K x j ≤ stochasticMaxLoss T K x :=
  le_ciSup (Set.finite_range _).bddAbove j

/-- The stochastic maximum loss $\mathcal{L}$ is nonnegative. -/
@[simp]
theorem stochasticMaxLoss_nonneg (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) :
    0 ≤ stochasticMaxLoss T K x := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hne
  · simp [stochasticMaxLoss]
  · obtain ⟨j₀⟩ := hne
    exact (stochasticSampleNorms_nonneg T K x j₀).trans
      (stochasticSampleNorms_le_stochasticMaxLoss T K x j₀)

/-- The stochastic maximum loss $\max(Y)$ is bounded above by $\|T^K\|$. -/
theorem stochasticMaxLoss_le_pow_l2_opNorm (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) :
    stochasticMaxLoss T K x ≤ ‖T ^ K‖ := by
  rcases isEmpty_or_nonempty (Fin m) with hm | _
  · simp [stochasticMaxLoss]
  · exact ciSup_le (stochasticSampleNorms_le_pow_l2_opNorm T K x)

/-- The $K$-th root of the stochastic maximum loss satisfies $\max(Y)^{1/K} \le \|T^K\|^{1/K}$. -/
theorem stochasticMaxLoss_rpow_le_pow_l2_opNorm_rpow (T : Matrix I I ℝ) (K : ℕ) {m : ℕ}
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) :
    (stochasticMaxLoss T K x) ^ (1 / (K : ℝ)) ≤ ‖T ^ K‖ ^ (1 / (K : ℝ)) :=
  Real.rpow_le_rpow (stochasticMaxLoss_nonneg T K x)
    (stochasticMaxLoss_le_pow_l2_opNorm T K x) (by positivity)

/-- For $m > 0$, `stochasticMaxLoss` coincides with the finite maximum `Finset.max'` over the
sample set $Y = \{\|T^K x_1\|, \dots, \|T^K x_m\|\}$. -/
theorem stochasticMaxLoss_eq_max' (T : Matrix I I ℝ) (K : ℕ) {m : ℕ} (hm : 0 < m)
    (x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1) :
    stochasticMaxLoss T K x =
      (Finset.univ.image (stochasticSampleNorms T K x)).max'
        (Finset.Nonempty.image (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) _) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  apply le_antisymm
  · rw [stochasticMaxLoss_def]
    refine ciSup_le fun j ↦ Finset.le_max' _ _ ?_
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact stochasticSampleNorms_le_stochasticMaxLoss T K x j

/-- **Probabilistic optimality of the stochastic maximum spectral loss.**
For any nonzero matrix $T$, accuracy $\varepsilon > 0$, and failure probability $\delta \in (0, 1)$,
there exist a sample threshold $M \in \mathbb{N}$ and an iteration count $K \in \mathbb{N}$ with
$K > 0$ such that for every sample size $m > M$, when $x_1, \dots, x_m$ are drawn independently
and uniformly from the unit Euclidean sphere $\{x \in \mathbb{R}^I : \|x\| = 1\}$,
$$
  P\bigl(\bigl|\rho(T) - \max_{1 \le j \le m} \|T^K x_j\|^{1/K}\bigr| < \varepsilon\bigr)
  > 1 - \delta.
$$ -/
theorem exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt
    (T : Matrix I I ℝ) (hT : T ≠ 0) {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ M K : ℕ, 0 < K ∧ ∀ m : ℕ, M < m →
      1 - δ < (Measure.pi (fun _ : Fin m ↦
        uniformSphereMeasure (EuclideanSpace ℝ I))).real
        {x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1 |
          |realSpectralRadius T - (stochasticMaxLoss T K x) ^ (1 / (K : ℝ))| < ε} := by
  have : Nonempty I := by
    by_contra! hI
    exact hT (Subsingleton.elim T 0)
  have : Nontrivial (EuclideanSpace ℝ I) := inferInstance
  have : (uniformSphereMeasure (EuclideanSpace ℝ I)).IsOpenPosMeasure :=
    ProbabilityTheory.isOpenPosMeasure_uniformSphereMeasure
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (tendsto_pow_l2_opNorm_rpow_one_div T) (ε / 2) hε₂
  let K : ℕ := max L 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right L 1)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have hK_inv_pos : 0 < 1 / (K : ℝ) := by positivity
  have hK_err : |realSpectralRadius T - ‖T ^ K‖ ^ (1 / (K : ℝ))| < ε / 2 := by
    have hd := hL K (le_max_left L 1)
    rwa [Real.dist_eq, abs_sub_comm] at hd
  obtain ⟨x_star, hx_star⟩ := exists_mem_sphere_norm_toEuclideanLin_pow_eq T K
  let r : ℝ :=
    if ‖T ^ K‖ = 0 then 1 else (ε / (2 * ‖T ^ K‖ ^ (1 / (K : ℝ)))) ^ K
  have hr_pos : 0 < r := by
    dsimp [r]
    split_ifs with hTK
    · exact zero_lt_one
    · have hTK_pos : 0 < ‖T ^ K‖ := (norm_nonneg _).lt_of_ne' hTK
      have hTK_rpow_pos : 0 < ‖T ^ K‖ ^ (1 / (K : ℝ)) := Real.rpow_pos_of_pos hTK_pos _
      positivity
  let B : Set (sphere (0 : EuclideanSpace ℝ I) 1) := Metric.ball x_star r
  have hu_approx : ∀ u ∈ B,
      ‖T ^ K‖ ^ (1 / (K : ℝ)) - ‖(T ^ K).toEuclideanLin u.1‖ ^ (1 / (K : ℝ)) < ε / 2 := by
    intro u hu
    have hdist : ‖x_star.1 - u.1‖ < r := by
      have hd : dist u x_star < r := Metric.mem_ball.mp hu
      rwa [dist_comm, Subtype.dist_eq, dist_eq_norm] at hd
    dsimp [r] at hdist
    split_ifs at hdist with hTK
    · have hzero : ‖T ^ K‖ ^ (1 / (K : ℝ)) = 0 := by
        rw [hTK, Real.zero_rpow hK_inv_pos.ne']
      have hnonneg : 0 ≤ ‖(T ^ K).toEuclideanLin u.1‖ ^ (1 / (K : ℝ)) :=
        Real.rpow_nonneg (norm_nonneg _) _
      linarith
    · have hTK_pos : 0 < ‖T ^ K‖ := (norm_nonneg _).lt_of_ne' hTK
      let c : ℝ := ‖T ^ K‖ ^ (1 / (K : ℝ))
      have hc_pos : 0 < c := Real.rpow_pos_of_pos hTK_pos _
      let ε_tilde : ℝ := ε / (2 * c)
      have hε_tilde_pos : 0 < ε_tilde := by positivity
      have hrpow_lt : ‖x_star.1 - u.1‖ ^ (1 / (K : ℝ)) < ε_tilde := by
        have hlt := Real.rpow_lt_rpow (norm_nonneg _) hdist hK_inv_pos
        have hpow_rpow : (ε_tilde ^ K) ^ (1 / (K : ℝ)) = ε_tilde := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hε_tilde_pos.le,
            mul_one_div_cancel hK_ne, Real.rpow_one]
        rwa [hpow_rpow] at hlt
      have hsub_le := norm_toEuclideanLin_pow_rpow_sub_le T x_star.1 u.1 K
      rw [hx_star] at hsub_le
      calc
        ‖T ^ K‖ ^ (1 / (K : ℝ)) - ‖(T ^ K).toEuclideanLin u.1‖ ^ (1 / (K : ℝ))
          ≤ c * ‖x_star.1 - u.1‖ ^ (1 / (K : ℝ)) := hsub_le
        _ < c * ε_tilde := mul_lt_mul_of_pos_left hrpow_lt hc_pos
        _ = ε / 2 := by
          dsimp [ε_tilde]
          field_simp [hc_pos.ne']
  let μ : Measure (sphere (0 : EuclideanSpace ℝ I) 1) :=
    uniformSphereMeasure (EuclideanSpace ℝ I)
  have hB_pos : 0 < μ.real B := by
    have hB_ne : μ B ≠ 0 :=
      Metric.isOpen_ball.measure_ne_zero μ ⟨x_star, Metric.mem_ball_self hr_pos⟩
    exact ENNReal.toReal_pos hB_ne (measure_ne_top μ B)
  have hBc_eq : μ.real Bᶜ = 1 - μ.real B :=
    probReal_compl_eq_one_sub measurableSet_ball
  have hBc_lt_one : μ.real Bᶜ < 1 := by linarith
  have hM_exists : ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M < m → (μ.real Bᶜ) ^ m < δ := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Bᶜ)) with hq0 | hq_pos
    · refine ⟨1, Nat.one_pos, fun m hm ↦ ?_⟩
      rw [← hq0, zero_pow (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_pos.trans hm))).ne']
      exact hδ₀
    · have hlog_δ : Real.log δ < 0 := Real.log_neg hδ₀ hδ₁
      have hlog_q : Real.log (μ.real Bᶜ) < 0 := Real.log_neg hq_pos hBc_lt_one
      have hdiv_pos : 0 < Real.log δ / Real.log (μ.real Bᶜ) :=
        div_pos_of_neg_of_neg hlog_δ hlog_q
      obtain ⟨M, hM⟩ := exists_nat_gt (Real.log δ / Real.log (μ.real Bᶜ))
      have hM_pos : 0 < M := Nat.cast_pos.mp (hdiv_pos.trans hM)
      refine ⟨M, hM_pos, fun m hm ↦ ?_⟩
      have hm_gt : Real.log δ / Real.log (μ.real Bᶜ) < (m : ℝ) :=
        hM.trans (Nat.cast_lt.mpr hm)
      have hlog_pow : Real.log ((μ.real Bᶜ) ^ m) < Real.log δ := by
        rw [Real.log_pow, ← div_mul_cancel₀ (Real.log δ) hlog_q.ne]
        exact mul_lt_mul_of_neg_right hm_gt hlog_q
      exact (Real.log_lt_log_iff (pow_pos hq_pos m) hδ₀).mp hlog_pow
  obtain ⟨M, _, hM⟩ := hM_exists
  refine ⟨M, K, hK_pos, fun m hm ↦ ?_⟩
  let μ_m : Measure (Fin m → sphere (0 : EuclideanSpace ℝ I) 1) :=
    Measure.pi (fun _ : Fin m ↦ μ)
  let Bad : Set (Fin m → sphere (0 : EuclideanSpace ℝ I) 1) :=
    Set.univ.pi (fun _ : Fin m ↦ Bᶜ)
  have hBad_meas : MeasurableSet Bad :=
    MeasurableSet.univ_pi (fun _ ↦ measurableSet_ball.compl)
  have hBad_real : μ_m.real Bad = (μ.real Bᶜ) ^ m := by
    simp [μ_m, Bad, measureReal_def, Measure.pi_pi, ENNReal.toReal_pow]
  have hBad_lt : μ_m.real Bad < δ := by
    rw [hBad_real]
    exact hM m hm
  have hBadc_gt : 1 - δ < μ_m.real Badᶜ := by
    rw [probReal_compl_eq_one_sub hBad_meas]
    linarith
  have hsub : Badᶜ ⊆ {x : Fin m → sphere (0 : EuclideanSpace ℝ I) 1 |
      |realSpectralRadius T - (stochasticMaxLoss T K x) ^ (1 / (K : ℝ))| < ε} := by
    intro x hx
    simp only [Bad, mem_compl_iff, mem_univ_pi, not_forall, not_not] at hx
    obtain ⟨j, hjB⟩ := hx
    have h_sample_err :
        ‖T ^ K‖ ^ (1 / (K : ℝ)) -
          (stochasticSampleNorms T K x j) ^ (1 / (K : ℝ)) < ε / 2 :=
      hu_approx (x j) hjB
    have h_sample_le_max :
        (stochasticSampleNorms T K x j) ^ (1 / (K : ℝ)) ≤
          (stochasticMaxLoss T K x) ^ (1 / (K : ℝ)) :=
      Real.rpow_le_rpow (stochasticSampleNorms_nonneg T K x j)
        (stochasticSampleNorms_le_stochasticMaxLoss T K x j) hK_inv_pos.le
    have h_max_le_op :
        (stochasticMaxLoss T K x) ^ (1 / (K : ℝ)) ≤ ‖T ^ K‖ ^ (1 / (K : ℝ)) :=
      stochasticMaxLoss_rpow_le_pow_l2_opNorm_rpow T K x
    have h_max_err :
        |‖T ^ K‖ ^ (1 / (K : ℝ)) - (stochasticMaxLoss T K x) ^ (1 / (K : ℝ))| < ε / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr h_max_le_op)]
      linarith
    simp only [mem_ofPred_eq]
    calc
      |realSpectralRadius T - (stochasticMaxLoss T K x) ^ (1 / (K : ℝ))|
        ≤ |realSpectralRadius T - ‖T ^ K‖ ^ (1 / (K : ℝ))| +
            |‖T ^ K‖ ^ (1 / (K : ℝ)) - (stochasticMaxLoss T K x) ^ (1 / (K : ℝ))| :=
          abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hK_err h_max_err
      _ = ε := add_halves ε
  exact hBadc_gt.trans_le (measureReal_mono hsub)

/-- Specialization of
`exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt` to $n \times n$
matrices indexed by `Fin n`. -/
theorem exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt_fin
    {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hT : T ≠ 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ M K : ℕ, 0 < K ∧ ∀ m : ℕ, M < m →
      1 - δ < (Measure.pi (fun _ : Fin m ↦
        uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).real
        {x : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          |realSpectralRadius T - (stochasticMaxLoss T K x) ^ (1 / (K : ℝ))| < ε} :=
  exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt T hT hε hδ₀ hδ₁

end Papers.arxiv_2205_09833

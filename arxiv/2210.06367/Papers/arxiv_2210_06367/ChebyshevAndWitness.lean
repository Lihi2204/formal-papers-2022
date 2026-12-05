module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Adrien Taylor, Aymeric
   Dieuleveut, "Quadratic minimization: from conjugate gradient to an adaptive Heavy-ball method
   with Polyak step-sizes", arXiv:2210.06367 (v1), https://arxiv.org/abs/2210.06367. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_06367.ConvergenceProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Worst-Case Chebyshev Rate, Single-Step Polyak Descent, Remark 3.1, and 2D Witness

Worst-case Chebyshev convergence rate (Property (iii)) on $\mu I \preceq H \preceq L I$, the
single-step Polyak step-size Euclidean descent identity, Remark 3.1
(`Step-size parametrization.`), and a concrete two-dimensional positive definite witness from
`main.tex` (`arXiv:2210.06367v1`), all proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2210_06367.polyakHeavyBallSeq_chebyshev_rate_spectral`,
  `Papers.arxiv_2210_06367.polyakHeavyBallSeq_chebyshev_rate`: Property (iii)
  (worst-case Chebyshev convergence rate on $\mu I \preceq H \preceq L I$).
- `Papers.arxiv_2210_06367.polyak_single_step_descent`: optimal single-step Euclidean progress
  for $\gamma_t = 2 (f(x_t) - f_\star) / \|\nabla f(x_t)\|^2$.
- `Papers.arxiv_2210_06367.remark_stepsize_parametrization`: Remark 3.1 relating
  $\gamma_t = (1 + m_t) h_t$ and $h_t = 2 / (L + \mu)$ in stationary Heavy-ball and Chebyshev
  tunings.
- `Papers.arxiv_2210_06367.exists_nondegenerate_polyakHeavyBall_witness`: concrete
  two-dimensional positive definite witness converging in exact $2$ iterations.

## Source correspondence

- Section 1, Property (iii), `main.tex` lines 173–175.
- Section 2.1, Polyak steps & Chebyshev tuning, `main.tex` lines 231–247 and 285–294.
- Section 3, Remark (`Step-size parametrization.`), `main.tex` lines 496–503.

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2210_06367

open scoped InnerProductSpace Matrix MatrixOrder

section PropertyThreeChebyshev

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eq_zero_of_posDef_toEuclideanLin_eq_zero' {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : H.toEuclideanLin v = 0) : v = 0 := by
  by_contra hne
  have hvo : v.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
  have hpos := hH.dotProduct_mulVec_pos hvo
  have hzero : star v.ofLp ⬝ᵥ H *ᵥ v.ofLp = 0 := by
    have hinn : ⟪v, H.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ H *ᵥ v.ofLp := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
    rw [← hinn, hv, inner_zero_right]
  simp only [star_trivial] at hpos hzero
  linarith

omit [Fintype ι] in
private lemma posDef_of_pos_smul_one_le {H : Matrix ι ι ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hμH : μ • (1 : Matrix ι ι ℝ) ≤ H) : H.PosDef := by
  have h1 : (μ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hμ
  simpa only [add_sub_cancel] using h1.add_posSemidef (Matrix.le_iff.mp hμH)

private lemma eigenvalues_mem_Icc_of_loewner {H : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμH : μ • (1 : Matrix ι ι ℝ) ≤ H) (hHL : H ≤ L • (1 : Matrix ι ι ℝ)) :
    ∀ i : ι, (posDef_of_pos_smul_one_le hμ hμH).isHermitian.eigenvalues i ∈ Set.Icc μ L := by
  intro i
  let hH := (posDef_of_pos_smul_one_le hμ hμH).isHermitian
  let v := hH.eigenvectorBasis i
  have hv_inner : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.norm_eq_one i, one_pow]
  have hHv : H.toEuclideanLin v = hH.eigenvalues i • v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hH i
  have h1 : ⟪v, (1 : Matrix ι ι ℝ).toEuclideanLin v⟫_ℝ = 1 := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using hv_inner
  have hquad_nn : ∀ {M : Matrix ι ι ℝ}, M.PosSemidef → 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ :=
    fun {M} hM ↦ by
      have heq : ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct_comm]
      simpa only [heq, star_trivial] using hM.dotProduct_mulVec_nonneg v.ofLp
  have hlo := hquad_nn (Matrix.le_iff.mp hμH)
  have hhi := hquad_nn (Matrix.le_iff.mp hHL)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    real_inner_smul_right, hHv, hv_inner, h1] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

private lemma exists_residualPoly_abs_eval_le_chebyshev {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (k : ℕ) :
    ∃ p ∈ Polynomial.residualPolySet ℝ k, ∀ t ∈ Set.Icc μ L,
      |p.eval t| ≤ 2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ k := by
  let κ : ℝ := L / μ
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  let γ : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hsub_pos : 0 < L - μ := sub_pos.mpr hμL
  let ψ : ℝ[X] := C ((L + μ) / (L - μ)) - C (2 / (L - μ)) * X
  have hψ_natDeg : ψ.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hψ0 : ψ.eval 0 = (γ⁻¹ + (γ⁻¹)⁻¹) / 2 := by
    simp only [ψ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, sub_zero, inv_inv, γ]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
    have hκ_sub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
    have hs_add : Real.sqrt κ + 1 ≠ 0 := by positivity
    have hs_sub : Real.sqrt κ - 1 ≠ 0 := sub_ne_zero.mpr hsqrt_gt.ne'
    have hdiff_sq : (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1 := by linear_combination hsq
    have hL : L = κ * μ := (div_mul_cancel₀ L hμ.ne').symm
    rw [show (L + μ) / (L - μ) = (κ + 1) / (κ - 1) by rw [hL]; field_simp [hμ.ne', hκ_sub],
      inv_div]
    field_simp [hs_add, hs_sub, hκ_sub]
    linear_combination 2 * (κ + 1) * hdiff_sq - 2 * (κ - 1) * hsq
  let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp ψ
  have hQ0_ge : (γ⁻¹) ^ k / 2 ≤ Q.eval 0 := by
    rw [show Q.eval 0 = ((γ⁻¹) ^ k + γ ^ k) / 2 by
      rw [Polynomial.eval_comp, hψ0, chebyshev_T_eval_half_add_inv (inv_ne_zero hγ_pos.ne') k,
        inv_inv]]
    linarith [pow_nonneg hγ_pos.le k]
  have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (by positivity) hQ0_ge
  let p : ℝ[X] := C (Q.eval 0)⁻¹ * Q
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
      ((Polynomial.natDegree_C_mul_le _ _).trans
        (by rw [Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ k,
              Int.natAbs_natCast]
            exact (Nat.mul_le_mul_left k hψ_natDeg).trans (Nat.mul_one k).le))),
      by simp [p, inv_mul_cancel₀ hQ0_pos.ne']⟩, fun t ht ↦ ?_⟩
  rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t) by simp [p, Q],
    abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
  have hψt : |ψ.eval t| ≤ 1 := by
    rw [show ψ.eval t = (L + μ - 2 * t) / (L - μ) by
      simp only [ψ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      ring,
      abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
    rcases ht with ⟨ht1, ht2⟩
    exact ⟨by linarith, by linarith⟩
  calc (Q.eval 0)⁻¹ * |(Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t)|
      ≤ (Q.eval 0)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Polynomial.Chebyshev.abs_eval_T_real_le_one k hψt)
          (inv_nonneg.mpr hQ0_pos.le)
    _ ≤ ((γ⁻¹) ^ k / 2)⁻¹ := by rw [mul_one]; exact inv_anti₀ (by positivity) hQ0_ge
    _ = 2 * γ ^ k := by rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv]

/-- **Property (iii) (Worst-case Chebyshev rate, spectral formulation)**: if $H \succ 0$ has all
eigenvalues in $[\mu, L]$ with $0 < \mu \le L$ and $\kappa = L / \mu$, then Algorithm 1 achieves
$\|x_t - x_\star\| \le 2 \left(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}\right)^t
\|x_0 - x_\star\|$. -/
theorem polyakHeavyBallSeq_chebyshev_rate_spectral {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ i : ι, hH.isHermitian.eigenvalues i ∈ Set.Icc μ L)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    let κ := L / μ
    ‖polyakHeavyBallSeq H xStar fStar x₀ t - xStar‖ ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ t * ‖x₀ - xStar‖ := by
  intro κ
  have hQ1 : ∀ lam : ℝ, 0 < lam → 0 < (1 : ℝ[X]).eval lam := fun _ _ ↦ by simp
  rw [← qHeavyBallSeq_one_eq_polyakHeavyBallSeq hH.posSemidef xStar fStar x₀ t]
  cases t with
  | zero =>
    rw [qHeavyBallSeq_zero, pow_zero, mul_one]
    linarith [norm_nonneg (x₀ - xStar)]
  | succ s =>
    set r := (activeEigenvalues H hH.posSemidef (x₀ - xStar)).card
    by_cases hsr : s < r
    · have hκ_ge : 1 ≤ κ := (one_le_div hμ).mpr hμL
      have hsqrt_ge : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ_ge
      have hC_nn : 0 ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (s + 1) :=
        mul_nonneg zero_le_two (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)) _)
      have hex : ∃ p ∈ Polynomial.residualPolySet ℝ (s + 1), ∀ lam ∈ Set.Icc μ L,
          |p.eval lam| ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (s + 1) := by
        rcases eq_or_lt_of_le hμL with rfl | hlt
        · refine ⟨1 - C μ⁻¹ * X, Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr
              ⟨C μ⁻¹, Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt
                (WithBot.coe_lt_coe.mpr (Nat.succ_pos s))), by ring⟩, fun lam hlam ↦ ?_⟩
          have hlam_eq : lam = μ := le_antisymm hlam.2 hlam.1
          simp only [hlam_eq, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, inv_mul_cancel₀ hμ.ne', sub_self, abs_zero]
          exact hC_nn
        · exact exists_residualPoly_abs_eval_le_chebyshev hμ hlt (s + 1)
      rcases hex with ⟨p, hp_mem, hp_bound⟩
      have hP_exact : ∀ k ≤ s, (orthoResidualPoly H hH.posSemidef 1 (x₀ - xStar) k).natDegree = k ∧
          (orthoResidualPoly H hH.posSemidef 1 (x₀ - xStar) k).eval 0 = 1 ∧
          qHeavyBallSeq H 1 xStar x₀ k - xStar =
            (Polynomial.aeval H.toEuclideanLin
              (orthoResidualPoly H hH.posSemidef 1 (x₀ - xStar) k))
              (qHeavyBallSeq H 1 xStar x₀ 0 - xStar) := by
        intro k hk
        rw [qHeavyBallSeq_zero]
        exact ⟨orthoResidualPoly_natDegree_eq hH.posSemidef hQ1 (x₀ - xStar)
            (hk.trans (le_of_lt hsr)),
          orthoResidualPoly_eval_zero hH.posSemidef hQ1 (x₀ - xStar) k,
          qHeavyBallSeq_sub_xStar_eq hH.posSemidef hQ1 xStar x₀ k⟩
      let y := xStar + (Polynomial.aeval H.toEuclideanLin p) (x₀ - xStar)
      have hy_mem : y - qHeavyBallSeq H 1 xStar x₀ 0 ∈
          firstOrderSubspace H xStar (qHeavyBallSeq H 1 xStar x₀) (s + 1) := by
        refine (mem_firstOrderSubspace_iff_exists_residualPoly hP_exact y).mpr ?_
        exact ⟨p, hp_mem, by simp [y, qHeavyBallSeq_zero]⟩
      have hq_min := ((isQMinIterateSeq_def H 1 xStar (qHeavyBallSeq H 1 xStar x₀)).mp
        (qHeavyBallSeq_isQMinIterateSeq hH.posSemidef hQ1 xStar x₀) s).2 y hy_mem
      have hy_sq :
          qWeightedSqError H 1 xStar y ≤
            (2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (s + 1)) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
        have hspec := qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian 1 xStar y (x₀ - xStar) p
          (by simp [y])
        rw [hspec, polyInnerQ_self_eq_sum hH.posSemidef]
        have hnorm0 : ‖x₀ - xStar‖ ^ 2 =
            ∑ i : ι, (hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i) ^ 2 := by
          have hspec1 := polyInnerQ_self_eq_sum hH.posSemidef 1 (x₀ - xStar) 1
          have hq1 : qWeightedSqError H 1 xStar x₀ = polyInnerQ H 1 (x₀ - xStar) 1 1 :=
            qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian 1 xStar x₀ (x₀ - xStar) 1
              (by simp)
          rw [← hq1, qWeightedSqError_one] at hspec1
          simpa using hspec1
        rw [hnorm0, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbi := hp_bound (hH.isHermitian.eigenvalues i) (heig i)
        have hsq_le : p.eval (hH.isHermitian.eigenvalues i) ^ 2 ≤
            (2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (s + 1)) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (p.eval (hH.isHermitian.eigenvalues i))]) hbi
        have hterm := mul_le_mul_of_nonneg_right hsq_le
          (sq_nonneg (hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i))
        simpa [mul_assoc] using hterm
      rw [qWeightedSqError_one] at hq_min
      have hsq : ‖qHeavyBallSeq H 1 xStar x₀ (s + 1) - xStar‖ ^ 2 ≤
          (2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (s + 1) * ‖x₀ - xStar‖) ^ 2 := by
        calc ‖qHeavyBallSeq H 1 xStar x₀ (s + 1) - xStar‖ ^ 2
            ≤ qWeightedSqError H 1 xStar y := hq_min
          _ ≤ (2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (s + 1)) ^ 2 *
                ‖x₀ - xStar‖ ^ 2 := hy_sq
          _ = (2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (s + 1) * ‖x₀ - xStar‖) ^ 2 := by
            ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _))).mp hsq
    · have hgrad0 : quadMinGrad H xStar (qHeavyBallSeq H 1 xStar x₀ (s + 1)) = 0 :=
        quadMinGrad_qHeavyBallSeq_eq_zero_of_rank_le hH.posSemidef hQ1 xStar x₀ (by omega)
      have hzero : qHeavyBallSeq H 1 xStar x₀ (s + 1) = xStar :=
        sub_eq_zero.mp (eq_zero_of_posDef_toEuclideanLin_eq_zero' hH
          (by simpa [quadMinGrad_def] using hgrad0))
      rw [hzero, sub_self, norm_zero]
      have hκ_ge : 1 ≤ κ := (one_le_div hμ).mpr hμL
      have hsqrt_ge : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ_ge
      exact mul_nonneg (mul_nonneg zero_le_two
        (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)) _)) (norm_nonneg _)

/-- **Property (iii) (Worst-case Chebyshev convergence rate, Loewner formulation)**: for any
$\mu I \preceq H \preceq L I$ with $0 < \mu \le L$, Algorithm 1 achieves the optimal Chebyshev
rate
$\|x_t - x_\star\| \le 2 \left(\frac{\sqrt{L} - \sqrt{\mu}}{\sqrt{L} + \sqrt{\mu}}\right)^t
\|x_0 - x_\star\|$. -/
theorem polyakHeavyBallSeq_chebyshev_rate {H : Matrix ι ι ℝ} {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hμH : μ • (1 : Matrix ι ι ℝ) ≤ H) (hHL : H ≤ L • (1 : Matrix ι ι ℝ))
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    ‖polyakHeavyBallSeq H xStar fStar x₀ t - xStar‖ ≤
      2 * ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ t * ‖x₀ - xStar‖ := by
  have hPD : H.PosDef := posDef_of_pos_smul_one_le hμ hμH
  have heig := eigenvalues_mem_Icc_of_loewner hμ hμH hHL
  have hrate := polyakHeavyBallSeq_chebyshev_rate_spectral hPD hμ hμL heig xStar fStar x₀ t
  have hratio : (Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1) =
      (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ) := by
    have hL_nn : 0 ≤ L := hμ.le.trans hμL
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    rw [Real.sqrt_div hL_nn]
    field_simp [hsμ.ne']
  simpa [hratio] using hrate

end PropertyThreeChebyshev

section SingleStepRemarkAndWitness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Section 2.1 (Polyak step-size single-step optimality)**: for any quadratic
$f(x) = \frac{1}{2}\langle x - x_\star, H(x - x_\star)\rangle + f_\star$,
taking $x_+ = x - \gamma \nabla f(x)$ satisfies
$\|x_+ - x_\star\|^2 = \|x - x_\star\|^2 - 4\gamma(f(x) - f_\star) + \gamma^2 \|\nabla f(x)\|^2$,
and the choice $h = \frac{2(f(x) - f_\star)}{\|\nabla f(x)\|^2}$ realizes the orthogonal
projection of $x - x_\star$ onto $(\nabla f(x))^\perp$ and minimizes $\|x_+ - x_\star\|^2$ over
$\gamma \in \mathbb{R}$. -/
theorem polyak_single_step_descent (H : Matrix ι ι ℝ)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x : EuclideanSpace ℝ ι) :
    (∀ γ : ℝ,
      ‖(x - γ • quadMinGrad H xStar x) - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 4 * γ * (quadMinObj H xStar fStar x - fStar) +
          γ ^ 2 * ‖quadMinGrad H xStar x‖ ^ 2) ∧
    (⟪(x - polyakHeavyBallStepSize H xStar fStar x • quadMinGrad H xStar x) - xStar,
        quadMinGrad H xStar x⟫_ℝ = 0 ∧
      ∀ γ : ℝ,
        ‖(x - polyakHeavyBallStepSize H xStar fStar x • quadMinGrad H xStar x) - xStar‖ ^ 2 ≤
          ‖(x - γ • quadMinGrad H xStar x) - xStar‖ ^ 2) := by
  have hexp : ∀ γ : ℝ,
      ‖(x - γ • quadMinGrad H xStar x) - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 4 * γ * (quadMinObj H xStar fStar x - fStar) +
          γ ^ 2 * ‖quadMinGrad H xStar x‖ ^ 2 := by
    intro γ
    have hsub : (x - γ • quadMinGrad H xStar x) - xStar =
        (x - xStar) - γ • quadMinGrad H xStar x := by abel
    rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hip : ⟪x - xStar, quadMinGrad H xStar x⟫_ℝ = 2 * (quadMinObj H xStar fStar x - fStar) := by
      rw [quadMinGrad_def, ← two_mul_quadMinObj_sub_fStar H xStar fStar x]
    rw [hip]
    ring
  refine ⟨hexp, ?_⟩
  set h := polyakHeavyBallStepSize H xStar fStar x
  set g := quadMinGrad H xStar x
  have horth : ⟪(x - h • g) - xStar, g⟫_ℝ = 0 := by
    have hsub : (x - h • g) - xStar = (x - xStar) - h • g := by abel
    rw [hsub, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    have hip : ⟪x - xStar, g⟫_ℝ = 2 * (quadMinObj H xStar fStar x - fStar) := by
      rw [show g = quadMinGrad H xStar x from rfl, quadMinGrad_def,
        ← two_mul_quadMinObj_sub_fStar H xStar fStar x]
    rw [hip]
    by_cases hg : g = 0
    · have hlin : H.toEuclideanLin (x - xStar) = 0 := by simpa only [g, quadMinGrad_def] using hg
      rw [quadMinObj_sub_fStar_eq, hlin, inner_zero_right, mul_zero]
      simp [hg]
    · have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
      have hh : h = 2 * (quadMinObj H xStar fStar x - fStar) / ‖g‖ ^ 2 :=
        polyakHeavyBallStepSize_def H xStar fStar x
      rw [hh, RCLike.conj_to_real, div_mul_cancel₀ _ hgn, sub_self]
  refine ⟨horth, fun γ ↦ ?_⟩
  have hid :
      (x - γ • g) - xStar = ((x - h • g) - xStar) + (h - γ) • g := by
    rw [sub_smul]
    abel
  rw [hid, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero]
  linarith [sq_nonneg ‖(h - γ) • g‖]

/-- **Remark 3.1 (`Step-size parametrization.`, Section 3 & Section 2.1)**:
1. For any $\gamma, h, m \in \mathbb{R}$ with $\gamma = (1 + m) h$, the two Heavy-ball forms
   `x - γ • g + m • (x - xPrev)` and `x - ((1 + m) * h) • g + m • (x - xPrev)` agree.
2. In the optimal stationary Heavy-ball tuning $m = \left(\frac{\sqrt{L} - \sqrt{\mu}}{\sqrt{L} +
   \sqrt{\mu}}\right)^2$, $\gamma = \left(\frac{2}{\sqrt{L} + \sqrt{\mu}}\right)^2$ ($0 < \mu \le
   L$), we have $1 + m \neq 0$ and $h = \frac{\gamma}{1 + m} = \frac{2}{L + \mu}$.
3. In the Chebyshev tuning $m_t = \rho^2 \frac{1 + \rho^{2(t-1)}}{1 + \rho^{2(t+1)}}$ ($t \ge 1$,
   $\rho = \frac{\sqrt{L} - \sqrt{\mu}}{\sqrt{L} + \sqrt{\mu}}$) and
   $\gamma_t = \frac{2}{L + \mu}(1 + m_t)$, we likewise have $1 + m_t \neq 0$ and
   $\frac{\gamma_t}{1 + m_t} = \frac{2}{L + \mu}$. -/
theorem remark_stepsize_parametrization {E : Type*} [AddCommGroup E] [Module ℝ E] :
    (∀ (x xPrev g : E) (γ h m : ℝ), γ = (1 + m) * h →
      x - γ • g + m • (x - xPrev) = x - ((1 + m) * h) • g + m • (x - xPrev)) ∧
    (∀ {μ L : ℝ}, 0 < μ → μ ≤ L →
      let m := ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ 2
      let γ := (2 / (Real.sqrt L + Real.sqrt μ)) ^ 2
      1 + m ≠ 0 ∧ γ / (1 + m) = 2 / (L + μ)) ∧
    (∀ {μ L : ℝ}, 0 < μ → μ ≤ L → ∀ t : ℕ, 1 ≤ t →
      let ρ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
      let m := ρ ^ 2 * (1 + ρ ^ (2 * (t - 1))) / (1 + ρ ^ (2 * (t + 1)))
      let γ := (2 / (L + μ)) * (1 + m)
      1 + m ≠ 0 ∧ γ / (1 + m) = 2 / (L + μ)) := by
  refine ⟨fun x xPrev g γ h m hγ ↦ by rw [hγ], ?_, ?_⟩
  · intro μ L hμ hμL m γ
    have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (hμ.trans_le hμL)
    have hs_sum : Real.sqrt L + Real.sqrt μ ≠ 0 := by positivity
    have hm_nn : 0 ≤ m := sq_nonneg _
    have h1m_ne : 1 + m ≠ 0 := by linarith
    refine ⟨h1m_ne, ?_⟩
    have hL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (hμ.le.trans hμL)
    have hμ_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
    have h1m_eq : 1 + m = 2 * (L + μ) / (Real.sqrt L + Real.sqrt μ) ^ 2 := by
      dsimp only [m]
      field_simp [hs_sum]
      linear_combination 2 * hL_sq + 2 * hμ_sq
    rw [h1m_eq]
    dsimp only [γ]
    have hLμ_ne : L + μ ≠ 0 := by linarith
    field_simp [hs_sum, hLμ_ne]
  · intro μ L hμ hμL t _ ρ m γ
    have hρ_nn : 0 ≤ ρ := by
      dsimp only [ρ]
      have h1 : Real.sqrt μ ≤ Real.sqrt L := Real.sqrt_le_sqrt hμL
      have h2 : 0 < Real.sqrt L + Real.sqrt μ := by positivity
      exact div_nonneg (sub_nonneg.mpr h1) h2.le
    have hm_nn : 0 ≤ m := by
      dsimp only [m]
      positivity
    have h1m_ne : 1 + m ≠ 0 := by linarith
    refine ⟨h1m_ne, ?_⟩
    dsimp only [γ]
    exact mul_div_cancel_right₀ (2 / (L + μ)) h1m_ne

/-- Concrete two-dimensional non-degenerate witness for Algorithm 1:
on $H = \mathrm{diag}(1, 4) \succ 0$ with $x_\star = 0$, $f_\star = 0$, and $x_0 = (1, 1)$,
the algorithm satisfies $H \neq I$, $x_1 \neq x_0$, $x_1 \neq 0$, nonzero momentum
$m_1 = \frac{9}{25} \neq 0$, and exact finite-time convergence $x_2 = 0$ in two steps. -/
theorem exists_nondegenerate_polyakHeavyBall_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (xStar x₀ : EuclideanSpace ℝ (Fin 2)),
      H.PosDef ∧ H ≠ 1 ∧ x₀ ≠ xStar ∧
      polyakHeavyBallSeq H xStar 0 x₀ 1 ≠ x₀ ∧
      polyakHeavyBallSeq H xStar 0 x₀ 1 ≠ xStar ∧
      polyakHeavyBallMomentum H xStar 0 x₀ (polyakHeavyBallSeq H xStar 0 x₀ 1) ≠ 0 ∧
      polyakHeavyBallSeq H xStar 0 x₀ 2 = xStar := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hPD : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hH_ne : H ≠ 1 := by
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    norm_num [H, Matrix.diagonal_apply] at h11
  have hx0_ne : x₀ ≠ xStar := by
    intro h
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    norm_num [x₀, xStar] at h0
  have hx1_eq : polyakHeavyBallSeq H xStar 0 x₀ 1 = WithLp.toLp 2 ![12 / 17, -3 / 17] := by
    rw [polyakHeavyBallSeq_one, polyakHeavyBallStepSize_def]
    simp only [quadMinObj_def, quadMinGrad_def]
    ext i
    fin_cases i <;>
      simp [H, xStar, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        Matrix.diagonal_apply, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hx1_ne_x0 : polyakHeavyBallSeq H xStar 0 x₀ 1 ≠ x₀ := by
    rw [hx1_eq]
    intro h
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    norm_num [x₀] at h0
  have hx1_ne_xStar : polyakHeavyBallSeq H xStar 0 x₀ 1 ≠ xStar := by
    rw [hx1_eq]
    intro h
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    norm_num [xStar] at h0
  have hm1_eq : polyakHeavyBallMomentum H xStar 0 x₀ (polyakHeavyBallSeq H xStar 0 x₀ 1) =
      9 / 25 := by
    rw [hx1_eq]
    simp only [polyakHeavyBallMomentum_def, quadMinObj_def, quadMinGrad_def]
    simp [H, xStar, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      Matrix.diagonal_apply, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have hm1_ne : polyakHeavyBallMomentum H xStar 0 x₀ (polyakHeavyBallSeq H xStar 0 x₀ 1) ≠ 0 := by
    rw [hm1_eq]
    norm_num
  have hx2_eq : polyakHeavyBallSeq H xStar 0 x₀ 2 = xStar := by
    rw [polyakHeavyBallSeq_succ_succ, polyakHeavyBallSeq_zero, hm1_eq, hx1_eq,
      polyakHeavyBallStepSize_def]
    simp only [quadMinObj_def, quadMinGrad_def]
    ext i
    fin_cases i <;>
      simp [H, xStar, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        Matrix.diagonal_apply, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        dotProduct, Fin.sum_univ_two] <;>
      norm_num
  exact ⟨H, xStar, x₀, hPD, hH_ne, hx0_ne, hx1_ne_x0, hx1_ne_xStar, hm1_ne, hx2_eq⟩

end SingleStepRemarkAndWitness

end Papers.arxiv_2210_06367

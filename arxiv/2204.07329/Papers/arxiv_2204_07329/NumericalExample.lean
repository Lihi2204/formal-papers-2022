module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v1),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2204_07329.Defs
public import Papers.arxiv_2204_07329.EventTriggered
public import Papers.arxiv_2204_07329.Lyapunov

/-!
# Numerical Example Non-Vacuity Verification (`Section V-D`)

Verification that the concrete two-dimensional system parameters of `Section V-D`
(`root2.tex:787-807`) satisfy all standing hypotheses of the paper's main theorems
(`\Sigma_w \succ 0`, `\|A + B K\| < 1`, reachability of `(A + B K, E)`, and
`\varepsilon \in (0, 1)`) together with the `r = 6` ultimate-boundedness thresholds at equality
in `eqs. (31)–(32)` (`root2.tex:804`).

## Main declarations

- `Papers.arxiv_2204_07329.exampleA`, `exampleB`, `exampleE`, `exampleSigmaw`, `exampleK`,
  `exampleX0`, `exampleEps`: Concrete `Section V-D` matrices, initial state, and risk level.
- `Papers.arxiv_2204_07329.numerical_example_valid`: Joint non-vacuity theorem establishing
  `exampleSigmaw.PosDef`, `Matrix.spectralNorm (exampleA + exampleB * exampleK) < 1`,
  `IsReachable (exampleA + exampleB * exampleK) exampleE`, and
  `exampleEps ∈ Set.Ioo (0 : ℝ) 1`.
- `Papers.arxiv_2204_07329.numerical_example_cor_et_at_equality`,
  `Papers.arxiv_2204_07329.numerical_example_cor_et2_at_equality`: Instantiations of `cor_et`
  and `cor_et2` at `r = 6` with exact equality in `eqs. (31)–(32)` (`root2.tex:804–807`).

## Source correspondence

- Equations `(38)–(40)` and `Section V-D` (`root2.tex:788-807`): `exampleA`, `exampleB`,
  `exampleE`, `exampleX0`, `exampleSigmaw`, `exampleK`, `exampleEps`, `numerical_example_valid`,
  `numerical_example_cor_et_at_equality`, `numerical_example_cor_et2_at_equality`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

open scoped Matrix

namespace Papers.arxiv_2204_07329

public section

/-! ### Section V-D Numerical System Parameters (`eq. (38)–(40)`) -/

/-- Plant state matrix `A` from `Section V-D` (`eq. (38)`). -/
def exampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1.2 : ℝ), 0.3; 0, 0.5]

/-- Control input matrix `B` from `Section V-D` (`eq. (38)`). -/
def exampleB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![(1 : ℝ); 0.5]

/-- Disturbance input matrix `E` from `Section V-D` (`eq. (38)`). -/
def exampleE : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), 2; 0.5, -0.5]

/-- Initial condition `x_0 = [2, 3]^\top` from `Section V-D` (`eq. (38)`). -/
noncomputable def exampleX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 3]

/-- Disturbance covariance `\Sigma_w = \mathrm{diag}(0.5, 0.25)` from `Section V-D` (`eq. (39)`). -/
def exampleSigmaw : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0.5 : ℝ), 0; 0, 0.25]

/-- State-feedback gain `K = [-0.7, -0.2]` from `Section V-D` (`eq. (40)`). -/
def exampleK : Matrix (Fin 1) (Fin 2) ℝ :=
  !![(-0.7 : ℝ), -0.2]

/-- Risk parameter `\varepsilon = 0.3` from `Section V-D`. -/
def exampleEps : ℝ := 0.3

/-- `\Sigma_w = \mathrm{diag}(0.5, 0.25)` is symmetric positive definite. -/
theorem exampleSigmaw_posDef : exampleSigmaw.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleSigmaw]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, exampleSigmaw,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2
    rcases hne with h0 | h1
    · have h0_sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1)]
    · have h1_sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0)]

/-- Closed-loop matrix `A + B K` is strictly Schur-contractive
(`\|A + B K\| \leq \sqrt{0.5425} < 1`). -/
theorem exampleClosedLoop_spectralNorm_lt_one :
    Matrix.spectralNorm (exampleA + exampleB * exampleK) < 1 := by
  have hcl : exampleA + exampleB * exampleK = !![(0.5 : ℝ), 0.1; -0.35, 0.4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleA, exampleB, exampleK] <;> norm_num
  rw [hcl, Matrix.spectralNorm_def]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_)
    (by norm_num : (0.8 : ℝ) < 1)
  have hnorm_sq : ‖(!![(0.5 : ℝ), 0.1; -0.35, 0.4]).toEuclideanLin x‖ ^ 2 ≤
      0.5425 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    set x0 : ℝ := x.ofLp 0
    set x1 : ℝ := x.ofLp 1
    nlinarith [sq_nonneg (0.1 * x0 - 0.5 * x1), sq_nonneg (0.4 * x0 + 0.35 * x1)]
  have hbound_sq : ‖(!![(0.5 : ℝ), 0.1; -0.35, 0.4]).toEuclideanLin x‖ ^ 2 ≤
      (0.8 * ‖x‖) ^ 2 := by
    nlinarith [sq_nonneg ‖x‖]
  change ‖(!![(0.5 : ℝ), 0.1; -0.35, 0.4]).toEuclideanLin x‖ ≤ 0.8 * ‖x‖
  nlinarith [norm_nonneg ((!![(0.5 : ℝ), 0.1; -0.35, 0.4]).toEuclideanLin x), norm_nonneg x]

/-- The pair `(A + B K, E)` is one-step reachable since `\det(E) = -1.5 \neq 0`. -/
theorem exampleClosedLoop_reachable :
    IsReachable (exampleA + exampleB * exampleK) exampleE := by
  rw [IsReachable_def]
  intro y
  let u1 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2
      ![(-0.5 * y.ofLp 0 - 2 * y.ofLp 1) / (-1.5 : ℝ),
        (-0.5 * y.ofLp 0 + y.ofLp 1) / (-1.5 : ℝ)]
  refine ⟨WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.1 = 0 then 0 else u1.ofLp p.2, ?_⟩
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, blockControllabilityMatrix_apply,
      exampleE] <;>
    dsimp only [u1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    ring

/-- Joint non-vacuity verification for all standing hypotheses on the `Section V-D` system. -/
theorem numerical_example_valid :
    exampleSigmaw.PosDef ∧
    Matrix.spectralNorm (exampleA + exampleB * exampleK) < 1 ∧
    IsReachable (exampleA + exampleB * exampleK) exampleE ∧
    exampleEps ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨exampleSigmaw_posDef, exampleClosedLoop_spectralNorm_lt_one,
    exampleClosedLoop_reachable, ⟨by norm_num [exampleEps], by norm_num [exampleEps]⟩⟩

/-- Exact verification of `r^2 > \varepsilon^{-1}\mathrm{Tr}(P)` at `r = 6` (`root2.tex:804`,
where `\varepsilon^{-1}\mathrm{Tr}(P) = 4204000 / 486353 \approx 2.94^2 < 36`). -/
theorem exampleClosedLoop_lyapunov_lt_36 :
    exampleEps⁻¹ *
      (discreteLyapunovSeries (exampleA + exampleB * exampleK) exampleE exampleSigmaw).trace <
      (6 : ℝ) ^ 2 := by
  set P := discreteLyapunovSeries (exampleA + exampleB * exampleK) exampleE exampleSigmaw
  have hcl : exampleA + exampleB * exampleK = !![(0.5 : ℝ), 0.1; -0.35, 0.4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleA, exampleB, exampleK] <;> norm_num
  have hsolve := discreteLyapunovSeries_solve (exampleA + exampleB * exampleK)
    exampleE exampleSigmaw exampleClosedLoop_spectralNorm_lt_one
  change (exampleA + exampleB * exampleK) * P * (exampleA + exampleB * exampleK)ᵀ - P +
    exampleE * exampleSigmaw * exampleEᵀ = 0 at hsolve
  rw [hcl] at hsolve
  have h00 := congrFun (congrFun hsolve 0) 0
  have h01 := congrFun (congrFun hsolve 0) 1
  have h10 := congrFun (congrFun hsolve 1) 0
  have h11 := congrFun (congrFun hsolve 1) 1
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, exampleE, exampleSigmaw] at h00 h01 h10 h11
  have htr : P.trace = P 0 0 + P 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  rw [htr]
  norm_num [exampleEps] at h00 h01 h10 h11 ⊢
  linarith

/-- Concrete `Section V-D` instantiation of `Corollary 5.1` (`root2.tex:804–807`): at `r = 6` and
exact equality in `eq. (31)`
(`\|B K\| \sigma_1 = (1 - \|A + B K\|)(6 - \sqrt{\varepsilon^{-1}\mathrm{Tr}(P)})`), `cor_et`
guarantees worst-case CVaR ultimate boundedness for `(exampleA, exampleB, exampleE, exampleK)`. -/
theorem numerical_example_cor_et_at_equality :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧
      Matrix.spectralNorm (exampleB * exampleK) * σ₁ =
        (1 - Matrix.spectralNorm (exampleA + exampleB * exampleK)) *
          (6 - Real.sqrt (exampleEps⁻¹ *
            (discreteLyapunovSeries
              (exampleA + exampleB * exampleK) exampleE exampleSigmaw).trace)) ∧
      ∃ T₁ : ℕ, 0 < T₁ ∧ ∀ t : ℕ, T₁ ≤ t →
        worstCaseCVaR (IidAmbiguitySet t exampleSigmaw) exampleEps
          (fun w ↦ ‖eventTriggeredState exampleA exampleB exampleE exampleK
            (fun x xhat ↦ σ₁ < ‖xhat - x‖) exampleX0 (extendFin w) t‖ ^ 2 - 6 ^ 2) ≤ 0 := by
  have hBK_ne : exampleB * exampleK ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [exampleB, exampleK] at h00
    norm_num at h00
  have hBK_pos : 0 < Matrix.spectralNorm (exampleB * exampleK) :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff _).not.mpr hBK_ne))
  have hε : exampleEps ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by norm_num [exampleEps], by norm_num [exampleEps]⟩
  have hP_pos := discreteLyapunovSeries_posDef (exampleA + exampleB * exampleK) exampleE
    exampleSigmaw_posDef exampleClosedLoop_spectralNorm_lt_one exampleClosedLoop_reachable
  set trTerm : ℝ := exampleEps⁻¹ *
    (discreteLyapunovSeries (exampleA + exampleB * exampleK) exampleE exampleSigmaw).trace
  have htr_nn : 0 ≤ trTerm :=
    mul_nonneg (inv_nonneg.mpr hε.1.le) hP_pos.posSemidef.trace_nonneg
  have hsqrt_lt : Real.sqrt trTerm < 6 := by
    have hsq := Real.sq_sqrt htr_nn
    have hlt := exampleClosedLoop_lyapunov_lt_36
    change trTerm < (6 : ℝ) ^ 2 at hlt
    nlinarith [Real.sqrt_nonneg trTerm]
  have hrhs_pos : 0 < (1 - Matrix.spectralNorm (exampleA + exampleB * exampleK)) *
      (6 - Real.sqrt trTerm) :=
    mul_pos (sub_pos.mpr exampleClosedLoop_spectralNorm_lt_one) (sub_pos.mpr hsqrt_lt)
  let σ₁ : ℝ := ((1 - Matrix.spectralNorm (exampleA + exampleB * exampleK)) *
      (6 - Real.sqrt trTerm)) / Matrix.spectralNorm (exampleB * exampleK)
  have hσ₁_pos : 0 < σ₁ := div_pos hrhs_pos hBK_pos
  have hσ₁_eq : Matrix.spectralNorm (exampleB * exampleK) * σ₁ =
      (1 - Matrix.spectralNorm (exampleA + exampleB * exampleK)) * (6 - Real.sqrt trTerm) :=
    mul_div_cancel₀ _ hBK_pos.ne'
  exact ⟨σ₁, hσ₁_pos, hσ₁_eq,
    cor_et exampleSigmaw_posDef exampleClosedLoop_spectralNorm_lt_one
      exampleClosedLoop_reachable hε (by norm_num) hσ₁_pos.le
      exampleClosedLoop_lyapunov_lt_36 hσ₁_eq.le exampleX0⟩

/-- Concrete `Section V-D` instantiation of `Corollary 5.2` (`root2.tex:804–807`): at `r = 6` and
exact equality in `eq. (32)`
(`\|B\| \sigma_2 = (1 - \|A + B K\|)(6 - \sqrt{\varepsilon^{-1}\mathrm{Tr}(P)})`), `cor_et2`
guarantees worst-case CVaR ultimate boundedness for `(exampleA, exampleB, exampleE, exampleK)`. -/
theorem numerical_example_cor_et2_at_equality :
    ∃ σ₂ : ℝ, 0 < σ₂ ∧
      Matrix.spectralNorm exampleB * σ₂ =
        (1 - Matrix.spectralNorm (exampleA + exampleB * exampleK)) *
          (6 - Real.sqrt (exampleEps⁻¹ *
            (discreteLyapunovSeries
              (exampleA + exampleB * exampleK) exampleE exampleSigmaw).trace)) ∧
      ∃ T₂ : ℕ, 0 < T₂ ∧ ∀ t : ℕ, T₂ ≤ t →
        worstCaseCVaR (IidAmbiguitySet t exampleSigmaw) exampleEps
          (fun w ↦ ‖eventTriggeredState exampleA exampleB exampleE exampleK
            (fun x xhat ↦ σ₂ < ‖exampleK.toEuclideanLin (xhat - x)‖)
            exampleX0 (extendFin w) t‖ ^ 2 - 6 ^ 2) ≤ 0 := by
  have hB_ne : exampleB ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [exampleB] at h00
  have hB_pos : 0 < Matrix.spectralNorm exampleB :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff _).not.mpr hB_ne))
  have hε : exampleEps ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by norm_num [exampleEps], by norm_num [exampleEps]⟩
  have hP_pos := discreteLyapunovSeries_posDef (exampleA + exampleB * exampleK) exampleE
    exampleSigmaw_posDef exampleClosedLoop_spectralNorm_lt_one exampleClosedLoop_reachable
  set trTerm : ℝ := exampleEps⁻¹ *
    (discreteLyapunovSeries (exampleA + exampleB * exampleK) exampleE exampleSigmaw).trace
  have htr_nn : 0 ≤ trTerm :=
    mul_nonneg (inv_nonneg.mpr hε.1.le) hP_pos.posSemidef.trace_nonneg
  have hsqrt_lt : Real.sqrt trTerm < 6 := by
    have hsq := Real.sq_sqrt htr_nn
    have hlt := exampleClosedLoop_lyapunov_lt_36
    change trTerm < (6 : ℝ) ^ 2 at hlt
    nlinarith [Real.sqrt_nonneg trTerm]
  have hrhs_pos : 0 < (1 - Matrix.spectralNorm (exampleA + exampleB * exampleK)) *
      (6 - Real.sqrt trTerm) :=
    mul_pos (sub_pos.mpr exampleClosedLoop_spectralNorm_lt_one) (sub_pos.mpr hsqrt_lt)
  let σ₂ : ℝ := ((1 - Matrix.spectralNorm (exampleA + exampleB * exampleK)) *
      (6 - Real.sqrt trTerm)) / Matrix.spectralNorm exampleB
  have hσ₂_pos : 0 < σ₂ := div_pos hrhs_pos hB_pos
  have hσ₂_eq : Matrix.spectralNorm exampleB * σ₂ =
      (1 - Matrix.spectralNorm (exampleA + exampleB * exampleK)) * (6 - Real.sqrt trTerm) :=
    mul_div_cancel₀ _ hB_pos.ne'
  exact ⟨σ₂, hσ₂_pos, hσ₂_eq,
    cor_et2 exampleSigmaw_posDef exampleClosedLoop_spectralNorm_lt_one
      exampleClosedLoop_reachable hε (by norm_num) hσ₂_pos.le
      exampleClosedLoop_lyapunov_lt_36 hσ₂_eq.le exampleX0⟩

end

end Papers.arxiv_2204_07329

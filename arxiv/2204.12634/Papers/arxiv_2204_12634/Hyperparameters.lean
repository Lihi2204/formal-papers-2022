module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Fisher, Anuradha M. Annaswamy,
   "Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners",
   arXiv:2204.12634, https://arxiv.org/abs/2204.12634. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12634.HighOrderTuner

/-!
# Extended Allowable Hyperparameter Region for the High-Order Tuner (`arXiv:2204.12634`)

Formalization of Appendix E (`e_appendix.tex`, `subsec:ht_hyperparameters`) of Fisher and
Annaswamy, *Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order
Tuners* (`arXiv:2204.12634`), establishing an extended stability region strictly larger than
Proposition 3 (`pro:ht_Lyapunov`).

## Main declarations

- `htLambda`: normalized regressor ratio `λ_k = ‖φ_k‖² / N_k ∈ [0, 1]` (`eqn:ht_lambda`).
- `htCoeffA`, `htCoeffB`, `htCoeffC`, `htCoeffD`: `λ`-dependent quadratic coefficients
  `a(γ, β, λ)`, `b(γ, β, λ)`, `c(γ, β, λ)`, and `d(γ, β, λ)` (`e_appendix.tex:44-61`).
- `htCoeffCMin`, `htCoeffDMin`: worst-case minima `c(γ, β) = inf_{λ ∈ [0, 1]} c(γ, β, λ)` and
  `d(γ, β) = inf_{λ ∈ [0, 1]} d(γ, β, λ)` (`eqn:ht_c_min`, `eqn:ht_d_min`).
- `htLyapunov_step_le_extended`: extended one-step Lyapunov descent
  `ΔV_k ≤ -d(γ, β) ‖ε_{k+1}‖² / N_k ≤ 0` (`eqn:ht_Lyapunov_increment_2`).
- `pro_ht_Lyapunov_extended`, `thm_ht_error_bounded_extended`: global boundedness and asymptotic
  state-error convergence `‖e_k‖ → 0` whenever `0 < β < 2`, `c(γ, β) > 0`, and `d(γ, β) > 0`.
- `ht_extended_hyperparameters_witness`: concrete witness at `(β, γ) = (1/2, 3/2)` showing
  `c(3/2, 1/2) > 0`, `d(3/2, 1/2) > 0`, `htAlpha (1/2) (3/2) ≤ 0` (outside Proposition 3), and
  full closed-loop tracking convergence via `thm_ht_error_bounded_extended`.

## Source correspondence

- `eqn:ht_lambda` (`e_appendix.tex:19-21`): `htLambda`, `htLambda_mem_Icc`
- `eqn:ht_d`, `eqn:ht_c_min`, `eqn:ht_d_min` (`e_appendix.tex:44-64`):
  `htCoeffA`, `htCoeffB`, `htCoeffC`, `htCoeffD`, `htCoeffCMin`, `htCoeffDMin`
- `eqn:ht_Lyapunov_increment_2` (`e_appendix.tex:66-69`):
  `htLyapunov_step_le_extended`, `pro_ht_Lyapunov_extended`, `thm_ht_error_bounded_extended`
- `fig:ht_allowable_hyperparameters` (`e_appendix.tex:75-85`):
  `ht_extended_hyperparameters_witness`

## Formalization Notes

None in this module (the graphical discretization note at `e_appendix.tex:75-85` and Figure 1
agree with the exact algebraic characterization `c(γ, β) > 0 ∧ d(γ, β) > 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_12634

open Filter Matrix Topology

section ExtendedCoefficients

/-- Normalized squared regressor ratio `λ = ‖φ‖² / N ∈ [0, 1]` (`eqn:ht_lambda`,
`e_appendix.tex:20`). -/
def htLambda {n p : Type*} [Fintype n] [Fintype p]
    (mu : ℝ) (phi : EuclideanSpace ℝ (n ⊕ p)) : ℝ :=
  ‖phi‖ ^ 2 / normFactor mu phi

/-- Definitional unfolding of `htLambda`. -/
theorem htLambda_def {n p : Type*} [Fintype n] [Fintype p]
    (mu : ℝ) (phi : EuclideanSpace ℝ (n ⊕ p)) :
    htLambda mu phi = ‖phi‖ ^ 2 / normFactor mu phi := (rfl)

theorem htLambda_mem_Icc {n p : Type*} [Fintype n] [Fintype p]
    {mu : ℝ} (hmu : 0 < mu) (phi : EuclideanSpace ℝ (n ⊕ p)) :
    htLambda mu phi ∈ Set.Icc (0 : ℝ) 1 := by
  rw [htLambda_def]
  have hN : 0 < normFactor mu phi := normFactor_pos hmu phi
  exact ⟨div_nonneg (sq_nonneg _) hN.le, (div_le_one hN).mpr (normFactor_ge_norm_sq mu phi)⟩

/-- Coefficient `a(γ, β, λ)` from `e_appendix.tex:44,51`. -/
def htCoeffA (gamma beta lam : ℝ) : ℝ :=
  gamma * (2 * (1 - gamma * lam) * (1 - gamma * beta * lam) ^ 2 + gamma * beta ^ 2 * lam)

/-- Definitional unfolding of `htCoeffA`. -/
theorem htCoeffA_def (gamma beta lam : ℝ) :
    htCoeffA gamma beta lam =
      gamma * (2 * (1 - gamma * lam) * (1 - gamma * beta * lam) ^ 2 + gamma * beta ^ 2 * lam) :=
  (rfl)

/-- Coefficient `b(γ, β, λ)` from `e_appendix.tex:45-46,52`. -/
def htCoeffB (gamma beta lam : ℝ) : ℝ :=
  gamma *
    (2 * beta * (1 - gamma * lam) * (1 - gamma * beta * lam) - beta +
      2 * (1 - beta) * (1 - gamma * beta * lam))

/-- Definitional unfolding of `htCoeffB`. -/
theorem htCoeffB_def (gamma beta lam : ℝ) :
    htCoeffB gamma beta lam =
      gamma *
        (2 * beta * (1 - gamma * lam) * (1 - gamma * beta * lam) - beta +
          2 * (1 - beta) * (1 - gamma * beta * lam)) := (rfl)

/-- Coefficient `c(γ, β, λ)` from `e_appendix.tex:47-48,53`. -/
def htCoeffC (gamma beta lam : ℝ) : ℝ :=
  beta * (2 * gamma * beta * (1 - gamma * lam) + 2 - beta + 4 * gamma * (1 - beta))

/-- Definitional unfolding of `htCoeffC`. -/
theorem htCoeffC_def (gamma beta lam : ℝ) :
    htCoeffC gamma beta lam =
      beta * (2 * gamma * beta * (1 - gamma * lam) + 2 - beta + 4 * gamma * (1 - beta)) := (rfl)

/-- Discriminant coefficient `d(γ, β, λ) = a(γ, β, λ) - b(γ, β, λ)² / c(γ, β, λ)`
(`eqn:ht_d`, `e_appendix.tex:61`). -/
def htCoeffD (gamma beta lam : ℝ) : ℝ :=
  htCoeffA gamma beta lam - (htCoeffB gamma beta lam) ^ 2 / htCoeffC gamma beta lam

/-- Definitional unfolding of `htCoeffD`. -/
theorem htCoeffD_def (gamma beta lam : ℝ) :
    htCoeffD gamma beta lam =
      htCoeffA gamma beta lam - (htCoeffB gamma beta lam) ^ 2 / htCoeffC gamma beta lam := (rfl)

/-- Worst-case coefficient `c(γ, β) = inf_{λ ∈ [0, 1]} c(γ, β, λ)`
(`eqn:ht_c_min`, `e_appendix.tex:62`). -/
def htCoeffCMin (gamma beta : ℝ) : ℝ :=
  sInf (htCoeffC gamma beta '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `htCoeffCMin`. -/
theorem htCoeffCMin_def (gamma beta : ℝ) :
    htCoeffCMin gamma beta = sInf (htCoeffC gamma beta '' Set.Icc (0 : ℝ) 1) := (rfl)

/-- Worst-case coefficient `d(γ, β) = inf_{λ ∈ [0, 1]} d(γ, β, λ)`
(`eqn:ht_d_min`, `e_appendix.tex:63`). -/
def htCoeffDMin (gamma beta : ℝ) : ℝ :=
  sInf (htCoeffD gamma beta '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `htCoeffDMin`. -/
theorem htCoeffDMin_def (gamma beta : ℝ) :
    htCoeffDMin gamma beta = sInf (htCoeffD gamma beta '' Set.Icc (0 : ℝ) 1) := (rfl)

private lemma continuous_htCoeffA (gamma beta : ℝ) : Continuous (htCoeffA gamma beta) := by
  have h1 : Continuous (fun lam : ℝ ↦ 1 - gamma * lam) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have h2 : Continuous (fun lam : ℝ ↦ (1 - gamma * beta * lam) ^ 2) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).pow 2
  have h3 : Continuous (fun lam : ℝ ↦ gamma * beta ^ 2 * lam) :=
    continuous_const.mul continuous_id
  change Continuous fun lam : ℝ ↦
    gamma * (2 * (1 - gamma * lam) * (1 - gamma * beta * lam) ^ 2 + gamma * beta ^ 2 * lam)
  exact continuous_const.mul (((continuous_const.mul h1).mul h2).add h3)

private lemma continuous_htCoeffB (gamma beta : ℝ) : Continuous (htCoeffB gamma beta) := by
  have h1 : Continuous (fun lam : ℝ ↦ 1 - gamma * lam) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have h2 : Continuous (fun lam : ℝ ↦ 1 - gamma * beta * lam) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  change Continuous fun lam : ℝ ↦
    gamma *
      (2 * beta * (1 - gamma * lam) * (1 - gamma * beta * lam) - beta +
        2 * (1 - beta) * (1 - gamma * beta * lam))
  exact continuous_const.mul
    ((((continuous_const.mul h1).mul h2).sub continuous_const).add (continuous_const.mul h2))

private lemma continuous_htCoeffC (gamma beta : ℝ) : Continuous (htCoeffC gamma beta) := by
  have h1 : Continuous (fun lam : ℝ ↦ 1 - gamma * lam) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  change Continuous fun lam : ℝ ↦
    beta * (2 * gamma * beta * (1 - gamma * lam) + 2 - beta + 4 * gamma * (1 - beta))
  exact continuous_const.mul
    ((((continuous_const.mul h1).add continuous_const).sub continuous_const).add continuous_const)

/-- For every `λ ∈ [0, 1]`, `c(γ, β) ≤ c(γ, β, λ)`. -/
theorem htCoeffCMin_le {gamma beta lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    htCoeffCMin gamma beta ≤ htCoeffC gamma beta lam := by
  rw [htCoeffCMin_def]
  have hcomp : IsCompact (htCoeffC gamma beta '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (continuous_htCoeffC gamma beta)
  exact csInf_le hcomp.bddBelow ⟨lam, hlam, rfl⟩

/-- Lower bound criterion: if `m ≤ c(γ, β, λ)` for all `λ ∈ [0, 1]`, then `m ≤ c(γ, β)`. -/
theorem le_htCoeffCMin {gamma beta m : ℝ}
    (hm : ∀ lam ∈ Set.Icc (0 : ℝ) 1, m ≤ htCoeffC gamma beta lam) :
    m ≤ htCoeffCMin gamma beta := by
  rw [htCoeffCMin_def]
  refine le_csInf (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact hm lam hlam

/-- For every `λ ∈ [0, 1]`, `d(γ, β) ≤ d(γ, β, λ)` whenever `0 < c(γ, β)`. -/
theorem htCoeffDMin_le {gamma beta lam : ℝ} (hcMin : 0 < htCoeffCMin gamma beta)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    htCoeffDMin gamma beta ≤ htCoeffD gamma beta lam := by
  rw [htCoeffDMin_def]
  have hcont : ContinuousOn (htCoeffD gamma beta) (Set.Icc (0 : ℝ) 1) := by
    have hD : htCoeffD gamma beta = fun t ↦
        htCoeffA gamma beta t - (htCoeffB gamma beta t) ^ 2 / htCoeffC gamma beta t := by
      ext t; exact htCoeffD_def gamma beta t
    rw [hD]
    refine (continuous_htCoeffA gamma beta).continuousOn.sub ?_
    refine ((continuous_htCoeffB gamma beta).pow 2).continuousOn.div
      (continuous_htCoeffC gamma beta).continuousOn fun t ht ↦ ?_
    exact (lt_of_lt_of_le hcMin (htCoeffCMin_le ht)).ne'
  have hcomp : IsCompact (htCoeffD gamma beta '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hcont
  exact csInf_le hcomp.bddBelow ⟨lam, hlam, rfl⟩

/-- Lower bound criterion: if `m ≤ d(γ, β, λ)` for all `λ ∈ [0, 1]`, then `m ≤ d(γ, β)`. -/
theorem le_htCoeffDMin {gamma beta m : ℝ}
    (hm : ∀ lam ∈ Set.Icc (0 : ℝ) 1, m ≤ htCoeffD gamma beta lam) :
    m ≤ htCoeffDMin gamma beta := by
  rw [htCoeffDMin_def]
  refine le_csInf (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact hm lam hlam

end ExtendedCoefficients

section ExtendedStability

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Extended one-step Lyapunov descent (`eqn:ht_Lyapunov_increment_2`, `e_appendix.tex:66-69`):
if `μ > 0`, `0 < β < 2`, `c(γ, β) > 0`, and `d(γ, β) > 0`, then
`ΔV_k ≤ -d(γ, β) ‖ε_{k+1}‖² / N_k ≤ 0`. -/
theorem htLyapunov_step_le_extended {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {mu beta gamma : ℝ} (hmu : 0 < mu) (hbeta0 : 0 < beta) (hbeta2 : beta < 2)
    (hcMin : 0 < htCoeffCMin gamma beta) (hdMin : 0 < htCoeffDMin gamma beta)
    (thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m)
    (heps : eps = WithLp.toLp 2 (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp)) :
    let step := htSeqStep mu beta gamma xi thetaHat phi eps
    htLyapunov thetaStar step.1 step.2 - htLyapunov thetaStar xi thetaHat ≤
        -htCoeffDMin gamma beta * (‖eps‖ ^ 2 / normFactor mu phi) ∧
      -htCoeffDMin gamma beta * (‖eps‖ ^ 2 / normFactor mu phi) ≤ 0 := by
  intro step
  set N := normFactor mu phi
  set lam := htLambda mu phi
  set thetaBar := thetaHat - (gamma * beta / N) • Matrix.vecMulVec eps.ofLp phi.ofLp
  set thetaTildeNext := WithLp.toLp 2 (thetaTilde step.2 thetaStar *ᵥ phi.ofLp)
  set diffPhi := WithLp.toLp 2 ((thetaBar - xi) *ᵥ phi.ofLp)
  have hNpos : 0 < N := normFactor_pos hmu phi
  have hlamIcc : lam ∈ Set.Icc (0 : ℝ) 1 := htLambda_mem_Icc hmu phi
  have hlamDef : ‖phi‖ ^ 2 / N = lam := (htLambda_def mu phi).symm
  have hdV := htLyapunov_step_eq_base hmu beta gamma thetaStar xi thetaHat phi eps heps
  dsimp only at hdV
  have hap := ht_a_posteriori_predictionError_eq mu beta gamma thetaStar xi thetaHat phi eps heps
  dsimp only at hap
  have hap' : thetaTildeNext =
      (1 - gamma * beta * (‖phi‖ ^ 2 / N)) • eps - beta • diffPhi := hap
  have hDPhiNorm : ‖diffPhi‖ ^ 2 ≤ N * ‖thetaBar - xi‖ ^ 2 := by
    have h1 := norm_toLp_mulVec_le_frobenius (thetaBar - xi) phi
    have h2 : ‖diffPhi‖ ^ 2 ≤ (‖thetaBar - xi‖ * ‖phi‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) h1
    have h3 : (‖thetaBar - xi‖ * ‖phi‖) ^ 2 = ‖phi‖ ^ 2 * ‖thetaBar - xi‖ ^ 2 := by ring
    have h4 : ‖phi‖ ^ 2 * ‖thetaBar - xi‖ ^ 2 ≤ N * ‖thetaBar - xi‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (normFactor_ge_norm_sq mu phi) (sq_nonneg _)
    linarith
  have hB2Bd : -beta * (2 - beta) * ‖thetaBar - xi‖ ^ 2 ≤
      -(beta * (2 - beta) / N) * ‖diffPhi‖ ^ 2 := by
    have hbm : 0 < beta * (2 - beta) := mul_pos hbeta0 (sub_pos.mpr hbeta2)
    have hdiv : ‖diffPhi‖ ^ 2 / N ≤ ‖thetaBar - xi‖ ^ 2 := (div_le_iff₀ hNpos).mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_left hdiv hbm.le
    have hid : beta * (2 - beta) * (‖diffPhi‖ ^ 2 / N) =
        (beta * (2 - beta) / N) * ‖diffPhi‖ ^ 2 := by ring
    linarith
  have htNextSq : ‖thetaTildeNext‖ ^ 2 =
      (1 - gamma * beta * lam) ^ 2 * ‖eps‖ ^ 2 -
        2 * beta * (1 - gamma * beta * lam) * ⟪diffPhi, eps⟫_ℝ + beta ^ 2 * ‖diffPhi‖ ^ 2 := by
    rw [hap', hlamDef, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm eps diffPhi]
    ring
  have hcDT : ⟪diffPhi, thetaTildeNext⟫_ℝ =
      (1 - gamma * beta * lam) * ⟪diffPhi, eps⟫_ℝ - beta * ‖diffPhi‖ ^ 2 := by
    rw [hap', hlamDef, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hquad :
      htLyapunov thetaStar step.1 step.2 - htLyapunov thetaStar xi thetaHat ≤
        -(htCoeffA gamma beta lam / N) * ‖eps‖ ^ 2 +
          (2 * htCoeffB gamma beta lam / N) * ⟪diffPhi, eps⟫_ℝ -
          (htCoeffC gamma beta lam / N) * ‖diffPhi‖ ^ 2 := by
    have hid :
        -(2 * gamma / N) * (1 - gamma * lam) *
            ((1 - gamma * beta * lam) ^ 2 * ‖eps‖ ^ 2 -
              2 * beta * (1 - gamma * beta * lam) * ⟪diffPhi, eps⟫_ℝ +
              beta ^ 2 * ‖diffPhi‖ ^ 2) -
          (gamma ^ 2 * beta ^ 2 * ‖phi‖ ^ 2 / N ^ 2) * ‖eps‖ ^ 2 -
          (2 * gamma * beta / N) * ⟪diffPhi, eps⟫_ℝ -
          (beta * (2 - beta) / N) * ‖diffPhi‖ ^ 2 +
          (4 * gamma * (1 - beta) / N) *
            ((1 - gamma * beta * lam) * ⟪diffPhi, eps⟫_ℝ - beta * ‖diffPhi‖ ^ 2) =
        -(htCoeffA gamma beta lam / N) * ‖eps‖ ^ 2 +
          (2 * htCoeffB gamma beta lam / N) * ⟪diffPhi, eps⟫_ℝ -
          (htCoeffC gamma beta lam / N) * ‖diffPhi‖ ^ 2 := by
      have hphiEq : ‖phi‖ ^ 2 = lam * N := by
        rw [← hlamDef]; field_simp [hNpos.ne']
      rw [hphiEq, htCoeffA_def, htCoeffB_def, htCoeffC_def]
      field_simp [hNpos.ne']
      ring
    rw [hlamDef, htNextSq, hcDT] at hdV
    linarith
  have hcPos : 0 < htCoeffC gamma beta lam := lt_of_lt_of_le hcMin (htCoeffCMin_le hlamIcc)
  set w := diffPhi - (htCoeffB gamma beta lam / htCoeffC gamma beta lam) • eps
  have hwSq : 0 ≤ (htCoeffC gamma beta lam / N) * ‖w‖ ^ 2 := by positivity
  have hwExp : ‖w‖ ^ 2 =
      ‖diffPhi‖ ^ 2 -
        2 * (htCoeffB gamma beta lam / htCoeffC gamma beta lam) * ⟪diffPhi, eps⟫_ℝ +
        (htCoeffB gamma beta lam / htCoeffC gamma beta lam) ^ 2 * ‖eps‖ ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  have hdEq :
      -(htCoeffA gamma beta lam / N) * ‖eps‖ ^ 2 +
          (2 * htCoeffB gamma beta lam / N) * ⟪diffPhi, eps⟫_ℝ -
          (htCoeffC gamma beta lam / N) * ‖diffPhi‖ ^ 2 +
          (htCoeffC gamma beta lam / N) * ‖w‖ ^ 2 =
        -htCoeffD gamma beta lam * (‖eps‖ ^ 2 / N) := by
    rw [hwExp, htCoeffD_def]
    field_simp [hNpos.ne', hcPos.ne']
    ring
  have hdLe : htLyapunov thetaStar step.1 step.2 - htLyapunov thetaStar xi thetaHat ≤
      -htCoeffD gamma beta lam * (‖eps‖ ^ 2 / N) := by linarith
  have hdMinLe : htCoeffDMin gamma beta ≤ htCoeffD gamma beta lam := htCoeffDMin_le hcMin hlamIcc
  have hcomp : -htCoeffD gamma beta lam * (‖eps‖ ^ 2 / N) ≤
      -htCoeffDMin gamma beta * (‖eps‖ ^ 2 / N) := by
    have hm := mul_le_mul_of_nonneg_right hdMinLe (div_nonneg (sq_nonneg ‖eps‖) hNpos.le)
    linarith
  refine ⟨hdLe.trans hcomp, ?_⟩
  have hnn : 0 ≤ htCoeffDMin gamma beta * (‖eps‖ ^ 2 / N) :=
    mul_nonneg hdMin.le (div_nonneg (sq_nonneg ‖eps‖) hNpos.le)
  linarith

private lemma htLyapunov_bounds_ext {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ} {B : ℝ}
    (hB : htLyapunov thetaStar xi thetaHat ≤ B) :
    ‖thetaHat - thetaStar‖ ≤ 2 * Real.sqrt B ∧ ‖xi‖ ≤ ‖thetaStar‖ + Real.sqrt B := by
  rw [htLyapunov_def] at hB
  have hxi : ‖xi - thetaStar‖ ≤ Real.sqrt B :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖thetaHat - xi‖])
  have hdiff : ‖thetaHat - xi‖ ≤ Real.sqrt B :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖xi - thetaStar‖])
  refine ⟨?_, ?_⟩
  · have htri : thetaHat - thetaStar = (thetaHat - xi) + (xi - thetaStar) := by abel
    rw [htri]
    calc ‖(thetaHat - xi) + (xi - thetaStar)‖
        ≤ ‖thetaHat - xi‖ + ‖xi - thetaStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt B + Real.sqrt B := add_le_add hdiff hxi
      _ = 2 * Real.sqrt B := by ring
  · have htri : xi = (xi - thetaStar) + thetaStar := by abel
    rw [htri]
    calc ‖(xi - thetaStar) + thetaStar‖
        ≤ ‖xi - thetaStar‖ + ‖thetaStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt B + ‖thetaStar‖ := add_le_add hxi le_rfl
      _ = ‖thetaStar‖ + Real.sqrt B := add_comm _ _

/-- Extended Proposition 3 (`e_appendix.tex:66-69`): for any `μ > 0`, `0 < β < 2` with
`c(γ, β) > 0` and `d(γ, β) > 0`, `V_k = ‖Ξ̂_k - Θ_*‖_F² + ‖Θ̂_k - Ξ̂_k‖_F²` is a nonincreasing
Lyapunov function for Algorithm 2 (`htAdaptStep`), guaranteeing uniform boundedness of `Θ̃_k`,
`Ξ̂_k`, and the auxiliary state `s_k`. -/
theorem pro_ht_Lyapunov_extended
    {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    (hB : LinearIndependent ℝ B.col) (hMatch : Am = Ap + B * KStar)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (r : ℕ → EuclideanSpace ℝ m) {mu beta gamma : ℝ}
    (hmu : 0 < mu) (hbeta0 : 0 < beta) (hbeta2 : beta < 2)
    (hcMin : 0 < htCoeffCMin gamma beta) (hdMin : 0 < htCoeffDMin gamma beta)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ s₀ : Matrix m (n ⊕ p) ℝ) :
    let adapt := htAdaptStep mu beta gamma
    let thetaStar := thetaParam KStar a
    let xiHat : ℕ → Matrix m (n ⊕ p) ℝ := fun k ↦
      if k = 0 then theta₀ else adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k
    let V : ℕ → ℝ := fun k ↦
      htLyapunov thetaStar (xiHat k) (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
    let epsNext := adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀
    let N := adaptiveNormFactor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ mu
    (∀ k : ℕ,
      V (k + 1) - V k ≤ -htCoeffDMin gamma beta * (‖epsNext k‖ ^ 2 / N k) ∧
        -htCoeffDMin gamma beta * (‖epsNext k‖ ^ 2 / N k) ≤ 0) ∧
      Antitone V ∧
      (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
        ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) thetaStar‖ ≤ Bθ) ∧
      (∃ Bξ : ℝ, 0 ≤ Bξ ∧
        (∀ k : ℕ, ‖xiHat k‖ ≤ Bξ) ∧
        (∀ k : ℕ, ‖adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖ ≤ Bξ)) := by
  intro adapt thetaStar xiHat V epsNext N
  have hinc : ∀ k : ℕ,
      V (k + 1) - V k ≤ -htCoeffDMin gamma beta * (‖epsNext k‖ ^ 2 / N k) ∧
        -htCoeffDMin gamma beta * (‖epsNext k‖ ^ 2 / N k) ≤ 0 := by
    intro k
    have hstep := adaptiveControlLoop_ht_step Ap B a f Am r mu beta gamma xp₀ xm₀ theta₀ s₀ k
    have heps : epsNext k =
        WithLp.toLp 2 (thetaTilde
          (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) thetaStar *ᵥ
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp) :=
      adaptivePredictionError_eq_thetaTilde_mulVec a f r adapt xp₀ xm₀ theta₀ s₀ hB hMatch k
    have hle := htLyapunov_step_le_extended hmu hbeta0 hbeta2 hcMin hdMin thetaStar
      (xiHat k) (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
      (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) (epsNext k) heps
    have hfst : xiHat (k + 1) =
        (htSeqStep mu beta gamma (xiHat k)
          (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) (epsNext k)).1 :=
      congrArg Prod.fst hstep
    have hsnd : adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
        (htSeqStep mu beta gamma (xiHat k)
          (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) (epsNext k)).2 :=
      congrArg Prod.snd hstep
    dsimp only [V, N]
    rw [hfst, hsnd, adaptiveNormFactor_def]
    exact hle
  have hanti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have ⟨h1, h2⟩ := hinc k
    linarith
  have hbd : ∀ k : ℕ,
      ‖adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k - thetaStar‖ ≤
          2 * Real.sqrt (V 0) ∧
        ‖xiHat k‖ ≤ ‖thetaStar‖ + Real.sqrt (V 0) :=
    fun k ↦ htLyapunov_bounds_ext (hanti (Nat.zero_le k))
  refine ⟨hinc, hanti, ?_, ?_⟩
  · refine ⟨2 * Real.sqrt (V 0), by positivity, fun k ↦ ?_⟩
    rw [thetaTilde_def]
    exact (hbd k).1
  · refine ⟨max ‖s₀‖ (‖thetaStar‖ + Real.sqrt (V 0)),
        (norm_nonneg s₀).trans (le_max_left _ _), ?_, ?_⟩
    · intro k
      exact (hbd k).2.trans (le_max_right _ _)
    · intro k
      cases k with
      | zero =>
        rw [adaptiveAuxState_zero]
        exact le_max_left _ _
      | succ j =>
        have heq : adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (j + 1) =
            xiHat (j + 1) := by
          dsimp only [xiHat]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [heq]
        exact (hbd (j + 1)).2.trans (le_max_right _ _)

/-- Extended Theorem 2 (`e_appendix.tex:66-79`): closed-loop boundedness and asymptotic state-error
convergence `‖e_k‖ → 0` for the High-Order Tuner across the extended hyperparameter region
`0 < β < 2`, `c(γ, β) > 0`, `d(γ, β) > 0`. -/
theorem thm_ht_error_bounded_extended
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    {a : p → EuclideanSpace ℝ m} {f : p → EuclideanSpace ℝ n → ℝ} {M : p → NNReal}
    (hAsn : PlantAssumptions Ap B f M)
    (hAm : Am.IsSchurStable) (hMatch : Am = Ap + B * KStar)
    (r : ℕ → EuclideanSpace ℝ m) {rmax mu beta gamma : ℝ}
    (hr : ∀ k : ℕ, ‖r k‖ ≤ rmax)
    (hmu : 0 < mu) (hbeta0 : 0 < beta) (hbeta2 : beta < 2)
    (hcMin : 0 < htCoeffCMin gamma beta) (hdMin : 0 < htCoeffDMin gamma beta)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ s₀ : Matrix m (n ⊕ p) ℝ) :
    let adapt := htAdaptStep mu beta gamma
    let thetaStar := thetaParam KStar a
    (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
      ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) thetaStar‖ ≤ Bθ) ∧
    (∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ,
      ‖adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖ ≤ Bx) ∧
    Tendsto (fun k : ℕ ↦ ‖adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖)
      atTop (𝓝 0) := by
  intro adapt thetaStar
  obtain ⟨hinc, _, hBθ, _⟩ := pro_ht_Lyapunov_extended
    ((plantAssumptions_iff Ap B f M).mp hAsn).2.1 hMatch a f r hmu hbeta0 hbeta2
    hcMin hdMin xp₀ xm₀ theta₀ s₀
  set xiHat : ℕ → Matrix m (n ⊕ p) ℝ := fun k ↦
    if k = 0 then theta₀ else adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k
  set V : ℕ → ℝ := fun k ↦
    htLyapunov thetaStar (xiHat k) (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
  set epsNext := adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀
  set N := adaptiveNormFactor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ mu
  have hsum : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, (‖epsNext k‖ ^ 2 / N k) ≤ V 0 / htCoeffDMin gamma beta := by
    intro K
    have hle : ∑ k ∈ Finset.range K, (‖epsNext k‖ ^ 2 / N k) ≤
        ∑ k ∈ Finset.range K, (V k - V (k + 1)) / htCoeffDMin gamma beta := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := (hinc k).1
      exact (le_div_iff₀ hdMin).mpr (by linarith)
    rw [← Finset.sum_div, Finset.sum_range_sub' V K] at hle
    have hVK : 0 ≤ V K := htLyapunov_nonneg _ _ _
    exact hle.trans (div_le_div_of_nonneg_right (by linarith) hdMin.le)
  have hlim : Tendsto (fun k : ℕ ↦ ‖epsNext k‖ ^ 2 / N k) atTop (𝓝 0) := by
    have hpos : ∀ k : ℕ, 0 ≤ ‖epsNext k‖ ^ 2 / N k := fun k ↦ by
      dsimp only [N]
      rw [adaptiveNormFactor_def]
      exact div_nonneg (sq_nonneg _) (normFactor_pos hmu _).le
    exact (summable_of_sum_range_le hpos hsum).tendsto_atTop_zero
  obtain ⟨hBx, heLim⟩ :=
    closedLoop_bounded_and_tendsto_zero hAsn hAm hMatch r hmu hr adapt xp₀ xm₀ theta₀ s₀ hlim
  exact ⟨hBθ, hBx, heLim⟩

/-- Concrete non-vacuity witness showing the extended stability region strictly enlarges
Proposition 3: at `(β, γ) = (1 / 2, 3 / 2)`, we have `htAlpha (1 / 2) (3 / 2) = -3 ≤ 0` (outside
Proposition 3 and Theorem 2), yet `c(3 / 2, 1 / 2) ≥ 15 / 8 > 0` and
`d(3 / 2, 1 / 2) ≥ 3 / 16 > 0`, so `thm_ht_error_bounded_extended` establishes closed-loop
boundedness and asymptotic tracking convergence. -/
theorem ht_extended_hyperparameters_witness :
    let Ap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let KStar : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, -1 / 2]]
    let Am : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 1 / 2]]
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ Real.sin (x.ofLp 0)
    let r : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let beta : ℝ := 1 / 2
    let gamma : ℝ := 3 / 2
    let adapt := htAdaptStep (n := Fin 2) (p := Fin 1) (m := Fin 1) 1 beta gamma
    let xp₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xm₀ : EuclideanSpace ℝ (Fin 2) := 0
    let theta₀ : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℝ := 0
    htAlpha beta gamma ≤ 0 ∧
      0 < htCoeffCMin gamma beta ∧
      0 < htCoeffDMin gamma beta ∧
      (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
        ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀ k)
          (thetaParam KStar a)‖ ≤ Bθ) ∧
      (∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ,
        ‖adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀ k‖ ≤ Bx) ∧
      Tendsto (fun k : ℕ ↦ ‖adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀ k‖)
        atTop (𝓝 0) := by
  intro Ap B KStar Am a f r beta gamma adapt xp₀ xm₀ theta₀
  have halpha : htAlpha beta gamma ≤ 0 := by
    rw [htAlpha_def]
    norm_num [beta, gamma]
  have hcMin : 0 < htCoeffCMin gamma beta := by
    have hlow : (15 / 8 : ℝ) ≤ htCoeffCMin gamma beta := by
      refine le_htCoeffCMin fun lam hlam ↦ ?_
      rw [htCoeffC_def]
      rcases hlam with ⟨h0, h1⟩
      dsimp only [beta, gamma]
      nlinarith
    linarith
  have hdMin : 0 < htCoeffDMin gamma beta := by
    have hlow : (3 / 16 : ℝ) ≤ htCoeffDMin gamma beta := by
      refine le_htCoeffDMin fun lam hlam ↦ ?_
      rcases hlam with ⟨h0, h1⟩
      have hcPos : 0 < htCoeffC gamma beta lam := by
        rw [htCoeffC_def]; dsimp only [beta, gamma]; nlinarith
      have hcLe : htCoeffC gamma beta lam ≤ 3 := by
        rw [htCoeffC_def]; dsimp only [beta, gamma]; nlinarith
      have hnum : (9 / 16 : ℝ) ≤
          htCoeffC gamma beta lam * htCoeffA gamma beta lam - (htCoeffB gamma beta lam) ^ 2 := by
        rw [htCoeffA_def, htCoeffB_def, htCoeffC_def]
        dsimp only [beta, gamma]
        have hnn : 0 ≤ (1 - lam) * (4 - 3 * lam) ^ 2 := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)
        nlinarith
      have hdiv : (3 / 16 : ℝ) ≤ htCoeffD gamma beta lam := by
        rw [htCoeffD_def, le_sub_iff_add_le]
        have hstep : ((3 / 16 : ℝ) * htCoeffC gamma beta lam + (htCoeffB gamma beta lam) ^ 2) /
            htCoeffC gamma beta lam ≤ htCoeffA gamma beta lam :=
          (div_le_iff₀ hcPos).mpr (by
            rw [mul_comm (htCoeffA gamma beta lam)]
            linarith [hcLe, hnum])
        have hadd : 3 / 16 + (htCoeffB gamma beta lam) ^ 2 / htCoeffC gamma beta lam =
            ((3 / 16 : ℝ) * htCoeffC gamma beta lam + (htCoeffB gamma beta lam) ^ 2) /
              htCoeffC gamma beta lam := by
          field_simp [hcPos.ne']
        rw [hadd]
        exact hstep
      exact hdiv
    linarith
  obtain ⟨hAsn, hAm, hMatch, hr, _⟩ := concretePlant_assumptions_witness
  obtain ⟨hBθ, hBx, heLim⟩ := thm_ht_error_bounded_extended hAsn hAm hMatch r hr one_pos
    (by norm_num) (by norm_num) hcMin hdMin xp₀ xm₀ theta₀ theta₀
  exact ⟨halpha, hcMin, hdMin, hBθ, hBx, heLim⟩

end ExtendedStability

end Papers.arxiv_2204_12634

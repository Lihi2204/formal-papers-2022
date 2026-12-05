module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinsong Hu, Xiaoqiang Shi, Youjia Chen,
   Tiesong Zhao, Feng Shu, "Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
   Communications", arXiv:2203.12223 (v2), https://arxiv.org/abs/2203.12223, DOI:
   https://doi.org/10.1051/sands/2023015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2203_12223.PowerOptimization
public import Papers.arxiv_2203_12223.SubproblemAnalysis

/-!
# Closed-Form Subproblem (P3) Solution, Alternating Optimization, and Non-Vacuity

This file formalizes the closed-form optimal HR-RIS phase and amplitude updates of Section III-C2
and connects the alternating-optimization blocks of Sections III-A through III-D in Jinsong Hu,
Xiaoqiang Shi, Youjia Chen, Tiesong Zhao, and Feng Shu, *"Hybrid Relay-Reflecting Intelligent
Surface-Aided Covert Communications"*, arXiv:2203.12223 (v2), under standard Lean axioms.

## Main declarations

* `optimalPhase`, `optimalPhaseNormalized`, `phaseFactor_optimalPhase_mul`,
  `re_mul_phaseFactor_optimalPhase_mul`, `re_mul_le_norm_mul`, `re_mul_le_optimalPhase`, and
  `norm_ofReal_mul_phaseFactor`: optimal phase angle $\mu_n^* = -\mathrm{arg}(\lambda_n)$
  maximizing $\mathrm{Re}(e^{j\mu_n}\lambda_n)$, together with its $[0, 2\pi)$ principal
  representative.
* `eigenLambda_matrixE_eq`, `arg_eigenLambda_matrixE`, `quadC_matrixCVec_le_matrixBCoeff`,
  `re_det_subproblemMatrixF1_eq_rank2`, and `subproblemRateF1_eq_logb_rank2_closedForm`:
  invariance of $\mathrm{arg}(\lambda_n)$ across all moduli in $\mathbf{E}_n = \mathbf{A}_n +
  |w|^2 \mathbf{B}_n$, the matrix Cauchy-Schwarz bound $q_c(\mathbf{A}_n, \mathbf{c}_n) \le
  \rho \|\mathbf{a}_n\|^2 + \mathbf{1}_{n \in \mathbb{Q}}$, and the exact rank-2 expression for
  $f_1(z)$ in terms of $\mathbf{A}_n$.
* `optimalActiveAmplitude`, `optimalActiveAmplitude_insert_le`, `optimalActiveAmplitude_insert_lt`,
  `thetaOptimalPhase`, `optimalThetaCoeff`, `isFeasibleP3_optimalThetaCoeff_of_notMem`,
  `isFeasibleP3_optimalThetaCoeff_of_mem`, `isFeasibleP3_optimalThetaCoeff`, and
  `isFeasibleP3_thetaCoeff_of_relayBudget`: closed-form optimal amplitude and coefficient
  $\theta_n^*$ for Problem $\mathrm{(P3)}$, monotonicity in the active subset $\mathbb{Q}$
  (Remark 1), and feasibility verification.
* `subproblemRateF1_le_optimalPhase`, `subproblemRateF1_le_optimalPhaseNormalized`,
  `subproblemRateF1_le_optimalThetaCoeff_of_notMem`, `subproblemRateF1_le_optimalThetaCoeff_of_mem`,
  `subproblemRateF1_le_optimalThetaCoeff`, `subproblemRateF1_le_optimalThetaCoeff_of_mem_fin_one`,
  `covertRateUpperBound_update_le_optimalThetaCoeff`, and
  `covertRateUpperBound_update_le_optimalThetaCoeff_of_relayBudget`: general-$N_b$ optimality of
  the closed-form phase and amplitude update in Problem $\mathrm{(P3)}$ for both passive ($n \notin
  \mathbb{Q}$) and active ($n \in \mathbb{Q}$) elements and monotonicity of
  $f_0(\mathbf{\Theta}, P_a)$ under each single-coordinate update.
* `errata_line345_arg_sign_counterexample`: counterexample showing that $\mu_n^* =
  +\mathrm{arg}(\lambda_n)$ on line 345 can strictly decrease $f_1(\theta_n)$ relative to
  $-\mathrm{arg}(\lambda_n)$.
* `intendedDomain_nonvacuity_witness`: joint intended-domain non-vacuity witness on a multi-antenna
  hybrid relay-reflecting configuration ($N = 4$, $N_a = N_b = N_w = 2$, $K = 2$, $M = 2$,
  $L = 100$, $\epsilon = 1/100$, all five wireless channel matrices nonzero, normalized phases in
  $[0, 2\pi)$) satisfying `IsFeasibleP1WithRelayBudget` and `IsFeasibleP3`.

## Source correspondence

* Section III-C2, lines 345–375, Equations (25)–(27) and Remark 1: `optimalPhase`,
  `optimalPhaseNormalized`, `optimalActiveAmplitude`, `optimalActiveAmplitude_insert_le`,
  `optimalActiveAmplitude_insert_lt`, `thetaOptimalPhase`, `optimalThetaCoeff`,
  `isFeasibleP3_optimalThetaCoeff`, `isFeasibleP3_thetaCoeff_of_relayBudget`,
  `subproblemRateF1_le_optimalPhase`, `subproblemRateF1_le_optimalPhaseNormalized`,
  `subproblemRateF1_le_optimalThetaCoeff_of_notMem`, `subproblemRateF1_le_optimalThetaCoeff_of_mem`,
  `subproblemRateF1_le_optimalThetaCoeff`, `subproblemRateF1_le_optimalThetaCoeff_of_mem_fin_one`,
  `covertRateUpperBound_update_le_optimalThetaCoeff`,
  `covertRateUpperBound_update_le_optimalThetaCoeff_of_relayBudget`.

## Formalization notes

* Section III-C2, line 345 writes $\mu_n^* = \mathrm{arg}(\lambda_n)$ in prose immediately before
  Equations (25) and (27), which use $e^{-j\mathrm{arg}(\lambda_n)}$ ($\mu_n^* =
  -\mathrm{arg}(\lambda_n)$); maximizing $\mathrm{Re}(e^{j\mu_n}\lambda_n)$ requires
  $\mu_n^* = -\mathrm{arg}(\lambda_n)$ (`errata_line345_arg_sign_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2203_12223

open Matrix Complex
open scoped Matrix ComplexOrder

variable {N N_a N_b : ℕ}

/-! ### Optimal Phase Angle and Invariance of $\mathrm{arg}(\lambda_n)$ -/

/-- Optimal phase angle $\mu_n^* = -\mathrm{arg}(\lambda_n)$ maximizing
$\mathrm{Re}(e^{j\mu_n}\lambda_n)$. -/
noncomputable def optimalPhase (lam : ℂ) : ℝ := -Complex.arg lam

theorem optimalPhase_def (lam : ℂ) : optimalPhase lam = -Complex.arg lam := rfl

/-- Multiplying $\lambda_n$ by $e^{-j\mathrm{arg}(\lambda_n)}$ aligns its phase to the nonnegative
real axis: $e^{-j\mathrm{arg}(\lambda_n)} \lambda_n = |\lambda_n|$. -/
theorem phaseFactor_optimalPhase_mul (lam : ℂ) :
    phaseFactor (optimalPhase lam) * lam = (‖lam‖ : ℂ) := by
  calc phaseFactor (optimalPhase lam) * lam
      = phaseFactor (optimalPhase lam) *
          ((‖lam‖ : ℂ) * Complex.exp (Complex.arg lam * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
    _ = (‖lam‖ : ℂ) *
          (Complex.exp (Complex.I * ((-Complex.arg lam : ℝ) : ℂ)) *
            Complex.exp (Complex.arg lam * Complex.I)) := by
        rw [phaseFactor_def, optimalPhase_def]; ring
    _ = (‖lam‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    _ = (‖lam‖ : ℂ) := by rw [Complex.exp_zero, mul_one]

/-- For any real amplitude $r$, $\mathrm{Re}(r e^{-j\mathrm{arg}(\lambda_n)} \lambda_n) =
r |\lambda_n|$. -/
theorem re_mul_phaseFactor_optimalPhase_mul (r : ℝ) (lam : ℂ) :
    (((r : ℂ) * phaseFactor (optimalPhase lam)) * lam).re = r * ‖lam‖ := by
  rw [mul_assoc, phaseFactor_optimalPhase_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For any complex number $z$, $\mathrm{Re}(z \lambda_n) \le |z| |\lambda_n|$. -/
theorem re_mul_le_norm_mul (z lam : ℂ) : (z * lam).re ≤ ‖z‖ * ‖lam‖ :=
  (Complex.re_le_norm (z * lam)).trans_eq (norm_mul z lam)

/-- For any $z \in \mathbb{C}$, replacing $z$ by $|z| e^{-j\mathrm{arg}(\lambda_n)}$ preserves the
modulus and maximizes $\mathrm{Re}(z \lambda_n)$. -/
theorem re_mul_le_optimalPhase (z lam : ℂ) :
    (z * lam).re ≤ (((‖z‖ : ℂ) * phaseFactor (optimalPhase lam)) * lam).re := by
  rw [re_mul_phaseFactor_optimalPhase_mul]; exact re_mul_le_norm_mul z lam

/-- Modulus of $r e^{j\mu}$ for $r \ge 0$. -/
theorem norm_ofReal_mul_phaseFactor {r : ℝ} (hr : 0 ≤ r) (μ : ℝ) :
    ‖(r : ℂ) * phaseFactor μ‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_phaseFactor, mul_one]

/-- Principal optimal phase angle representative in $[0, 2\pi)$ satisfying
$e^{j\mu_n^*} = e^{-j\mathrm{arg}(\lambda_n)}$. -/
noncomputable def optimalPhaseNormalized (lam : ℂ) : ℝ :=
  normalizePhaseTwoPi (-Complex.arg lam)

theorem optimalPhaseNormalized_def (lam : ℂ) :
    optimalPhaseNormalized lam = normalizePhaseTwoPi (-Complex.arg lam) := rfl

theorem optimalPhaseNormalized_eq (lam : ℂ) :
    optimalPhaseNormalized lam = normalizePhaseTwoPi (optimalPhase lam) := rfl

/-- The normalized optimal phase angle lies in $[0, 2\pi)$ (line 135). -/
theorem optimalPhaseNormalized_mem_Ico (lam : ℂ) :
    optimalPhaseNormalized lam ∈ Set.Ico 0 (2 * Real.pi) :=
  normalizePhaseTwoPi_mem_Ico (-Complex.arg lam)

/-- `optimalPhaseNormalized` realizes the same complex phase factor as `optimalPhase`. -/
theorem phaseFactor_optimalPhaseNormalized (lam : ℂ) :
    phaseFactor (optimalPhaseNormalized lam) = phaseFactor (optimalPhase lam) :=
  phaseFactor_normalizePhaseTwoPi (-Complex.arg lam)

/-- For any $w \in \mathbb{C}$, evaluating $\lambda_n$ at $\mathbf{E}_n = \mathbf{A}_n +
|w|^2 \mathbf{B}_n$ scales $\lambda_n(\mathbf{A}_n)$ by the positive real factor
$(1 + |w|^2 \iota_n)^{-1}$. -/
theorem eigenLambda_matrixE_eq (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (w : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n
    let E_n := matrixE A_n B_n w
    let b_n := bobVec H_rb n
    let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    eigenLambda E_n b_n c_n =
      (((1 + ‖w‖ ^ 2 * eigenIota Q ρ H_rb H_ar A_n n)⁻¹ : ℝ) : ℂ) *
        eigenLambda A_n b_n c_n := by
  dsimp only
  set A_n := matrixA Q ρ H_rb H_ar H_ab θ n
  set B_n := matrixB Q ρ H_rb H_ar n
  set E_n := matrixE A_n B_n w
  set b_n := bobVec H_rb n
  set c_n := matrixCVec ρ H_rb H_ar H_ab θ n
  set ι := eigenIota Q ρ H_rb H_ar A_n n
  have hA : A_n.PosDef := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hB : B_n.PosSemidef := posSemidef_matrixB Q hρ H_rb H_ar n
  have hA_unit : IsUnit A_n.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hE_unit : IsUnit E_n.det := isUnit_det_matrixE hA hB w
  have hd : 0 < 1 + ‖w‖ ^ 2 * ι :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (eigenIota_nonneg Q hρ H_rb H_ar hA n))
  have hx0 : A_n *ᵥ (A_n⁻¹ *ᵥ b_n) = b_n := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
  have hB_vec : B_n *ᵥ (A_n⁻¹ *ᵥ b_n) = (ι : ℂ) • b_n := by
    dsimp only [B_n, ι]
    rw [matrixB_eq_smul_outerProd, Matrix.smul_mulVec, outerProd_mulVec,
      ← ofReal_quadB_eq hA.isHermitian, smul_smul, ← Complex.ofReal_mul, eigenIota_def, quadB_def]
  have hE_vec : E_n *ᵥ (A_n⁻¹ *ᵥ b_n) = ((1 + ‖w‖ ^ 2 * ι : ℝ) : ℂ) • b_n := by
    dsimp only [E_n]
    rw [matrixE_eq_add hA_unit, Matrix.add_mulVec, Matrix.smul_mulVec, hx0, hB_vec, smul_smul,
      ← Complex.ofReal_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  have hEinv_mul : ((1 + ‖w‖ ^ 2 * ι : ℝ) : ℂ) • (E_n⁻¹ *ᵥ b_n) = A_n⁻¹ *ᵥ b_n := by
    calc ((1 + ‖w‖ ^ 2 * ι : ℝ) : ℂ) • (E_n⁻¹ *ᵥ b_n)
        = E_n⁻¹ *ᵥ (((1 + ‖w‖ ^ 2 * ι : ℝ) : ℂ) • b_n) := (Matrix.mulVec_smul _ _ _).symm
      _ = E_n⁻¹ *ᵥ (E_n *ᵥ (A_n⁻¹ *ᵥ b_n)) := by rw [hE_vec]
      _ = A_n⁻¹ *ᵥ b_n := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE_unit, Matrix.one_mulVec]
  have hEinv_vec : E_n⁻¹ *ᵥ b_n = (((1 + ‖w‖ ^ 2 * ι)⁻¹ : ℝ) : ℂ) • (A_n⁻¹ *ᵥ b_n) := by
    have hsmul := congrArg (fun x ↦ (((1 + ‖w‖ ^ 2 * ι)⁻¹ : ℝ) : ℂ) • x) hEinv_mul
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one,
      one_smul] at hsmul
    exact hsmul
  rw [eigenLambda_def, hEinv_vec, dotProduct_smul, smul_eq_mul, eigenLambda_def]

/-- For any $w \in \mathbb{C}$, the phase angle $\mathrm{arg}(\lambda_n)$ computed from
$\mathbf{E}_n = \mathbf{A}_n + |w|^2 \mathbf{B}_n$ equals $\mathrm{arg}(\lambda_n(\mathbf{A}_n))$
and is independent of $w$. -/
theorem arg_eigenLambda_matrixE (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (w : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n
    let E_n := matrixE A_n B_n w
    let b_n := bobVec H_rb n
    let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    Complex.arg (eigenLambda E_n b_n c_n) = Complex.arg (eigenLambda A_n b_n c_n) := by
  dsimp only
  have hA : (matrixA Q ρ H_rb H_ar H_ab θ n).PosDef := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hd : 0 < 1 + ‖w‖ ^ 2 * eigenIota Q ρ H_rb H_ar (matrixA Q ρ H_rb H_ar H_ab θ n) n :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (eigenIota_nonneg Q hρ H_rb H_ar hA n))
  rw [eigenLambda_matrixE_eq Q hρ H_rb H_ar H_ab θ n w, Complex.arg_real_mul _ (inv_pos.mpr hd)]

/-! ### Matrix Cauchy-Schwarz Bound and Rank-2 Exact $f_1$ Expansion -/

private theorem dotProduct_star_mulVec_adj {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ)
    (x : Fin k → ℂ) (y : Fin m → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem posSemidef_sum_outerProd' {s : Finset (Fin N)} {w : Fin N → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (v : Fin N → Fin N_b → ℂ) :
    (∑ i ∈ s, ((w i : ℝ) : ℂ) • outerProd (v i) (v i)).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert i s his ih =>
      rw [Finset.sum_insert his]
      exact ((posSemidef_outerProd_self (v i)).smul
        (by exact_mod_cast hw i (Finset.mem_insert_self i s))).add
        (ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))

/-- Matrix Cauchy-Schwarz bound $q_c(\mathbf{A}_n, \mathbf{c}_n) \le \rho \|\mathbf{a}_n\|^2 +
\mathbf{1}_{n \in \mathbb{Q}}$ for arbitrary legitimate-receiver antenna count $N_b$. -/
theorem quadC_matrixCVec_le_matrixBCoeff (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    quadC A_n c_n ≤ matrixBCoeff Q ρ H_ar n := by
  dsimp only
  set A_n := matrixA Q ρ H_rb H_ar H_ab θ n
  set R_n := remChannel H_rb H_ar H_ab θ n
  set a_n := aliceVec H_ar n
  set c_n := matrixCVec ρ H_rb H_ar H_ab θ n
  have hA : A_n.PosDef := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hA_unit : IsUnit A_n.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  set w : Fin N_b → ℂ := A_n⁻¹ *ᵥ (R_n *ᵥ a_n)
  set y : Fin N_a → ℂ := R_nᴴ *ᵥ w
  set sy : ℝ := ∑ j : Fin N_a, ‖y j‖ ^ 2
  set sa : ℝ := ∑ j : Fin N_a, ‖a_n j‖ ^ 2
  have hc_vec : c_n = (ρ : ℂ) • (R_n *ᵥ a_n) := matrixCVec_def ρ H_rb H_ar H_ab θ n
  have hAinv_c : A_n⁻¹ *ᵥ c_n = (ρ : ℂ) • w := by rw [hc_vec, Matrix.mulVec_smul]
  have hstar_c : star c_n = (ρ : ℂ) • star (R_n *ᵥ a_n) := by ext i; simp [hc_vec]
  have hAw : A_n *ᵥ w = R_n *ᵥ a_n := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
  have hdot_symm : star w ⬝ᵥ (R_n *ᵥ a_n) = star (star (R_n *ᵥ a_n) ⬝ᵥ w) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  set q : ℝ := (star w ⬝ᵥ (A_n *ᵥ w)).re
  have hq_nonneg : 0 ≤ q := hA.posSemidef.re_dotProduct_nonneg w
  have hq_eq_y : q = (star a_n ⬝ᵥ y).re := by
    rw [show q = (star w ⬝ᵥ (R_n *ᵥ a_n)).re by rw [← hAw], hdot_symm, RCLike.star_def,
      Complex.conj_re, dotProduct_star_mulVec_adj]
  have hquadC_eq : quadC A_n c_n = ρ ^ 2 * q := by
    rw [quadC_def, hAinv_c, hstar_c, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hre_dot : (star (R_n *ᵥ a_n) ⬝ᵥ w).re = q := by
      have h1 : (star (R_n *ᵥ a_n) ⬝ᵥ w).re = (star w ⬝ᵥ (R_n *ᵥ a_n)).re := by
        rw [hdot_symm, RCLike.star_def, Complex.conj_re]
      rw [h1, ← hAw]
    rw [hre_dot]
  let S : Matrix (Fin N_b) (Fin N_b) ℂ :=
    ∑ i ∈ Q.erase n, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb i) (bobVec H_rb i)
  have hS_psd : S.PosSemidef :=
    posSemidef_sum_outerProd' (w := fun i ↦ ‖θ i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) _
  have h1_nonneg : 0 ≤ (star w ⬝ᵥ ((1 : Matrix (Fin N_b) (Fin N_b) ℂ) *ᵥ w)).re :=
    Matrix.PosSemidef.one.re_dotProduct_nonneg w
  have hS_nonneg : 0 ≤ (star w ⬝ᵥ (S *ᵥ w)).re := hS_psd.re_dotProduct_nonneg w
  have hy_norm : (star w ⬝ᵥ ((R_n * R_nᴴ) *ᵥ w)).re = sy := by
    have hdot : star w ⬝ᵥ ((R_n * R_nᴴ) *ᵥ w) = star y ⬝ᵥ y := by
      calc star w ⬝ᵥ ((R_n * R_nᴴ) *ᵥ w)
          = star w ⬝ᵥ (R_n *ᵥ (R_nᴴ *ᵥ w)) := by
              rw [show (R_n * R_nᴴ) *ᵥ w = R_n *ᵥ (R_nᴴ *ᵥ w) from
                (Matrix.mulVec_mulVec _ _ _).symm]
        _ = star (R_nᴴ *ᵥ w) ⬝ᵥ (R_nᴴ *ᵥ w) := by
            have := dotProduct_star_mulVec_adj R_nᴴ w (R_nᴴ *ᵥ w)
            simpa [Matrix.conjTranspose_conjTranspose] using this.symm
    rw [hdot, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
  have hq_ge : ρ * sy ≤ q := by
    have hAw_exp : star w ⬝ᵥ (A_n *ᵥ w) =
        star w ⬝ᵥ ((1 : Matrix (Fin N_b) (Fin N_b) ℂ) *ᵥ w) +
          star w ⬝ᵥ (S *ᵥ w) + (ρ : ℂ) * (star w ⬝ᵥ ((R_n * R_nᴴ) *ᵥ w)) := by
      have hA_eq : A_n = 1 + S + (ρ : ℂ) • (R_n * R_nᴴ) := matrixA_def Q ρ H_rb H_ar H_ab θ n
      rw [hA_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hq_exp : q = (star w ⬝ᵥ ((1 : Matrix (Fin N_b) (Fin N_b) ℂ) *ᵥ w)).re +
        (star w ⬝ᵥ (S *ᵥ w)).re + ρ * sy := by
      change (star w ⬝ᵥ (A_n *ᵥ w)).re = _
      rw [hAw_exp, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, hy_norm]
    linarith
  have hq_le_sum : q ≤ ∑ j : Fin N_a, ‖a_n j‖ * ‖y j‖ := by
    rw [hq_eq_y, dotProduct, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [Pi.star_apply, norm_mul, norm_star] using Complex.re_le_norm (star (a_n j) * y j)
  have hq_sq : q ^ 2 ≤ sa * sy := by
    calc q ^ 2 ≤ (∑ j : Fin N_a, ‖a_n j‖ * ‖y j‖) ^ 2 :=
          pow_le_pow_left₀ hq_nonneg hq_le_sum 2
      _ ≤ sa * sy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖a_n j‖) (fun j ↦ ‖y j‖)
  have hsa_nonneg : 0 ≤ sa := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hρq_le : ρ * q ≤ sa := by
    rcases hq_nonneg.eq_or_lt with hq0 | hq_pos
    · rw [← hq0, mul_zero]; exact hsa_nonneg
    · have hmul : ρ * q * q ≤ sa * q := by
        calc ρ * q * q = ρ * q ^ 2 := by ring
          _ ≤ ρ * (sa * sy) := mul_le_mul_of_nonneg_left hq_sq hρ
          _ = sa * (ρ * sy) := by ring
          _ ≤ sa * q := mul_le_mul_of_nonneg_left hq_ge hsa_nonneg
      exact le_of_mul_le_mul_right hmul hq_pos
  have hquadC_le : quadC A_n c_n ≤ ρ * sa := by
    rw [hquadC_eq]
    calc ρ ^ 2 * q = ρ * (ρ * q) := by ring
      _ ≤ ρ * sa := mul_le_mul_of_nonneg_left hρq_le hρ
  refine hquadC_le.trans ?_
  rw [matrixBCoeff_def]
  change ρ * sa ≤ ρ * sa + if n ∈ Q then (1 : ℝ) else 0
  have hite : (0 : ℝ) ≤ if n ∈ Q then 1 else 0 := by split_ifs <;> norm_num
  linarith

/-- Direct rank-2 Sylvester determinant formula for `subproblemMatrixF1` about $\mathbf{A}_n$:
$\mathrm{Re}\det(\mathrm{subproblemMatrixF1}(\mathbf{A}_n, \mathbf{B}_n, \mathbf{C}_n, z)) =
1 + 2\,\mathrm{Re}(z \lambda_0) +
|z|^2 (q_b(\mathbf{A}_n, \mathbf{b}_n)(\alpha_n - q_c(\mathbf{A}_n, \mathbf{c}_n)) +
|\lambda_0|^2)$, where $\lambda_0 = \lambda_n(\mathbf{A}_n)$ and $\alpha_n =
\rho \|\mathbf{a}_n\|^2 + \mathbf{1}_{n \in \mathbb{Q}}$. -/
theorem re_det_subproblemMatrixF1_eq_rank2 (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n
    let C_n := matrixC ρ H_rb H_ar H_ab θ n
    let b_n := bobVec H_rb n
    let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    let lam0 := eigenLambda A_n b_n c_n
    let coeff := quadB A_n b_n * (matrixBCoeff Q ρ H_ar n - quadC A_n c_n) + ‖lam0‖ ^ 2
    (subproblemMatrixF1 A_n B_n C_n z).det.re = 1 + 2 * (z * lam0).re + ‖z‖ ^ 2 * coeff := by
  dsimp only
  set A_n := matrixA Q ρ H_rb H_ar H_ab θ n
  set B_n := matrixB Q ρ H_rb H_ar n
  set C_n := matrixC ρ H_rb H_ar H_ab θ n
  set b_n := bobVec H_rb n
  set c_n := matrixCVec ρ H_rb H_ar H_ab θ n
  set lam0 := eigenLambda A_n b_n c_n
  set α := matrixBCoeff Q ρ H_ar n
  have hA : A_n.PosDef := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hHerm : A_n⁻¹.IsHermitian := hA.inv.isHermitian
  set u₁ : Fin N_b → ℂ := A_n⁻¹ *ᵥ b_n
  set v₁ : Fin N_b → ℂ := ((‖z‖ ^ 2 * α : ℝ) : ℂ) • b_n + star z • c_n
  set u₂ : Fin N_b → ℂ := A_n⁻¹ *ᵥ c_n
  set v₂ : Fin N_b → ℂ := z • b_n
  have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) • (A_n⁻¹ * B_n) =
      outerProd u₁ (((‖z‖ ^ 2 * α : ℝ) : ℂ) • b_n) := by
    rw [inv_mul_matrixB_eq_smul_outerProd, smul_smul, ← Complex.ofReal_mul, outerProd_smul_right,
      Complex.star_def, Complex.conj_ofReal]
  have h2 : z • (A_n⁻¹ * C_n) = outerProd u₁ (star z • c_n) := by
    dsimp only [C_n, u₁, c_n]
    rw [matrixC_eq_outerProd, mul_outerProd, outerProd_smul_right, star_star]
  have h3 : star z • (A_n⁻¹ * C_nᴴ) = outerProd u₂ (z • b_n) := by
    dsimp only [C_n, u₂, b_n]
    rw [matrixC_eq_outerProd, conjTranspose_outerProd, mul_outerProd, outerProd_smul_right]
  have hF1_eq : subproblemMatrixF1 A_n B_n C_n z = 1 + outerProd u₁ v₁ + outerProd u₂ v₂ := by
    rw [subproblemMatrixF1_def, h1, h2, h3, add_assoc 1 (outerProd u₁ _) (outerProd u₁ _),
      ← outerProd_add_right]
  have hb_u1 : star b_n ⬝ᵥ u₁ = (quadB A_n b_n : ℂ) := (ofReal_quadB_eq hA.isHermitian b_n).symm
  have hc_u1 : star c_n ⬝ᵥ u₁ = lam0 := rfl
  have hc_u2 : star c_n ⬝ᵥ u₂ = (quadC A_n c_n : ℂ) := (ofReal_quadC_eq hA.isHermitian c_n).symm
  have hb_u2 : star b_n ⬝ᵥ u₂ = star lam0 := by
    rw [← hHerm.star_dotProduct_mulVec_comm c_n b_n]; rfl
  have hsv1 : star v₁ = ((‖z‖ ^ 2 * α : ℝ) : ℂ) • star b_n + z • star c_n := by
    ext i; simp [v₁, mul_comm]
  have hsv2 : star v₂ = star z • star b_n := by ext i; simp [v₂]
  have hv1u1 : star v₁ ⬝ᵥ u₁ = ((‖z‖ ^ 2 * α : ℝ) : ℂ) * (quadB A_n b_n : ℂ) + z * lam0 := by
    rw [hsv1, add_dotProduct, smul_dotProduct, smul_dotProduct, hb_u1, hc_u1, smul_eq_mul,
      smul_eq_mul]
  have hv2u2 : star v₂ ⬝ᵥ u₂ = star z * star lam0 := by
    rw [hsv2, smul_dotProduct, hb_u2, smul_eq_mul]
  have hv1u2 : star v₁ ⬝ᵥ u₂ =
      ((‖z‖ ^ 2 * α : ℝ) : ℂ) * star lam0 + z * (quadC A_n c_n : ℂ) := by
    rw [hsv1, add_dotProduct, smul_dotProduct, smul_dotProduct, hb_u2, hc_u2, smul_eq_mul,
      smul_eq_mul]
  have hv2u1 : star v₂ ⬝ᵥ u₁ = star z * (quadB A_n b_n : ℂ) := by
    rw [hsv2, smul_dotProduct, hb_u1, smul_eq_mul]
  have hz_star : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hlam_star : lam0 * star lam0 = ((‖lam0‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hre_zlam : z * lam0 + star z * star lam0 = ((2 * (z * lam0).re : ℝ) : ℂ) := by
    rw [← star_mul', RCLike.star_def, Complex.add_conj]
  have hdet_eq : (subproblemMatrixF1 A_n B_n C_n z).det =
      ((1 + 2 * (z * lam0).re +
        ‖z‖ ^ 2 * (quadB A_n b_n * (α - quadC A_n c_n) + ‖lam0‖ ^ 2) : ℝ) : ℂ) := by
    rw [hF1_eq, det_one_add_two_outerProd, hv1u1, hv2u2, hv1u2, hv2u1]
    calc (1 + (((‖z‖ ^ 2 * α : ℝ) : ℂ) * (quadB A_n b_n : ℂ) + z * lam0)) *
            (1 + star z * star lam0) -
          (((‖z‖ ^ 2 * α : ℝ) : ℂ) * star lam0 + z * (quadC A_n c_n : ℂ)) *
            (star z * (quadB A_n b_n : ℂ))
        = 1 + (z * lam0 + star z * star lam0) +
            ((‖z‖ ^ 2 * α : ℝ) : ℂ) * (quadB A_n b_n : ℂ) +
            (z * star z) * ((lam0 * star lam0) - (quadB A_n b_n : ℂ) * (quadC A_n c_n : ℂ)) := by
          ring
      _ = ((1 + 2 * (z * lam0).re +
            ‖z‖ ^ 2 * (quadB A_n b_n * (α - quadC A_n c_n) + ‖lam0‖ ^ 2) : ℝ) : ℂ) := by
          rw [hre_zlam, hz_star, hlam_star]; push_cast; ring
  rw [hdet_eq, Complex.ofReal_re]

/-- Direct rank-2 Sylvester closed-form expression for $f_1(z)$ about $\mathbf{A}_n$. -/
theorem subproblemRateF1_eq_logb_rank2_closedForm (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n
    let C_n := matrixC ρ H_rb H_ar H_ab θ n
    let b_n := bobVec H_rb n
    let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    let lam0 := eigenLambda A_n b_n c_n
    let coeff := quadB A_n b_n * (matrixBCoeff Q ρ H_ar n - quadC A_n c_n) + ‖lam0‖ ^ 2
    subproblemRateF1 A_n B_n C_n z =
      Real.logb 2 (1 + 2 * (z * lam0).re + ‖z‖ ^ 2 * coeff) := by
  dsimp only
  rw [subproblemRateF1_eq_logb_subproblemMatrixF1,
    re_det_subproblemMatrixF1_eq_rank2 Q hρ H_rb H_ar H_ab θ n z]

/-! ### Section III-C2: Closed-Form Optimal Solution to Problem (P3) -/

/-- Counterexample showing that the prose formula $\mu_n^* = +\mathrm{arg}(\lambda_n)$ on line 345
can strictly decrease $f_1(\theta_n)$ compared to $\mu_n^* = -\mathrm{arg}(\lambda_n)$ used in
Equations (25) and (27). -/
theorem errata_line345_arg_sign_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin 1) (Fin 2) ℂ)
      (H_ar : Matrix (Fin 2) (Fin 1) ℂ) (H_ab : Matrix (Fin 1) (Fin 1) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2),
      H_rb ≠ 0 ∧ H_ar ≠ 0 ∧ H_ab ≠ 0 ∧
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ HasUnitPassiveModulus Q β ∧
      (∀ i : Fin 2, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧ n ∉ Q ∧
      let ρ := transmitSNR P_a σ_b_sq; let θ := thetaCoeff Q β μ
      let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
      let C_n := matrixC ρ H_rb H_ar H_ab θ n; let E_n := matrixE A_n B_n 1
      let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
      subproblemRateF1 A_n B_n C_n (phaseFactor (Complex.arg lam)) <
        subproblemRateF1 A_n B_n C_n (phaseFactor (-Complex.arg lam)) := by
  let H12 : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let H21 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H11 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ -Complex.I
  let β0 : Fin 2 → ℂ := fun _ ↦ 1; let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨{0}, 1, 1, H12, H21, H11, β0, μ0, 1,
    by intro h; have := congrArg (fun M ↦ M 0 0) h; simp [H12] at this,
    by intro h; have := congrArg (fun M ↦ M 0 0) h; simp [H21] at this,
    by intro h; have := congrArg (fun M ↦ M 0 0) h; simp [H11] at this,
    by simp [activeCount_def], by simp [activeCount_def], zero_lt_one, zero_lt_one,
    hasUnitPassiveModulus_of_norm_eq_one _ (fun _ ↦ norm_one),
    fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩, by decide, ?_⟩
  dsimp only; set ρ := transmitSNR 1 1; set θ := thetaCoeff ({0} : Finset (Fin 2)) β0 μ0
  set A_n := matrixA ({0} : Finset (Fin 2)) ρ H12 H21 H11 θ 1
  set B_n := matrixB ({0} : Finset (Fin 2)) ρ H12 H21 1; set C_n := matrixC ρ H12 H21 H11 θ 1
  set E_n := matrixE A_n B_n 1; set b_n := bobVec H12 1; set c_n := matrixCVec ρ H12 H21 H11 θ 1
  have hρ : 0 ≤ ρ := transmitSNR_nonneg zero_le_one zero_lt_one
  have hA : A_n.PosDef := posDef_matrixA ({0} : Finset (Fin 2)) hρ H12 H21 H11 θ 1
  have hEn : E_n = Matrix.of fun _ _ ↦ 5 := by
    change matrixE A_n B_n 1 = _
    rw [matrixE_eq_add ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)]
    change matrixA ({0} : Finset (Fin 2)) ρ H12 H21 H11 θ 1 +
      ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ) • matrixB ({0} : Finset (Fin 2)) ρ H12 H21 1 = _
    rw [matrixA_def, matrixB_def, remChannel_def]; ext i j; fin_cases i; fin_cases j
    simp [θ, ρ, transmitSNR_def, bobVec_apply, aliceVec_apply, H12, H21, H11, β0, μ0,
      Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.ext_iff]; norm_num
  have hEn_inv : E_n⁻¹ 0 0 = (5 : ℂ)⁻¹ := by
    rw [hEn, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Matrix.of_apply,
      Ring.inverse_eq_inv]
  have hlambda : eigenLambda E_n b_n c_n = (1 + Complex.I) / 5 := by
    simp only [eigenLambda_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply,
      hEn_inv, b_n, c_n, matrixCVec_def, remChannel_def, ρ, transmitSNR_def]
    simp [θ, bobVec_apply, aliceVec_apply, H12, H21, H11, β0, μ0, Matrix.mulVec, dotProduct]; ring
  set lam := eigenLambda E_n b_n c_n
  have hE_plus : matrixE A_n B_n (phaseFactor (Complex.arg lam)) = E_n :=
    matrixE_congr_norm A_n B_n (by simp)
  have hE_minus : matrixE A_n B_n (phaseFactor (-Complex.arg lam)) = E_n :=
    matrixE_congr_norm A_n B_n (by simp)
  rw [subproblemRateF1_fin_one {0} hρ H12 H21 H11 θ 1 (phaseFactor (Complex.arg lam)),
    subproblemRateF1_fin_one {0} hρ H12 H21 H11 θ 1 (phaseFactor (-Complex.arg lam)),
    hE_plus, hE_minus, norm_phaseFactor, norm_phaseFactor]
  have hre_minus : (phaseFactor (-Complex.arg lam) * lam).re = ‖lam‖ := by
    simpa [optimalPhase_def] using re_mul_phaseFactor_optimalPhase_mul 1 lam
  have hlam_ne : lam ≠ 0 := by rw [hlambda]; intro h0; have := congrArg Complex.im h0; simp at this
  have hre_plus : (phaseFactor (Complex.arg lam) * lam).re = 0 := by
    have hre_pf : (phaseFactor lam.arg).re = Real.cos lam.arg := by
      rw [phaseFactor_def, mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
    have him_pf : (phaseFactor lam.arg).im = Real.sin lam.arg := by
      rw [phaseFactor_def, mul_comm, Complex.exp_mul_I]; simp [Complex.sin_ofReal_re]
    have hre_eq : lam.re = lam.im := by rw [hlambda]; simp
    rw [Complex.mul_re, hre_pf, him_pf, Complex.cos_arg hlam_ne, Complex.sin_arg, hre_eq, sub_self]
  have hpos_plus : 0 < 1 + 2 * (phaseFactor (Complex.arg lam) * lam).re := by
    rw [hre_plus]; norm_num
  have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hlog_lt : Real.logb 2 (1 + 2 * (phaseFactor (Complex.arg lam) * lam).re) <
      Real.logb 2 (1 + 2 * (phaseFactor (-Complex.arg lam) * lam).re) :=
    Real.logb_lt_logb one_lt_two hpos_plus (by linarith)
  linarith

/-- For any fixed modulus $|z| = r$, the optimal phase $e^{-j\mathrm{arg}(\lambda_n)}$ maximizes
the exact subproblem objective $f_1(z)$. -/
theorem subproblemRateF1_le_optimalPhase (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
    let C_n := matrixC ρ H_rb H_ar H_ab θ n; let E_n := matrixE A_n B_n z
    let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
    subproblemRateF1 A_n B_n C_n z ≤
      subproblemRateF1 A_n B_n C_n ((‖z‖ : ℂ) * phaseFactor (optimalPhase lam)) := by
  dsimp only; set A_n := matrixA Q ρ H_rb H_ar H_ab θ n; set B_n := matrixB Q ρ H_rb H_ar n
  set C_n := matrixC ρ H_rb H_ar H_ab θ n; set E_n := matrixE A_n B_n z
  set b_n := bobVec H_rb n; set c_n := matrixCVec ρ H_rb H_ar H_ab θ n
  set lam := eigenLambda E_n b_n c_n; set z_opt : ℂ := (‖z‖ : ℂ) * phaseFactor (optimalPhase lam)
  have hnorm : ‖z_opt‖ = ‖z‖ := norm_ofReal_mul_phaseFactor (norm_nonneg z) (optimalPhase lam)
  have hE_eq : matrixE A_n B_n z_opt = E_n := matrixE_congr_norm A_n B_n hnorm
  rw [subproblemRateF1_eq_exact_closedForm Q hρ H_rb H_ar H_ab θ n z,
    subproblemRateF1_eq_exact_closedForm Q hρ H_rb H_ar H_ab θ n z_opt, hnorm, hE_eq]
  have hlog_le : Real.logb 2 (exactSecondDet E_n b_n c_n z) ≤
      Real.logb 2 (exactSecondDet E_n b_n c_n z_opt) := by
    refine Real.logb_le_logb_of_le one_lt_two (exactSecondDet_pos Q hρ H_rb H_ar H_ab θ n z) ?_
    rw [exactSecondDet_def, exactSecondDet_def, hnorm]
    linarith [re_mul_le_optimalPhase z lam]
  linarith

/-- Normalized $[0, 2\pi)$ optimality variant of `subproblemRateF1_le_optimalPhase`. -/
theorem subproblemRateF1_le_optimalPhaseNormalized (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
    let C_n := matrixC ρ H_rb H_ar H_ab θ n; let E_n := matrixE A_n B_n z
    let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
    subproblemRateF1 A_n B_n C_n z ≤
      subproblemRateF1 A_n B_n C_n ((‖z‖ : ℂ) * phaseFactor (optimalPhaseNormalized lam)) := by
  dsimp only
  rw [phaseFactor_optimalPhaseNormalized]
  exact subproblemRateF1_le_optimalPhase Q hρ H_rb H_ar H_ab θ n z

/-- Optimal active relay amplitude
$|\beta_n|^* = \sqrt{(P_r^{\mathrm{max}} - \widetilde{P}_{r,n}) /
(\sigma_b^2 + P_a \|\mathbf{b}_n\|^2)}$ for $n \in \mathbb{Q}$. -/
noncomputable def optimalActiveAmplitude (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) : ℝ := Real.sqrt
    ((P_r_max - otherRelayPower Q P_a σ_b_sq H_rb β n) / (σ_b_sq + P_a * bobVecNormSq H_rb n))

theorem optimalActiveAmplitude_def (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) :
    optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n = Real.sqrt
        ((P_r_max - otherRelayPower Q P_a σ_b_sq H_rb β n) /
          (σ_b_sq + P_a * bobVecNormSq H_rb n)) := rfl

theorem optimalActiveAmplitude_nonneg (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) :
    0 ≤ optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n := Real.sqrt_nonneg _

/-- Enlarging the active subset $\mathbb{Q}$ by inserting an element $m \neq n$ decreases
`optimalActiveAmplitude` monotonically (Remark 1). -/
theorem optimalActiveAmplitude_insert_le (Q : Finset (Fin N)) {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a)
    (hσ : 0 < σ_b_sq) (P_r_max : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ)
    {m n : Fin N} (hmn : m ≠ n) :
    optimalActiveAmplitude (insert m Q) P_a σ_b_sq P_r_max H_rb β n ≤
      optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n := by
  rw [optimalActiveAmplitude_def, optimalActiveAmplitude_def]
  have hden : 0 < σ_b_sq + P_a * bobVecNormSq H_rb n :=
    add_pos_of_pos_of_nonneg hσ (mul_nonneg hPa (bobVecNormSq_nonneg H_rb n))
  have hother := otherRelayPower_le_insert (Q := Q) hPa hσ.le H_rb β hmn
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_sub_left hother P_r_max) hden.le)

/-- Inserting a nonzero-gain active element $m \notin \mathbb{Q}$ ($m \neq n$) strictly decreases
`optimalActiveAmplitude` whenever `otherRelayPower Q < P_r_max` and $\sigma_b^2 > 0$ (Remark 1). -/
theorem optimalActiveAmplitude_insert_lt {Q : Finset (Fin N)} {P_a σ_b_sq P_r_max : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ)
    {m n : Fin N} (hm : m ∉ Q) (hmn : m ≠ n) (hβm : β m ≠ 0)
    (hPr : otherRelayPower Q P_a σ_b_sq H_rb β n < P_r_max) :
    optimalActiveAmplitude (insert m Q) P_a σ_b_sq P_r_max H_rb β n <
      optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n := by
  rw [optimalActiveAmplitude_def, optimalActiveAmplitude_def]
  have hden : 0 < σ_b_sq + P_a * bobVecNormSq H_rb n :=
    add_pos_of_pos_of_nonneg hσ (mul_nonneg hPa (bobVecNormSq_nonneg H_rb n))
  by_cases hins : otherRelayPower (insert m Q) P_a σ_b_sq H_rb β n ≤ P_r_max
  · have hlt := otherRelayPower_lt_insert (Q := Q) hPa hσ H_rb β hm hmn hβm
    exact Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hins) hden.le)
      (div_lt_div_of_pos_right (sub_lt_sub_left hlt P_r_max) hden)
  · have hneg : (P_r_max - otherRelayPower (insert m Q) P_a σ_b_sq H_rb β n) /
        (σ_b_sq + P_a * bobVecNormSq H_rb n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hins).le) hden.le
    have hle0 : Real.sqrt ((P_r_max - otherRelayPower (insert m Q) P_a σ_b_sq H_rb β n) /
        (σ_b_sq + P_a * bobVecNormSq H_rb n)) ≤ 0 := by
      simpa using Real.sqrt_le_sqrt hneg
    have hpos : 0 < Real.sqrt ((P_r_max - otherRelayPower Q P_a σ_b_sq H_rb β n) /
        (σ_b_sq + P_a * bobVecNormSq H_rb n)) :=
      Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hPr) hden)
    exact lt_of_le_of_lt hle0 hpos

/-- Phase-optimized HR-RIS reflection coefficient $\theta_n^*$ for given amplitude vector $\beta$:
$|\beta_n| e^{-j\mathrm{arg}(\lambda_n)}$ if $n \in \mathbb{Q}$ and $e^{-j\mathrm{arg}(\lambda_n)}$
if $n \notin \mathbb{Q}$. -/
noncomputable def thetaOptimalPhase (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (n : Fin N) (lam : ℂ) : ℂ :=
  if n ∈ Q then (‖β n‖ : ℂ) * phaseFactor (-Complex.arg lam) else phaseFactor (-Complex.arg lam)

theorem thetaOptimalPhase_def (Q : Finset (Fin N)) (β : Fin N → ℂ) (n : Fin N) (lam : ℂ) :
    thetaOptimalPhase Q β n lam = if n ∈ Q then (‖β n‖ : ℂ) * phaseFactor (-Complex.arg lam)
      else phaseFactor (-Complex.arg lam) := rfl

/-- Closed-form optimal reflection/relay coefficient $\theta_n^*$ for Problem $\mathrm{(P3)}$:
$\sqrt{(P_r^{\mathrm{max}} - \widetilde{P}_{r,n}) / (\sigma_b^2 + P_a \|\mathbf{b}_n\|^2)}
e^{-j\mathrm{arg}(\lambda_n)}$ if $n \in \mathbb{Q}$ and $e^{-j\mathrm{arg}(\lambda_n)}$ if
$n \notin \mathbb{Q}$. -/
noncomputable def optimalThetaCoeff (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) (lam : ℂ) : ℂ := if n ∈ Q then
    (optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n : ℂ) * phaseFactor (-Complex.arg lam)
  else phaseFactor (-Complex.arg lam)

theorem optimalThetaCoeff_def (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) (lam : ℂ) :
    optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam = if n ∈ Q then
        (optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n : ℂ) *
          phaseFactor (-Complex.arg lam)
      else phaseFactor (-Complex.arg lam) := rfl

@[simp] theorem optimalThetaCoeff_of_mem {Q : Finset (Fin N)} (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {n : Fin N} (hn : n ∈ Q) (lam : ℂ) :
    optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam =
      (optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n : ℂ) *
        phaseFactor (-Complex.arg lam) := by simp [optimalThetaCoeff, hn]

@[simp] theorem optimalThetaCoeff_of_notMem {Q : Finset (Fin N)} (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {n : Fin N} (hn : n ∉ Q) (lam : ℂ) :
    optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam = phaseFactor (-Complex.arg lam) := by
  simp [optimalThetaCoeff, hn]

theorem norm_optimalThetaCoeff_of_mem {Q : Finset (Fin N)} (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {n : Fin N} (hn : n ∈ Q) (lam : ℂ) :
    ‖optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam‖ =
      optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n := by
  rw [optimalThetaCoeff_of_mem _ _ _ _ _ hn,
    norm_ofReal_mul_phaseFactor (optimalActiveAmplitude_nonneg Q P_a σ_b_sq P_r_max H_rb β n)]

theorem norm_optimalThetaCoeff_of_notMem {Q : Finset (Fin N)} (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {n : Fin N} (hn : n ∉ Q) (lam : ℂ) :
    ‖optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam‖ = 1 := by
  rw [optimalThetaCoeff_of_notMem _ _ _ _ _ hn, norm_phaseFactor]

/-- When $|\beta_n| = \mathrm{optimalActiveAmplitude}$, `thetaOptimalPhase` coincides with
`optimalThetaCoeff`. -/
theorem thetaOptimalPhase_eq_optimalThetaCoeff (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) (lam : ℂ)
    (hβ : n ∈ Q → ‖β n‖ = optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n) :
    thetaOptimalPhase Q β n lam = optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam := by
  by_cases hn : n ∈ Q <;> simp [thetaOptimalPhase, hn, hβ]

/-- For a passive element $n \notin \mathbb{Q}$, `optimalThetaCoeff` satisfies `IsFeasibleP3`. -/
theorem isFeasibleP3_optimalThetaCoeff_of_notMem {Q : Finset (Fin N)} (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {n : Fin N} (hn : n ∉ Q) (lam : ℂ) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n
      (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam) := by
  rw [isFeasibleP3_of_notMem _ _ _ _ _ hn, norm_optimalThetaCoeff_of_notMem _ _ _ _ _ hn]

/-- For an active element $n \in \mathbb{Q}$ with $\widetilde{P}_{r,n} \le P_r^{\mathrm{max}}$,
`optimalThetaCoeff` achieves the relay power bound with equality and satisfies `IsFeasibleP3`. -/
theorem isFeasibleP3_optimalThetaCoeff_of_mem {Q : Finset (Fin N)} {P_a σ_b_sq P_r_max : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ)
    {n : Fin N} (hn : n ∈ Q) (hPr : otherRelayPower Q P_a σ_b_sq H_rb β n ≤ P_r_max) (lam : ℂ) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n
      (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam) := by
  rw [isFeasibleP3_of_mem _ _ _ _ _ hn, norm_optimalThetaCoeff_of_mem _ _ _ _ _ hn,
    optimalActiveAmplitude_def]
  have hden : 0 < σ_b_sq + P_a * bobVecNormSq H_rb n :=
    add_pos_of_pos_of_nonneg hσ (mul_nonneg hPa (bobVecNormSq_nonneg H_rb n))
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hPr) hden.le)]

/-- `optimalThetaCoeff` satisfies `IsFeasibleP3` for any $n$ whenever
$n \in \mathbb{Q} \implies \widetilde{P}_{r,n} \le P_r^{\mathrm{max}}$. -/
theorem isFeasibleP3_optimalThetaCoeff (Q : Finset (Fin N)) {P_a σ_b_sq P_r_max : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ)
    (n : Fin N) (hPr : n ∈ Q → otherRelayPower Q P_a σ_b_sq H_rb β n ≤ P_r_max) (lam : ℂ) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n
      (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam) := by
  by_cases hn : n ∈ Q
  · exact isFeasibleP3_optimalThetaCoeff_of_mem hPa hσ H_rb β hn (hPr hn) lam
  · exact isFeasibleP3_optimalThetaCoeff_of_notMem P_a σ_b_sq P_r_max H_rb β hn lam

/-- Global optimality of `optimalThetaCoeff` for a passive reflecting element $n \notin \mathbb{Q}$
over all feasible $z \in \mathbb{C}$ (`‖z‖ = 1`), for arbitrary $N_b$ and $\mathbf{E}_n =
\mathbf{A}_n + |w|^2 \mathbf{B}_n$. -/
theorem subproblemRateF1_le_optimalThetaCoeff_of_notMem (Q : Finset (Fin N))
    {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (θ : Fin N → ℂ)
    {n : Fin N} (hn : n ∉ Q) (w : ℂ) {z : ℂ}
    (hfeas : IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n z) :
    (let ρ := transmitSNR P_a σ_b_sq; let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n; let C_n := matrixC ρ H_rb H_ar H_ab θ n
    let E_n := matrixE A_n B_n w
    let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
    subproblemRateF1 A_n B_n C_n z ≤
      subproblemRateF1 A_n B_n C_n (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam)) := by
  dsimp only
  have hz : ‖z‖ = 1 := (isFeasibleP3_of_notMem P_a σ_b_sq P_r_max H_rb β hn z).mp hfeas
  have hρ : 0 ≤ transmitSNR P_a σ_b_sq := transmitSNR_nonneg hPa hσ
  have hstep := subproblemRateF1_le_optimalPhase Q hρ H_rb H_ar H_ab θ n z
  dsimp only at hstep
  have harg_z : Complex.arg (eigenLambda (matrixE (matrixA Q (transmitSNR P_a σ_b_sq) H_rb H_ar
      H_ab θ n) (matrixB Q (transmitSNR P_a σ_b_sq) H_rb H_ar n) z) (bobVec H_rb n)
      (matrixCVec (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n)) =
      Complex.arg (eigenLambda (matrixE (matrixA Q (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n)
      (matrixB Q (transmitSNR P_a σ_b_sq) H_rb H_ar n) w) (bobVec H_rb n)
      (matrixCVec (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n)) := by
    rw [arg_eigenLambda_matrixE Q hρ H_rb H_ar H_ab θ n z,
      arg_eigenLambda_matrixE Q hρ H_rb H_ar H_ab θ n w]
  rw [hz, Complex.ofReal_one, one_mul, optimalPhase_def, harg_z] at hstep
  rwa [optimalThetaCoeff_of_notMem _ _ _ _ _ hn]

/-- Global optimality of `optimalThetaCoeff` for an active relaying element $n \in \mathbb{Q}$
over all feasible $z \in \mathbb{C}$, for arbitrary legitimate-receiver antenna count $N_b$ and
any $\mathbf{E}_n = \mathbf{A}_n + |w|^2 \mathbf{B}_n$. -/
theorem subproblemRateF1_le_optimalThetaCoeff_of_mem (Q : Finset (Fin N))
    {P_a σ_b_sq P_r_max : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (θ : Fin N → ℂ)
    {n : Fin N} (hn : n ∈ Q) (hPr : otherRelayPower Q P_a σ_b_sq H_rb β n ≤ P_r_max)
    (w : ℂ) {z : ℂ} (hfeas : IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n z) :
    (let ρ := transmitSNR P_a σ_b_sq; let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n; let C_n := matrixC ρ H_rb H_ar H_ab θ n
    let E_n := matrixE A_n B_n w
    let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
    subproblemRateF1 A_n B_n C_n z ≤
      subproblemRateF1 A_n B_n C_n (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam)) := by
  dsimp only
  set ρ := transmitSNR P_a σ_b_sq
  set A_n := matrixA Q ρ H_rb H_ar H_ab θ n
  set B_n := matrixB Q ρ H_rb H_ar n
  set C_n := matrixC ρ H_rb H_ar H_ab θ n
  set E_n := matrixE A_n B_n w
  set b_n := bobVec H_rb n
  set c_n := matrixCVec ρ H_rb H_ar H_ab θ n
  set lam := eigenLambda E_n b_n c_n
  set lam0 := eigenLambda A_n b_n c_n
  set z_opt := optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam
  set r_opt := optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n
  have hρ : 0 ≤ ρ := transmitSNR_nonneg hPa hσ
  have hA : A_n.PosDef := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hden : 0 < σ_b_sq + P_a * bobVecNormSq H_rb n :=
    add_pos_of_pos_of_nonneg hσ (mul_nonneg hPa (bobVecNormSq_nonneg H_rb n))
  have hz_sq : ‖z‖ ^ 2 ≤ r_opt ^ 2 := by
    have h1 := (isFeasibleP3_of_mem P_a σ_b_sq P_r_max H_rb β hn z).mp hfeas
    dsimp only [r_opt]
    rw [optimalActiveAmplitude_def, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hPr) hden.le)]
    exact h1
  have hr_nonneg : 0 ≤ r_opt := optimalActiveAmplitude_nonneg Q P_a σ_b_sq P_r_max H_rb β n
  have hz_le : ‖z‖ ≤ r_opt := le_of_pow_le_pow_left₀ two_ne_zero hr_nonneg hz_sq
  have hz_opt_norm : ‖z_opt‖ = r_opt :=
    norm_optimalThetaCoeff_of_mem P_a σ_b_sq P_r_max H_rb β hn lam
  have harg : Complex.arg lam = Complex.arg lam0 :=
    arg_eigenLambda_matrixE Q hρ H_rb H_ar H_ab θ n w
  have hre_opt : (z_opt * lam0).re = r_opt * ‖lam0‖ := by
    rw [show z_opt = (r_opt : ℂ) * phaseFactor (optimalPhase lam0) by
      dsimp only [z_opt, r_opt]
      rw [optimalThetaCoeff_of_mem _ _ _ _ _ hn, harg, optimalPhase_def]]
    exact re_mul_phaseFactor_optimalPhase_mul r_opt lam0
  have hre_z : (z * lam0).re ≤ (z_opt * lam0).re := by
    rw [hre_opt]
    exact (re_mul_le_norm_mul z lam0).trans (mul_le_mul_of_nonneg_right hz_le (norm_nonneg _))
  set coeff : ℝ := quadB A_n b_n * (matrixBCoeff Q ρ H_ar n - quadC A_n c_n) + ‖lam0‖ ^ 2
  have hcoeff_nonneg : 0 ≤ coeff := by
    have hqb := quadB_nonneg hA b_n
    have hdiff : 0 ≤ matrixBCoeff Q ρ H_ar n - quadC A_n c_n :=
      sub_nonneg.mpr (quadC_matrixCVec_le_matrixBCoeff Q hρ H_rb H_ar H_ab θ n)
    exact add_nonneg (mul_nonneg hqb hdiff) (sq_nonneg _)
  have hquad_le : ‖z‖ ^ 2 * coeff ≤ ‖z_opt‖ ^ 2 * coeff := by
    rw [hz_opt_norm]; exact mul_le_mul_of_nonneg_right hz_sq hcoeff_nonneg
  have hdet_pos : 0 < 1 + 2 * (z * lam0).re + ‖z‖ ^ 2 * coeff := by
    rw [← re_det_subproblemMatrixF1_eq_rank2 Q hρ H_rb H_ar H_ab θ n z]
    exact re_det_subproblemMatrixF1_pos Q hρ H_rb H_ar H_ab θ n z
  rw [subproblemRateF1_eq_logb_rank2_closedForm Q hρ H_rb H_ar H_ab θ n z,
    subproblemRateF1_eq_logb_rank2_closedForm Q hρ H_rb H_ar H_ab θ n z_opt]
  exact Real.logb_le_logb_of_le one_lt_two hdet_pos (by linarith)

/-- Unified global optimality of `optimalThetaCoeff` in Problem $\mathrm{(P3)}$ for both active
($n \in \mathbb{Q}$) and passive ($n \notin \mathbb{Q}$) elements and arbitrary $N_b$. -/
theorem subproblemRateF1_le_optimalThetaCoeff (Q : Finset (Fin N))
    {P_a σ_b_sq P_r_max : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (θ : Fin N → ℂ) (n : Fin N)
    (hPr : n ∈ Q → otherRelayPower Q P_a σ_b_sq H_rb β n ≤ P_r_max) (w : ℂ) {z : ℂ}
    (hfeas : IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n z) :
    (let ρ := transmitSNR P_a σ_b_sq; let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n; let C_n := matrixC ρ H_rb H_ar H_ab θ n
    let E_n := matrixE A_n B_n w
    let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
    subproblemRateF1 A_n B_n C_n z ≤
      subproblemRateF1 A_n B_n C_n (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam)) := by
  by_cases hn : n ∈ Q
  · exact subproblemRateF1_le_optimalThetaCoeff_of_mem Q hPa hσ H_rb H_ar H_ab β θ hn (hPr hn)
      w hfeas
  · exact subproblemRateF1_le_optimalThetaCoeff_of_notMem Q hPa hσ P_r_max H_rb H_ar H_ab β θ hn
      w hfeas

/-- Global optimality of updating the $n$-th HR-RIS element via `optimalThetaCoeff` for the full
covert-rate upper bound $f_0(\mathbf{\Theta}, P_a)$ in Problem $\mathrm{(P2)}$ for arbitrary $N_b$,
preserving passive unit-modulus constraints and the relay transmit power budget. -/
theorem covertRateUpperBound_update_le_optimalThetaCoeff (Q : Finset (Fin N))
    {P_a σ_b_sq P_r_max : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) {β : Fin N → ℂ} (hβ : HasUnitPassiveModulus Q β)
    (μ : Fin N → ℝ) (n : Fin N)
    (hPr : n ∈ Q → otherRelayPower Q P_a σ_b_sq H_rb β n ≤ P_r_max)
    (hfeas : IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n (thetaCoeff Q β μ n)) (w : ℂ) :
    let ρ := transmitSNR P_a σ_b_sq; let θ := thetaCoeff Q β μ
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
    let E_n := matrixE A_n B_n w
    let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
    let z_opt := optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam
    let β' := if n ∈ Q then Function.update β n z_opt else β
    let μ' := Function.update μ n (optimalPhase lam)
    HasUnitPassiveModulus Q β' ∧
      (n ∈ Q → relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β' μ') ≤ P_r_max) ∧
      thetaCoeff Q β' μ' = Function.update θ n z_opt ∧
      covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab ≤
        covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β' μ') (psiMatrix Q β' μ')
          H_ar H_ab := by
  dsimp only
  set ρ := transmitSNR P_a σ_b_sq
  set θ := thetaCoeff Q β μ
  set A_n := matrixA Q ρ H_rb H_ar H_ab θ n
  set B_n := matrixB Q ρ H_rb H_ar n
  set C_n := matrixC ρ H_rb H_ar H_ab θ n
  set E_n := matrixE A_n B_n w
  set lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
  set z_opt := optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam
  set β' := if n ∈ Q then Function.update β n z_opt else β
  set μ' := Function.update μ n (optimalPhase lam)
  have hβ' : HasUnitPassiveModulus Q β' := by
    intro i hi
    by_cases hn : n ∈ Q
    · have hin : i ≠ n := fun heq ↦ hi (heq ▸ hn)
      simp only [β', hn, ↓reduceIte, Function.update_of_ne hin]; exact hβ i hi
    · simp only [β', hn, ↓reduceIte]; exact hβ i hi
  have hθ' : thetaCoeff Q β' μ' = Function.update θ n z_opt := by
    ext i
    by_cases hi : i = n
    · subst hi
      rw [Function.update_self]
      by_cases hn : i ∈ Q
      · have hβi : β' i = z_opt := by simp only [β', hn, ↓reduceIte, Function.update_self]
        rw [thetaCoeff_of_mem _ _ hn, hβi, norm_optimalThetaCoeff_of_mem _ _ _ _ _ hn]
        simp only [μ', Function.update_self, optimalPhase_def]
        exact (optimalThetaCoeff_of_mem _ _ _ _ _ hn lam).symm
      · rw [thetaCoeff_of_notMem _ _ hn]
        simp only [μ', Function.update_self, optimalPhase_def]
        exact (optimalThetaCoeff_of_notMem _ _ _ _ _ hn lam).symm
    · rw [Function.update_of_ne hi]
      have hβi : β' i = β i := by
        dsimp only [β']; split_ifs <;> simp [Function.update_of_ne hi]
      have hμi : μ' i = μ i := by simp only [μ', Function.update_of_ne hi]
      change thetaCoeff Q β' μ' i = thetaCoeff Q β μ i
      by_cases hiQ : i ∈ Q
      · rw [thetaCoeff_of_mem _ _ hiQ, thetaCoeff_of_mem _ _ hiQ, hβi, hμi]
      · rw [thetaCoeff_of_notMem _ _ hiQ, thetaCoeff_of_notMem _ _ hiQ, hμi]
  have hPr' : n ∈ Q → relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β' μ') ≤ P_r_max := by
    intro hn
    rw [← isFeasibleP3_thetaCoeff_of_mem_iff_relayTransmitPower_le Q hPa hσ P_r_max H_rb β' μ' hn,
      hθ', Function.update_self]
    have hβeq : β' = Function.update β n z_opt := by simp only [β', hn, ↓reduceIte]
    have hother : otherRelayPower Q P_a σ_b_sq H_rb β' n =
        otherRelayPower Q P_a σ_b_sq H_rb β n := by
      rw [hβeq, otherRelayPower_update_self]
    rw [isFeasibleP3_of_mem _ _ _ _ _ hn, hother]
    exact (isFeasibleP3_of_mem _ _ _ _ _ hn _).mp
      (isFeasibleP3_optimalThetaCoeff_of_mem hPa hσ H_rb β hn (hPr hn) lam)
  have hrate : covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar
      H_ab ≤ covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β' μ') (psiMatrix Q β' μ') H_ar
      H_ab := by
    rw [covertRateUpperBound_eq_logb_det_A_add_subproblemRateF1 Q hPa hσ H_rb H_ar H_ab β μ n,
      covertRateUpperBound_eq_logb_det_A_add_subproblemRateF1 Q hPa hσ H_rb H_ar H_ab β' μ' n,
      hθ', matrixA_update_self, matrixC_update_self, Function.update_self]
    have hsub := subproblemRateF1_le_optimalThetaCoeff Q hPa hσ H_rb H_ar H_ab β θ n hPr w hfeas
    dsimp only at hsub
    linarith
  exact ⟨hβ', hPr', hθ', hrate⟩

/-- Under the active relay power budget $P_r \le P_r^{\mathrm{max}}$, every current coordinate
$\theta_n$ satisfies `IsFeasibleP3`. -/
theorem isFeasibleP3_thetaCoeff_of_relayBudget {Q : Finset (Fin N)} {P_a σ_b_sq P_r_max : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ)
    (μ : Fin N → ℝ)
    (hPr : relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ P_r_max) (n : Fin N) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n (thetaCoeff Q β μ n) := by
  by_cases hn : n ∈ Q
  · exact
      (isFeasibleP3_thetaCoeff_of_mem_iff_relayTransmitPower_le Q hPa hσ P_r_max H_rb β μ hn).mpr
        hPr
  · rw [isFeasibleP3_of_notMem _ _ _ _ _ hn, norm_thetaCoeff_of_notMem _ _ hn]

/-- Relay-budget-preserving single-coordinate $\mathrm{(P2)}$ update using the normalized principal
phase `optimalPhaseNormalized lam ∈ [0, 2π)`: derives `IsFeasibleP3` from
$P_r \le P_r^{\mathrm{max}}$, preserves `HasUnitPassiveModulus`, phase membership in $[0, 2\pi)$,
and $P_r \le P_r^{\mathrm{max}}$ for all $n$, and increases $f_0(\mathbf{\Theta}, P_a)$
monotonically. -/
theorem covertRateUpperBound_update_le_optimalThetaCoeff_of_relayBudget (Q : Finset (Fin N))
    {P_a σ_b_sq P_r_max : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) {β : Fin N → ℂ} (hβ : HasUnitPassiveModulus Q β)
    (μ : Fin N → ℝ) (n : Fin N)
    (hPr : relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ P_r_max) (w : ℂ) :
    let ρ := transmitSNR P_a σ_b_sq; let θ := thetaCoeff Q β μ
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
    let E_n := matrixE A_n B_n w
    let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
    let z_opt := optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam
    let β' := if n ∈ Q then Function.update β n z_opt else β
    let μ' := Function.update μ n (optimalPhaseNormalized lam)
    HasUnitPassiveModulus Q β' ∧
      (∀ i, μ i ∈ Set.Ico 0 (2 * Real.pi) → μ' i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β' μ') ≤ P_r_max ∧
      thetaCoeff Q β' μ' = Function.update θ n z_opt ∧
      covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab ≤
        covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β' μ') (psiMatrix Q β' μ')
          H_ar H_ab := by
  dsimp only
  set ρ := transmitSNR P_a σ_b_sq
  set θ := thetaCoeff Q β μ
  set A_n := matrixA Q ρ H_rb H_ar H_ab θ n
  set B_n := matrixB Q ρ H_rb H_ar n
  set E_n := matrixE A_n B_n w
  set lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
  set z_opt := optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam
  set β' := if n ∈ Q then Function.update β n z_opt else β
  set μ_raw := Function.update μ n (optimalPhase lam)
  set μ' := Function.update μ n (optimalPhaseNormalized lam)
  have hother : n ∈ Q → otherRelayPower Q P_a σ_b_sq H_rb β n ≤ P_r_max := fun _ ↦
    le_trans (otherRelayPower_le_relayTransmitPower Q hPa hσ.le H_rb β μ n) hPr
  have hfeas : IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n (thetaCoeff Q β μ n) :=
    isFeasibleP3_thetaCoeff_of_relayBudget hPa hσ H_rb β μ hPr n
  obtain ⟨hβ', hPr_raw, hθ_raw, hrate_raw⟩ :=
    covertRateUpperBound_update_le_optimalThetaCoeff Q hPa hσ H_rb H_ar H_ab hβ μ n hother hfeas w
  have hθ_congr : thetaCoeff Q β' μ' = thetaCoeff Q β' μ_raw := by
    ext i
    by_cases hi : i = n
    · subst hi
      simp only [thetaCoeff_def, μ', μ_raw, Function.update_self,
        phaseFactor_optimalPhaseNormalized]
    · simp only [thetaCoeff_def, μ', μ_raw, Function.update_of_ne hi]
  have hψ_congr : psiCoeff Q β' μ' = psiCoeff Q β' μ_raw := by
    ext i
    by_cases hi : i = n
    · subst hi
      simp only [psiCoeff_def, μ', μ_raw, Function.update_self,
        phaseFactor_optimalPhaseNormalized]
    · simp only [psiCoeff_def, μ', μ_raw, Function.update_of_ne hi]
  have hΘ_eq : thetaMatrix Q β' μ' = thetaMatrix Q β' μ_raw := by
    rw [thetaMatrix_def, thetaMatrix_def, hθ_congr]
  have hΨ_eq : psiMatrix Q β' μ' = psiMatrix Q β' μ_raw := by
    rw [psiMatrix_def, psiMatrix_def, hψ_congr]
  have hμ_ico : ∀ i, μ i ∈ Set.Ico 0 (2 * Real.pi) → μ' i ∈ Set.Ico 0 (2 * Real.pi) := by
    intro i hi
    by_cases hin : i = n
    · subst hin; simp only [μ', Function.update_self]; exact optimalPhaseNormalized_mem_Ico lam
    · simp only [μ', Function.update_of_ne hin]; exact hi
  have hPr' : relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β' μ') ≤ P_r_max := by
    rw [hΨ_eq]
    by_cases hn : n ∈ Q
    · exact hPr_raw hn
    · have hβeq : β' = β := by simp only [β', hn, ↓reduceIte]
      rw [relayTransmitPower_psiMatrix_eq_sum, hβeq,
        ← relayTransmitPower_psiMatrix_eq_sum Q _ _ _ _ μ]
      exact hPr
  refine ⟨hβ', hμ_ico, hPr', hθ_congr.trans hθ_raw, ?_⟩
  rw [hΘ_eq, hΨ_eq]
  exact hrate_raw

/-- For a single-antenna receiver ($N_b = 1$) and any positive definite $1 \times 1$ matrix
$\mathbf{E}_n$, the argument of $\lambda_n = \mathbf{c}_n^H \mathbf{E}_n^{-1} \mathbf{b}_n$ equals
$\mathrm{arg}((\mathbf{b}_n\mathbf{c}_n^H)_{0,0})$ and is independent of $\mathbf{E}_n$. -/
theorem arg_eigenLambda_fin_one {E_n : Matrix (Fin 1) (Fin 1) ℂ} (hE : E_n.PosDef)
    (b_n c_n : Fin 1 → ℂ) :
    Complex.arg (eigenLambda E_n b_n c_n) = Complex.arg (outerProd b_n c_n 0 0) := by
  have hHerm : E_n⁻¹.IsHermitian := hE.inv.isHermitian
  set e0 : ℝ := (E_n⁻¹ 0 0).re
  have hEinv_pos : 0 < e0 := by
    have hdet := re_det_posDef_pos hE.inv; rwa [Matrix.det_fin_one] at hdet
  have him : (E_n⁻¹ 0 0).im = 0 := by
    have h0 := congrArg (fun M ↦ (M 0 0).im) hHerm.eq
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h0; linarith
  have hE0 : E_n⁻¹ 0 0 = (e0 : ℂ) := Complex.ext rfl him
  have hL : eigenLambda E_n b_n c_n = (e0 : ℂ) * outerProd b_n c_n 0 0 := by
    simp only [eigenLambda_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply,
      outerProd_apply]
    rw [hE0]; ring
  rw [hL, Complex.arg_real_mul _ hEinv_pos]

/-- Explicit $1 \times 1$ determinant formula for `singleElementMatrix` at $N_b = 1$. -/
theorem re_det_singleElementMatrix_fin_one (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin 1) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin 1) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re =
      (matrixA Q ρ H_rb H_ar H_ab θ n 0 0).re +
        ‖z‖ ^ 2 * (matrixB Q ρ H_rb H_ar n 0 0).re +
        2 * (z * matrixC ρ H_rb H_ar H_ab θ n 0 0).re := by
  rw [Matrix.det_fin_one, singleElementMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]
  have hstar : (star z * star (matrixC ρ H_rb H_ar H_ab θ n 0 0)).re =
      (z * matrixC ρ H_rb H_ar H_ab θ n 0 0).re := by
    rw [← star_mul', RCLike.star_def, Complex.conj_re]
  rw [hstar]; ring

/-- Global optimality of `optimalThetaCoeff` for an active relaying element $n \in \mathbb{Q}$ in
the single-antenna legitimate receiver case ($N_b = 1$) over all feasible $z \in \mathbb{C}$ and
any positive definite $1 \times 1$ matrix $\mathbf{E}_n$. -/
theorem subproblemRateF1_le_optimalThetaCoeff_of_mem_fin_one (Q : Finset (Fin N))
    {P_a σ_b_sq P_r_max : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin 1) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin 1) (Fin N_a) ℂ) (β : Fin N → ℂ) (θ : Fin N → ℂ)
    {n : Fin N} (hn : n ∈ Q) (hPr : otherRelayPower Q P_a σ_b_sq H_rb β n ≤ P_r_max)
    {E_n : Matrix (Fin 1) (Fin 1) ℂ} (hE : E_n.PosDef) {z : ℂ}
    (hfeas : IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n z) :
    let ρ := transmitSNR P_a σ_b_sq; let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n; let C_n := matrixC ρ H_rb H_ar H_ab θ n
    let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
    subproblemRateF1 A_n B_n C_n z ≤
      subproblemRateF1 A_n B_n C_n (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam) := by
  dsimp only
  have hρ : 0 ≤ transmitSNR P_a σ_b_sq := transmitSNR_nonneg hPa hσ
  have hz_sq : ‖z‖ ^ 2 ≤ (optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n) ^ 2 := by
    have h1 := (isFeasibleP3_of_mem P_a σ_b_sq P_r_max H_rb β hn z).mp hfeas
    have hden : 0 < σ_b_sq + P_a * bobVecNormSq H_rb n :=
      add_pos_of_pos_of_nonneg hσ (mul_nonneg hPa (bobVecNormSq_nonneg H_rb n))
    rw [optimalActiveAmplitude_def, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hPr) hden.le)]
    exact h1
  have hz_le : ‖z‖ ≤ optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n :=
    le_of_pow_le_pow_left₀ two_ne_zero (optimalActiveAmplitude_nonneg Q P_a σ_b_sq P_r_max H_rb β n)
      hz_sq
  have hB_nonneg : 0 ≤ (matrixB Q (transmitSNR P_a σ_b_sq) H_rb H_ar n 0 0).re := by
    simpa [Matrix.det_fin_one] using re_det_posSemidef_nonneg (posSemidef_matrixB Q hρ H_rb H_ar n)
  have harg : Complex.arg (eigenLambda E_n (bobVec H_rb n)
      (matrixCVec (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n)) =
      Complex.arg (matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n 0 0) := by
    rw [matrixC_eq_outerProd]; exact arg_eigenLambda_fin_one hE _ _
  set lam := eigenLambda E_n (bobVec H_rb n)
    (matrixCVec (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n)
  have hz_star_norm := norm_optimalThetaCoeff_of_mem P_a σ_b_sq P_r_max H_rb β hn lam
  have hz_star_re : (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam *
      matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n 0 0).re =
      optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n *
        ‖matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n 0 0‖ := by
    rw [optimalThetaCoeff_of_mem _ _ _ _ _ hn, harg]
    simpa [optimalPhase_def] using re_mul_phaseFactor_optimalPhase_mul
      (optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n)
      (matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n 0 0)
  have hz_re : (z * matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n 0 0).re ≤
      optimalActiveAmplitude Q P_a σ_b_sq P_r_max H_rb β n *
        ‖matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n 0 0‖ :=
    (re_mul_le_norm_mul z _).trans (mul_le_mul_of_nonneg_right hz_le (norm_nonneg _))
  have hS_le : (singleElementMatrix Q (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n z).det.re ≤
      (singleElementMatrix Q (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab θ n
        (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam)).det.re := by
    rw [re_det_singleElementMatrix_fin_one, re_det_singleElementMatrix_fin_one,
      hz_star_norm, hz_star_re]
    linarith [mul_le_mul_of_nonneg_right hz_sq hB_nonneg]
  have hlog_le := Real.logb_le_logb_of_le one_lt_two
    (re_det_singleElementMatrix_pos Q hρ H_rb H_ar H_ab θ n z) hS_le
  rw [logb_det_singleElementMatrix_eq_add_subproblemRateF1 Q hρ H_rb H_ar H_ab θ n z,
    logb_det_singleElementMatrix_eq_add_subproblemRateF1 Q hρ H_rb H_ar H_ab θ n
      (optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam)] at hlog_le
  linarith

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness: a concrete multi-antenna hybrid relay-reflecting
covert communication configuration ($N = 4$, $N_a = N_b = N_w = 2$, active subset
$\mathbb{Q} = \{0, 1\}$ with $K = 2$ active and $M = 2$ passive elements, $L = 100$,
$\epsilon = 1 / 100$, $\sigma_b^2 = \sigma_w^2$, all five wireless channel matrices nonzero)
simultaneously satisfying all system constraints, covertness threshold positivity, Problem
$\mathrm{(P1)}$ and Problem $\mathrm{(P3)}$ feasibility, and strictly positive Bob covert rate
strictly bounded above by $f_0(\mathbf{\Theta}, P_a)$. -/
theorem intendedDomain_nonvacuity_witness :
    ∃ (Q : Finset (Fin 4)) (ε P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ)
      (H_rb : Matrix (Fin 2) (Fin 4) ℂ) (H_rw : Matrix (Fin 2) (Fin 4) ℂ)
      (H_ar : Matrix (Fin 4) (Fin 2) ℂ) (H_ab : Matrix (Fin 2) (Fin 2) ℂ)
      (H_aw : Matrix (Fin 2) (Fin 2) ℂ) (β : Fin 4 → ℂ) (μ : Fin 4 → ℝ),
      H_rb ≠ 0 ∧ H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_ab ≠ 0 ∧ H_aw ≠ 0 ∧
      1 ≤ activeCount Q ∧ activeCount Q < 4 ∧ passiveCount Q + activeCount Q = 4 ∧
      0 < L ∧ 0 < ε ∧ 0 < σ_b_sq ∧ 0 < σ_w_sq ∧ σ_b_sq = σ_w_sq ∧ 0 < P_a_max ∧ 0 < P_r_max ∧
      (∀ i : Fin 4, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      let Θ := thetaMatrix Q β μ; let Ψ := psiMatrix Q β μ
      let P_a_star := covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw
      let P_a_opt := optimalTransmitPower P_a_max L ε σ_w_sq H_rw Θ Ψ H_ar H_aw
      0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re ∧ 0 < P_a_star ∧
      willieKLDivergence L P_a_star σ_w_sq H_rw Θ Ψ H_ar H_aw = 2 * ε ^ 2 ∧
      IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a_opt ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ P_a_opt ∧
      relayTransmitPower 1 σ_b_sq H_rb Ψ ≤ P_r_max ∧
      (∀ n : Fin 4, ∀ lam : ℂ,
        IsFeasibleP3 Q 1 σ_b_sq P_r_max H_rb β n
          (optimalThetaCoeff Q 1 σ_b_sq P_r_max H_rb β n lam)) ∧
      0 < bobCovertRate 1 σ_b_sq H_rb Θ Ψ H_ar H_ab ∧
      bobCovertRate 1 σ_b_sq H_rb Θ Ψ H_ar H_ab <
        covertRateUpperBound 1 σ_b_sq H_rb Θ Ψ H_ar H_ab := by
  let Q : Finset (Fin 4) := {0, 1}
  let H_rb : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) % 2 then 1 else 0
  let H_rw : Matrix (Fin 2) (Fin 4) ℂ := H_rb
  let H_ar : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if (i : ℕ) % 2 = (j : ℕ) then 1 else 0
  let H_ab : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H_aw : Matrix (Fin 2) (Fin 2) ℂ := 1
  let β0 : Fin 4 → ℂ := fun _ ↦ 1
  let μ0 : Fin 4 → ℝ := fun _ ↦ 0
  have hH_rb_ne : H_rb ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M ↦ M 0 0) h0
    simp [H_rb] at h00
  have hH_ar_ne : H_ar ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M ↦ M 0 0) h0
    simp [H_ar] at h00
  refine ⟨Q, 1 / 100, 10, 30, 100, 1, 1, H_rb, H_rw, H_ar, H_ab, H_aw, β0, μ0,
    hH_rb_ne, hH_rb_ne, hH_ar_ne, one_ne_zero, one_ne_zero,
    by simp [activeCount_def, Q], by simp [activeCount_def, Q], passiveCount_add_activeCount Q,
    by norm_num, by norm_num, zero_lt_one, zero_lt_one, rfl, by norm_num, by norm_num,
    fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
  dsimp only; set Θ := thetaMatrix Q β0 μ0; set Ψ := psiMatrix Q β0 μ0
  have hβ : HasUnitPassiveModulus Q β0 := hasUnitPassiveModulus_of_norm_eq_one Q (fun _ ↦ norm_one)
  have hΘ_eq : Θ = 1 := by
    rw [show Θ = thetaMatrix Q β0 μ0 from rfl, thetaMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [Q, β0, μ0])
  have hΨ_eq : Ψ = Matrix.diagonal (fun i : Fin 4 ↦ if i ∈ Q then (1 : ℂ) else 0) := by
    rw [show Ψ = psiMatrix Q β0 μ0 from rfl, psiMatrix_def]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [Q, β0, μ0])
  have hH_prod : H_rb * (1 : Matrix (Fin 4) (Fin 4) ℂ) * H_ar =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H_rb, H_ar, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hUw_eq : willieSignalCov H_rw Θ H_ar H_aw = (9 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ_eq]
    change (H_rb * (1 : Matrix (Fin 4) (Fin 4) ℂ) * H_ar + 1) *
      (H_rb * (1 : Matrix (Fin 4) (Fin 4) ℂ) * H_ar + 1)ᴴ = _
    rw [hH_prod]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hUw : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re := by
    rw [hUw_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  have hPstar_pos := covertPowerThreshold_pos (by norm_num : (0 : ℝ) < 100) zero_lt_one
    (by norm_num : (1 / 100 : ℝ) ≠ 0) H_rw Θ Ψ H_ar H_aw hUw
  have hKL_eq := willieKLDivergence_covertPowerThreshold (by norm_num : (0 : ℝ) < 100)
    zero_lt_one (1 / 100) H_rw Θ Ψ H_ar H_aw hUw
  have hfeasP1 := isFeasibleP1_optimalTransmitPower Q (1 / 100) (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (0 : ℝ) < 100) zero_lt_one H_rw H_ar H_aw hβ μ0 hUw
  have hbv : ∀ i : Fin 4, bobVecNormSq H_rb i = 1 := fun i ↦ by
    fin_cases i <;> simp [bobVecNormSq_def, H_rb, Fin.sum_univ_two]
  have hfeasP1_rb : IsFeasibleP1WithRelayBudget Q (1 / 100) 10 30 100 1 1 H_rb H_rw H_ar H_aw
      β0 μ0 (optimalTransmitPower 10 100 (1 / 100) 1 H_rw Θ Ψ H_ar H_aw) := by
    rw [isFeasibleP1WithRelayBudget_iff]
    refine ⟨hfeasP1, ?_⟩
    rw [show Ψ = psiMatrix Q β0 μ0 from rfl, relayTransmitPower_psiMatrix_eq_linear]
    have hgain : ∑ n ∈ Q, ‖β0 n‖ ^ 2 * bobVecNormSq H_rb n = 2 := by
      have hs : ∑ n ∈ Q, ‖β0 n‖ ^ 2 * bobVecNormSq H_rb n = ∑ _n ∈ Q, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hbv i]; simp [β0]
      rw [hs, Finset.sum_const, show Q.card = 2 by decide]; norm_num
    have hidle : ∑ n ∈ Q, ‖β0 n‖ ^ 2 = 2 := by
      have hs : ∑ n ∈ Q, ‖β0 n‖ ^ 2 = ∑ _n ∈ Q, (1 : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [β0]
      rw [hs, Finset.sum_const, show Q.card = 2 by decide]; norm_num
    have hle10 := ((isFeasibleP1_iff _ _ _ _ _ _ _ _ _ _ _).mp hfeasP1).2.2.2
    rw [hgain, hidle]; linarith
  have hPr_eq : relayTransmitPower 1 1 H_rb Ψ = 4 := by
    rw [show Ψ = psiMatrix Q β0 μ0 from rfl, relayTransmitPower_psiMatrix_eq_sum]
    have hsum : ∑ n ∈ Q, ‖β0 n‖ ^ 2 * (1 * bobVecNormSq H_rb n + 1) = ∑ _n ∈ Q, (2 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hbv i]; simp [β0]; norm_num
    rw [hsum, Finset.sum_const, show Q.card = 2 by decide]; norm_num
  have hPr : relayTransmitPower 1 1 H_rb Ψ ≤ 30 := by rw [hPr_eq]; norm_num
  have hother : ∀ n : Fin 4, otherRelayPower Q 1 1 H_rb β0 n ≤ 30 := by
    intro n; refine le_trans ?_ hPr
    rw [otherRelayPower_def, show Ψ = psiMatrix Q β0 μ0 from rfl,
      relayTransmitPower_psiMatrix_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset n Q) fun i _ _ ↦
      mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg zero_le_one (bobVecNormSq_nonneg H_rb i))
        zero_le_one)
  have hfeasP3 := fun n lam ↦ isFeasibleP3_optimalThetaCoeff Q zero_le_one zero_lt_one H_rb β0 n
    (fun _ ↦ hother n) lam
  have hUb_eq : bobSignalCov H_rb Θ H_ar H_ab = (9 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [bobSignalCov_def, effectiveBobChannel_def, hΘ_eq]
    change (H_rb * (1 : Matrix (Fin 4) (Fin 4) ℂ) * H_ar + 1) *
      (H_rb * (1 : Matrix (Fin 4) (Fin 4) ℂ) * H_ar + 1)ᴴ = _
    rw [hH_prod]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hHΨ : (H_rb * Ψ) * (H_rb * Ψ)ᴴ = 1 := by
    rw [hΨ_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, H_rb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_four]
  have hR_eq : bobNoiseCov H_rb Ψ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [bobNoiseCov_def, hHΨ]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hRinv : (bobNoiseCov H_rb Ψ)⁻¹ = ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hR_eq]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hOmega_eq : bobOmegaMatrix 1 1 H_rb Θ Ψ H_ar H_ab =
      ((9 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [bobOmegaMatrix_def, hUb_eq, hRinv]
    simp only [div_one, Complex.ofReal_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul]
    congr 1; push_cast; ring
  have hrate_pos : 0 < bobCovertRate 1 1 H_rb Θ Ψ H_ar H_ab := by
    rw [bobCovertRate_def, hOmega_eq]
    have hdet2 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((9 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re = 121 / 4 := by
      rw [Matrix.det_fin_two]; norm_num
    rw [hdet2]; exact Real.logb_pos one_lt_two (by norm_num)
  have hrate_lt : bobCovertRate 1 1 H_rb Θ Ψ H_ar H_ab <
      covertRateUpperBound 1 1 H_rb Θ Ψ H_ar H_ab := by
    rw [bobCovertRate_eq_covertRateUpperBound_sub zero_le_one zero_lt_one, hR_eq,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    have hdetR : (((2 : ℂ) ^ 2).re) = 4 := by norm_num
    rw [hdetR]
    have hlog4 : 0 < Real.logb 2 4 := Real.logb_pos one_lt_two (by norm_num)
    linarith
  refine ⟨hUw, hPstar_pos, hKL_eq, hfeasP1, hfeasP1_rb, hPr, hfeasP3, hrate_pos, hrate_lt⟩

end Papers.arxiv_2203_12223

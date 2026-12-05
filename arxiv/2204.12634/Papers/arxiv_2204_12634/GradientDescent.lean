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

public import Papers.arxiv_2204_12634.ClosedLoopStability

/-!
# Gradient Descent Adaptive Control Stability (`arXiv:2204.12634`)

Formalization of Section 4 (`pro:gd_Lyapunov`, `thm:gd_error_bounded`) and Appendix A–B of
Fisher and Annaswamy, *Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using
High-Order Tuners* (`arXiv:2204.12634`).

## Main declarations

- `gdLyapunov`: Frobenius squared parameter-error Lyapunov function `V_k = ‖Θ̃_k‖_F²`
  (`eqn:gd_Lyapunov_function`).
- `gdLyapunov_step_eq`, `gdLyapunov_step_le`: exact step expansion and non-positive Lyapunov
  increment `ΔV_k ≤ -γ(2 - γ) ‖ε_{k+1}‖² / N_k ≤ 0` (`eqn:gd_Lyapunov_increment`).
- `pro_gd_Lyapunov`: parameter-error boundedness and monotone Lyapunov descent (`pro:gd_Lyapunov`).
- `thm_gd_error_bounded`: global boundedness of parameter error and plant state together with
  asymptotic tracking convergence `‖e_k‖ → 0` under normalized gradient descent
  (`thm:gd_error_bounded`).
- `gd_adaptive_control_witness`: concrete non-vacuity witness satisfying all hypotheses of
  `thm_gd_error_bounded` with `γ = 1, μ = 1`.

## Source correspondence

- `eqn:gd_Lyapunov_function` (`4_gd_adaptive_control.tex:54`): `gdLyapunov`
- `eqn:gd_Lyapunov_increment` (`a_appendix.tex:15-36`): `gdLyapunov_step_eq`, `gdLyapunov_step_le`
- `pro:gd_Lyapunov` (`4_gd_adaptive_control.tex:51-64`): `pro_gd_Lyapunov`
- `eqn:gd_lim_goes_to_0` (`b_appendix.tex:4-13`), `thm:gd_error_bounded`
  (`4_gd_adaptive_control.tex:68-74`): `thm_gd_error_bounded`

## Formalization Notes

None in this module (the incomplete sequence dichotomy in `b_appendix.tex:65` is bypassed via the
repaired boundedness theorem in `ClosedLoopStability.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_12634

open Filter Matrix Topology

section GradientDescentStability

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Lyapunov function `V(Θ̂) = ‖Θ̂ - Θ_*‖_F²` for the gradient descent adaptive law
(`eqn:gd_Lyapunov_function`, `4_gd_adaptive_control.tex:54`). -/
def gdLyapunov {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar thetaHat : Matrix m (n ⊕ p) ℝ) : ℝ :=
  ‖thetaTilde thetaHat thetaStar‖ ^ 2

/-- Definitional unfolding of `gdLyapunov`. -/
theorem gdLyapunov_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar thetaHat : Matrix m (n ⊕ p) ℝ) :
    gdLyapunov thetaStar thetaHat = ‖thetaTilde thetaHat thetaStar‖ ^ 2 := (rfl)

theorem gdLyapunov_nonneg {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar thetaHat : Matrix m (n ⊕ p) ℝ) :
    0 ≤ gdLyapunov thetaStar thetaHat := by
  rw [gdLyapunov_def]
  exact sq_nonneg _

/-- Exact one-step Lyapunov identity for normalized gradient descent (`a_appendix.tex:15-31`). -/
theorem gdLyapunov_step_eq {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {mu : ℝ} (hmu : 0 < mu) (gamma : ℝ) (k : ℕ)
    (thetaStar thetaHat : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (eps : EuclideanSpace ℝ m)
    (heps : eps = WithLp.toLp 2 (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp)) :
    let thetaNext := (gdAdaptStep mu gamma k () thetaHat phi eps).2
    gdLyapunov thetaStar thetaNext - gdLyapunov thetaStar thetaHat =
      -(gamma / normFactor mu phi) * (2 - gamma * (‖phi‖ ^ 2 / normFactor mu phi)) *
        ‖eps‖ ^ 2 := by
  intro thetaNext
  have hNpos : 0 < normFactor mu phi := normFactor_pos hmu phi
  have hdiff : thetaTilde thetaNext thetaStar =
      thetaTilde thetaHat thetaStar -
        (gamma / normFactor mu phi) • Matrix.vecMulVec eps.ofLp phi.ofLp := by
    simp only [thetaNext, gdAdaptStep_snd, thetaTilde_def]
    abel
  rw [gdLyapunov_def, gdLyapunov_def, hdiff, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
    real_inner_comm]
  have hinner : ⟪thetaTilde thetaHat thetaStar, Matrix.vecMulVec eps.ofLp phi.ofLp⟫_ℝ =
      ‖eps‖ ^ 2 := by
    rw [real_inner_comm, frobenius_inner_vecMulVec_eq, ← heps, real_inner_self_eq_norm_sq]
  have hnormM : ‖Matrix.vecMulVec eps.ofLp phi.ofLp‖ ^ 2 = ‖eps‖ ^ 2 * ‖phi‖ ^ 2 :=
    frobenius_norm_sq_vecMulVec_eq eps phi
  have hsqabs : |gamma / normFactor mu phi| ^ 2 = (gamma / normFactor mu phi) ^ 2 :=
    sq_abs _
  rw [hinner, mul_pow, hsqabs, hnormM]
  field_simp [hNpos.ne']
  ring

/-- One-step Lyapunov inequality (`eqn:gd_Lyapunov_increment`, `a_appendix.tex:33-36`):
`ΔV_k ≤ -γ(2 - γ) ‖ε_{k+1}‖² / N_k ≤ 0` whenever `μ > 0` and `0 < γ < 2`. -/
theorem gdLyapunov_step_le {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {mu gamma : ℝ} (hmu : 0 < mu) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2) (k : ℕ)
    (thetaStar thetaHat : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (eps : EuclideanSpace ℝ m)
    (heps : eps = WithLp.toLp 2 (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp)) :
    let thetaNext := (gdAdaptStep mu gamma k () thetaHat phi eps).2
    gdLyapunov thetaStar thetaNext - gdLyapunov thetaStar thetaHat ≤
        -(gamma * (2 - gamma)) * (‖eps‖ ^ 2 / normFactor mu phi) ∧
      -(gamma * (2 - gamma)) * (‖eps‖ ^ 2 / normFactor mu phi) ≤ 0 := by
  intro thetaNext
  have hNpos : 0 < normFactor mu phi := normFactor_pos hmu phi
  have hlam : ‖phi‖ ^ 2 / normFactor mu phi ≤ 1 :=
    (div_le_one hNpos).mpr (normFactor_ge_norm_sq mu phi)
  have hcoeff : 2 - gamma ≤ 2 - gamma * (‖phi‖ ^ 2 / normFactor mu phi) := by
    have hm := mul_le_mul_of_nonneg_left hlam hgamma0.le
    linarith
  have heq := gdLyapunov_step_eq hmu gamma k thetaStar thetaHat phi eps heps
  dsimp only at heq
  have hmul : (gamma / normFactor mu phi) * (2 - gamma) * ‖eps‖ ^ 2 ≤
      (gamma / normFactor mu phi) * (2 - gamma * (‖phi‖ ^ 2 / normFactor mu phi)) *
        ‖eps‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
  refine ⟨?_, ?_⟩
  · have hid : (gamma / normFactor mu phi) * (2 - gamma) * ‖eps‖ ^ 2 =
        gamma * (2 - gamma) * (‖eps‖ ^ 2 / normFactor mu phi) := by ring
    linarith
  · have hnonneg : 0 ≤ gamma * (2 - gamma) * (‖eps‖ ^ 2 / normFactor mu phi) := by
      have h2m : 0 < 2 - gamma := sub_pos.mpr hgamma2
      positivity
    linarith

/-- Proposition 2 (`pro:gd_Lyapunov`, `4_gd_adaptive_control.tex:51-64`):
For `μ > 0` and `0 < γ < 2`, `V_k = ‖Θ̃_k‖_F²` is a nonincreasing Lyapunov function for the
gradient descent adaptive law (`gdAdaptStep`), satisfying `eqn:gd_Lyapunov_increment` at every
step and guaranteeing uniform boundedness of `Θ̃_k` for all `k`. -/
theorem pro_gd_Lyapunov
    {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    (hB : LinearIndependent ℝ B.col) (hMatch : Am = Ap + B * KStar)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (r : ℕ → EuclideanSpace ℝ m) {mu gamma : ℝ}
    (hmu : 0 < mu) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) :
    let adapt := gdAdaptStep mu gamma
    let thetaStar := thetaParam KStar a
    let V : ℕ → ℝ :=
      fun k ↦ gdLyapunov thetaStar (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () k)
    let epsNext := adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ ()
    let N := adaptiveNormFactor Ap B a f Am r adapt xp₀ xm₀ theta₀ () mu
    (∀ k : ℕ,
      V (k + 1) - V k ≤ -(gamma * (2 - gamma)) * (‖epsNext k‖ ^ 2 / N k) ∧
        -(gamma * (2 - gamma)) * (‖epsNext k‖ ^ 2 / N k) ≤ 0) ∧
      Antitone V ∧
      (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
        ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () k) thetaStar‖ ≤
          Bθ) := by
  intro adapt thetaStar V epsNext N
  have hinc : ∀ k : ℕ,
      V (k + 1) - V k ≤ -(gamma * (2 - gamma)) * (‖epsNext k‖ ^ 2 / N k) ∧
        -(gamma * (2 - gamma)) * (‖epsNext k‖ ^ 2 / N k) ≤ 0 := by
    intro k
    have hsucc : adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () (k + 1) =
        (gdAdaptStep mu gamma k ()
          (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () k)
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ () k)
          (epsNext k)).2 := adaptiveThetaHat_succ Ap B a f Am r adapt xp₀ xm₀ theta₀ () k
    have heps : epsNext k =
        WithLp.toLp 2 (thetaTilde
          (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () k) thetaStar *ᵥ
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ () k).ofLp) :=
      adaptivePredictionError_eq_thetaTilde_mulVec a f r adapt xp₀ xm₀ theta₀ () hB hMatch k
    dsimp only [V, N]
    rw [hsucc, adaptiveNormFactor_def]
    exact gdLyapunov_step_le hmu hgamma0 hgamma2 k thetaStar _ _ _ heps
  have hanti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have ⟨h1, h2⟩ := hinc k
    linarith
  refine ⟨hinc, hanti, ‖thetaTilde theta₀ thetaStar‖, norm_nonneg _, fun k ↦ ?_⟩
  have hle : V k ≤ V 0 := hanti (Nat.zero_le k)
  have hV0 : V 0 = ‖thetaTilde theta₀ thetaStar‖ ^ 2 := by
    simp [V, gdLyapunov_def]
  have hVk : V k = ‖thetaTilde
      (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () k) thetaStar‖ ^ 2 := (rfl)
  rw [hVk, hV0] at hle
  exact le_of_sq_le_sq hle (norm_nonneg _)

/-- Theorem 1 (`thm:gd_error_bounded`, `4_gd_adaptive_control.tex:68-74`, `b_appendix.tex`):
Under Assumption 1 (`PlantAssumptions`), Schur stability of `A_m`, the matching condition
`A_m = A_p + B K_*`, bounded reference input `‖r_k‖ ≤ rmax`, `μ > 0`, and `0 < γ < 2`,
the closed-loop adaptive system with normalized gradient descent guarantees uniform boundedness
of parameter error `Θ̃_k` and plant state `x_{pk}`, and asymptotic state-error convergence
`‖e_k‖ → 0` as `k → ∞`. -/
theorem thm_gd_error_bounded
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    {a : p → EuclideanSpace ℝ m} {f : p → EuclideanSpace ℝ n → ℝ} {M : p → NNReal}
    (hAsn : PlantAssumptions Ap B f M)
    (hAm : Am.IsSchurStable) (hMatch : Am = Ap + B * KStar)
    (r : ℕ → EuclideanSpace ℝ m) {rmax mu gamma : ℝ}
    (hr : ∀ k : ℕ, ‖r k‖ ≤ rmax)
    (hmu : 0 < mu) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) :
    let adapt := gdAdaptStep mu gamma
    let thetaStar := thetaParam KStar a
    (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
      ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () k) thetaStar‖ ≤ Bθ) ∧
    (∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ,
      ‖adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ () k‖ ≤ Bx) ∧
    Tendsto (fun k : ℕ ↦ ‖adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ () k‖)
      atTop (𝓝 0) := by
  intro adapt thetaStar
  obtain ⟨hinc, _, hBθ⟩ :=
    pro_gd_Lyapunov ((plantAssumptions_iff Ap B f M).mp hAsn).2.1
      hMatch a f r hmu hgamma0 hgamma2 xp₀ xm₀ theta₀
  set V : ℕ → ℝ :=
    fun k ↦ gdLyapunov thetaStar (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () k)
  set epsNext := adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ ()
  set N := adaptiveNormFactor Ap B a f Am r adapt xp₀ xm₀ theta₀ () mu
  have hc : 0 < gamma * (2 - gamma) := mul_pos hgamma0 (sub_pos.mpr hgamma2)
  have hsum : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, (‖epsNext k‖ ^ 2 / N k) ≤ V 0 / (gamma * (2 - gamma)) := by
    intro K
    have hle : ∑ k ∈ Finset.range K, (‖epsNext k‖ ^ 2 / N k) ≤
        ∑ k ∈ Finset.range K, (V k - V (k + 1)) / (gamma * (2 - gamma)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := (hinc k).1
      exact (le_div_iff₀ hc).mpr (by linarith)
    rw [← Finset.sum_div, Finset.sum_range_sub' V K] at hle
    have hVK : 0 ≤ V K := gdLyapunov_nonneg _ _
    exact hle.trans (div_le_div_of_nonneg_right (by linarith) hc.le)
  have hlim : Tendsto (fun k : ℕ ↦ ‖epsNext k‖ ^ 2 / N k) atTop (𝓝 0) := by
    have hpos : ∀ k : ℕ, 0 ≤ ‖epsNext k‖ ^ 2 / N k := fun k ↦ by
      dsimp only [N]
      rw [adaptiveNormFactor_def]
      exact div_nonneg (sq_nonneg _) (normFactor_pos hmu _).le
    exact (summable_of_sum_range_le hpos hsum).tendsto_atTop_zero
  obtain ⟨hBx, heLim⟩ :=
    closedLoop_bounded_and_tendsto_zero hAsn hAm hMatch r hmu hr adapt xp₀ xm₀ theta₀ () hlim
  exact ⟨hBθ, hBx, heLim⟩

/-- Concrete non-vacuity witness instantiating `thm_gd_error_bounded` with `γ = 1, μ = 1` on a
nontrivial 2-state nonlinear controllable plant with nonzero initial tracking error. -/
theorem gd_adaptive_control_witness :
    let Ap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let KStar : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, -1 / 2]]
    let Am : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 1 / 2]]
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ Real.sin (x.ofLp 0)
    let r : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let adapt := gdAdaptStep (n := Fin 2) (p := Fin 1) (m := Fin 1) 1 1
    let xp₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xm₀ : EuclideanSpace ℝ (Fin 2) := 0
    let theta₀ : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℝ := 0
    (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
      ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ () k)
        (thetaParam KStar a)‖ ≤ Bθ) ∧
    (∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ,
      ‖adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ () k‖ ≤ Bx) ∧
    Tendsto (fun k : ℕ ↦ ‖adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ () k‖)
      atTop (𝓝 0) := by
  intro Ap B KStar Am a f r adapt xp₀ xm₀ theta₀
  obtain ⟨hAsn, hAm, hMatch, hr, _⟩ := concretePlant_assumptions_witness
  exact thm_gd_error_bounded hAsn hAm hMatch r hr one_pos one_pos one_lt_two xp₀ xm₀ theta₀

end GradientDescentStability

end Papers.arxiv_2204_12634

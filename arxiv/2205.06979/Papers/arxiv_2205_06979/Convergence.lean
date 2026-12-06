module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Ma, Jinlong Lei, Peng Yi, Jie Chen,
   "Distributed coordination for seeking the optimal Nash equilibrium of aggregative games",
   arXiv:2205.06979, https://arxiv.org/abs/2205.06979. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06979.Algorithm
public import PaperLib.Optimization.FirstOrder.PolyakRecurrence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stepsize Condition, Weighted Lyapunov Contraction, and Main Convergence Theorem

Formalization of the main theorem of Section III of Ma, Lei, Yi, and Chen,
"Distributed coordination for seeking the optimal Nash equilibrium of aggregative games",
arXiv:2205.06979, under standard Lean axioms.

## Main declarations

- **Stepsize stability coefficients & condition**: `quadCoeffC1`, `quadCoeffC2`, `quadCoeffC3`,
  `StepsizeCondition`, `eulerContract_le_of_stepsizeCondition`.
- **Weighted Lyapunov contraction & convergence**: `weightedErrorNorm`,
  `weightedErrorNorm_nonneg`, `norm_errorVec_succ_le_weighted_tail`, `tendsto_errorVec_zero`,
  and `tendsto_algIterates_optimalNE`.

## Source correspondence

Anchored to `equilibrium0407.tex`, Section III Main Theorem:
- `quadCoeffC1`, `quadCoeffC2`, `quadCoeffC3`, `StepsizeCondition`: repaired `min`/quadratic
  stepsize condition (Eq. (16), `equilibrium0407.tex:732`).
- `norm_errorVec_succ_le_weighted_tail`, `tendsto_errorVec_zero`,
  `tendsto_algIterates_optimalNE`: convergence of `errorVec` to `0` and `algIterates` to
  `optimalNE f g`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2205_06979/Witnesses.lean`:
- Eq. (16) (`equilibrium0407.tex:732`) prints `\max` instead of `\min` and divides by `2 c_1` (zero
  when `L_2 = 0`); `StepsizeCondition` expresses the intended joint `min` / quadratic inequality.
- Main Theorem part (1)'s unweighted 2-norm contraction `‖Δ_{k+1}‖ ≤ (1 - 0.5 γ_k η_k μ_g) ‖Δ_k‖ +
  Θ Γ_{k-1}` fails when `L_2 ‖W - I_N‖` is large; parts (2) and (3) hold via the weighted
  Lyapunov norm `weightedErrorNorm` (`norm_errorVec_succ_le_weighted_tail`) and Polyak's
  diminishing-gain recurrence.
-/

public section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2205_06979

section MainTheorem

/-- Quadratic stability coefficients $c_1, c_2, c_3$ from Section III of the paper. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadCoeffC1 (L_F μ_g L_1 L_2 η₀ : ℝ) : ℝ :=
  η₀ ^ 2 * μ_g * L_2 * (L_F + η₀ * L_1) + 8 * η₀ * L_2 * (L_F + η₀ * L_1) ^ 2

/-- Definitional unfolding of `quadCoeffC1`. -/
theorem quadCoeffC1_def (L_F μ_g L_1 L_2 η₀ : ℝ) :
    quadCoeffC1 L_F μ_g L_1 L_2 η₀ =
      η₀ ^ 2 * μ_g * L_2 * (L_F + η₀ * L_1) + 8 * η₀ * L_2 * (L_F + η₀ * L_1) ^ 2 := rfl

/-- Linear quadratic-stability coefficient $c_2$ from Section III of the paper. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadCoeffC2 {N : ℕ} (L_F μ_g L_1 L_2 : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) (η₀ : ℝ) : ℝ :=
  let ρ := consensusFactor m W
  let wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
  0.5 * η₀ ^ 2 * μ_g * L_2 * wDiff + (1 - ρ) * (L_F + η₀ * L_1) ^ 2 +
    2 * η₀ * L_2 * (L_F + η₀ * L_1) * wDiff + 2 * η₀ * L_2 * (1 - ρ) * (L_F + η₀ * L_1)

/-- Definitional unfolding of `quadCoeffC2`. -/
theorem quadCoeffC2_def {N : ℕ} (L_F μ_g L_1 L_2 : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (m : ℕ) (η₀ : ℝ) :
    quadCoeffC2 L_F μ_g L_1 L_2 W m η₀ =
      let ρ := consensusFactor m W
      let wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
      0.5 * η₀ ^ 2 * μ_g * L_2 * wDiff + (1 - ρ) * (L_F + η₀ * L_1) ^ 2 +
        2 * η₀ * L_2 * (L_F + η₀ * L_1) * wDiff +
        2 * η₀ * L_2 * (1 - ρ) * (L_F + η₀ * L_1) := rfl

/-- Constant quadratic-stability coefficient $c_3 = \frac{1}{8}\mu_g(1-\rho)^2$ from Section III
of the paper. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadCoeffC3 {N : ℕ} (μ_g : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (m : ℕ) : ℝ :=
  0.125 * μ_g * (1 - consensusFactor m W) ^ 2

/-- Definitional unfolding of `quadCoeffC3`. -/
theorem quadCoeffC3_def {N : ℕ} (μ_g : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    quadCoeffC3 μ_g W m = 0.125 * μ_g * (1 - consensusFactor m W) ^ 2 := rfl

/-- Intended `min` stepsize condition for Eq. (16) (`equilibrium0407.tex:732`), replacing `max` by
`min` and expressing the fourth condition as `c_1 γ₀² + c_2 γ₀ < c_3 η₀` to handle both `L_2 > 0`
and `L_2 = 0`. -/
structure StepsizeCondition (N m : ℕ) (L_F μ_g L_1 L_2 γ₀ η₀ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) : Prop where
  gamma0_pos : 0 < γ₀
  lt_inv_L : γ₀ * (L_F + η₀ * L_1) < 1
  lt_thresh2 : γ₀ * (η₀ * μ_g + 2 * (L_F + η₀ * L_1)) < 1 - consensusFactor m W
  lt_thresh3 : γ₀ * (η₀ * μ_g + 4 * L_2 * η₀) < 1 - consensusFactor m W
  lt_quad : quadCoeffC1 L_F μ_g L_1 L_2 η₀ * γ₀ ^ 2 +
      quadCoeffC2 L_F μ_g L_1 L_2 W m η₀ * γ₀ <
    quadCoeffC3 μ_g W m * η₀

private lemma stepsizeGamma_div_stepsizeEta_le {γ₀ η₀ a b : ℝ}
    (hsteps : StepsizeAssumptions γ₀ η₀ a b) (k : ℕ) :
    stepsizeGamma γ₀ a k / stepsizeEta η₀ b k ≤ γ₀ / η₀ := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow_le : ((k : ℝ) + 1) ^ b ≤ ((k : ℝ) + 1) ^ a :=
    Real.rpow_le_rpow_of_exponent_le hk1 hsteps.b_lt_a.le
  have hpa : 0 < ((k : ℝ) + 1) ^ a := Real.rpow_pos_of_pos (by positivity) a
  have hpb : 0 < ((k : ℝ) + 1) ^ b := Real.rpow_pos_of_pos (by positivity) b
  rw [stepsizeGamma_def, stepsizeEta_def]
  have heq : γ₀ / ((k : ℝ) + 1) ^ a / (η₀ / ((k : ℝ) + 1) ^ b) =
      (γ₀ / η₀) * (((k : ℝ) + 1) ^ b / ((k : ℝ) + 1) ^ a) := by
    field_simp [hpa.ne', hpb.ne', hsteps.eta0_pos.ne']
  rw [heq]
  calc (γ₀ / η₀) * (((k : ℝ) + 1) ^ b / ((k : ℝ) + 1) ^ a)
      ≤ (γ₀ / η₀) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpa).mpr hpow_le)
          (div_nonneg hsteps.gamma0_pos.le hsteps.eta0_pos.le)
    _ = γ₀ / η₀ := mul_one _

/-- Under `StepsizeCondition`, the exact forward-Euler factor satisfies
`eulerContract μ_g (L_F + η_k L_1) (γ_k) (η_k) ≤ 1 - (7/8) γ_k η_k μ_g`. -/
theorem eulerContract_le_of_stepsizeCondition {N m : ℕ}
    {L_F μ_g L_1 L_2 γ₀ η₀ a b : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hL_F : 0 ≤ L_F) (hμ : 0 < μ_g) (hL_1 : 0 ≤ L_1) (hL_2 : 0 ≤ L_2)
    (_hρ₀ : 0 ≤ consensusFactor m W) (hρ₁ : consensusFactor m W < 1)
    (hs : StepsizeCondition N m L_F μ_g L_1 L_2 γ₀ η₀ W)
    (hsteps : StepsizeAssumptions γ₀ η₀ a b) (k : ℕ) :
    eulerContract μ_g (L_F + stepsizeEta η₀ b k * L_1) (stepsizeGamma γ₀ a k)
      (stepsizeEta η₀ b k) ≤ 1 - (7 / 8 : ℝ) * stepsizeGamma γ₀ a k *
        stepsizeEta η₀ b k * μ_g := by
  have hγ_pos : 0 < stepsizeGamma γ₀ a k := stepsizeGamma_pos hsteps k
  have hη_pos : 0 < stepsizeEta η₀ b k := stepsizeEta_pos hsteps k
  have hγ_le : stepsizeGamma γ₀ a k ≤ γ₀ := by
    simpa only [stepsizeGamma_zero] using antitone_stepsizeGamma hsteps (Nat.zero_le k)
  have hη_le : stepsizeEta η₀ b k ≤ η₀ := by
    simpa only [stepsizeEta_zero] using antitone_stepsizeEta hsteps (Nat.zero_le k)
  have h1mρ_pos : 0 < 1 - consensusFactor m W := sub_pos.mpr hρ₁
  have h1mρ_le : 1 - consensusFactor m W ≤ 1 := by
    linarith [consensusFactor_nonneg m W]
  have hc1_nn : 0 ≤ quadCoeffC1 L_F μ_g L_1 L_2 η₀ := by
    dsimp only [quadCoeffC1]
    have hL0 : 0 ≤ L_F + η₀ * L_1 := add_nonneg hL_F (mul_nonneg hsteps.eta0_pos.le hL_1)
    have h1 : 0 ≤ η₀ ^ 2 * μ_g * L_2 * (L_F + η₀ * L_1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg η₀) hμ.le) hL_2) hL0
    have h2 : 0 ≤ 8 * η₀ * L_2 * (L_F + η₀ * L_1) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsteps.eta0_pos.le) hL_2) (sq_nonneg _)
    exact add_nonneg h1 h2
  have hwDiff_nn : 0 ≤ ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖ := norm_nonneg _
  have hc2_ge : (1 - consensusFactor m W) * (L_F + η₀ * L_1) ^ 2 ≤
      quadCoeffC2 L_F μ_g L_1 L_2 W m η₀ := by
    dsimp only [quadCoeffC2]
    have hL0 : 0 ≤ L_F + η₀ * L_1 := add_nonneg hL_F (mul_nonneg hsteps.eta0_pos.le hL_1)
    have h1 : 0 ≤ 0.5 * η₀ ^ 2 * μ_g * L_2 * ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg η₀)) hμ.le) hL_2)
        hwDiff_nn
    have h2 : 0 ≤ 2 * η₀ * L_2 * (L_F + η₀ * L_1) *
        ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hsteps.eta0_pos.le) hL_2) hL0)
        hwDiff_nn
    have h3 : 0 ≤ 2 * η₀ * L_2 * (1 - consensusFactor m W) * (L_F + η₀ * L_1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hsteps.eta0_pos.le) hL_2)
        h1mρ_pos.le) hL0
    linarith
  have hc1_sq : 0 ≤ quadCoeffC1 L_F μ_g L_1 L_2 η₀ * γ₀ ^ 2 :=
    mul_nonneg hc1_nn (sq_nonneg γ₀)
  have hprod_lt : (1 - consensusFactor m W) * (L_F + η₀ * L_1) ^ 2 * γ₀ <
      quadCoeffC3 μ_g W m * η₀ := by
    have hle := mul_le_mul_of_nonneg_right hc2_ge hs.gamma0_pos.le
    linarith [hs.lt_quad]
  have hquad0 : γ₀ * (L_F + η₀ * L_1) ^ 2 ≤ 0.125 * (1 - consensusFactor m W) * μ_g * η₀ := by
    dsimp only [quadCoeffC3] at hprod_lt
    have hlt' : (1 - consensusFactor m W) * (γ₀ * (L_F + η₀ * L_1) ^ 2) <
        (1 - consensusFactor m W) * (0.125 * (1 - consensusFactor m W) * μ_g * η₀) := by
      linarith
    exact ((mul_lt_mul_iff_of_pos_left h1mρ_pos).mp hlt').le
  have hquad0_le : γ₀ * (L_F + η₀ * L_1) ^ 2 ≤ 0.25 * μ_g * η₀ := by
    have hpos : 0 ≤ 0.125 * μ_g * η₀ :=
      mul_nonneg (mul_nonneg (by norm_num) hμ.le) hsteps.eta0_pos.le
    have hle1 : 0.125 * (1 - consensusFactor m W) * μ_g * η₀ ≤ 0.125 * μ_g * η₀ := by nlinarith
    linarith [hquad0, hle1, hpos]
  have hratio_le : stepsizeGamma γ₀ a k / stepsizeEta η₀ b k ≤ γ₀ / η₀ :=
    stepsizeGamma_div_stepsizeEta_le hsteps k
  have hquad_k : stepsizeGamma γ₀ a k * (L_F + stepsizeEta η₀ b k * L_1) ^ 2 ≤
      (2 - 2 * (7 / 8 : ℝ)) * (stepsizeEta η₀ b k * μ_g) := by
    have hL_le : L_F + stepsizeEta η₀ b k * L_1 ≤ L_F + η₀ * L_1 := by gcongr
    have hL_nn : 0 ≤ L_F + stepsizeEta η₀ b k * L_1 :=
      add_nonneg hL_F (mul_nonneg hη_pos.le hL_1)
    have hL2_le : (L_F + stepsizeEta η₀ b k * L_1) ^ 2 ≤ (L_F + η₀ * L_1) ^ 2 :=
      pow_le_pow_left₀ hL_nn hL_le 2
    have hdiv0 : (γ₀ / η₀) * (L_F + η₀ * L_1) ^ 2 ≤ 0.25 * μ_g := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hsteps.eta0_pos]
      linarith
    have hdiv_k : (stepsizeGamma γ₀ a k / stepsizeEta η₀ b k) *
        (L_F + stepsizeEta η₀ b k * L_1) ^ 2 ≤ 0.25 * μ_g := by
      calc (stepsizeGamma γ₀ a k / stepsizeEta η₀ b k) * (L_F + stepsizeEta η₀ b k * L_1) ^ 2
          ≤ (γ₀ / η₀) * (L_F + η₀ * L_1) ^ 2 :=
            mul_le_mul hratio_le hL2_le (sq_nonneg _) (div_nonneg hs.gamma0_pos.le
              hsteps.eta0_pos.le)
        _ ≤ 0.25 * μ_g := hdiv0
    have hmul_k := mul_le_mul_of_nonneg_right hdiv_k hη_pos.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hη_pos.ne'] at hmul_k
    linarith
  have hθ_mul : (7 / 8 : ℝ) * stepsizeGamma γ₀ a k * stepsizeEta η₀ b k * μ_g ≤ 1 := by
    have hlt3 : γ₀ * (η₀ * μ_g) < 1 := by
      have h4 : 0 ≤ γ₀ * (4 * L_2 * η₀) :=
        mul_nonneg hs.gamma0_pos.le (mul_nonneg (mul_nonneg (by norm_num) hL_2) hsteps.eta0_pos.le)
      linarith [hs.lt_thresh3]
    have hmul_le : stepsizeGamma γ₀ a k * (stepsizeEta η₀ b k * μ_g) ≤ γ₀ * (η₀ * μ_g) := by
      gcongr
      exact hs.gamma0_pos.le
    linarith
  rw [eulerContract_def]
  simpa only [mul_assoc] using sqrt_euler_le_one_sub hγ_pos.le
    (by simpa [mul_assoc] using hθ_mul) hquad_k

/-- Weighted $\ell^\infty$ Lyapunov norm
`Φ_k = max (Δ_{k,0}) (max (Δ_{k,1} / (A * η_k)) (Δ_{k,2} / (B * η_k)))`
with constant positive weights `A, B > 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedErrorNorm {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m)
    (A B : ℝ) (k : ℕ) : ℝ :=
  let d := errorVec f g W γ η x₀ k
  max (d 0) (max (d 1 / (A * η k)) (d 2 / (B * η k)))

theorem weightedErrorNorm_nonneg {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m)
    (A B : ℝ) (k : ℕ) :
    0 ≤ weightedErrorNorm f g W γ η x₀ A B k :=
  le_trans (errorVec_nonneg f g W γ η x₀ k 0) (le_max_left _ _)

theorem errorVec_zero_le_weightedErrorNorm {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m)
    (A B : ℝ) (k : ℕ) :
    errorVec f g W γ η x₀ k 0 ≤ weightedErrorNorm f g W γ η x₀ A B k :=
  le_max_left _ _

theorem errorVec_one_le_weightedErrorNorm {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m)
    {A B : ℝ} (hA : 0 < A) (k : ℕ) (hη : 0 < η k) :
    errorVec f g W γ η x₀ k 1 ≤ A * η k * weightedErrorNorm f g W γ η x₀ A B k := by
  have hle : errorVec f g W γ η x₀ k 1 / (A * η k) ≤
      weightedErrorNorm f g W γ η x₀ A B k :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact (div_le_iff₀ (mul_pos hA hη)).mp hle |>.trans_eq (mul_comm _ _)

theorem errorVec_two_le_weightedErrorNorm {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m)
    {A B : ℝ} (hB : 0 < B) (k : ℕ) (hη : 0 < η k) :
    errorVec f g W γ η x₀ k 2 ≤ B * η k * weightedErrorNorm f g W γ η x₀ A B k := by
  have hle : errorVec f g W γ η x₀ k 2 / (B * η k) ≤
      weightedErrorNorm f g W γ η x₀ A B k :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact (div_le_iff₀ (mul_pos hB hη)).mp hle |>.trans_eq (mul_comm _ _)

private lemma eta_div_succ_le (η₀ b : ℝ) (hη₀ : 0 < η₀) (_hb₀ : 0 < b) (hb₁ : b < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    stepsizeEta η₀ b k / stepsizeEta η₀ b (k + 1) ≤ (1 + 1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hpow1 : 0 < ((k : ℝ) + 1) ^ b := Real.rpow_pos_of_pos hk1_pos b
  have hpow2 : 0 < ((k : ℝ) + 2) ^ b := Real.rpow_pos_of_pos hk2_pos b
  have hdiv_eq : stepsizeEta η₀ b k / stepsizeEta η₀ b (k + 1) =
      (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ b := by
    rw [stepsizeEta_def, stepsizeEta_def, Nat.cast_add, Nat.cast_one,
      Real.div_rpow hk2_pos.le hk1_pos.le]
    have hadd : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hadd]
    field_simp [hpow1.ne', hpow2.ne', hη₀.ne']
  have hbase_ge : 1 ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := (one_le_div hk1_pos).mpr (by linarith)
  have hrpow_le : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ b ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) :=
    Real.rpow_le_self_of_one_le hbase_ge hb₁.le
  have hfrac_le : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ 1 + 1 / (k : ℝ) := by
    rw [show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne']]
    rw [div_le_div_iff₀ hk1_pos hk_pos]
    nlinarith
  exact hdiv_eq.symm ▸ hrpow_le.trans hfrac_le

private lemma driftGamma_stepsizeEta_le {η₀ b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (hη₀ : 0 < η₀) {k : ℕ} (hk : 1 ≤ k) :
    driftGamma (stepsizeEta η₀ b) k ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hpowk : 0 < (k : ℝ) ^ b := Real.rpow_pos_of_pos hk_pos b
  have hpowk1 : 0 < ((k : ℝ) + 1) ^ b := Real.rpow_pos_of_pos hk1_pos b
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hratio : stepsizeEta η₀ b (k - 1) / stepsizeEta η₀ b k = (1 + 1 / (k : ℝ)) ^ b := by
    rw [stepsizeEta_def, stepsizeEta_def]
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsub
    rw [hcast, show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne'],
      Real.div_rpow hk1_pos.le hk_pos.le]
    field_simp [hpowk.ne', hpowk1.ne', hη₀.ne']
  have hbase_ge : 1 ≤ 1 + 1 / (k : ℝ) := by linarith [div_nonneg zero_le_one hk_pos.le]
  have hge_one : 1 ≤ (1 + 1 / (k : ℝ)) ^ b := Real.one_le_rpow hbase_ge hb₀.le
  have hle_base : (1 + 1 / (k : ℝ)) ^ b ≤ 1 + 1 / (k : ℝ) :=
    Real.rpow_le_self_of_one_le hbase_ge hb₁.le
  rw [driftGamma_def, hratio, abs_of_nonpos (by linarith), neg_sub]
  linarith

private lemma weighted_row0_step_le {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L_F μ_g L_1 L_2 γ₀ η₀ a b A B D_bias L₀ C : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hm : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2)
    (hsteps : StepsizeAssumptions γ₀ η₀ a b) (x₀ : ProfileSpace N m)
    (hA_pos : 0 < A) (hB_pos : 0 < B)
    (hL₀ : L₀ = L_F + η₀ * L_1)
    (hA_def : A = 0.2 * μ_g / (L₀ + 1))
    (hD_row0 : C / μ_g ≤ D_bias)
    {k : ℕ}
    (hetaB : stepsizeEta η₀ b k * B ≤ 0.2 * μ_g)
    (hgeta_lt : stepsizeGamma γ₀ a k * stepsizeEta η₀ b k * μ_g ≤ 0.5)
    (heuler_k : eulerContract μ_g (L_F + stepsizeEta η₀ b k * L_1)
      (stepsizeGamma γ₀ a k) (stepsizeEta η₀ b k) ≤
      1 - 0.875 * stepsizeGamma γ₀ a k * stepsizeEta η₀ b k * μ_g)
    (hi0 : errorVec f g W (stepsizeGamma γ₀ a) (stepsizeEta η₀ b) x₀ (k + 1) 0 ≤
      (gainHSharp L_F μ_g L_1 L_2 W m (stepsizeGamma γ₀ a k) (stepsizeEta η₀ b k) *ᵥ
        errorVec f g W (stepsizeGamma γ₀ a) (stepsizeEta η₀ b) x₀ k +
        ![max (eulerContract μ_g (L_F + stepsizeEta η₀ b k * L_1)
              (stepsizeGamma γ₀ a k) (stepsizeEta η₀ b k)) 1 *
            ((C / μ_g) * driftGamma (stepsizeEta η₀ b) k),
          (2 * stepsizeGamma γ₀ a k * C * (L_F + stepsizeEta η₀ b k * L_1) / μ_g) *
            driftGamma (stepsizeEta η₀ b) k,
          (4 * L_2 * stepsizeGamma γ₀ a k * C * (L_F + stepsizeEta η₀ b k * L_1) / μ_g) *
            driftGamma (stepsizeEta η₀ b) k]) 0) :
    let γ := stepsizeGamma γ₀ a
    let η := stepsizeEta η₀ b
    let Φk := weightedErrorNorm f g W γ η x₀ A B k
    errorVec f g W γ η x₀ (k + 1) 0 ≤
      (1 - 0.4 * γ k * η k * μ_g) * Φk + D_bias * driftGamma η k := by
  intro γ η Φk
  have hγ_pos : 0 < γ k := stepsizeGamma_pos hsteps k
  have hη_pos : 0 < η k := stepsizeEta_pos hsteps k
  have hη_le : η k ≤ η₀ := by
    simpa only [stepsizeEta_zero] using antitone_stepsizeEta hsteps (Nat.zero_le k)
  have hL₀_pos : 0 < L₀ + 1 := by
    have hnn : 0 ≤ L₀ := by
      rw [hL₀]; exact add_nonneg hm.L_F_nonneg (mul_nonneg hsteps.eta0_pos.le hg.L_1_nonneg)
    linarith
  have hLk_le : L_F + η k * L_1 ≤ L₀ := by
    rw [hL₀]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hη_le hg.L_1_nonneg)
  have hLk_nn : 0 ≤ L_F + η k * L_1 := add_nonneg hm.L_F_nonneg (mul_nonneg hη_pos.le hg.L_1_nonneg)
  have hΦk_nn : 0 ≤ Φk := weightedErrorNorm_nonneg _ _ _ _ _ _ _ _ _
  have hd0 : errorVec f g W γ η x₀ k 0 ≤ Φk := errorVec_zero_le_weightedErrorNorm _ _ _ _ _ _ _ _ _
  have hd1 : errorVec f g W γ η x₀ k 1 ≤ A * η k * Φk :=
    errorVec_one_le_weightedErrorNorm _ _ _ _ _ _ hA_pos k hη_pos
  have hd2 : errorVec f g W γ η x₀ k 2 ≤ B * η k * Φk :=
    errorVec_two_le_weightedErrorNorm _ _ _ _ _ _ hB_pos k hη_pos
  have hmax1 : max (eulerContract μ_g (L_F + η k * L_1) (γ k) (η k)) 1 = 1 :=
    max_eq_right (heuler_k.trans (by
      have : 0 ≤ 0.875 * γ k * η k * μ_g :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ_pos.le) hη_pos.le) hg.mu_g_pos.le
      linarith))
  have hi0_eq : (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ
        errorVec f g W γ η x₀ k +
        ![max (eulerContract μ_g (L_F + η k * L_1) (γ k) (η k)) 1 * ((C / μ_g) * driftGamma η k),
          (2 * γ k * C * (L_F + η k * L_1) / μ_g) * driftGamma η k,
          (4 * L_2 * γ k * C * (L_F + η k * L_1) / μ_g) * driftGamma η k]) 0 =
      eulerContract μ_g (L_F + η k * L_1) (γ k) (η k) * errorVec f g W γ η x₀ k 0 +
        γ k * (L_F + η k * L_1) * errorVec f g W γ η x₀ k 1 +
        γ k * η k * errorVec f g W γ η x₀ k 2 +
        (C / μ_g) * driftGamma η k := by
    simp [gainHSharp_def, dotProduct, Fin.sum_univ_three, hmax1]
  rw [hi0_eq] at hi0
  have hc1 : eulerContract μ_g (L_F + η k * L_1) (γ k) (η k) * errorVec f g W γ η x₀ k 0 ≤
      (1 - 0.875 * γ k * η k * μ_g) * Φk :=
    mul_le_mul heuler_k hd0 (errorVec_nonneg _ _ _ _ _ _ _ 0) (by linarith [hgeta_lt])
  have hc2 : γ k * (L_F + η k * L_1) * errorVec f g W γ η x₀ k 1 ≤
      (γ k * η k * (L₀ * A)) * Φk := by
    have h1 : γ k * (L_F + η k * L_1) * errorVec f g W γ η x₀ k 1 ≤
        γ k * L₀ * (A * η k * Φk) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLk_le hγ_pos.le) hd1
        (errorVec_nonneg _ _ _ _ _ _ _ 1) (mul_nonneg hγ_pos.le (hLk_nn.trans hLk_le))
    linarith [h1]
  have hc3 : γ k * η k * errorVec f g W γ η x₀ k 2 ≤ (γ k * η k * (η k * B)) * Φk := by
    have h1 : γ k * η k * errorVec f g W γ η x₀ k 2 ≤ γ k * η k * (B * η k * Φk) :=
      mul_le_mul_of_nonneg_left hd2 (mul_nonneg hγ_pos.le hη_pos.le)
    linarith [h1]
  have hLA : L₀ * A ≤ 0.2 * μ_g := by
    have hL0_nn : 0 ≤ L₀ := hLk_nn.trans hLk_le
    have hdiv_le : L₀ / (L₀ + 1) ≤ 1 := (div_le_one hL₀_pos).mpr (by linarith)
    rw [hA_def]
    calc L₀ * (0.2 * μ_g / (L₀ + 1)) = (0.2 * μ_g) * (L₀ / (L₀ + 1)) := by ring
      _ ≤ (0.2 * μ_g) * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (by norm_num) hg.mu_g_pos.le)
      _ = 0.2 * μ_g := mul_one _
  have hsum_coeff :
      (1 - 0.875 * γ k * η k * μ_g) + γ k * η k * (L₀ * A) + γ k * η k * (η k * B) ≤
        1 - 0.4 * γ k * η k * μ_g := by
    have hgeta_nn : 0 ≤ γ k * η k := mul_nonneg hγ_pos.le hη_pos.le
    have hLA_mul : γ k * η k * (L₀ * A) ≤ γ k * η k * (0.2 * μ_g) :=
      mul_le_mul_of_nonneg_left hLA hgeta_nn
    have hηB_mul : γ k * η k * (η k * B) ≤ γ k * η k * (0.2 * μ_g) :=
      mul_le_mul_of_nonneg_left hetaB hgeta_nn
    have hge_nn : 0 ≤ γ k * η k * μ_g := mul_nonneg hgeta_nn hg.mu_g_pos.le
    calc (1 - 0.875 * γ k * η k * μ_g) + γ k * η k * (L₀ * A) + γ k * η k * (η k * B)
        ≤ (1 - 0.875 * γ k * η k * μ_g) + γ k * η k * (0.2 * μ_g) + γ k * η k * (0.2 * μ_g) :=
          add_le_add (add_le_add le_rfl hLA_mul) hηB_mul
      _ = 1 - 0.475 * (γ k * η k * μ_g) := by ring
      _ ≤ 1 - 0.4 * (γ k * η k * μ_g) := by linarith [hge_nn]
      _ = 1 - 0.4 * γ k * η k * μ_g := by ring
  have hb0 : (C / μ_g) * driftGamma η k ≤ D_bias * driftGamma η k :=
    mul_le_mul_of_nonneg_right hD_row0 (driftGamma_nonneg _ _)
  have hi0_sum : errorVec f g W γ η x₀ (k + 1) 0 ≤
      ((1 - 0.875 * γ k * η k * μ_g) + γ k * η k * (L₀ * A) + γ k * η k * (η k * B)) * Φk +
        (C / μ_g) * driftGamma η k := by
    have hcomb := add_le_add (add_le_add hc1 hc2) hc3
    have hcomb2 := add_le_add hcomb (le_refl ((C / μ_g) * driftGamma η k))
    have hrew : ((1 - 0.875 * γ k * η k * μ_g) * Φk + γ k * η k * (L₀ * A) * Φk +
          γ k * η k * (η k * B) * Φk) + (C / μ_g) * driftGamma η k =
        ((1 - 0.875 * γ k * η k * μ_g) + γ k * η k * (L₀ * A) + γ k * η k * (η k * B)) * Φk +
          (C / μ_g) * driftGamma η k := by ring
    exact hi0.trans (hcomb2.trans_eq hrew)
  exact hi0_sum.trans (add_le_add (mul_le_mul_of_nonneg_right hsum_coeff hΦk_nn) hb0)

private lemma weighted_row1_step_le {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L_F μ_g L_1 L_2 γ₀ η₀ a b A B D_bias L₀ C : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hm : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2)
    (hsteps : StepsizeAssumptions γ₀ η₀ a b)
    (x₀ : ProfileSpace N m)
    (hA_pos : 0 < A) (hB_pos : 0 < B) (hC_pos : 0 < C)
    (hL₀ : L₀ = L_F + η₀ * L_1)
    {k₀ : ℕ} (hk₀_pos : 1 ≤ k₀)
    (hD_row1 : 2 * (1 + 1 / (k₀ : ℝ)) * γ₀ * C * L₀ / (A * η₀ * μ_g) ≤ D_bias)
    {k : ℕ} (hk : k₀ ≤ k)
    (hrow2_cond : 2 * (stepsizeGamma γ₀ a k / stepsizeEta η₀ b k) * (L₀ / A) +
      stepsizeGamma γ₀ a k * L₀ + stepsizeGamma γ₀ a k * stepsizeEta η₀ b k * (B / A) ≤
      (1 - consensusFactor m W) / 2)
    (hinvk : (1 + 1 / (k : ℝ)) * ((1 + consensusFactor m W) / 2) ≤
      (3 + consensusFactor m W) / 4)
    (h3rho : (3 + consensusFactor m W) / 4 ≤
      1 - 0.4 * stepsizeGamma γ₀ a k * stepsizeEta η₀ b k * μ_g)
    (hi1 : errorVec f g W (stepsizeGamma γ₀ a) (stepsizeEta η₀ b) x₀ (k + 1) 1 ≤
      (gainHSharp L_F μ_g L_1 L_2 W m (stepsizeGamma γ₀ a k) (stepsizeEta η₀ b k) *ᵥ
        errorVec f g W (stepsizeGamma γ₀ a) (stepsizeEta η₀ b) x₀ k +
        ![max (eulerContract μ_g (L_F + stepsizeEta η₀ b k * L_1)
              (stepsizeGamma γ₀ a k) (stepsizeEta η₀ b k)) 1 *
            ((C / μ_g) * driftGamma (stepsizeEta η₀ b) k),
          (2 * stepsizeGamma γ₀ a k * C * (L_F + stepsizeEta η₀ b k * L_1) / μ_g) *
            driftGamma (stepsizeEta η₀ b) k,
          (4 * L_2 * stepsizeGamma γ₀ a k * C * (L_F + stepsizeEta η₀ b k * L_1) / μ_g) *
            driftGamma (stepsizeEta η₀ b) k]) 1) :
    let γ := stepsizeGamma γ₀ a
    let η := stepsizeEta η₀ b
    let Φk := weightedErrorNorm f g W γ η x₀ A B k
    errorVec f g W γ η x₀ (k + 1) 1 / (A * η (k + 1)) ≤
      (1 - 0.4 * γ k * η k * μ_g) * Φk + D_bias * driftGamma η k := by
  intro γ η Φk
  let ρ := consensusFactor m W
  have hρ₀ : 0 ≤ ρ := consensusFactor_nonneg m W
  have hk1 : 1 ≤ k := hk₀_pos.trans hk
  have hγ_pos : 0 < γ k := stepsizeGamma_pos hsteps k
  have hη_pos : ∀ j, 0 < η j := stepsizeEta_pos hsteps
  have hη_le : η k ≤ η₀ := by
    simpa only [stepsizeEta_zero] using antitone_stepsizeEta hsteps (Nat.zero_le k)
  have hLk_le : L_F + η k * L_1 ≤ L₀ := by
    rw [hL₀]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hη_le hg.L_1_nonneg)
  have hLk_nn : 0 ≤ L_F + η k * L_1 :=
    add_nonneg hm.L_F_nonneg (mul_nonneg (hη_pos k).le hg.L_1_nonneg)
  have hL0_nn : 0 ≤ L₀ := hLk_nn.trans hLk_le
  have hΦk_nn : 0 ≤ Φk := weightedErrorNorm_nonneg _ _ _ _ _ _ _ _ _
  have hd0 : errorVec f g W γ η x₀ k 0 ≤ Φk := errorVec_zero_le_weightedErrorNorm _ _ _ _ _ _ _ _ _
  have hd1 : errorVec f g W γ η x₀ k 1 ≤ A * η k * Φk :=
    errorVec_one_le_weightedErrorNorm _ _ _ _ _ _ hA_pos k (hη_pos k)
  have hd2 : errorVec f g W γ η x₀ k 2 ≤ B * η k * Φk :=
    errorVec_two_le_weightedErrorNorm _ _ _ _ _ _ hB_pos k (hη_pos k)
  have hi1_eq : (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ
        errorVec f g W γ η x₀ k +
        ![max (eulerContract μ_g (L_F + η k * L_1) (γ k) (η k)) 1 * ((C / μ_g) * driftGamma η k),
          (2 * γ k * C * (L_F + η k * L_1) / μ_g) * driftGamma η k,
          (4 * L_2 * γ k * C * (L_F + η k * L_1) / μ_g) * driftGamma η k]) 1 =
      2 * γ k * (L_F + η k * L_1) * errorVec f g W γ η x₀ k 0 +
        (ρ + γ k * (L_F + η k * L_1)) * errorVec f g W γ η x₀ k 1 +
        γ k * η k * errorVec f g W γ η x₀ k 2 +
        (2 * γ k * C * (L_F + η k * L_1) / μ_g) * driftGamma η k := by
    simp [gainHSharp_def, dotProduct, Fin.sum_univ_three, ρ]
  rw [hi1_eq] at hi1
  have hAηk : 0 < A * η k := mul_pos hA_pos (hη_pos k)
  have hdiv1 : errorVec f g W γ η x₀ (k + 1) 1 / (A * η k) ≤
      ((1 + ρ) / 2) * Φk + (2 * γ k * C * L₀ / (A * η k * μ_g)) * driftGamma η k := by
    have hterm0 : 2 * γ k * (L_F + η k * L_1) * errorVec f g W γ η x₀ k 0 ≤
        (2 * γ k * L₀) * Φk :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLk_le (mul_nonneg zero_le_two hγ_pos.le))
        hd0 (errorVec_nonneg _ _ _ _ _ _ _ 0)
        (mul_nonneg (mul_nonneg zero_le_two hγ_pos.le) hL0_nn)
    have hterm1 : (ρ + γ k * (L_F + η k * L_1)) * errorVec f g W γ η x₀ k 1 ≤
        ((ρ + γ k * L₀) * (A * η k)) * Φk := by
      have h1 : (ρ + γ k * (L_F + η k * L_1)) * errorVec f g W γ η x₀ k 1 ≤
          (ρ + γ k * L₀) * (A * η k * Φk) :=
        mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLk_le hγ_pos.le))
          hd1 (errorVec_nonneg _ _ _ _ _ _ _ 1)
          (add_nonneg hρ₀ (mul_nonneg hγ_pos.le hL0_nn))
      linarith [h1]
    have hterm2 : γ k * η k * errorVec f g W γ η x₀ k 2 ≤ (γ k * η k * (B * η k)) * Φk := by
      have h1 : γ k * η k * errorVec f g W γ η x₀ k 2 ≤ γ k * η k * (B * η k * Φk) :=
        mul_le_mul_of_nonneg_left hd2 (mul_nonneg hγ_pos.le (hη_pos k).le)
      linarith [h1]
    have hbias1 : 2 * γ k * C * (L_F + η k * L_1) / μ_g * driftGamma η k ≤
        (2 * γ k * C * L₀ / μ_g) * driftGamma η k := by
      have h1 : 2 * γ k * C * (L_F + η k * L_1) / μ_g ≤ 2 * γ k * C * L₀ / μ_g :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLk_le
            (mul_nonneg (mul_nonneg zero_le_two hγ_pos.le) hC_pos.le))
          hg.mu_g_pos.le
      exact mul_le_mul_of_nonneg_right h1 (driftGamma_nonneg _ _)
    have hnum : errorVec f g W γ η x₀ (k + 1) 1 ≤
        (((ρ + 2 * (γ k / η k) * (L₀ / A) + γ k * L₀ + γ k * η k * (B / A)) * Φk) +
          (2 * γ k * C * L₀ / (A * η k * μ_g)) * driftGamma η k) * (A * η k) := by
      have halg : (A * η k) * (ρ + 2 * (γ k / η k) * (L₀ / A) + γ k * L₀ +
            γ k * η k * (B / A)) =
          2 * γ k * L₀ + (ρ + γ k * L₀) * (A * η k) + γ k * η k * (B * η k) := by
        field_simp [hA_pos.ne', (hη_pos k).ne']; ring
      have hbalg : (A * η k) * (2 * γ k * C * L₀ / (A * η k * μ_g)) =
          2 * γ k * C * L₀ / μ_g := by
        field_simp [hA_pos.ne', (hη_pos k).ne', hg.mu_g_pos.ne']
      rw [mul_comm _ (A * η k), mul_add, ← mul_assoc (A * η k) _ Φk, halg,
        ← mul_assoc (A * η k) _ (driftGamma η k), hbalg]
      have hcomb := add_le_add (add_le_add (add_le_add hterm0 hterm1) hterm2) hbias1
      have hrew : (2 * γ k * L₀ * Φk + (ρ + γ k * L₀) * (A * η k) * Φk +
            γ k * η k * (B * η k) * Φk) + (2 * γ k * C * L₀ / μ_g) * driftGamma η k =
          (2 * γ k * L₀ + (ρ + γ k * L₀) * (A * η k) + γ k * η k * (B * η k)) * Φk +
            2 * γ k * C * L₀ / μ_g * driftGamma η k := by ring
      exact hi1.trans (hcomb.trans_eq hrew)
    have hdiv' := (div_le_iff₀ hAηk).mpr hnum
    have hcoeff_le : ρ + 2 * (γ k / η k) * (L₀ / A) + γ k * L₀ + γ k * η k * (B / A) ≤
        (1 + ρ) / 2 := by
      have h2 := hrow2_cond
      dsimp only [γ, η, ρ] at h2 ⊢
      linarith
    calc errorVec f g W γ η x₀ (k + 1) 1 / (A * η k)
        ≤ (ρ + 2 * (γ k / η k) * (L₀ / A) + γ k * L₀ + γ k * η k * (B / A)) * Φk +
            (2 * γ k * C * L₀ / (A * η k * μ_g)) * driftGamma η k := hdiv'
      _ ≤ ((1 + ρ) / 2) * Φk +
            (2 * γ k * C * L₀ / (A * η k * μ_g)) * driftGamma η k :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff_le hΦk_nn) le_rfl
  have hη_ratio : η k / η (k + 1) ≤ 1 + 1 / (k : ℝ) :=
    eta_div_succ_le η₀ b hsteps.eta0_pos hsteps.b_pos hsteps.b_lt_one k hk1
  have hη_ratio_k0 : η k / η (k + 1) ≤ 1 + 1 / (k₀ : ℝ) := by
    have hk_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk0_pos_r : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀_pos
    have hinv : 1 / (k : ℝ) ≤ 1 / (k₀ : ℝ) := one_div_le_one_div_of_le hk0_pos_r hk_le
    linarith
  have hη_ratio_nn : 0 ≤ η k / η (k + 1) := div_nonneg (hη_pos k).le (hη_pos (k + 1)).le
  have hge_rat : γ k / η k ≤ γ₀ / η₀ := stepsizeGamma_div_stepsizeEta_le hsteps k
  have hmul_ratio : errorVec f g W γ η x₀ (k + 1) 1 / (A * η (k + 1)) =
      (η k / η (k + 1)) * (errorVec f g W γ η x₀ (k + 1) 1 / (A * η k)) := by
    field_simp [hA_pos.ne', (hη_pos k).ne', (hη_pos (k + 1)).ne']
  have hmult_step : (η k / η (k + 1)) * ((1 + ρ) / 2) ≤ 1 - 0.4 * γ k * η k * μ_g := by
    calc (η k / η (k + 1)) * ((1 + ρ) / 2)
        ≤ (1 + 1 / (k : ℝ)) * ((1 + ρ) / 2) :=
          mul_le_mul_of_nonneg_right hη_ratio (by linarith [hρ₀])
      _ ≤ (3 + ρ) / 4 := hinvk
      _ ≤ 1 - 0.4 * γ k * η k * μ_g := h3rho
  have hbias_step : (η k / η (k + 1)) * (2 * γ k * C * L₀ / (A * η k * μ_g)) ≤ D_bias := by
    have hrew : (η k / η (k + 1)) * (2 * γ k * C * L₀ / (A * η k * μ_g)) =
        (η k / η (k + 1)) * (2 * (γ k / η k) * C * L₀ / (A * μ_g)) := by
      field_simp [hA_pos.ne', (hη_pos k).ne', (hη_pos (k + 1)).ne', hg.mu_g_pos.ne']
    have hpos_rhs : 2 * (γ k / η k) * C * L₀ / (A * μ_g) ≤
        2 * (γ₀ / η₀) * C * L₀ / (A * μ_g) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hge_rat zero_le_two) hC_pos.le) hL0_nn)
        (mul_nonneg hA_pos.le hg.mu_g_pos.le)
    have hnn_rhs : 0 ≤ 2 * (γ k / η k) * C * L₀ / (A * μ_g) :=
      div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
          (div_nonneg hγ_pos.le (hη_pos k).le)) hC_pos.le) hL0_nn)
        (mul_nonneg hA_pos.le hg.mu_g_pos.le)
    have hnn_k0 : 0 ≤ 1 + 1 / (k₀ : ℝ) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg k₀))
    have h1 : (η k / η (k + 1)) * (2 * (γ k / η k) * C * L₀ / (A * μ_g)) ≤
        (1 + 1 / (k₀ : ℝ)) * (2 * (γ₀ / η₀) * C * L₀ / (A * μ_g)) :=
      mul_le_mul hη_ratio_k0 hpos_rhs hnn_rhs hnn_k0
    have h2 : (1 + 1 / (k₀ : ℝ)) * (2 * (γ₀ / η₀) * C * L₀ / (A * μ_g)) =
        2 * (1 + 1 / (k₀ : ℝ)) * γ₀ * C * L₀ / (A * η₀ * μ_g) := by
      field_simp [hA_pos.ne', hsteps.eta0_pos.ne', hg.mu_g_pos.ne']
    exact (hrew.le.trans (h1.trans_eq h2)).trans hD_row1
  calc errorVec f g W γ η x₀ (k + 1) 1 / (A * η (k + 1))
      = (η k / η (k + 1)) * (errorVec f g W γ η x₀ (k + 1) 1 / (A * η k)) := hmul_ratio
    _ ≤ (η k / η (k + 1)) * (((1 + ρ) / 2) * Φk +
          (2 * γ k * C * L₀ / (A * η k * μ_g)) * driftGamma η k) :=
        mul_le_mul_of_nonneg_left hdiv1 hη_ratio_nn
    _ = ((η k / η (k + 1)) * ((1 + ρ) / 2)) * Φk +
          ((η k / η (k + 1)) * (2 * γ k * C * L₀ / (A * η k * μ_g))) * driftGamma η k := by ring
    _ ≤ (1 - 0.4 * γ k * η k * μ_g) * Φk + D_bias * driftGamma η k :=
        add_le_add (mul_le_mul_of_nonneg_right hmult_step hΦk_nn)
          (mul_le_mul_of_nonneg_right hbias_step (driftGamma_nonneg _ _))

private lemma weighted_row2_step_le {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L_F μ_g L_1 L_2 γ₀ η₀ a b A B D_bias L₀ C : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hm : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2)
    (hW : GraphAssumptions N m W) (hsteps : StepsizeAssumptions γ₀ η₀ a b)
    (x₀ : ProfileSpace N m)
    (hA_pos : 0 < A) (hB_pos : 0 < B) (hC_pos : 0 < C)
    (hL₀ : L₀ = L_F + η₀ * L_1)
    (hB_def : B = 4 * (L_2 * ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖ + 1) * A /
      (1 - consensusFactor m W))
    {k₀ : ℕ} (hk₀_pos : 1 ≤ k₀)
    (hD_row2 : 4 * (1 + 1 / (k₀ : ℝ)) * L_2 * γ₀ * C * L₀ / (B * η₀ * μ_g) ≤ D_bias)
    {k : ℕ} (hk : k₀ ≤ k)
    (hrow3_cond : 4 * L_2 * (stepsizeGamma γ₀ a k / stepsizeEta η₀ b k) * (L₀ / B) +
      2 * L_2 * stepsizeGamma γ₀ a k * L₀ * (A / B) +
      2 * L_2 * stepsizeGamma γ₀ a k * stepsizeEta η₀ b k ≤ (1 - consensusFactor m W) / 4)
    (hinvk : (1 + 1 / (k : ℝ)) * ((1 + consensusFactor m W) / 2) ≤
      (3 + consensusFactor m W) / 4)
    (h3rho : (3 + consensusFactor m W) / 4 ≤
      1 - 0.4 * stepsizeGamma γ₀ a k * stepsizeEta η₀ b k * μ_g)
    (hi2 : errorVec f g W (stepsizeGamma γ₀ a) (stepsizeEta η₀ b) x₀ (k + 1) 2 ≤
      (gainHSharp L_F μ_g L_1 L_2 W m (stepsizeGamma γ₀ a k) (stepsizeEta η₀ b k) *ᵥ
        errorVec f g W (stepsizeGamma γ₀ a) (stepsizeEta η₀ b) x₀ k +
        ![max (eulerContract μ_g (L_F + stepsizeEta η₀ b k * L_1)
              (stepsizeGamma γ₀ a k) (stepsizeEta η₀ b k)) 1 *
            ((C / μ_g) * driftGamma (stepsizeEta η₀ b) k),
          (2 * stepsizeGamma γ₀ a k * C * (L_F + stepsizeEta η₀ b k * L_1) / μ_g) *
            driftGamma (stepsizeEta η₀ b) k,
          (4 * L_2 * stepsizeGamma γ₀ a k * C * (L_F + stepsizeEta η₀ b k * L_1) / μ_g) *
            driftGamma (stepsizeEta η₀ b) k]) 2) :
    let γ := stepsizeGamma γ₀ a
    let η := stepsizeEta η₀ b
    let Φk := weightedErrorNorm f g W γ η x₀ A B k
    errorVec f g W γ η x₀ (k + 1) 2 / (B * η (k + 1)) ≤
      (1 - 0.4 * γ k * η k * μ_g) * Φk + D_bias * driftGamma η k := by
  intro γ η Φk
  let ρ := consensusFactor m W
  let wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
  have hρ₀ : 0 ≤ ρ := consensusFactor_nonneg m W
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hW.consensusFactor_lt_one
  have hwDiff_nn : 0 ≤ wDiff := norm_nonneg _
  have hk1 : 1 ≤ k := hk₀_pos.trans hk
  have hγ_pos : 0 < γ k := stepsizeGamma_pos hsteps k
  have hη_pos : ∀ j, 0 < η j := stepsizeEta_pos hsteps
  have hη_le : η k ≤ η₀ := by
    simpa only [stepsizeEta_zero] using antitone_stepsizeEta hsteps (Nat.zero_le k)
  have hLk_le : L_F + η k * L_1 ≤ L₀ := by
    rw [hL₀]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hη_le hg.L_1_nonneg)
  have hLk_nn : 0 ≤ L_F + η k * L_1 :=
    add_nonneg hm.L_F_nonneg (mul_nonneg (hη_pos k).le hg.L_1_nonneg)
  have hL0_nn : 0 ≤ L₀ := hLk_nn.trans hLk_le
  have hΦk_nn : 0 ≤ Φk := weightedErrorNorm_nonneg _ _ _ _ _ _ _ _ _
  have hd0 : errorVec f g W γ η x₀ k 0 ≤ Φk := errorVec_zero_le_weightedErrorNorm _ _ _ _ _ _ _ _ _
  have hd1 : errorVec f g W γ η x₀ k 1 ≤ A * η k * Φk :=
    errorVec_one_le_weightedErrorNorm _ _ _ _ _ _ hA_pos k (hη_pos k)
  have hd2 : errorVec f g W γ η x₀ k 2 ≤ B * η k * Φk :=
    errorVec_two_le_weightedErrorNorm _ _ _ _ _ _ hB_pos k (hη_pos k)
  have hi2_eq : (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ
        errorVec f g W γ η x₀ k +
        ![max (eulerContract μ_g (L_F + η k * L_1) (γ k) (η k)) 1 * ((C / μ_g) * driftGamma η k),
          (2 * γ k * C * (L_F + η k * L_1) / μ_g) * driftGamma η k,
          (4 * L_2 * γ k * C * (L_F + η k * L_1) / μ_g) * driftGamma η k]) 2 =
      4 * L_2 * γ k * (L_F + η k * L_1) * errorVec f g W γ η x₀ k 0 +
        (L_2 * wDiff + 2 * L_2 * γ k * (L_F + η k * L_1)) * errorVec f g W γ η x₀ k 1 +
        (ρ + 2 * L_2 * γ k * η k) * errorVec f g W γ η x₀ k 2 +
        (4 * L_2 * γ k * C * (L_F + η k * L_1) / μ_g) * driftGamma η k := by
    simp [gainHSharp_def, dotProduct, Fin.sum_univ_three, ρ, wDiff]
  rw [hi2_eq] at hi2
  have hBηk : 0 < B * η k := mul_pos hB_pos (hη_pos k)
  have hLwA_B : L_2 * wDiff * (A / B) ≤ (1 - ρ) / 4 := by
    have hrew : L_2 * wDiff * (A / B) =
        (L_2 * wDiff) / (4 * (L_2 * wDiff + 1)) * (1 - ρ) := by
      rw [hB_def]; dsimp only [ρ, wDiff]; field_simp [h1mρ.ne', hA_pos.ne']
    have hfrac : (L_2 * wDiff) / (4 * (L_2 * wDiff + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith [mul_nonneg hg.L_2_nonneg hwDiff_nn]) (by norm_num)]
      linarith [mul_nonneg hg.L_2_nonneg hwDiff_nn]
    have := mul_le_mul_of_nonneg_right hfrac h1mρ.le
    linarith
  have hdiv2 : errorVec f g W γ η x₀ (k + 1) 2 / (B * η k) ≤
      ((1 + ρ) / 2) * Φk + (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g)) * driftGamma η k := by
    have hterm0 : 4 * L_2 * γ k * (L_F + η k * L_1) * errorVec f g W γ η x₀ k 0 ≤
        (4 * L_2 * γ k * L₀) * Φk :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hLk_le
          (mul_nonneg (mul_nonneg (by norm_num) hg.L_2_nonneg) hγ_pos.le))
        hd0 (errorVec_nonneg _ _ _ _ _ _ _ 0)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg.L_2_nonneg) hγ_pos.le) hL0_nn)
    have hterm1 : (L_2 * wDiff + 2 * L_2 * γ k * (L_F + η k * L_1)) *
          errorVec f g W γ η x₀ k 1 ≤
        ((L_2 * wDiff + 2 * L_2 * γ k * L₀) * (A * η k)) * Φk := by
      have h1 : (L_2 * wDiff + 2 * L_2 * γ k * (L_F + η k * L_1)) *
            errorVec f g W γ η x₀ k 1 ≤
          (L_2 * wDiff + 2 * L_2 * γ k * L₀) * (A * η k * Φk) :=
        mul_le_mul
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hLk_le
              (mul_nonneg (mul_nonneg zero_le_two hg.L_2_nonneg) hγ_pos.le)))
          hd1 (errorVec_nonneg _ _ _ _ _ _ _ 1)
          (add_nonneg (mul_nonneg hg.L_2_nonneg hwDiff_nn)
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hg.L_2_nonneg) hγ_pos.le) hL0_nn))
      linarith [h1]
    have hterm2 : (ρ + 2 * L_2 * γ k * η k) * errorVec f g W γ η x₀ k 2 ≤
        ((ρ + 2 * L_2 * γ k * η k) * (B * η k)) * Φk := by
      have h1 : (ρ + 2 * L_2 * γ k * η k) * errorVec f g W γ η x₀ k 2 ≤
          (ρ + 2 * L_2 * γ k * η k) * (B * η k * Φk) :=
        mul_le_mul_of_nonneg_left hd2
          (add_nonneg hρ₀ (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hg.L_2_nonneg)
            hγ_pos.le) (hη_pos k).le))
      linarith [h1]
    have hbias2 : 4 * L_2 * γ k * C * (L_F + η k * L_1) / μ_g * driftGamma η k ≤
        (4 * L_2 * γ k * C * L₀ / μ_g) * driftGamma η k := by
      have h1 : 4 * L_2 * γ k * C * (L_F + η k * L_1) / μ_g ≤
          4 * L_2 * γ k * C * L₀ / μ_g :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLk_le
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg.L_2_nonneg) hγ_pos.le)
              hC_pos.le))
          hg.mu_g_pos.le
      exact mul_le_mul_of_nonneg_right h1 (driftGamma_nonneg _ _)
    have hnum : errorVec f g W γ η x₀ (k + 1) 2 ≤
        (((ρ + L_2 * wDiff * (A / B) +
            (4 * L_2 * (γ k / η k) * (L₀ / B) + 2 * L_2 * γ k * L₀ * (A / B) +
              2 * L_2 * γ k * η k)) * Φk) +
          (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g)) * driftGamma η k) * (B * η k) := by
      have halg : (B * η k) * (ρ + L_2 * wDiff * (A / B) +
            (4 * L_2 * (γ k / η k) * (L₀ / B) + 2 * L_2 * γ k * L₀ * (A / B) +
              2 * L_2 * γ k * η k)) =
          4 * L_2 * γ k * L₀ + (L_2 * wDiff + 2 * L_2 * γ k * L₀) * (A * η k) +
            (ρ + 2 * L_2 * γ k * η k) * (B * η k) := by
        field_simp [hB_pos.ne', (hη_pos k).ne']; ring
      have hbalg : (B * η k) * (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g)) =
          4 * L_2 * γ k * C * L₀ / μ_g := by
        field_simp [hB_pos.ne', (hη_pos k).ne', hg.mu_g_pos.ne']
      rw [mul_comm _ (B * η k), mul_add, ← mul_assoc (B * η k) _ Φk, halg,
        ← mul_assoc (B * η k) _ (driftGamma η k), hbalg]
      have hcomb := add_le_add (add_le_add (add_le_add hterm0 hterm1) hterm2) hbias2
      have hrew : (4 * L_2 * γ k * L₀ * Φk + (L_2 * wDiff + 2 * L_2 * γ k * L₀) * (A * η k) *
            Φk + (ρ + 2 * L_2 * γ k * η k) * (B * η k) * Φk) +
            (4 * L_2 * γ k * C * L₀ / μ_g) * driftGamma η k =
          (4 * L_2 * γ k * L₀ + (L_2 * wDiff + 2 * L_2 * γ k * L₀) * (A * η k) +
            (ρ + 2 * L_2 * γ k * η k) * (B * η k)) * Φk +
            4 * L_2 * γ k * C * L₀ / μ_g * driftGamma η k := by ring
      exact hi2.trans (hcomb.trans_eq hrew)
    have hdiv' := (div_le_iff₀ hBηk).mpr hnum
    have hcoeff_le : ρ + L_2 * wDiff * (A / B) +
        (4 * L_2 * (γ k / η k) * (L₀ / B) + 2 * L_2 * γ k * L₀ * (A / B) +
          2 * L_2 * γ k * η k) ≤ (1 + ρ) / 2 := by
      have h3 := hrow3_cond
      dsimp only [γ, η, ρ, wDiff] at h3 ⊢
      linarith
    calc errorVec f g W γ η x₀ (k + 1) 2 / (B * η k)
        ≤ (ρ + L_2 * wDiff * (A / B) +
            (4 * L_2 * (γ k / η k) * (L₀ / B) + 2 * L_2 * γ k * L₀ * (A / B) +
              2 * L_2 * γ k * η k)) * Φk +
            (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g)) * driftGamma η k := hdiv'
      _ ≤ ((1 + ρ) / 2) * Φk +
            (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g)) * driftGamma η k :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff_le hΦk_nn) le_rfl
  have hη_ratio : η k / η (k + 1) ≤ 1 + 1 / (k : ℝ) :=
    eta_div_succ_le η₀ b hsteps.eta0_pos hsteps.b_pos hsteps.b_lt_one k hk1
  have hη_ratio_k0 : η k / η (k + 1) ≤ 1 + 1 / (k₀ : ℝ) := by
    have hk_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk0_pos_r : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀_pos
    have hinv : 1 / (k : ℝ) ≤ 1 / (k₀ : ℝ) := one_div_le_one_div_of_le hk0_pos_r hk_le
    linarith
  have hη_ratio_nn : 0 ≤ η k / η (k + 1) := div_nonneg (hη_pos k).le (hη_pos (k + 1)).le
  have hge_rat : γ k / η k ≤ γ₀ / η₀ := stepsizeGamma_div_stepsizeEta_le hsteps k
  have hmul_ratio : errorVec f g W γ η x₀ (k + 1) 2 / (B * η (k + 1)) =
      (η k / η (k + 1)) * (errorVec f g W γ η x₀ (k + 1) 2 / (B * η k)) := by
    field_simp [hB_pos.ne', (hη_pos k).ne', (hη_pos (k + 1)).ne']
  have hmult_step : (η k / η (k + 1)) * ((1 + ρ) / 2) ≤ 1 - 0.4 * γ k * η k * μ_g := by
    calc (η k / η (k + 1)) * ((1 + ρ) / 2)
        ≤ (1 + 1 / (k : ℝ)) * ((1 + ρ) / 2) :=
          mul_le_mul_of_nonneg_right hη_ratio (by linarith [hρ₀])
      _ ≤ (3 + ρ) / 4 := hinvk
      _ ≤ 1 - 0.4 * γ k * η k * μ_g := h3rho
  have hbias_step : (η k / η (k + 1)) * (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g)) ≤ D_bias := by
    have hrew : (η k / η (k + 1)) * (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g)) =
        (η k / η (k + 1)) * (4 * L_2 * (γ k / η k) * C * L₀ / (B * μ_g)) := by
      field_simp [hB_pos.ne', (hη_pos k).ne', (hη_pos (k + 1)).ne', hg.mu_g_pos.ne']
    have hpos_rhs : 4 * L_2 * (γ k / η k) * C * L₀ / (B * μ_g) ≤
        4 * L_2 * (γ₀ / η₀) * C * L₀ / (B * μ_g) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hge_rat (mul_nonneg (by norm_num) hg.L_2_nonneg))
            hC_pos.le) hL0_nn)
        (mul_nonneg hB_pos.le hg.mu_g_pos.le)
    have hnn_rhs : 0 ≤ 4 * L_2 * (γ k / η k) * C * L₀ / (B * μ_g) :=
      div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg.L_2_nonneg)
          (div_nonneg hγ_pos.le (hη_pos k).le)) hC_pos.le) hL0_nn)
        (mul_nonneg hB_pos.le hg.mu_g_pos.le)
    have hnn_k0 : 0 ≤ 1 + 1 / (k₀ : ℝ) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg k₀))
    have h1 : (η k / η (k + 1)) * (4 * L_2 * (γ k / η k) * C * L₀ / (B * μ_g)) ≤
        (1 + 1 / (k₀ : ℝ)) * (4 * L_2 * (γ₀ / η₀) * C * L₀ / (B * μ_g)) :=
      mul_le_mul hη_ratio_k0 hpos_rhs hnn_rhs hnn_k0
    have h2 : (1 + 1 / (k₀ : ℝ)) * (4 * L_2 * (γ₀ / η₀) * C * L₀ / (B * μ_g)) =
        4 * (1 + 1 / (k₀ : ℝ)) * L_2 * γ₀ * C * L₀ / (B * η₀ * μ_g) := by
      field_simp [hB_pos.ne', hsteps.eta0_pos.ne', hg.mu_g_pos.ne']
    exact (hrew.le.trans (h1.trans_eq h2)).trans hD_row2
  calc errorVec f g W γ η x₀ (k + 1) 2 / (B * η (k + 1))
      = (η k / η (k + 1)) * (errorVec f g W γ η x₀ (k + 1) 2 / (B * η k)) := hmul_ratio
    _ ≤ (η k / η (k + 1)) * (((1 + ρ) / 2) * Φk +
          (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g)) * driftGamma η k) :=
        mul_le_mul_of_nonneg_left hdiv2 hη_ratio_nn
    _ = ((η k / η (k + 1)) * ((1 + ρ) / 2)) * Φk +
          ((η k / η (k + 1)) * (4 * L_2 * γ k * C * L₀ / (B * η k * μ_g))) *
            driftGamma η k := by ring
    _ ≤ (1 - 0.4 * γ k * η k * μ_g) * Φk + D_bias * driftGamma η k :=
        add_le_add (mul_le_mul_of_nonneg_right hmult_step hΦk_nn)
          (mul_le_mul_of_nonneg_right hbias_step (driftGamma_nonneg _ _))

/-- Tail weighted contraction inequality for `weightedErrorNorm`: for any `0 < γ₀` under the
standing game, social cost, graph, and stepsize assumptions, there exist fixed weights `A, B > 0`,
a tail index `k₀ ≥ 1`, and a bias constant `D_bias ≥ 0` such that for all `k ≥ k₀`,
`Φ_{k+1} ≤ (1 - 0.4 * γ_k * η_k * μ_g) * Φ_k + D_bias * Γ_{k-1}`. -/
theorem norm_errorVec_succ_le_weighted_tail {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L_F μ_g L_1 L_2 γ₀ η₀ a b : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) (hW : GraphAssumptions N m W)
    (hsteps : StepsizeAssumptions γ₀ η₀ a b) (x₀ : ProfileSpace N m) :
    ∃ A > 0, ∃ B > 0, ∃ D_bias ≥ 0, ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      let γ := stepsizeGamma γ₀ a
      let η := stepsizeEta η₀ b
      0.4 * γ k * η k * μ_g < 1 ∧
      weightedErrorNorm f g W γ η x₀ A B (k + 1) ≤
        (1 - 0.4 * γ k * η k * μ_g) * weightedErrorNorm f g W γ η x₀ A B k +
          D_bias * driftGamma η k := by
  let γ := stepsizeGamma γ₀ a
  let η := stepsizeEta η₀ b
  have hγ_pos : ∀ k, 0 < γ k := stepsizeGamma_pos hsteps
  have hη_pos : ∀ k, 0 < η k := stepsizeEta_pos hsteps
  have hγ_lim : Tendsto γ atTop (𝓝 0) := tendsto_stepsizeGamma hsteps
  have hη_lim : Tendsto η atTop (𝓝 0) := tendsto_stepsizeEta hsteps
  obtain ⟨C, hC_pos, hC_drift⟩ := norm_tikhonovPt_sub_le hreg hm hg hη_pos hη_lim
  let ρ := consensusFactor m W
  have hρ₁ : ρ < 1 := hW.consensusFactor_lt_one
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  let wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
  have hwDiff_nn : 0 ≤ wDiff := norm_nonneg _
  let L₀ := L_F + η₀ * L_1
  have hL₀_pos : 0 < L₀ + 1 := by
    have hnn : 0 ≤ L₀ := add_nonneg hm.L_F_nonneg (mul_nonneg hsteps.eta0_pos.le hg.L_1_nonneg)
    linarith
  let A : ℝ := 0.2 * μ_g / (L₀ + 1)
  have hA_pos : 0 < A := div_pos (mul_pos (by norm_num) hg.mu_g_pos) hL₀_pos
  let B : ℝ := 4 * (L_2 * wDiff + 1) * A / (1 - ρ)
  have hB_pos : 0 < B := div_pos (mul_pos (mul_pos (by norm_num)
    (by linarith [mul_nonneg hg.L_2_nonneg hwDiff_nn])) hA_pos) h1mρ
  have hratio_lim : Tendsto (fun k ↦ γ k / η k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (γ₀ / η₀) * ((k : ℝ) + 1) ^ (-(a - b))) atTop (𝓝 0) := by
      have hb : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      have hc := ((tendsto_rpow_neg_atTop (sub_pos.mpr hsteps.b_lt_a)).comp hb).const_mul (γ₀ / η₀)
      simpa only [Function.comp_def, mul_zero] using hc
    refine hpow.congr fun k ↦ ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp only [γ, η]
    rw [stepsizeGamma_def, stepsizeEta_def, Real.rpow_neg hk1.le, Real.rpow_sub hk1]
    field_simp [(Real.rpow_pos_of_pos hk1 a).ne', (Real.rpow_pos_of_pos hk1 b).ne',
      hsteps.eta0_pos.ne']
  have hgeta_lim : Tendsto (fun k ↦ γ k * η k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hγ_lim.mul hη_lim
  have hinvk_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ev_eta_B : ∀ᶠ k in atTop, η k * B ≤ 0.2 * μ_g := by
    have hlim : Tendsto (fun k ↦ η k * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using hη_lim.mul_const B
    exact (hlim.eventually (gt_mem_nhds (mul_pos (by norm_num) hg.mu_g_pos))).mono
      fun _ h ↦ h.le
  have ev_ratio_euler : ∀ᶠ k in atTop, γ k * L₀ ^ 2 ≤ 0.25 * (η k * μ_g) := by
    have hlim : Tendsto (fun k ↦ (γ k / η k) * L₀ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_mul] using hratio_lim.mul_const (L₀ ^ 2)
    have hev : ∀ᶠ k in atTop, (γ k / η k) * L₀ ^ 2 < 0.25 * μ_g :=
      hlim.eventually (gt_mem_nhds (by linarith [hg.mu_g_pos]))
    filter_upwards [hev] with k hk
    have hηk := hη_pos k
    have hmul := mul_le_mul_of_nonneg_right hk.le hηk.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hηk.ne'] at hmul
    linarith
  have ev_geta_lt : ∀ᶠ k in atTop, γ k * η k * μ_g ≤ 0.5 := by
    have hlim : Tendsto (fun k ↦ γ k * η k * μ_g) atTop (𝓝 0) := by
      simpa only [zero_mul] using hgeta_lim.mul_const μ_g
    exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.5))).mono fun _ h ↦ h.le
  have ev_row2 : ∀ᶠ k in atTop,
      2 * (γ k / η k) * (L₀ / A) + γ k * L₀ + γ k * η k * (B / A) ≤ (1 - ρ) / 2 := by
    have hlim : Tendsto (fun k ↦ 2 * (γ k / η k) * (L₀ / A) + γ k * L₀ + γ k * η k * (B / A))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 2 * (γ k / η k) * (L₀ / A)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using ((hratio_lim.const_mul 2).mul_const (L₀ / A))
      have h2 : Tendsto (fun k ↦ γ k * L₀) atTop (𝓝 0) := by
        simpa only [zero_mul] using hγ_lim.mul_const L₀
      have h3 : Tendsto (fun k ↦ γ k * η k * (B / A)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hgeta_lim.mul_const (B / A)
      simpa only [add_zero] using (h1.add h2).add h3
    exact (hlim.eventually (gt_mem_nhds (by linarith [h1mρ]))).mono fun _ h ↦ h.le
  have ev_row3 : ∀ᶠ k in atTop,
      4 * L_2 * (γ k / η k) * (L₀ / B) + 2 * L_2 * γ k * L₀ * (A / B) +
        2 * L_2 * γ k * η k ≤ (1 - ρ) / 4 := by
    have hlim : Tendsto (fun k ↦
        4 * L_2 * (γ k / η k) * (L₀ / B) + 2 * L_2 * γ k * L₀ * (A / B) +
          2 * L_2 * γ k * η k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 4 * L_2 * (γ k / η k) * (L₀ / B)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((hratio_lim.const_mul (4 * L_2)).mul_const (L₀ / B))
      have h2 : Tendsto (fun k ↦ 2 * L_2 * γ k * L₀ * (A / B)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          (((hγ_lim.const_mul (2 * L_2)).mul_const L₀).mul_const (A / B))
      have h3 : Tendsto (fun k ↦ 2 * L_2 * γ k * η k) atTop (𝓝 0) := by
        simpa only [mul_zero, mul_assoc] using hgeta_lim.const_mul (2 * L_2)
      simpa only [add_zero] using (h1.add h2).add h3
    exact (hlim.eventually (gt_mem_nhds (by linarith [h1mρ]))).mono fun _ h ↦ h.le
  have ev_invk : ∀ᶠ k : ℕ in atTop,
      (1 + 1 / (k : ℝ)) * ((1 + ρ) / 2) ≤ (3 + ρ) / 4 := by
    have hlim : Tendsto (fun k : ℕ ↦ (1 + 1 / (k : ℝ)) * ((1 + ρ) / 2))
        atTop (𝓝 ((1 + ρ) / 2)) := by
      simpa only [add_zero, one_mul] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add hinvk_lim).mul_const ((1 + ρ) / 2))
    exact (hlim.eventually (gt_mem_nhds (by linarith [hρ₁]))).mono fun _ h ↦ h.le
  have ev_3rho : ∀ᶠ k : ℕ in atTop, (3 + ρ) / 4 ≤ 1 - 0.4 * γ k * η k * μ_g := by
    have hlim : Tendsto (fun k ↦ 1 - 0.4 * (γ k * η k) * μ_g) atTop (𝓝 1) := by
      simpa only [mul_zero, zero_mul, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub ((hgeta_lim.const_mul 0.4).mul_const μ_g)
    have hlt : (3 + ρ) / 4 < 1 := by linarith [hρ₁]
    filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with k hk
    simpa only [mul_assoc] using hk.le
  have ev_all := (eventually_ge_atTop 1).and (ev_eta_B.and (ev_ratio_euler.and
    (ev_geta_lt.and (ev_row2.and (ev_row3.and (ev_invk.and ev_3rho))))))
  rw [Filter.eventually_atTop] at ev_all
  obtain ⟨k₀, hk₀⟩ := ev_all
  have hk₀_pos : 1 ≤ k₀ := (hk₀ k₀ le_rfl).1
  let D_bias : ℝ := max (C / μ_g)
    (max (2 * (1 + 1 / (k₀ : ℝ)) * γ₀ * C * L₀ / (A * η₀ * μ_g))
         (4 * (1 + 1 / (k₀ : ℝ)) * L_2 * γ₀ * C * L₀ / (B * η₀ * μ_g)))
  have hD_nn : 0 ≤ D_bias :=
    le_trans (div_nonneg hC_pos.le hg.mu_g_pos.le) (le_max_left _ _)
  refine ⟨A, hA_pos, B, hB_pos, D_bias, hD_nn, k₀, hk₀_pos, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hetaB, heuler, hgeta_lt, hrow2, hrow3, hinvk, h3rho⟩ := hk₀ k hk
  have hη_le : η k ≤ η₀ := by
    simpa only [stepsizeEta_zero] using antitone_stepsizeEta hsteps (Nat.zero_le k)
  have hLk_le : L_F + η k * L_1 ≤ L₀ := by
    dsimp only [L₀]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hη_le hg.L_1_nonneg)
  have hLk_nn : 0 ≤ L_F + η k * L_1 :=
    add_nonneg hm.L_F_nonneg (mul_nonneg (hη_pos k).le hg.L_1_nonneg)
  have heuler_k : eulerContract μ_g (L_F + η k * L_1) (γ k) (η k) ≤
      1 - 0.875 * γ k * η k * μ_g := by
    have hL2_le : (L_F + η k * L_1) ^ 2 ≤ L₀ ^ 2 := pow_le_pow_left₀ hLk_nn hLk_le 2
    have hq : γ k * (L_F + η k * L_1) ^ 2 ≤ (2 - 2 * (0.875 : ℝ)) * (η k * μ_g) := by
      calc γ k * (L_F + η k * L_1) ^ 2
          ≤ γ k * L₀ ^ 2 := mul_le_mul_of_nonneg_left hL2_le (hγ_pos k).le
        _ ≤ 0.25 * (η k * μ_g) := heuler
        _ = (2 - 2 * (0.875 : ℝ)) * (η k * μ_g) := by ring
    have hmul1 : (0.875 : ℝ) * γ k * η k * μ_g ≤ 1 := by nlinarith [hgeta_lt]
    rw [eulerContract_def]
    simpa only [mul_assoc] using sqrt_euler_le_one_sub (hγ_pos k).le
      (by simpa [mul_assoc] using hmul1) hq
  have hsharp := errorVec_succ_le_sharp hreg hm hg hW.doublyStochastic
    (fun j ↦ (hγ_pos j).le) hη_pos x₀ hC_drift k hk1
  refine ⟨by nlinarith [hgeta_lt], ?_⟩
  have h0 := weighted_row0_step_le (D_bias := D_bias) hm hg hsteps x₀ hA_pos hB_pos rfl rfl
    (le_max_left _ _) hetaB hgeta_lt heuler_k (hsharp 0)
  have h1 := weighted_row1_step_le (D_bias := D_bias) hm hg hsteps x₀ hA_pos hB_pos hC_pos rfl
    hk₀_pos ((le_max_left _ _).trans (le_max_right _ _)) hk hrow2 hinvk h3rho (hsharp 1)
  have h2 := weighted_row2_step_le (D_bias := D_bias) hm hg hW hsteps x₀ hA_pos hB_pos hC_pos
    rfl rfl hk₀_pos ((le_max_right _ _).trans (le_max_right _ _)) hk hrow3 hinvk h3rho (hsharp 2)
  exact max_le h0 (max_le h1 h2)

/-- Main convergence theorem (part (2)): under the standing assumptions (`GameRegularity`,
`GameMonotonicity`, `SocialCostAssumptions`, `GraphAssumptions`, `StepsizeAssumptions`),
every component of the error vector `errorVec` converges to `0` as `k → ∞` (for any initial
profile `x₀` and any positive `γ₀`, in particular under `StepsizeCondition`). -/
theorem tendsto_errorVec_zero {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L_F μ_g L_1 L_2 γ₀ η₀ a b : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) (hW : GraphAssumptions N m W)
    (hsteps : StepsizeAssumptions γ₀ η₀ a b) (x₀ : ProfileSpace N m) :
    Tendsto (fun k ↦ errorVec f g W (stepsizeGamma γ₀ a) (stepsizeEta η₀ b) x₀ k)
      atTop (𝓝 0) := by
  let γ := stepsizeGamma γ₀ a
  let η := stepsizeEta η₀ b
  obtain ⟨A, hA_pos, B, hB_pos, D_bias, hD_nn, k₀, hk₀, htail⟩ :=
    norm_errorVec_succ_le_weighted_tail hreg hm hg hW hsteps x₀
  let Φ : ℕ → ℝ := weightedErrorNorm f g W γ η x₀ A B
  let α : ℕ → ℝ := fun k ↦ 0.4 * γ k * η k * μ_g
  let ε : ℕ → ℝ := fun k ↦ D_bias * driftGamma η k
  have hΦ_nn : ∀ k ≥ k₀, 0 ≤ Φ k := fun k _ ↦ weightedErrorNorm_nonneg _ _ _ _ _ _ _ _ _
  have hα_pos : ∀ k ≥ k₀, 0 < α k := fun k _ ↦
    mul_pos (mul_pos (mul_pos (by norm_num) (stepsizeGamma_pos hsteps k))
      (stepsizeEta_pos hsteps k)) hg.mu_g_pos
  have hα_le : ∀ k ≥ k₀, α k ≤ 1 := fun k hk ↦ (htail k hk).1.le
  have hε_nn : ∀ k ≥ k₀, 0 ≤ ε k := fun k _ ↦ mul_nonneg hD_nn (driftGamma_nonneg _ _)
  have hrec : ∀ k ≥ k₀, Φ (k + 1) ≤ (1 - α k) * Φ k + ε k := fun k hk ↦ (htail k hk).2
  have hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.Ico k₀ n, α k) atTop atTop := by
    have hconst_pos : 0 < 0.4 * γ₀ * η₀ * μ_g :=
      mul_pos (mul_pos (mul_pos (by norm_num) hsteps.gamma0_pos) hsteps.eta0_pos) hg.mu_g_pos
    have hpow := (Optimization.tendsto_sum_Ico_rpow_neg_succ_atTop k₀
      hsteps.add_lt_one.le).const_mul_atTop hconst_pos
    refine hpow.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp only [α, γ, η]
    rw [stepsizeGamma_def, stepsizeEta_def, Real.rpow_neg hk1.le, Real.rpow_add hk1]
    ring
  have hratio : Tendsto (fun k ↦ ε k / α k) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 - (a + b)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hsteps.add_lt_one)).comp hbase
    have hc : Tendsto (fun k : ℕ ↦
        (2 * D_bias / (0.4 * γ₀ * η₀ * μ_g)) * (((k : ℝ) + 1) ^ (-(1 - (a + b))))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        hrpow.const_mul (2 * D_bias / (0.4 * γ₀ * η₀ * μ_g))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
    · filter_upwards [eventually_ge_atTop k₀] with k hk
      exact div_nonneg (hε_nn k hk) (hα_pos k hk).le
    · filter_upwards [eventually_ge_atTop k₀] with k hk
      have hk1 : 1 ≤ k := hk₀.trans hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hdg := driftGamma_stepsizeEta_le hsteps.b_pos hsteps.b_lt_one hsteps.eta0_pos hk1
      have h1k : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hk_pos]
        linarith
      have hpa : 0 < ((k : ℝ) + 1) ^ a := Real.rpow_pos_of_pos hk1_pos a
      have hpb : 0 < ((k : ℝ) + 1) ^ b := Real.rpow_pos_of_pos hk1_pos b
      have hdiv_eq : ε k / α k =
          (D_bias / (0.4 * γ₀ * η₀ * μ_g)) * (driftGamma η k * ((k : ℝ) + 1) ^ (a + b)) := by
        dsimp only [ε, α, γ, η]
        rw [stepsizeGamma_def, stepsizeEta_def, Real.rpow_add hk1_pos]
        field_simp [hsteps.gamma0_pos.ne', hsteps.eta0_pos.ne', hg.mu_g_pos.ne', hpa.ne', hpb.ne']
      have hC_nn : 0 ≤ D_bias / (0.4 * γ₀ * η₀ * μ_g) :=
        div_nonneg hD_nn (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsteps.gamma0_pos.le)
          hsteps.eta0_pos.le) hg.mu_g_pos.le)
      have hstep1 : (D_bias / (0.4 * γ₀ * η₀ * μ_g)) *
            (driftGamma η k * ((k : ℝ) + 1) ^ (a + b)) ≤
          (D_bias / (0.4 * γ₀ * η₀ * μ_g)) * ((1 / (k : ℝ)) * ((k : ℝ) + 1) ^ (a + b)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hdg (Real.rpow_nonneg hk1_pos.le _)) hC_nn
      have hstep2 : (1 / (k : ℝ)) * ((k : ℝ) + 1) ^ (a + b) =
          (((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 1) ^ (a + b) / ((k : ℝ) + 1)) := by
        field_simp [hk_pos.ne', hk1_pos.ne']
      have hstep3 : (D_bias / (0.4 * γ₀ * η₀ * μ_g)) *
            ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 1) ^ (a + b) / ((k : ℝ) + 1))) ≤
          (D_bias / (0.4 * γ₀ * η₀ * μ_g)) *
            (2 * (((k : ℝ) + 1) ^ (a + b) / ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1k
            (div_nonneg (Real.rpow_nonneg hk1_pos.le _) hk1_pos.le)) hC_nn
      have hstep4 : (D_bias / (0.4 * γ₀ * η₀ * μ_g)) *
            (2 * (((k : ℝ) + 1) ^ (a + b) / ((k : ℝ) + 1))) =
          (2 * D_bias / (0.4 * γ₀ * η₀ * μ_g)) * ((k : ℝ) + 1) ^ (-(1 - (a + b))) := by
        rw [Real.rpow_neg hk1_pos.le, Real.rpow_sub hk1_pos, Real.rpow_one]
        field_simp [hk1_pos.ne', hsteps.gamma0_pos.ne', hsteps.eta0_pos.ne', hg.mu_g_pos.ne']
      rw [hdiv_eq]
      exact hstep1.trans (hstep2 ▸ hstep3.trans_eq hstep4)
  have hΦ_lim : Tendsto Φ atTop (𝓝 0) :=
    Optimization.tendsto_zero_of_le_one_sub_mul_add_of_tail hΦ_nn hα_pos hα_le hε_nn
      hrec hdiv hratio
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΦ_lim
      (Filter.Eventually.of_forall fun k ↦ errorVec_nonneg _ _ _ _ _ _ _ 0)
      (Filter.Eventually.of_forall fun k ↦ errorVec_zero_le_weightedErrorNorm _ _ _ _ _ _ _ _ k)
  · have hmul : Tendsto (fun k ↦ (A * η₀) * Φ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hΦ_lim.const_mul (A * η₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Filter.Eventually.of_forall fun k ↦ errorVec_nonneg _ _ _ _ _ _ _ 1)
      (Filter.Eventually.of_forall fun k ↦ by
        have h1 := errorVec_one_le_weightedErrorNorm f g W γ η x₀ (B := B) hA_pos k
          (stepsizeEta_pos hsteps k)
        have hη_le : η k ≤ η₀ := by
          simpa only [stepsizeEta_zero] using antitone_stepsizeEta hsteps (Nat.zero_le k)
        have hle : A * η k * Φ k ≤ (A * η₀) * Φ k := by
          gcongr
          exact weightedErrorNorm_nonneg _ _ _ _ _ _ _ _ _
        exact h1.trans hle)
  · have hmul : Tendsto (fun k ↦ (B * η₀) * Φ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hΦ_lim.const_mul (B * η₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Filter.Eventually.of_forall fun k ↦ errorVec_nonneg _ _ _ _ _ _ _ 2)
      (Filter.Eventually.of_forall fun k ↦ by
        have h2 := errorVec_two_le_weightedErrorNorm f g W γ η x₀ (A := A) hB_pos k
          (stepsizeEta_pos hsteps k)
        have hη_le : η k ≤ η₀ := by
          simpa only [stepsizeEta_zero] using antitone_stepsizeEta hsteps (Nat.zero_le k)
        have hle : B * η k * Φ k ≤ (B * η₀) * Φ k := by
          gcongr
          exact weightedErrorNorm_nonneg _ _ _ _ _ _ _ _ _
        exact h2.trans hle)

/-- Main convergence theorem (part (3)): the primal iterates `x^k` of Algorithm 1 converge to the
unique optimal Nash equilibrium `optimalNE f g` as `k → ∞`. -/
theorem tendsto_algIterates_optimalNE {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L_F μ_g L_1 L_2 γ₀ η₀ a b : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) (hW : GraphAssumptions N m W)
    (hsteps : StepsizeAssumptions γ₀ η₀ a b) (x₀ : ProfileSpace N m) :
    Tendsto (fun k ↦ (algIterates f g W (stepsizeGamma γ₀ a) (stepsizeEta η₀ b) x₀ k).x)
      atTop (𝓝 (optimalNE f g)) := by
  let γ := stepsizeGamma γ₀ a
  let η := stepsizeEta η₀ b
  have herr0 : Tendsto (fun k ↦ errorVec f g W γ η x₀ k 0) atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp (tendsto_errorVec_zero hreg hm hg hW hsteps x₀)) 0
  have htikh : Tendsto (fun k ↦ tikhonovPt f g (η (k - 1))) atTop (𝓝 (optimalNE f g)) := by
    have hprev : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; refine ⟨b + 1, fun a ha ↦ by omega⟩
    exact (tendsto_tikhonovPt hreg hm hg (stepsizeEta_pos hsteps)
      (tendsto_stepsizeEta hsteps)).comp hprev
  have hdiff : Tendsto (fun k ↦
      (algIterates f g W γ η x₀ k).x - tikhonovPt f g (η (k - 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact herr0
  simpa only [sub_add_cancel, zero_add] using hdiff.add htikh

end MainTheorem

end Papers.arxiv_2205_06979

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2202_01283.SobolevBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2202_01283.ErrorAnalysis
import Papers.arxiv_2202_01283.SobolevApprox

/-!
# Minimax `L²(ω_α)` Convergence Rate for Truncated Least-Squares Jacobi Regression

Formalizes Section 3 (Corollary 1) of BenSaber, Dabo-Niang, and Karoui
(`arXiv:2202.01283v1`), showing that when `s > d * (α + 1 / 2)` (`s > 0`, `α ≥ -1 / 2`),
`u ∈ H^{s + d / 2}([0, 1]^d)`, and `N = N(n) ≍ n ^ (1 / (2 s + d))`, the truncated
least-squares Jacobi polynomial regression estimator achieves the minimax-optimal `L²`-risk
rate `O(n ^ (-2s / (2s + d)))`.

## Main declarations

* `truncJacobiEstimator_sobolev_minimax_rate`: Corollary 1 for any asymptotic truncation schedule
  `c_lo * n ^ (1 / (2s + d)) ≤ N n ≤ c_hi * n ^ (1 / (2s + d))`.
* `truncJacobiEstimator_sobolev_minimax_rate_ceil`: concrete specialization with
  `N n = ⌈n ^ (1 / (2s + d))⌉₊`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* Section 3, Corollary 1: `truncJacobiEstimator_sobolev_minimax_rate`,
  `truncJacobiEstimator_sobolev_minimax_rate_ceil`.

## Formalization notes

See `Papers/arxiv_2202_01283/README.md` (`## Formalization Notes`) for Theorem 3–4 adjustments
used as inputs to Corollary 1.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set

namespace Papers.arxiv_2202_01283

private lemma sqrt_div_two_le_div_log {x : ℝ} (hx : 1 < x) :
    Real.sqrt x / 2 ≤ x / Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsx : 1 < Real.sqrt x := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hx
  have hlsx_pos : 0 < Real.log (Real.sqrt x) := Real.log_pos hsx
  have hlsx_le : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans hsx)).trans (by linarith)
  have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx0.le]
    rw [Real.log_pow]
    push_cast
    ring
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  rw [div_le_div_iff₀ two_pos hlog_pos, hlog_x]
  calc Real.sqrt x * (2 * Real.log (Real.sqrt x))
      ≤ Real.sqrt x * (2 * Real.sqrt x) := by gcongr
    _ = 2 * (Real.sqrt x * Real.sqrt x) := by ring
    _ = x * 2 := by rw [Real.mul_self_sqrt hx0.le]; ring

/-- **Corollary 1**: for `α ≥ -1 / 2`, `s > 0`, `s > d * (α + 1 / 2)`, a periodic Sobolev
regression function `u ∈ H^{s + d / 2}([0, 1]^d)` bounded on `[0, 1]^d` by `M_f`, and degree
schedule `c_lo * n ^ (1 / (2s + d)) ≤ N n ≤ c_hi * n ^ (1 / (2s + d))`, the truncated
least-squares Jacobi estimator achieves expected weighted `L²(ω_α)` risk `O(n ^ (-2s / (2s + d)))`
uniformly over all i.i.d. `betaProdMeasure d α` designs and centered finite-variance noise
sequences. -/
theorem truncJacobiEstimator_sobolev_minimax_rate (d : ℕ) {α s M_f σ c_lo c_hi : ℝ}
    (hα : -1 / 2 ≤ α) (hs : 0 < s) (hs_cond : (d : ℝ) * (α + 1 / 2) < s)
    (hc_lo : 0 < c_lo) (hc_hi : c_lo ≤ c_hi) {n₁ : ℕ} {N : ℕ → ℕ}
    (hN : ∀ n ≥ n₁, c_lo * (n : ℝ) ^ (1 / (2 * s + (d : ℝ))) ≤ (N n : ℝ) ∧
      (N n : ℝ) ≤ c_hi * (n : ℝ) ^ (1 / (2 * s + (d : ℝ))))
    (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2))
    (hf_bdd : ∀ x ∈ unitCube d, |realBoxEval u x| ≤ M_f) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {X : Fin n → Ω → Fin d → ℝ} {ε : Fin n → Ω → ℝ},
        iIndepFun X μ →
        (∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ) →
        iIndepFun ε μ →
        IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ →
        (∀ i : Fin n, MemLp (ε i) 2 μ) →
        (∀ i : Fin n, ∫ ω, ε i ω ∂μ = 0) →
        (∀ i : Fin n, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2) →
        let Y : Fin n → Ω → ℝ := fun i ω ↦ realBoxEval u (X i ω) + ε i ω
        ∫ ω, jacobiWeightedNormSq d α
            (fun x ↦ realBoxEval u x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) ∂μ ≤
          C * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
  have hα_gt : -1 < α := by linarith
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hc_lo hc_hi
  have h2sd_pos : 0 < 2 * s + (d : ℝ) := by positivity
  let α_exp : ℝ := 1 / (2 * s + (d : ℝ))
  have hα_exp_pos : 0 < α_exp := div_pos zero_lt_one h2sd_pos
  obtain ⟨C_sob, hC_sob_pos, hsob⟩ := sobolev_jacobiProj_L2_error d hα
  let A_sob : ℝ := C_sob * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * ‖u‖
  have hA_sob_nn : 0 ≤ A_sob := by dsimp [A_sob]; positivity
  let B_log : ℝ := (s + (d : ℝ) + 1 / 2) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB_log_pos : 0 < B_log := by dsimp [B_log]; positivity
  let T_N : ℝ := (2 * max B_log 1) ^ 2
  have hT_N_ge4 : 4 ≤ T_N := by
    have h1 : 2 ≤ 2 * max B_log 1 := by linarith [le_max_right B_log 1]
    have hsq : (2 : ℝ) ^ 2 ≤ (2 * max B_log 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    linarith
  have hT_N_pos : 0 < T_N := by linarith
  let r_exp : ℝ := 2 * (s - (d : ℝ) * (α + 1 / 2)) / (2 * s + (d : ℝ))
  have hr_exp_pos : 0 < r_exp := by
    dsimp [r_exp]
    exact div_pos (mul_pos two_pos (sub_pos.mpr hs_cond)) h2sd_pos
  let m : ℕ := Nat.ceil (1 / r_exp)
  have hm_ge1 : 1 ≤ m := Nat.ceil_pos.mpr (div_pos zero_lt_one hr_exp_pos)
  have hm_r : 1 ≤ (m : ℝ) * r_exp := (div_le_iff₀ hr_exp_pos).mp (Nat.le_ceil (1 / r_exp))
  let K_exp : ℝ := 8 * (christoffelConstant α * (2 * c_hi) ^ (2 * α + 2)) ^ d
  have hK_exp_pos : 0 < K_exp := by
    dsimp [K_exp]; positivity [christoffelConstant_pos α]
  let K₁ : ℝ := 4 * (2 * c_hi) ^ d * (gammaConst d α * σ ^ 2)
  let K₂ : ℝ := 4 * (2 * c_hi) ^ d * ((christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d *
    A_sob ^ 2)
  let K₃ : ℝ := A_sob ^ 2 * c_lo ^ (-2 * s)
  let K₄ : ℝ := 4 * M_f ^ 2 * gammaConst d α * (m.factorial : ℝ) * K_exp ^ m * (2 * c_hi) ^ d
  let C : ℝ := max 1 (K₁ + K₂ + K₃ + K₄)
  let n₀ : ℕ := max 1 (max n₁ (Nat.ceil ((T_N / c_lo) ^ (2 * s + (d : ℝ)))))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), n₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_n1 : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_ceil : (T_N / c_lo) ^ (2 * s + (d : ℝ)) ≤ (n : ℝ) :=
    (Nat.ceil_le.mp (((le_max_right _ _).trans (le_max_right _ _)).trans hn))
  obtain ⟨hN_lo, hN_hi⟩ := hN n hn_n1
  have hT_le_n : T_N / c_lo ≤ (n : ℝ) ^ α_exp := by
    have hpow := Real.rpow_le_rpow (by positivity) hn_ceil hα_exp_pos.le
    rwa [← Real.rpow_mul (by positivity),
      show (2 * s + (d : ℝ)) * α_exp = 1 by dsimp [α_exp]; field_simp [h2sd_pos.ne'],
      Real.rpow_one] at hpow
  have hT_le_N : T_N ≤ (N n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hT_le_n hc_lo.le
    rw [mul_div_cancel₀ _ hc_lo.ne'] at this
    exact this.trans hN_lo
  have h4_le_N : (4 : ℝ) ≤ (N n : ℝ) := hT_N_ge4.trans hT_le_N
  have hN_ge4 : 4 ≤ N n := by exact_mod_cast h4_le_N
  have hN_ge2 : 2 ≤ N n := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N n : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N n : ℝ) := by positivity
  have h1_lt_N : (1 : ℝ) < (N n : ℝ) := by linarith
  have hlog_cond : B_log ≤ (N n : ℝ) / Real.log (N n) := by
    have hsq : (2 * B_log) ^ 2 ≤ (N n : ℝ) :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (le_max_left B_log 1)
        zero_le_two) 2).trans hT_le_N
    have hsqrt : 2 * B_log ≤ Real.sqrt (N n : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    exact (by linarith : B_log ≤ Real.sqrt (N n : ℝ) / 2).trans
      (sqrt_div_two_le_div_log h1_lt_N)
  have hr : (d : ℝ) / 2 < s + (d : ℝ) / 2 := by linarith
  have hu_cont : ContinuousOn (realBoxEval u) (unitCube d) :=
    (continuous_realBoxEval hr u).continuousOn
  have hE_proj_bound :
      jacobiWeightedNormSq d α
        (fun x ↦ realBoxEval u x - jacobiProj d α (N n) (realBoxEval u) x) ≤
        A_sob ^ 2 * (N n : ℝ) ^ (-2 * s) := by
    have hL2 : jacobiWeightedNorm d α
        (fun x ↦ realBoxEval u x - jacobiProj d α (N n) (realBoxEval u) x) ≤
        A_sob * (N n : ℝ) ^ (-s) :=
      (hsob hs hN_ge2 hlog_cond u).trans_eq (by dsimp [A_sob]; ring)
    rw [← jacobiWeightedNorm_sq]
    have hsq := pow_le_pow_left₀ (jacobiWeightedNorm_nonneg _ _ _) hL2 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((N n : ℝ) ^ (-s)) 2, ← Real.rpow_mul hN_pos.le]
    congr 2; push_cast; ring
  have hN_neg2s : (N n : ℝ) ^ (-2 * s) ≤
      c_lo ^ (-2 * s) * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hN_lo (by linarith : -2 * s ≤ 0)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow hc_lo.le (by positivity), ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  have hN1_le_hi : (N n : ℝ) + 1 ≤ 2 * c_hi * (n : ℝ) ^ α_exp := by linarith
  have hcard_div_n : (((N n + 1) ^ d : ℕ) : ℝ) / (n : ℝ) ≤
      (2 * c_hi) ^ d * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
    have hpow1 : (((N n + 1) ^ d : ℕ) : ℝ) ≤ (2 * c_hi) ^ d * (n : ℝ) ^ ((d : ℝ) * α_exp) := by
      have hcast : (((N n + 1) ^ d : ℕ) : ℝ) = ((N n : ℝ) + 1) ^ d := by push_cast; rfl
      rw [hcast]
      refine (pow_le_pow_left₀ (by positivity) hN1_le_hi d).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α_exp) d, ← Real.rpow_mul hn_pos.le,
        mul_comm α_exp (d : ℝ)]
    have hexp_eq : (n : ℝ) ^ ((d : ℝ) * α_exp) / (n : ℝ) =
        (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      congr 1; dsimp [α_exp]; field_simp [h2sd_pos.ne']; ring
    calc (((N n + 1) ^ d : ℕ) : ℝ) / (n : ℝ)
        ≤ ((2 * c_hi) ^ d * (n : ℝ) ^ ((d : ℝ) * α_exp)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hpow1 hn_pos.le
      _ = (2 * c_hi) ^ d * ((n : ℝ) ^ ((d : ℝ) * α_exp) / (n : ℝ)) := by ring
      _ = (2 * c_hi) ^ d * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by rw [hexp_eq]
  have hTerm2_inner :
      (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 1)) ^ d *
          jacobiWeightedNormSq d α
            (fun x ↦ realBoxEval u x - jacobiProj d α (N n) (realBoxEval u) x) ≤
        (christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d * A_sob ^ 2 := by
    have h2a1 : 0 ≤ 2 * α + 1 := by linarith
    have hN1_pow : ((N n : ℝ) + 1) ^ (2 * α + 1) ≤
        (2 : ℝ) ^ (2 * α + 1) * (N n : ℝ) ^ (2 * α + 1) :=
      (Real.rpow_le_rpow (by positivity) (by linarith) h2a1).trans_eq
        (Real.mul_rpow zero_le_two hN_pos.le)
    have hchr_pow : (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 1)) ^ d ≤
        (christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d *
          (N n : ℝ) ^ ((d : ℝ) * (2 * α + 1)) := by
      have h1 : christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 1) ≤
          (christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) * (N n : ℝ) ^ (2 * α + 1) := by
        nlinarith [(christoffelConstant_pos α).le]
      refine (pow_le_pow_left₀ (mul_nonneg (christoffelConstant_pos α).le (by positivity))
        h1 d).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((N n : ℝ) ^ (2 * α + 1)) d,
        ← Real.rpow_mul hN_pos.le, mul_comm (2 * α + 1) (d : ℝ)]
    have hN_exp_le : (N n : ℝ) ^ ((d : ℝ) * (2 * α + 1) - 2 * s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
    calc (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 1)) ^ d *
            jacobiWeightedNormSq d α
              (fun x ↦ realBoxEval u x - jacobiProj d α (N n) (realBoxEval u) x)
        ≤ ((christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d *
              (N n : ℝ) ^ ((d : ℝ) * (2 * α + 1))) *
            (A_sob ^ 2 * (N n : ℝ) ^ (-2 * s)) :=
          mul_le_mul hchr_pow hE_proj_bound (jacobiWeightedNormSq_nonneg _)
            (by positivity [christoffelConstant_pos α])
      _ = (christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d * A_sob ^ 2 *
            ((N n : ℝ) ^ ((d : ℝ) * (2 * α + 1)) * (N n : ℝ) ^ (-2 * s)) := by ring
      _ = (christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d * A_sob ^ 2 *
            (N n : ℝ) ^ ((d : ℝ) * (2 * α + 1) - 2 * s) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ (christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d * A_sob ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hN_exp_le (by positivity [christoffelConstant_pos α])
      _ = (christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d * A_sob ^ 2 := by ring
  have hexp_tail :
      Real.exp (- (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
          (2 * (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤
        (m.factorial : ℝ) * K_exp ^ m / (n : ℝ) := by
    have h2a2 : 0 ≤ 2 * α + 2 := by linarith
    have hpow_B : 2 * (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2)) ^ d ≤
        (K_exp / 4) * (n : ℝ) ^ ((d : ℝ) * (2 * α + 2) * α_exp) := by
      have h1 : ((N n : ℝ) + 1) ^ (2 * α + 2) ≤
          (2 * c_hi) ^ (2 * α + 2) * (n : ℝ) ^ ((2 * α + 2) * α_exp) :=
        (Real.rpow_le_rpow (by positivity) hN1_le_hi h2a2).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
            mul_comm α_exp (2 * α + 2)])
      have h2 : christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2) ≤
          (christoffelConstant α * (2 * c_hi) ^ (2 * α + 2)) *
            (n : ℝ) ^ ((2 * α + 2) * α_exp) := by
        nlinarith [(christoffelConstant_pos α).le]
      have h3 : (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2)) ^ d ≤
          (christoffelConstant α * (2 * c_hi) ^ (2 * α + 2)) ^ d *
            (n : ℝ) ^ ((d : ℝ) * (2 * α + 2) * α_exp) := by
        refine (pow_le_pow_left₀ (mul_nonneg (christoffelConstant_pos α).le (by positivity))
          h2 d).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 * α + 2) * α_exp)) d,
          ← Real.rpow_mul hn_pos.le]
        congr 2; ring
      dsimp [K_exp]; linarith
    let x_exp : ℝ := K_exp⁻¹ * (n : ℝ) ^ r_exp
    have hx_exp_pos : 0 < x_exp := by dsimp [x_exp]; positivity
    have hdiv_ge : x_exp ≤ (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
        (2 * (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2)) ^ d) := by
      have hden_pos : 0 < 2 * (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2)) ^ d := by
        positivity [christoffelConstant_pos α]
      have hr_eq : (n : ℝ) / (n : ℝ) ^ ((d : ℝ) * (2 * α + 2) * α_exp) = (n : ℝ) ^ r_exp := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        congr 1; dsimp [α_exp, r_exp]; field_simp [h2sd_pos.ne']; ring
      have h_eq : (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
          ((K_exp / 4) * (n : ℝ) ^ ((d : ℝ) * (2 * α + 2) * α_exp)) = x_exp := by
        dsimp [x_exp]; rw [← hr_eq]; field_simp [hK_exp_pos.ne']; ring
      exact h_eq.symm.trans_le (div_le_div_of_nonneg_left (by positivity) hden_pos hpow_B)
    have hexp_le : Real.exp (- (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
        (2 * (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤ Real.exp (-x_exp) :=
      Real.exp_le_exp.mpr (by
        rw [neg_mul, neg_div]
        exact neg_le_neg hdiv_ge)
    have hm_bound := Real.pow_div_factorial_le_exp x_exp hx_exp_pos.le m
    have hexp_neg_le : Real.exp (-x_exp) ≤ (m.factorial : ℝ) / x_exp ^ m := by
      rw [Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos x_exp) (pow_pos hx_exp_pos m), one_mul]
      exact (div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hm_bound
    have hx_pow_eq : (m.factorial : ℝ) / x_exp ^ m =
        (m.factorial : ℝ) * K_exp ^ m * (n : ℝ) ^ (-((m : ℝ) * r_exp)) := by
      dsimp [x_exp]
      rw [mul_pow, inv_pow, ← Real.rpow_natCast ((n : ℝ) ^ r_exp) m, ← Real.rpow_mul hn_pos.le,
        Real.rpow_neg hn_pos.le, mul_comm r_exp (m : ℝ)]
      field_simp [hK_exp_pos.ne']
    have hn_neg1 : (n : ℝ) ^ (-((m : ℝ) * r_exp)) ≤ (n : ℝ)⁻¹ := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : -((m : ℝ) * r_exp) ≤ -1)
      rwa [Real.rpow_neg_one] at h1
    calc Real.exp (- (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
            (2 * (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2)) ^ d))
        ≤ Real.exp (-x_exp) := hexp_le
      _ ≤ (m.factorial : ℝ) / x_exp ^ m := hexp_neg_le
      _ = (m.factorial : ℝ) * K_exp ^ m * (n : ℝ) ^ (-((m : ℝ) * r_exp)) := hx_pow_eq
      _ ≤ (m.factorial : ℝ) * K_exp ^ m * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hn_neg1 (by positivity)
      _ = (m.factorial : ℝ) * K_exp ^ m / (n : ℝ) := by rw [div_eq_mul_inv]
  intro Ω _ μ X ε hX_ind hX_law hε_ind hXε_ind hε_memLp hε_mean hε_var Y
  have hrisk := truncJacobiEstimator_l2_risk hn1 hα (N n) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (hu_cont.aestronglyMeasurable (measurableSet_unitCube d))
    ((ae_restrict_mem (measurableSet_unitCube d)).mono hf_bdd) hX_ind hX_law hε_ind hXε_ind
    hε_memLp hε_mean hε_var
  have hquarter : (((N n + 1) ^ d : ℕ) : ℝ) / ((n : ℝ) * (1 - (1 / 2 : ℝ)) ^ 2) =
      4 * ((((N n + 1) ^ d : ℕ) : ℝ) / (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  have hT12 :
      (((N n + 1) ^ d : ℕ) : ℝ) / ((n : ℝ) * (1 - (1 / 2 : ℝ)) ^ 2) *
          (gammaConst d α * σ ^ 2 +
            (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 1)) ^ d *
              jacobiWeightedNormSq d α
                (fun x ↦ realBoxEval u x - jacobiProj d α (N n) (realBoxEval u) x)) ≤
        (K₁ + K₂) * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
    rw [hquarter]
    have hinner : gammaConst d α * σ ^ 2 +
        (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 1)) ^ d *
          jacobiWeightedNormSq d α
            (fun x ↦ realBoxEval u x - jacobiProj d α (N n) (realBoxEval u) x) ≤
        gammaConst d α * σ ^ 2 + (christoffelConstant α * (2 : ℝ) ^ (2 * α + 1)) ^ d * A_sob ^ 2 :=
      add_le_add_right hTerm2_inner _
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hcard_div_n zero_le_four) hinner
      (add_nonneg (mul_nonneg (gammaConst_pos d hα_gt).le (sq_nonneg σ))
        (mul_nonneg (pow_nonneg (mul_nonneg (christoffelConstant_pos α).le (by positivity)) d)
          (jacobiWeightedNormSq_nonneg _))) (by positivity)
    refine hprod.trans_eq ?_
    dsimp [K₁, K₂]; ring
  have hT3 :
      jacobiWeightedNormSq d α
          (fun x ↦ realBoxEval u x - jacobiProj d α (N n) (realBoxEval u) x) ≤
        K₃ * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
    refine hE_proj_bound.trans ((mul_le_mul_of_nonneg_left hN_neg2s (sq_nonneg A_sob)).trans_eq ?_)
    dsimp [K₃]; ring
  have hT4 :
      4 * M_f ^ 2 * (((N n + 1) ^ d : ℕ) : ℝ) * gammaConst d α *
          Real.exp (- (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
            (2 * (christoffelConstant α * ((N n : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤
        K₄ * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_tail
      (by positivity [ (gammaConst_pos d hα_gt).le] :
        0 ≤ 4 * M_f ^ 2 * (((N n + 1) ^ d : ℕ) : ℝ) * gammaConst d α)
    have h2 : 4 * M_f ^ 2 * (((N n + 1) ^ d : ℕ) : ℝ) * gammaConst d α *
          ((m.factorial : ℝ) * K_exp ^ m / (n : ℝ)) =
        (4 * M_f ^ 2 * gammaConst d α * (m.factorial : ℝ) * K_exp ^ m) *
          ((((N n + 1) ^ d : ℕ) : ℝ) / (n : ℝ)) := by ring
    rw [h2] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hcard_div_n
      (by positivity [(gammaConst_pos d hα_gt).le])).trans_eq ?_)
    dsimp [K₄]; ring
  have htot :
      ∫ ω, jacobiWeightedNormSq d α
          (fun x ↦ realBoxEval u x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) ∂μ ≤
        (K₁ + K₂ + K₃ + K₄) * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
    calc ∫ ω, jacobiWeightedNormSq d α
            (fun x ↦ realBoxEval u x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) ∂μ
        ≤ _ := hrisk
      _ ≤ (K₁ + K₂) * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) +
            K₃ * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) +
            K₄ * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := add_le_add (add_le_add hT12 hT3) hT4
      _ = (K₁ + K₂ + K₃ + K₄) * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by ring
  exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Corollary 1 (`N n = ⌈n ^ (1 / (2s + d))⌉₊`)**: concrete specialization of
`truncJacobiEstimator_sobolev_minimax_rate` using the explicit ceiling truncation degree. -/
theorem truncJacobiEstimator_sobolev_minimax_rate_ceil (d : ℕ) {α s M_f σ : ℝ}
    (hα : -1 / 2 ≤ α) (hs : 0 < s) (hs_cond : (d : ℝ) * (α + 1 / 2) < s)
    (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2))
    (hf_bdd : ∀ x ∈ unitCube d, |realBoxEval u x| ≤ M_f) :
    let N : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (1 / (2 * s + (d : ℝ))))
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {X : Fin n → Ω → Fin d → ℝ} {ε : Fin n → Ω → ℝ},
        iIndepFun X μ →
        (∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ) →
        iIndepFun ε μ →
        IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ →
        (∀ i : Fin n, MemLp (ε i) 2 μ) →
        (∀ i : Fin n, ∫ ω, ε i ω ∂μ = 0) →
        (∀ i : Fin n, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2) →
        let Y : Fin n → Ω → ℝ := fun i ω ↦ realBoxEval u (X i ω) + ε i ω
        ∫ ω, jacobiWeightedNormSq d α
            (fun x ↦ realBoxEval u x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) ∂μ ≤
          C * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) := by
  intro N
  have hN : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) * (n : ℝ) ^ (1 / (2 * s + (d : ℝ))) ≤ (N n : ℝ) ∧
      (N n : ℝ) ≤ (2 : ℝ) * (n : ℝ) ^ (1 / (2 * s + (d : ℝ))) := fun n hn ↦ by
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * s + (d : ℝ))) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    refine ⟨(one_mul _).trans_le (Nat.le_ceil _), ?_⟩
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  exact truncJacobiEstimator_sobolev_minimax_rate d hα hs hs_cond zero_lt_one (by norm_num) hN u
    hf_bdd

end Papers.arxiv_2202_01283

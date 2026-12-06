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
import Mathlib.MeasureTheory.Integral.Pi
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
* `not_corollary1_one_sided_schedule`: witness showing that a one-sided schedule
  `1 ≤ N n ≤ c_hi * n ^ (1 / (2s + d))` (`N = O(n ^ (1 / (2s + d)))` from the paper's proof)
  does not yield the `O(n ^ (-2s / (2s + d)))` risk rate without a matching lower bound
  `c_lo * n ^ (1 / (2s + d)) ≤ N n`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* Section 3, Corollary 1: `truncJacobiEstimator_sobolev_minimax_rate`,
  `truncJacobiEstimator_sobolev_minimax_rate_ceil`, `not_corollary1_one_sided_schedule`.

## Formalization notes

See `Papers/arxiv_2202_01283/README.md` (`## Formalization Notes`) for Theorem 3–4 and Corollary 1
adjustments.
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
  let A_sob : ℝ := C_sob * Real.sqrt ((d : ℝ) / (2 * s)) * ‖u‖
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

private lemma poly_eval_eq_of_natDegree_le_one {p : Polynomial ℝ} (hp : p.natDegree ≤ 1) (t : ℝ) :
    p.eval t = p.coeff 0 + p.coeff 1 * t := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i =
      ∑ i ∈ Finset.range 2, p.coeff i * t ^ i := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
  rw [← Polynomial.coe_evalRingHom t, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma cos_sub_clamp_linear_sq_ge (a b : ℝ) :
    ∃ u₁ u₂ : ℝ, 0 ≤ u₁ ∧ u₂ ≤ 1 ∧ u₂ - u₁ = 1 / 8 ∧ ∀ t ∈ Set.Ioo u₁ u₂,
      (1 / 4 : ℝ) ≤ (Real.cos (2 * Real.pi * t) - max (-1) (min 1 (a + b * t))) ^ 2 := by
  let L : ℝ → ℝ := fun t ↦ a + b * t
  have hL_eq : ∀ t : ℝ, L t = L (1 / 2) + b * (t - 1 / 2) := fun t ↦ by dsimp [L]; ring
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; linarith
  by_cases hL0 : 0 ≤ L (1 / 2)
  · by_cases hb0 : 0 ≤ b
    · refine ⟨1 / 2, 5 / 8, by norm_num, by norm_num, by norm_num, fun t ht ↦ ?_⟩
      have hLt : 0 ≤ L t := by rw [hL_eq t]; nlinarith [ht.1]
      have hcl : 0 ≤ max (-1) (min 1 (L t)) := le_max_of_le_right (le_min zero_le_one hLt)
      have hθ0 : 0 ≤ 2 * Real.pi * t - Real.pi := by nlinarith [ht.1, Real.pi_pos]
      have hθ1 : 2 * Real.pi * t - Real.pi ≤ Real.pi / 4 := by nlinarith [ht.2, Real.pi_pos]
      have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * t - Real.pi) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ1
      have hcos_eq : Real.cos (2 * Real.pi * t) = -Real.cos (2 * Real.pi * t - Real.pi) := by
        conv_lhs =>
          rw [show 2 * Real.pi * t = (2 * Real.pi * t - Real.pi) + Real.pi by ring,
            Real.cos_add_pi]
      have hdiff : Real.cos (2 * Real.pi * t) - max (-1) (min 1 (L t)) ≤ -1 / 2 := by linarith
      nlinarith
    · refine ⟨3 / 8, 1 / 2, by norm_num, by norm_num, by norm_num, fun t ht ↦ ?_⟩
      have hLt : 0 ≤ L t := by rw [hL_eq t]; nlinarith [ht.2]
      have hcl : 0 ≤ max (-1) (min 1 (L t)) := le_max_of_le_right (le_min zero_le_one hLt)
      have hθ0 : 0 ≤ Real.pi - 2 * Real.pi * t := by nlinarith [ht.2, Real.pi_pos]
      have hθ1 : Real.pi - 2 * Real.pi * t ≤ Real.pi / 4 := by nlinarith [ht.1, Real.pi_pos]
      have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi - 2 * Real.pi * t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ1
      have hcos_eq : Real.cos (2 * Real.pi * t) = -Real.cos (Real.pi - 2 * Real.pi * t) := by
        conv_lhs =>
          rw [show 2 * Real.pi * t = Real.pi - (Real.pi - 2 * Real.pi * t) by ring,
            Real.cos_pi_sub]
      have hdiff : Real.cos (2 * Real.pi * t) - max (-1) (min 1 (L t)) ≤ -1 / 2 := by linarith
      nlinarith
  · by_cases hb0 : 0 ≤ b
    · refine ⟨0, 1 / 8, by norm_num, by norm_num, by norm_num, fun t ht ↦ ?_⟩
      have hLt : L t ≤ 0 := by rw [hL_eq t]; nlinarith [ht.2]
      have hcl : max (-1) (min 1 (L t)) ≤ 0 := max_le (by norm_num) (min_le_of_right_le hLt)
      have hθ0 : 0 ≤ 2 * Real.pi * t := by nlinarith [ht.1, Real.pi_pos]
      have hθ1 : 2 * Real.pi * t ≤ Real.pi / 4 := by nlinarith [ht.2, Real.pi_pos]
      have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ1
      have hdiff : 1 / 2 ≤ Real.cos (2 * Real.pi * t) - max (-1) (min 1 (L t)) := by linarith
      nlinarith
    · refine ⟨7 / 8, 1, by norm_num, by norm_num, by norm_num, fun t ht ↦ ?_⟩
      have hLt : L t ≤ 0 := by rw [hL_eq t]; nlinarith [ht.1]
      have hcl : max (-1) (min 1 (L t)) ≤ 0 := max_le (by norm_num) (min_le_of_right_le hLt)
      have hθ0 : 0 ≤ 2 * Real.pi - 2 * Real.pi * t := by nlinarith [ht.2, Real.pi_pos]
      have hθ1 : 2 * Real.pi - 2 * Real.pi * t ≤ Real.pi / 4 := by nlinarith [ht.1, Real.pi_pos]
      have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi - 2 * Real.pi * t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ1
      have hcos_eq : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi - 2 * Real.pi * t) := by
        conv_lhs =>
          rw [show 2 * Real.pi * t = 2 * Real.pi - (2 * Real.pi - 2 * Real.pi * t) by ring,
            Real.cos_two_pi_sub]
      have hdiff : 1 / 2 ≤ Real.cos (2 * Real.pi * t) - max (-1) (min 1 (L t)) := by linarith
      nlinarith

private lemma two_le_omegaWeight_neg_half {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (2 : ℝ) ≤ omegaWeight (-1 / 2) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hprod_pos : 0 < t * (1 - t) := mul_pos ht0 ht1
  have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hsqrt_pos : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr hprod_pos
  have hsqrt_le : Real.sqrt (t * (1 - t)) ≤ 1 / 2 :=
    (Real.sqrt_le_sqrt hprod_le).trans_eq (by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  rw [omegaWeight_def, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht0.le,
    Real.rpow_neg ht1.le, ← mul_inv, ← Real.mul_rpow ht0.le ht1.le, ← Real.sqrt_eq_rpow,
    inv_eq_one_div, le_div_iff₀ hsqrt_pos]
  linarith

/-- **Corollary 1 one-sided schedule necessity witness**: choosing only an upper-bounded
truncation degree `1 ≤ N n ≤ c_hi * n ^ (1 / (2s + d))` (`N = O(n ^ (1 / (2s + d)))`, as
written in the paper's proof of Corollary 1) does not yield the `O(n ^ (-2s / (2s + d)))`
convergence rate without a matching lower bound `c_lo * n ^ (1 / (2s + d)) ≤ N n`. Concretely,
at `d = 1, α = -1 / 2, s = 1, M_f = 1, σ = 0, c_hi = 1, N n = 1` and `u₀(x) = cos(2π x₀)`,
the expected `L²(ω_α)` risk stays at least `1 / 16` for all `n ≥ 1`. -/
theorem not_corollary1_one_sided_schedule :
    let d : ℕ := 1; let α : ℝ := -1 / 2; let s : ℝ := 1;
    let M_f : ℝ := 1; let σ : ℝ := 0; let c_hi : ℝ := 1; let N : ℕ → ℕ := fun _ ↦ 1;
    let u₀ : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2) :=
      PeriodicBox.single (unitLen d) (s + (d : ℝ) / 2) (fun _ ↦ 1) (1 / 2 : ℂ) +
      PeriodicBox.single (unitLen d) (s + (d : ℝ) / 2) (fun _ ↦ -1) (1 / 2 : ℂ);
    (-1 / 2 ≤ α) ∧ 0 < s ∧ (d : ℝ) * (α + 1 / 2) < s ∧ 0 < c_hi ∧
      (∀ n ≥ 1, 1 ≤ N n ∧ (N n : ℝ) ≤ c_hi * (n : ℝ) ^ (1 / (2 * s + (d : ℝ)))) ∧
      PeriodicBox.conj u₀ = u₀ ∧ (∀ x ∈ unitCube d, |realBoxEval u₀ x| ≤ M_f) ∧
      ∀ C : ℝ, ∀ n₀ : ℕ, ∃ n ≥ max 1 n₀,
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X : Fin n → Ω → Fin d → ℝ) (ε : Fin n → Ω → ℝ),
          IsProbabilityMeasure μ ∧
          iIndepFun X μ ∧ (∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ) ∧
          iIndepFun ε μ ∧ IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ ∧
          (∀ i : Fin n, MemLp (ε i) 2 μ) ∧
          (∀ i : Fin n, ∫ ω, ε i ω ∂μ = 0) ∧
          (∀ i : Fin n, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2) ∧
          (let Y : Fin n → Ω → ℝ := fun i ω ↦ realBoxEval u₀ (X i ω) + ε i ω;
            C * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) <
              ∫ ω, jacobiWeightedNormSq d α (fun x ↦
                realBoxEval u₀ x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) ∂μ) := by
  intro d α s M_f σ c_hi N u₀
  have hα_gt : (-1 : ℝ) < α := by norm_num [α]
  have hr : (d : ℝ) / 2 < s + (d : ℝ) / 2 := by norm_num [d, s]
  have hconj : PeriodicBox.conj u₀ = u₀ := by
    ext k
    simp only [u₀, PeriodicBox.conj_coeff, PeriodicBox.add_coeff, PeriodicBox.single_coeff]
    have he1 : (-k = fun _ : Fin d ↦ (1 : ℤ)) ↔ (k = fun _ : Fin d ↦ (-1 : ℤ)) := by
      simp [funext_iff, neg_eq_iff_eq_neg]
    have he2 : (-k = fun _ : Fin d ↦ (-1 : ℤ)) ↔ (k = fun _ : Fin d ↦ (1 : ℤ)) := by
      simp [funext_iff, neg_eq_iff_eq_neg]
    have hc_ite : ∀ (P : Prop) [Decidable P],
        (starRingEnd ℂ) (if P then (1 / 2 : ℂ) else 0) = if P then (1 / 2 : ℂ) else 0 :=
      fun P _ ↦ by split_ifs <;> simp [Complex.ext_iff]
    rw [map_add, hc_ite _, hc_ite _]
    simp only [he1, he2]
    ring
  have heval0 : ∀ x : Fin 1 → ℝ, realBoxEval u₀ x = Real.cos (2 * Real.pi * x 0) := fun x ↦ by
    have htu : toUnitBox u₀ =
        PeriodicBox.single (fun j ↦ unitLen d j - zeroVec d j) (s + (d : ℝ) / 2)
          (fun _ ↦ 1) (1 / 2 : ℂ) +
        PeriodicBox.single (fun j ↦ unitLen d j - zeroVec d j) (s + (d : ℝ) / 2)
          (fun _ ↦ -1) (1 / 2 : ℂ) := by
      ext k; simp [u₀, toUnitBox_coeff, PeriodicBox.add_coeff, PeriodicBox.single_coeff]
    rw [realBoxEval_def, htu, PeriodicBox.eval_add (zeroVec d) (unitLen d) hr,
      PeriodicBox.eval_single, PeriodicBox.eval_single, boxChar_eq_prod_1d, boxChar_eq_prod_1d,
      Fin.prod_univ_one, Fin.prod_univ_one, Complex.add_re, Complex.mul_re, Complex.mul_re]
    have h12 : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h12.1, h12.2, zero_mul, sub_zero, zero_mul, sub_zero,
      show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x 0 : ℂ) =
        ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (x 0 : ℂ) =
        ((-(2 * Real.pi * x 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have hN_sched : ∀ n ≥ 1, 1 ≤ N n ∧ (N n : ℝ) ≤ c_hi * (n : ℝ) ^ (1 / (2 * s + (d : ℝ))) :=
    fun n hn ↦ ⟨le_rfl, by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * s + (d : ℝ))) :=
        Real.one_le_rpow hn1 (by norm_num [s, d])
      dsimp [N, c_hi]
      linarith⟩
  have hu_bdd : ∀ x ∈ unitCube d, |realBoxEval u₀ x| ≤ M_f := fun x _ ↦ by
    rw [heval0 x]; exact Real.abs_cos_le_one _
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hN_sched, hconj, hu_bdd,
    fun C n₀ ↦ ?_⟩
  let C_pos : ℝ := max C 0
  let n : ℕ := max 1 (max n₀ (Nat.ceil ((16 * C_pos + 1) ^ 2)))
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn_max : max 1 n₀ ≤ n := max_le hn1 ((le_max_left _ _).trans (le_max_right _ _))
  have hn_ceil : (16 * C_pos + 1) ^ 2 ≤ (n : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans (le_max_right _ _))
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := by linarith
  let Ω : Type := Fin n → Fin 1 → ℝ
  have hprob_beta : IsProbabilityMeasure (betaProdMeasure 1 (-1 / 2)) :=
    isProbabilityMeasure_betaProdMeasure 1 (by norm_num)
  let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ betaProdMeasure 1 (-1 / 2)
  have hprob_μ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let X : Fin n → Ω → Fin 1 → ℝ := fun i ω ↦ ω i
  let ε : Fin n → Ω → ℝ := fun _ _ ↦ 0
  have hX_ind : iIndepFun X μ := ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX_law : ∀ i : Fin n, HasLaw (X i) (betaProdMeasure 1 (-1 / 2)) μ := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure 1 (-1 / 2)) i).hasLaw
  have hε_ind : iIndepFun ε μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S E _
    by_cases h0 : ∀ i ∈ S, (0 : ℝ) ∈ E i
    · have hinter : (⋂ i ∈ S, (ε i) ⁻¹' E i) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true, ε]
        exact h0
      have hprod : ∏ i ∈ S, μ ((ε i) ⁻¹' E i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          rw [show (ε i) ⁻¹' E i = Set.univ by ext ω; simp [ε, h0 i hi], measure_univ]
      rw [hinter, measure_univ, hprod]
    · push Not at h0
      obtain ⟨i₀, hi₀, hnot⟩ := h0
      have hinter : (⋂ i ∈ S, (ε i) ⁻¹' E i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall, ε]
        exact ⟨i₀, hi₀, hnot⟩
      have hprod : ∏ i ∈ S, μ ((ε i) ⁻¹' E i) = 0 :=
        Finset.prod_eq_zero hi₀ (by
          rw [show (ε i₀) ⁻¹' E i₀ = ∅ by ext ω; simp [ε, hnot], measure_empty])
      rw [hinter, measure_empty, hprod]
  have hXε_ind : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ :=
    ProbabilityTheory.indepFun_const_right (fun ω i ↦ X i ω) (0 : Fin n → ℝ)
  have hε_memLp : ∀ i : Fin n, MemLp (ε i) 2 μ := fun _ ↦ MemLp.zero
  have hε_mean : ∀ i : Fin n, ∫ ω, ε i ω ∂μ = 0 := fun _ ↦ integral_zero _ _
  have hε_var : ∀ i : Fin n, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2 := fun _ ↦ by simp [ε, σ]
  let Y : Fin n → Ω → ℝ := fun i ω ↦ realBoxEval u₀ (X i ω) + ε i ω
  have hpt_ge : ∀ ω : Ω, (1 / 16 : ℝ) ≤ jacobiWeightedNormSq d α
      (fun x ↦ realBoxEval u₀ x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) := by
    intro ω
    let p : Polynomial ℝ := ∑ m : Fin 1 → Fin 2,
      Polynomial.C (jacobiOlsCoeffs α 1 (X · ω) (Y · ω) m /
        Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) (m 0).val)) *
      shiftedJacobiPoly ℝ (α + 1) (α + 1) (m 0).val
    have hp_deg : p.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m _ ↦ ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [shiftedJacobiPoly_def]
      refine (Polynomial.natDegree_comp_le).trans ?_
      have h1 := Polynomial.natDegree_jacobiPoly_le ℝ (α + 1 - 1) (α + 1 - 1) (m 0).val
      have h2 : (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C (1 : ℝ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
          Polynomial.natDegree_X_le) (by simp))
      have hm1 : (m 0).val ≤ 1 := by omega
      calc (jacobiPoly ℝ (α + 1 - 1) (α + 1 - 1) (m 0).val).natDegree *
              (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C (1 : ℝ)).natDegree
          ≤ (m 0).val * 1 := Nat.mul_le_mul h1 h2
        _ ≤ 1 := by omega
    have hp_eq : ∀ t : ℝ, jacobiOlsEstimator α 1 (X · ω) (Y · ω) (fun _ ↦ t) = p.eval t :=
      fun t ↦ by
        rw [jacobiOlsEstimator_def]
        dsimp only [d, α, p]
        rw [← Polynomial.coe_evalRingHom t, map_sum]
        simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, tensorJacobiBasis_def,
          Fin.prod_univ_one, normShiftedJacobi_def]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    have hL_eq : ∀ t : ℝ, jacobiOlsEstimator α 1 (X · ω) (Y · ω) (fun _ ↦ t) =
        p.coeff 0 + p.coeff 1 * t := fun t ↦ by
      rw [hp_eq t, poly_eval_eq_of_natDegree_le_one hp_deg t]
    obtain ⟨u₁, u₂, hu₁, hu₂, hlen, hcos_sq⟩ :=
      cos_sub_clamp_linear_sq_ge (p.coeff 0) (p.coeff 1)
    let diff1d : ℝ → ℝ :=
      fun t ↦ Real.cos (2 * Real.pi * t) - max (-1) (min 1 (p.coeff 0 + p.coeff 1 * t))
    let g1d : ℝ → ℝ := fun t ↦ diff1d t ^ 2 * omegaWeight (-1 / 2) t
    have hdiff_cont : Continuous diff1d :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.max (continuous_const.min
          (continuous_const.add (continuous_const.mul continuous_id))))
    have hint_Icc : IntegrableOn g1d (Set.Icc (0 : ℝ) 1) volume :=
      integrable_continuousOn_mul_omegaWeight (by norm_num) (hdiff_cont.pow 2).continuousOn
    let S : Set ℝ := Set.Ioo u₁ u₂
    have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨hu₁.trans ht.1.le, ht.2.le.trans hu₂⟩
    have hS_Ioo01 : S ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨hu₁.trans_lt ht.1, ht.2.trans_le hu₂⟩
    have hS_lb : ∀ t ∈ S, (1 / 2 : ℝ) ≤ g1d t := fun t ht ↦ by
      have h1 : (1 / 4 : ℝ) ≤ diff1d t ^ 2 := hcos_sq t ht
      have h2 : (2 : ℝ) ≤ omegaWeight (-1 / 2) t := two_le_omegaWeight_neg_half (hS_Ioo01 ht)
      dsimp [g1d]
      nlinarith
    have hint_S : IntegrableOn g1d S volume := hint_Icc.mono_set hS_sub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) S volume :=
      integrableOn_const (hs := by simp [S, Real.volume_Ioo])
    have hS_mono : ∫ _ in S, (1 / 2 : ℝ) ≤ ∫ t in S, g1d t :=
      setIntegral_mono_on hconst_int hint_S measurableSet_Ioo hS_lb
    have hS_val : ∫ _ in S, (1 / 2 : ℝ) = (1 / 16 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, hlen,
        ENNReal.toReal_ofReal (by linarith)]
      norm_num
    have hnn_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g1d t := fun t ht ↦
      mul_nonneg (sq_nonneg _) (omegaWeight_nonneg ht.1 ht.2)
    have hmono_set : ∫ t in S, g1d t ≤ ∫ t in Set.Icc (0 : ℝ) 1, g1d t :=
      setIntegral_mono_set hint_Icc
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hnn_Icc t ht)
        (Filter.Eventually.of_forall fun _ h ↦ hS_sub h)
    have hnormSq_eq : jacobiWeightedNormSq d α
        (fun x ↦ realBoxEval u₀ x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) =
        ∫ t in Set.Icc (0 : ℝ) 1, g1d t := by
      dsimp only [d, α, N, M_f]
      rw [jacobiWeightedNormSq_def, unitCube_def, MeasureTheory.volume_pi,
        MeasureTheory.Measure.restrict_pi_pi]
      have hprod : (fun x : Fin 1 → ℝ ↦
            (realBoxEval u₀ x - truncJacobiEstimator (-1 / 2) 1 1 (X · ω) (Y · ω) x) ^ 2 *
              tensorWeight 1 (-1 / 2) x) =
          fun x : Fin 1 → ℝ ↦ ∏ j : Fin 1, g1d (x j) := funext fun x ↦ by
        have hx_eq : x = fun _ ↦ x 0 := funext fun j ↦ by rw [Fin.eq_zero j]
        rw [Fin.prod_univ_one]
        conv_lhs => rw [hx_eq]
        rw [tensorWeight_def, Fin.prod_univ_one, heval0,
          truncJacobiEstimator_eq_clamp (-1 / 2) 1 zero_le_one, hL_eq (x 0)]
      rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (fun _ t ↦ g1d t)]
      exact Fin.prod_univ_one _
    rw [hnormSq_eq]
    linarith
  have hint_risk : Integrable (fun ω : Ω ↦ jacobiWeightedNormSq d α
      (fun x ↦ realBoxEval u₀ x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x)) μ := by
    let κ := Fin 1 → Fin 2
    let ν := volume.restrict (unitCube 1)
    let F_int : (κ → ℝ) → (Fin 1 → ℝ) → ℝ := fun c x ↦
      (realBoxEval u₀ x -
        max (-1) (min 1 (∑ m : κ, c m * tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m j).val) x))) ^ 2 *
        tensorWeight 1 (-1 / 2) x
    have hint_w : Integrable (fun x : Fin 1 → ℝ ↦ 4 * tensorWeight 1 (-1 / 2) x) ν :=
      integrableOn_mul_tensorWeight hα_gt (continuousOn_const (c := (4 : ℝ)))
    have hdiff_bdd : ∀ (c : κ → ℝ) (x : Fin 1 → ℝ),
        |realBoxEval u₀ x -
          max (-1) (min 1 (∑ m : κ, c m * tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m j).val) x))| ≤
          2 := fun c x ↦ by
      have hu : |max (-1) (min 1 (∑ m : κ,
          c m * tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m j).val) x))| ≤ 1 :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hf : |realBoxEval u₀ x| ≤ 1 := by rw [heval0 x]; exact Real.abs_cos_le_one _
      exact (abs_sub _ _).trans (by linarith)
    have hF_dom : ∀ c : κ → ℝ, ∀ᵐ x ∂ν, ‖F_int c x‖ ≤ 4 * tensorWeight 1 (-1 / 2) x := fun c ↦
      (ae_restrict_mem (measurableSet_unitCube 1)).mono fun x hx ↦ by
        dsimp only [F_int]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (tensorWeight_nonneg hx))]
        refine mul_le_mul_of_nonneg_right ?_ (tensorWeight_nonneg hx)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hdiff_bdd c x) 2
        rw [sq_abs] at hsq
        linarith
    have hw_meas : Measurable (tensorWeight 1 (-1 / 2)) := by
      have heq : tensorWeight 1 (-1 / 2) = fun x : Fin 1 → ℝ ↦
          (x 0) ^ (-1 / 2 : ℝ) * (1 - x 0) ^ (-1 / 2 : ℝ) := by
        ext x; simp [tensorWeight_def, omegaWeight_def]
      rw [heq]
      exact ((measurable_pi_apply 0).pow measurable_const).mul
        ((measurable_const.sub (measurable_pi_apply 0)).pow measurable_const)
    have hF_meas : ∀ c : κ → ℝ, AEStronglyMeasurable (F_int c) ν := fun c ↦ by
      have hc : Continuous (fun x : Fin 1 → ℝ ↦ realBoxEval u₀ x -
          max (-1) (min 1 (∑ m : κ, c m * tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m j).val) x))) :=
        (continuous_realBoxEval hr u₀).sub
          (continuous_const.max (continuous_const.min (by fun_prop)))
      exact ((hc.measurable.pow_const 2).mul hw_meas).aestronglyMeasurable
    have hL_c : Continuous (fun c : κ → ℝ ↦ ∫ x, F_int c x ∂ν) :=
      MeasureTheory.continuous_of_dominated hF_meas hF_dom hint_w
        (ae_of_all _ fun x ↦ by
          have hc : Continuous (fun c : κ → ℝ ↦ realBoxEval u₀ x -
              max (-1) (min 1 (∑ m : κ, c m *
                tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m j).val) x))) :=
            continuous_const.sub (continuous_const.max (continuous_const.min (by fun_prop)))
          exact (hc.pow 2).mul continuous_const)
    have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i ↦ measurable_pi_apply i
    have hY_meas : ∀ i : Fin n, Measurable (Y i) := fun i ↦
      ((continuous_realBoxEval hr u₀).measurable.comp (hX_meas i)).add measurable_const
    let _ : MeasurableSpace (Matrix (Fin n) κ ℝ) :=
      inferInstanceAs (MeasurableSpace (Fin n → κ → ℝ))
    let _ : MeasurableSpace (Matrix κ κ ℝ) :=
      inferInstanceAs (MeasurableSpace (κ → κ → ℝ))
    let _ : BorelSpace (Matrix κ κ ℝ) :=
      inferInstanceAs (BorelSpace (κ → κ → ℝ))
    have hF_m : Measurable (fun ω : Ω ↦ designMatrix (-1 / 2) 1 (X · ω)) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦ by
        simp only [designMatrix_apply]
        exact measurable_const.mul ((continuous_tensorJacobiBasis 1 (-1 / 2) _).measurable.comp
          (hX_meas i))
    have hG_m : Measurable (fun ω : Ω ↦ ProbabilityTheory.gramMatrix
        (designMatrix (-1 / 2) 1 (X · ω))) :=
      Measurable.of_eval fun m₁ ↦ Measurable.of_eval fun m₂ ↦ by
        simp only [ProbabilityTheory.gramMatrix_apply]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_apply m₁).comp ((measurable_pi_apply i).comp hF_m)).mul
            ((measurable_pi_apply m₂).comp ((measurable_pi_apply i).comp hF_m))
    have hGinv_m : Measurable (fun ω : Ω ↦
        (ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) 1 (X · ω)))⁻¹) := by
      classical
      refine Measurable.of_eval fun m₁ ↦ Measurable.of_eval fun m₂ ↦ ?_
      simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
      exact ((Continuous.matrix_det continuous_id).measurable.inv.comp hG_m).mul
        (((continuous_apply m₂).comp ((continuous_apply m₁).comp
          (Continuous.matrix_adjugate continuous_id))).measurable.comp hG_m)
    have hc_m : Measurable (fun ω : Ω ↦ jacobiOlsCoeffs (-1 / 2) 1 (X · ω) (Y · ω)) := by
      classical
      refine Measurable.of_eval fun m₁ ↦ ?_
      simp only [jacobiOlsCoeffs_def, ProbabilityTheory.multipleOlsEstimate_apply, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun m₂ _ ↦
        (((measurable_pi_apply m₂).comp ((measurable_pi_apply m₁).comp hGinv_m)).mul
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (((measurable_pi_apply m₂).comp ((measurable_pi_apply i).comp hF_m)).mul
              ((hY_meas i).const_mul _))))
    have hbd_ub : ∀ ω : Ω, jacobiWeightedNormSq d α
        (fun x ↦ realBoxEval u₀ x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) ≤
        4 * gammaConst 1 (-1 / 2) := fun ω ↦ by
      dsimp only [d, α, N, M_f]
      rw [jacobiWeightedNormSq_def, ← integral_unitCube_tensorWeight 1 hα_gt, ← integral_const_mul]
      simp_rw [truncJacobiEstimator_eq_clamp (-1 / 2) 1 zero_le_one, jacobiOlsEstimator_def]
      refine integral_mono_ae ?_ hint_w
        ((hF_dom _).mono fun _ hx ↦ (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hx))
      have hc : Continuous (fun x : Fin 1 → ℝ ↦ realBoxEval u₀ x -
          max (-1) (min 1 (∑ m : κ, jacobiOlsCoeffs (-1 / 2) 1 (X · ω) (Y · ω) m *
            tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m j).val) x))) :=
        (continuous_realBoxEval hr u₀).sub
          (continuous_const.max (continuous_const.min (by fun_prop)))
      exact (hint_w).mono' (((hc.measurable.pow_const 2).mul hw_meas).aestronglyMeasurable)
        ((hF_dom _).mono fun x hx ↦ hx)
    have hfun_eq : (fun ω : Ω ↦ jacobiWeightedNormSq d α
        (fun x ↦ realBoxEval u₀ x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x)) =
        fun ω ↦ ∫ x, F_int (jacobiOlsCoeffs (-1 / 2) 1 (X · ω) (Y · ω)) x ∂ν := by
      ext ω
      dsimp only [d, α, N, M_f, F_int, ν]
      rw [jacobiWeightedNormSq_def]
      congr 1; ext x
      rw [truncJacobiEstimator_eq_clamp (-1 / 2) 1 zero_le_one, jacobiOlsEstimator_def]
    rw [hfun_eq]
    refine Integrable.of_mem_Icc 0 (4 * gammaConst 1 (-1 / 2))
      (hL_c.measurable.comp hc_m).aemeasurable (ae_of_all _ fun ω ↦ ⟨?_, ?_⟩)
    · rw [← congrFun hfun_eq ω]; exact jacobiWeightedNormSq_nonneg _
    · rw [← congrFun hfun_eq ω]; exact hbd_ub ω
  have hrisk_ge : (1 / 16 : ℝ) ≤ ∫ ω : Ω, jacobiWeightedNormSq d α
      (fun x ↦ realBoxEval u₀ x - truncJacobiEstimator α (N n) M_f (X · ω) (Y · ω) x) ∂μ := by
    have hconst := integral_mono (integrable_const (1 / 16 : ℝ)) hint_risk hpt_ge
    simpa using hconst
  have hC_lt : C * (n : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ))) < 1 / 16 := by
    have hexp_eq : (-(2 * s) / (2 * s + (d : ℝ))) = -(2 / 3 : ℝ) := by norm_num [s, d]
    rw [hexp_eq]
    have h16_pos : 0 ≤ 16 * C_pos + 1 := by dsimp [C_pos]; positivity
    have hsqrt : 16 * C_pos + 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hn_ceil (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast (16 * C_pos + 1) 2, ← Real.rpow_mul h16_pos,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hpows : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hmul : (16 * C_pos + 1) * (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      have hrpow_neg : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      have h1 : (16 * C_pos + 1) * (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤
          (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hsqrt.trans hpows) (by positivity)
      linarith
    have hnpow_pos : 0 < (n : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
    have hC_le : C * (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ C_pos * (n : ℝ) ^ (-(2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hnpow_pos.le
    linarith
  exact ⟨n, hn_max, Ω, inferInstance, μ, X, ε, hprob_μ, hX_ind, hX_law, hε_ind, hXε_ind,
    hε_memLp, hε_mean, hε_var, hC_lt.trans_le hrisk_ge⟩

end Papers.arxiv_2202_01283

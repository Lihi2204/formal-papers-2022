module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.RegretAnalysis

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regret Errata Counterexamples and Joint Non-Vacuity Witness

Formalizes concrete finite-domain counterexamples to the three source discrepancies in the regret
analysis of *Distributionally Robust Bayesian Optimization with $\varphi$-divergences*
(`arXiv:2203.02128v1`), together with a joint `Bool × Bool` intended-domain witness (`T = 2`)
satisfying every hypothesis of `theorem11_tv_regret_prob_bounded_noise`.

## Main declarations

* `Papers.arxiv_2203_02128.counterexample_thm11_unsquared_denom_bool`: counterexample to the
  unsquared `log(1 + σ_f⁻²)` denominator in Theorems 4, 11, and 14 (`σ_f = 1/1000`, `T = 1`).
* `Papers.arxiv_2203_02128.counterexample_thm11_adversarial_context_bool`: counterexample showing
  that omitting the Azuma context-drift term violates deterministic regret when `c t` differs from
  `p t` (`T = 10^12`).
* `Papers.arxiv_2203_02128.counterexample_adaptive_eps_kl_sum_gt_sqrt`: counterexample showing
  that the literal KL inverse schedule `ε_t = -log(1 - y_t)` fails `∑ ε_t ≤ √T` at `T = 2^17`.
* `Papers.arxiv_2203_02128.exists_nontrivial_drbo_regret_witness`: joint `T = 2` non-vacuity
  witness on `Bool` instantiating all hypotheses of `theorem11_tv_regret_prob_bounded_noise` with
  `f ≠ 0`, nonzero bounded zero-mean noise entering the round-1 GP update and argmax, nontrivial
  context distribution `p 0`, and `0 < P(good)`.

## Source correspondence & errata

* Section 3.2 (`content/theory.tex:175-181, 196`) and Appendix B
  (`content/appendix_August.tex:166-172, 218-235, 252-258`): Theorems 4, 11, and 14
  (`counterexample_thm11_unsquared_denom_bool`, `counterexample_thm11_adversarial_context_bool`,
  `counterexample_adaptive_eps_kl_sum_gt_sqrt`).
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

section ErrataAndWitness

private lemma exp_pow_lt {k : ℕ} (hk : k ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < Real.exp 1)
    (hb : b < a ^ k) : b < Real.exp k := by
  have := pow_lt_pow_left₀ ha1 ha hk
  rw [← Real.exp_nat_mul, mul_one] at this; exact hb.trans this

private lemma exp_pow_gt {k : ℕ} (hk : k ≠ 0) {a b : ℝ} (ha : Real.exp 1 < a)
    (hb : a ^ k < b) : Real.exp k < b := by
  have := pow_lt_pow_left₀ ha (Real.exp_pos 1).le hk
  rw [← Real.exp_nat_mul, mul_one] at this; exact this.trans hb

private lemma isRKHSBounded_linear_bool {Z : Type*} (k : Z → Z → ℝ) (φ₁ φ₂ : Z → ℝ)
    (hk : ∀ z₁ z₂, k z₁ z₂ = φ₁ z₁ * φ₁ z₂ + φ₂ z₁ * φ₂ z₂) (f : Z → ℝ) (c₁ c₂ B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ z, f z = c₁ * φ₁ z - c₂ * φ₂ z) (h1 : c₁ ^ 2 + c₂ ^ 2 ≤ B ^ 2) :
    IsRKHSBounded k f B := isRKHSBounded_iff.mpr ⟨hB, fun m z a ↦ by
  let S₁ := ∑ i : Fin m, a i * φ₁ (z i); let S₂ := ∑ i : Fin m, a i * φ₂ (z i)
  have hsq : ∑ i : Fin m, ∑ j : Fin m, a i * a j * k (z i) (z j) = S₁ ^ 2 + S₂ ^ 2 := by
    simp only [hk, mul_add, Finset.sum_add_distrib]; congr 1 <;>
      simp only [S₁, S₂, sq, Finset.sum_mul, Finset.mul_sum] <;>
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin : ∑ i : Fin m, a i * f (z i) = c₁ * S₁ - c₂ * S₂ := by
    simp only [hf, mul_sub, Finset.sum_sub_distrib]; congr 1 <;> rw [Finset.mul_sum] <;>
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, hlin]; exact (by nlinarith [sq_nonneg (c₁ * S₂ + c₂ * S₁)] :
    (c₁ * S₁ - c₂ * S₂) ^ 2 ≤ (c₁ ^ 2 + c₂ ^ 2) * (S₁ ^ 2 + S₂ ^ 2)).trans
    (mul_le_mul_of_nonneg_right h1 (by positivity))⟩

/-- **Erratum 1 for Theorems 4, 11, and 14 (`content/theory.tex:175-181`,
`content/appendix_August.tex:166-172, 233`)**: the unsquared `log(1 + σ_f⁻²)` denominator gives a
false bound `< 200` on `X = Bool`, `C = Unit`, `T = 1`, `σ_f = 1/1000`, `B_f = 150`, `δ = 1/2`,
while the repaired `.../log(1 + σ_f⁻²)` inside `√` bound exceeds `200`. -/
theorem counterexample_thm11_unsquared_denom_bool :
    let X := Bool; let C := Unit; let T := 1; let σ_f : ℝ := 1 / 1000; let B_f : ℝ := 150
    let δ : ℝ := 1 / 2; let p : ℕ → Measure C := fun _ ↦ Measure.dirac ()
    let ε : ℕ → ℝ := fun _ ↦ 0; let c : ℕ → C := fun _ ↦ ()
    let k : X × C → X × C → ℝ := fun z₁ z₂ ↦ if z₁.1 = z₂.1 then 1 else 0
    let f : X → C → ℝ := fun x _ ↦ if x then 100 else -100
    let x : ℕ → X := fun _ ↦ false; let xStar : ℕ → X := fun _ ↦ true
    let γ₁ : ℝ := Real.log (1 + (σ_f ^ 2)⁻¹)
    IsCovarianceKernel k ∧ (∀ z, k z z ≤ 1) ∧ IsRKHSBounded k (Function.uncurry f) B_f ∧
      detDrboMaxAcq k σ_f x c (fun _ ↦ 0) (fun _ ↦ 0) T (fun t ↦ alphaTV (p t) (ε t)) ∧
      (∀ t < T, IsMaxOn (fun y ↦ worstCasePhiExpect phiTV (p t) (ε t) (f y))
        Set.univ (xStar t)) ∧ 13 < γ₁ ∧ γ₁ < 14 ∧ robustRegret phiTV p ε f xStar x T = 200 ∧
      Real.sqrt (8 * (T : ℝ) * repairedBetaParam B_f γ₁ δ * γ₁) / γ₁ < 200 ∧
      Real.sqrt (8 * (T : ℝ) * betaParam B_f γ₁ T δ * γ₁) / γ₁ < 200 ∧
      200 < Real.sqrt (8 * (T : ℝ) * repairedBetaParam B_f γ₁ δ * γ₁ / γ₁) := by
  intro X C T σ_f B_f δ p ε c k f x xStar γ₁
  let φ₁ : X × C → ℝ := fun z ↦ if z.1 then 1 else 0
  let φ₂ : X × C → ℝ := fun z ↦ if z.1 then 0 else 1
  have hk_eq : k = fun z₁ z₂ ↦ ⟪φ₁ z₁, φ₁ z₂⟫_ℝ + ⟪φ₂ z₁, φ₂ z₂⟫_ℝ := by
    ext ⟨b₁, _⟩ ⟨b₂, _⟩; cases b₁ <;> cases b₂ <;> simp [k, φ₁, φ₂]
  have hk := hk_eq ▸ (isCovarianceKernel_inner φ₁).add (isCovarianceKernel_inner φ₂)
  have hRKHS := isRKHSBounded_linear_bool k φ₁ φ₂ (fun z₁ z₂ ↦ by rw [hk_eq]; simp [mul_comm])
    (Function.uncurry f) 100 100 B_f (by norm_num) (fun ⟨b, _⟩ ↦ by cases b <;> simp [f, φ₁, φ₂])
    (by norm_num [B_f])
  have hwc : ∀ b : X, worstCasePhiExpect phiTV (p 0) 0 (f b) = if b then 100 else -100 :=
    fun b ↦ by rw [worstCasePhiExpect_phiTV_zero, integral_dirac]
  have hγ_eq : 1 + (σ_f ^ 2)⁻¹ = (1000001 : ℝ) := by norm_num [σ_f]
  have hγ_lo : 13 < γ₁ := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (hγ_eq ▸ exp_pow_gt (by norm_num) Real.exp_one_lt_d9 (by norm_num))
  have hγ_hi : γ₁ < 14 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (hγ_eq ▸ exp_pow_lt (by norm_num) (by norm_num) Real.exp_one_gt_d9 (by norm_num))
  have hγ_pos : 0 < γ₁ := by linarith
  have hreg : robustRegret phiTV p ε f xStar x T = 200 := by
    simp [T, robustRegret_def, robustInstantRegret_def, ε, xStar, x, hwc]; norm_num
  have hrep_hi : repairedBetaParam B_f γ₁ δ < (156 : ℝ) ^ 2 := by
    rw [repairedBetaParam_def]; simp only [δ, B_f, one_div, inv_inv]
    have hsq : Real.sqrt (γ₁ + 2 * Real.log 2) < 6 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 6)).mpr (by linarith [Real.log_two_lt_d9])
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hrep_lo : (150 : ℝ) ^ 2 < repairedBetaParam B_f γ₁ δ := by
    rw [repairedBetaParam_def]; simp only [δ, B_f, one_div, inv_inv]
    have hsp : 0 < Real.sqrt (γ₁ + 2 * Real.log 2) :=
      Real.sqrt_pos.mpr (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hbeta_hi : betaParam B_f γ₁ T δ < 2 * B_f ^ 2 + 300 * 14 := by
    rw [betaParam_def]; simp only [T, B_f, δ, one_div, inv_inv, Nat.cast_one]
    have := pow_lt_one₀ (Real.log_nonneg (by norm_num))
      (by linarith [Real.log_two_lt_d9] : Real.log 2 < 1) (by norm_num : 3 ≠ 0); nlinarith
  have hre := repairedBetaParam_nonneg B_f γ₁ δ
  have hbe : 0 ≤ betaParam B_f γ₁ T δ :=
    betaParam_nonneg B_f hγ_pos.le T (by norm_num [δ]) (Or.inr (by norm_num [T, δ]))
  refine ⟨hk, fun _ ↦ by simp [k], hRKHS, fun t ht ↦ ?_, fun t ht ↦ ?_, hγ_lo, hγ_hi, hreg,
    ?_, ?_, ?_⟩
  · obtain rfl := Nat.lt_one_iff.mp ht
    exact isMaxOn_iff.mpr fun _ _ ↦ by simp [alphaTV_def, gpPosteriorMean_zero, ε, p]
  · obtain rfl := Nat.lt_one_iff.mp ht
    exact isMaxOn_iff.mpr fun y _ ↦ by cases y <;> simp only [ε, xStar, hwc] <;> norm_num
  · rw [div_lt_iff₀ hγ_pos, ← Real.sqrt_sq (by positivity : 0 ≤ 200 * γ₁)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_; simp only [T, Nat.cast_one, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hrep_hi.le hγ_pos.le, sq_nonneg (γ₁ - 13)]
  · rw [div_lt_iff₀ hγ_pos, ← Real.sqrt_sq (by positivity : 0 ≤ 200 * γ₁)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_; simp only [T, B_f, Nat.cast_one, mul_one] at *
    nlinarith [mul_le_mul_of_nonneg_left hbeta_hi.le hγ_pos.le, sq_nonneg (γ₁ - 13)]
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200)]; refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [mul_div_cancel_right₀ _ hγ_pos.ne']; simp only [T, Nat.cast_one, mul_one]; nlinarith

/-- **Erratum 2 for Theorems 4, 11, and 14 (`content/theory.tex:175-181`,
`content/appendix_August.tex:230-233`)**: omitting the Azuma context-drift term violates
deterministic regret under adversarial contexts `c t = false` vs `p t = dirac true`. -/
theorem counterexample_thm11_adversarial_context_bool :
    let X := Bool; let C := Bool; let T := (10 ^ 12 : ℕ); let σ_f : ℝ := 1; let B_f : ℝ := 1
    let δ : ℝ := 1 / 2; let p : ℕ → Measure C := fun _ ↦ Measure.dirac true
    let ε : ℕ → ℝ := fun _ ↦ 0; let c : ℕ → C := fun _ ↦ false
    let φ_ker : X × C → ℝ := fun z ↦ if z.2 then (if z.1 then 1 else -1) else 0
    let k : X × C → X × C → ℝ := fun z₁ z₂ ↦ φ_ker z₁ * φ_ker z₂
    let f : X → C → ℝ := fun x c' ↦ φ_ker (x, c'); let x : ℕ → X := fun _ ↦ false
    let xStar : ℕ → X := fun _ ↦ true; let γ_T : ℝ := maxInfoGain k σ_f T
    IsCovarianceKernel k ∧ (∀ z, k z z ≤ 1) ∧ IsRKHSBounded k (Function.uncurry f) B_f ∧
      detDrboMaxAcq k σ_f x c (fun _ ↦ 0) (fun _ ↦ 0) T (fun t ↦ alphaTV (p t) (ε t)) ∧
      (∀ t < T, IsMaxOn (fun y ↦ worstCasePhiExpect phiTV (p t) (ε t) (f y))
        Set.univ (xStar t)) ∧ γ_T ≤ Real.log (1 + (T : ℝ)) ∧
      robustRegret phiTV p ε f xStar x T = 2 * (T : ℝ) ∧
      Real.sqrt (8 * (T : ℝ) * repairedBetaParam B_f γ_T δ * γ_T / Real.log 2) <
        robustRegret phiTV p ε f xStar x T ∧
      Real.sqrt (8 * (T : ℝ) * betaParam B_f γ_T T δ * γ_T) / Real.log 2 <
        robustRegret phiTV p ε f xStar x T := by
  intro X C T σ_f B_f δ p ε c φ_ker k f x xStar γ_T
  have hk := (show k = fun z₁ z₂ ↦ ⟪φ_ker z₁, φ_ker z₂⟫_ℝ by ext; simp [k, mul_comm]) ▸
    isCovarianceKernel_inner φ_ker
  have hdiag : ∀ z, k z z ≤ 1 := fun ⟨b, c'⟩ ↦ by cases b <;> cases c' <;> simp [k, φ_ker]
  have hRKHS := isRKHSBounded_linear_bool k φ_ker (fun _ ↦ 0) (fun _ _ ↦ by simp [k])
    (Function.uncurry f) 1 0 B_f zero_le_one (fun ⟨_, _⟩ ↦ by simp [f]) (by norm_num [B_f])
  have hμ0 : ∀ t b c', gpPosteriorMean k σ_f (prefixDataset (fun i ↦ (x i, c i)) t)
      (prefixDataset (fun _ ↦ 0) t) (b, c') = 0 := fun t b c' ↦ by
    rw [gpPosteriorMean_def]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [kernelVec_apply, k, prefixDataset_apply, c, φ_ker]
  have hwc : ∀ t b, worstCasePhiExpect phiTV (p t) 0 (f b) = if b then 1 else -1 := fun t b ↦ by
    rw [worstCasePhiExpect_phiTV_zero (p := p t), integral_dirac]; cases b <;> simp [f, φ_ker]
  have hγ_bd : γ_T ≤ Real.log (1 + (T : ℝ)) := by
    rw [show γ_T = maxInfoGain k σ_f T by rfl, maxInfoGain_def]; refine ciSup_le fun D ↦ ?_
    rw [datasetInfoGain_def]; refine Real.log_le_log (lt_of_lt_of_le zero_lt_one
      (one_le_det_infoGainMatrix hk σ_f D)) ?_
    let u : Fin T → ℝ := fun i ↦ φ_ker (D i)
    have hm : infoGainMatrix k σ_f D =
        1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit u := by
      ext i j; simp [infoGainMatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, k, σ_f, u]
    rw [hm, Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) u u]
    have hdot : u ⬝ᵥ u ≤ (T : ℝ) := (Finset.sum_le_card_nsmul Finset.univ (fun i ↦ u i * u i) 1
      fun i _ ↦ by dsimp [u]; rcases D i with ⟨b, c'⟩; cases b <;> cases c' <;>
        simp [φ_ker]).trans_eq (by simp)
    linarith
  have hreg : robustRegret phiTV p ε f xStar x T = 2 * (T : ℝ) := by
    rw [robustRegret_def]; trans ∑ _t ∈ Finset.range T, (2 : ℝ)
    · exact Finset.sum_congr rfl fun t _ ↦ by
        simp [robustInstantRegret_def, ε, hwc t, xStar, x]; norm_num
    · simp [mul_comm]
  have hγ_nn := maxInfoGain_nonneg hk σ_f hdiag T
  have hT_eq : (T : ℝ) = (10 ^ 12 : ℝ) := by norm_num [T]
  have hγ_num : γ_T ≤ 28 := hγ_bd.trans <| (Real.log_le_iff_le_exp (by positivity)).mpr
    (exp_pow_lt (by norm_num) (by norm_num) Real.exp_one_gt_d9 (by rw [hT_eq]; norm_num)).le
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrep_hi : repairedBetaParam B_f γ_T δ < 100 := by
    rw [repairedBetaParam_def]; simp only [δ, B_f, one_div, inv_inv]
    have hsq : Real.sqrt (γ_T + 2 * Real.log 2) < 9 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 9)).mpr (by linarith [Real.log_two_lt_d9])
    linarith [pow_lt_pow_left₀ (by linarith : 1 + Real.sqrt (γ_T + 2 * Real.log 2) < 10)
      (by positivity) (by norm_num : 2 ≠ 0)]
  have hbeta_hi : betaParam B_f γ_T T δ < (10 ^ 9 : ℝ) := by
    rw [betaParam_def]; simp only [B_f, δ, one_div]
    have hlogT : Real.log ((T : ℝ) * 2) < 29 := (Real.log_lt_iff_lt_exp (by positivity)).mpr
      (exp_pow_lt (by norm_num) (by norm_num) Real.exp_one_gt_d9 (by rw [hT_eq]; norm_num))
    have := pow_le_pow_left₀ (Real.log_nonneg (by rw [hT_eq]; norm_num)) hlogT.le 3
    rw [div_inv_eq_mul]; nlinarith
  have hre := repairedBetaParam_nonneg B_f γ_T δ
  have hbe : 0 ≤ betaParam B_f γ_T T δ :=
    betaParam_nonneg B_f hγ_nn T (by norm_num [δ]) (Or.inr (by norm_num [T, δ]))
  refine ⟨hk, hdiag, hRKHS, fun t _ ↦ isMaxOn_iff.mpr fun _ _ ↦ by
      simp [alphaTV_def, ε, hμ0, p],
    fun t _ ↦ isMaxOn_iff.mpr fun y _ ↦ by cases y <;> simp only [ε, hwc t, xStar] <;> norm_num,
    hγ_bd, hreg, ?_, ?_⟩ <;> rw [hreg]
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (T : ℝ))]
    refine Real.sqrt_lt_sqrt (by positivity) ?_; rw [div_lt_iff₀ hlog2_pos]
    have := mul_le_mul (mul_le_mul_of_nonneg_left hrep_hi.le (by positivity : (0 : ℝ) ≤ 8 * T))
      hγ_num hγ_nn (by positivity)
    have : 8 * (T : ℝ) * 100 * 28 < (2 * (T : ℝ)) ^ 2 * Real.log 2 := by rw [hT_eq]; nlinarith
    linarith
  · rw [div_lt_iff₀ hlog2_pos, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * (T : ℝ) * Real.log 2)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hnum := mul_le_mul (mul_le_mul_of_nonneg_left hbeta_hi.le
      (by positivity : (0 : ℝ) ≤ 8 * T)) hγ_num hγ_nn (by positivity)
    have h1 : 8 * (T : ℝ) * (10 ^ 9 : ℝ) * 28 < (2 * (T : ℝ)) ^ 2 * (0.693 : ℝ) ^ 2 := by
      rw [hT_eq]; norm_num
    have h2 : (2 * (T : ℝ)) ^ 2 * (0.693 : ℝ) ^ 2 < (2 * (T : ℝ) * Real.log 2) ^ 2 := by
      rw [mul_pow (2 * (T : ℝ)) (Real.log 2)]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlog2_lo (by norm_num) (by norm_num : 2 ≠ 0))
        (by norm_num [T] : (0 : ℝ) < (2 * (T : ℝ)) ^ 2)
    exact hnum.trans_lt (h1.trans h2)

private lemma quad_le_neg_log_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    y + y ^ 2 / 2 ≤ -Real.log (1 - y) := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - (t + t ^ 2 / 2)
  have h0y := (monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    (fun t ht ↦ (((Real.continuousAt_log (sub_ne_zero.mpr ht.2.ne')).comp
      (continuousAt_const.sub continuousAt_id)).neg.sub
      (continuousAt_id.add ((continuousAt_id.pow 2).div_const 2))).continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact (((differentiableAt_id.const_sub 1).log
      (sub_ne_zero.mpr ht.2.ne')).neg.sub
      (differentiableAt_id.add ((differentiableAt_id.pow 2).div_const 2))).differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ico] at ht; have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have hda : HasDerivAt g ((1 - t)⁻¹ - (1 + t)) t :=
        (((hasDerivAt_id t).const_sub 1 |>.log h1t).fun_neg.fun_sub
          ((hasDerivAt_id t).fun_add hp)).congr_deriv (by simp; ring)
      change 0 ≤ deriv g t
      rw [hda.deriv, show (1 - t)⁻¹ - (1 + t) = t ^ 2 / (1 - t) by field_simp [h1t]; ring]
      exact div_nonneg (sq_nonneg t) (sub_pos.mpr ht.2).le)) ⟨le_rfl, zero_lt_one⟩ ⟨hy0, hy1⟩ hy0
  dsimp [g] at h0y; simp at h0y; linarith

/-- **Erratum 3 (`content/theory.tex:196`)**: the literal KL inverse schedule
`ε_t = -log(1 - y_t)` fails `∑_{t=1}^T ε_t ≤ √T` at `T = 2^17`. -/
theorem counterexample_adaptive_eps_kl_sum_gt_sqrt :
    ∃ T : ℕ, T = 2 ^ 17 ∧
      Real.sqrt (T : ℝ) < ∑ t ∈ Finset.Icc 1 T, adaptiveEps gammaKLInv t := by
  suffices h : ∀ T : ℕ, T = 2 ^ 17 →
      Real.sqrt (T : ℝ) < ∑ t ∈ Finset.Icc 1 T, adaptiveEps gammaKLInv t from
    ⟨2 ^ 17, rfl, h (2 ^ 17) rfl⟩
  intro T hT
  have hy_bd : ∀ t, 1 ≤ t →
      telescopingStep t + (telescopingStep t) ^ 2 / 2 ≤ adaptiveEps gammaKLInv t := fun t ht ↦ by
    rw [adaptiveEps_def, gammaKLInv_def]; exact quad_le_neg_log_sub
      (telescopingStep_nonneg t) ((telescopingStep_lt_half ht).trans (by norm_num))
  have hoct : ∀ k : ℕ, (1 / 16 : ℝ) ≤ ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      (telescopingStep t) ^ 2 / 2 := fun k ↦ by
    have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
      rw [Nat.card_Ico, Nat.pow_succ]; omega
    have hsum : ∑ _t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (1 / 16 : ℝ) * (2 ^ k : ℝ)⁻¹ ≤
        ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (telescopingStep t) ^ 2 / 2 :=
      Finset.sum_le_sum fun t ht ↦ by
        rw [Finset.mem_Ico] at ht
        have hs : ∀ u : ℕ, u ≤ 2 ^ (k + 1) →
            Real.sqrt (u : ℝ) ≤ Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) := fun u hu ↦ by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hu.trans_eq (by rw [Nat.pow_succ]; ring))
        have hts : 1 / (2 * Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ)) ≤ telescopingStep t := by
          have hs2 : Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using hs (t + 1) (Nat.succ_le_of_lt ht.2)
          rw [telescopingStep_def, one_div, one_div]
          exact inv_anti₀ (add_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
            ((Nat.one_le_pow k 2 (by norm_num)).trans ht.1))) (Real.sqrt_pos.mpr (by positivity)))
            (by linarith [hs t ht.2.le])
        have hsq : 1 / (8 * (2 ^ k : ℝ)) ≤ (telescopingStep t) ^ 2 := by
          rw [show 1 / (8 * (2 ^ k : ℝ)) = (1 / (2 * Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ))) ^ 2 by
            rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by positivity)]; ring]
          exact pow_le_pow_left₀ (by positivity) hts 2
        linarith [show (1 / (8 * (2 ^ k : ℝ))) / 2 = (1 / 16 : ℝ) * (2 ^ k : ℝ)⁻¹ by ring]
    rwa [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm,
      mul_inv_cancel₀ (by positivity), mul_one] at hsum
  have hsq_sum : ∀ n : ℕ, (n : ℝ) / 16 ≤ ∑ t ∈ Finset.Ico 1 (2 ^ n),
      (telescopingStep t) ^ 2 / 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_pow n 2 (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))]
      have := hoct n; push_cast; linarith
  have hlin_sum : Real.sqrt (T : ℝ) - 1 ≤ ∑ t ∈ Finset.Ico 1 (2 ^ 17), telescopingStep t := by
    have h := sum_telescopingStep_Icc_of_pos (by rw [hT]; norm_num : 1 ≤ T)
    have hss : Finset.Ico 1 (2 ^ 17) ∪ {T} = Finset.Icc 1 T := by ext t; simp [hT]
    have := telescopingStep_eq_sub T; linarith [show ∑ t ∈ Finset.Icc 1 T, telescopingStep t =
      ∑ t ∈ Finset.Ico 1 (2 ^ 17), telescopingStep t + telescopingStep T by
        rw [← hss, Finset.sum_union (by simp [hT]), Finset.sum_singleton]]
  calc Real.sqrt (T : ℝ) < (Real.sqrt (T : ℝ) - 1) + 17 / 16 := by linarith
    _ ≤ ∑ t ∈ Finset.Ico 1 (2 ^ 17), (telescopingStep t + (telescopingStep t) ^ 2 / 2) := by
        rw [Finset.sum_add_distrib]; exact add_le_add hlin_sum (by simpa using hsq_sum 17)
    _ ≤ ∑ t ∈ Finset.Ico 1 (2 ^ 17), adaptiveEps gammaKLInv t :=
        Finset.sum_le_sum fun t ht ↦ hy_bd t (Finset.mem_Ico.mp ht).1
    _ ≤ ∑ t ∈ Finset.Icc 1 T, adaptiveEps gammaKLInv t :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp ht).1, hT ▸ (Finset.mem_Ico.mp ht).2.le⟩) fun t ht _ ↦
          (add_nonneg (telescopingStep_nonneg t) (div_nonneg (sq_nonneg _) zero_le_two)).trans
            (hy_bd t (Finset.mem_Icc.mp ht).1)

private lemma isRKHSBounded_three_feat {Z : Type*} (k : Z → Z → ℝ) (φ₁ φ₂ φ₃ : Z → ℝ)
    (hk : ∀ z₁ z₂, k z₁ z₂ = φ₁ z₁ * φ₁ z₂ + φ₂ z₁ * φ₂ z₂ + φ₃ z₁ * φ₃ z₂)
    (f : Z → ℝ) (c₁ c₂ c₃ B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ z, f z = c₁ * φ₁ z + c₂ * φ₂ z + c₃ * φ₃ z)
    (h1 : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 ≤ B ^ 2) : IsRKHSBounded k f B :=
  isRKHSBounded_iff.mpr ⟨hB, fun m z a ↦ by
    let S₁ := ∑ i : Fin m, a i * φ₁ (z i)
    let S₂ := ∑ i : Fin m, a i * φ₂ (z i)
    let S₃ := ∑ i : Fin m, a i * φ₃ (z i)
    have hsq : ∑ i : Fin m, ∑ j : Fin m, a i * a j * k (z i) (z j) =
        S₁ ^ 2 + S₂ ^ 2 + S₃ ^ 2 := by
      simp only [hk, mul_add, Finset.sum_add_distrib]
      congr 1; · congr 1 <;> simp only [S₁, S₂, sq, Finset.sum_mul, Finset.mul_sum] <;>
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [S₃, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlin : ∑ i : Fin m, a i * f (z i) = c₁ * S₁ + c₂ * S₂ + c₃ * S₃ := by
      simp only [hf, mul_add, Finset.sum_add_distrib]
      congr 1; · congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsq, hlin]
    exact (by nlinarith [sq_nonneg (c₁ * S₂ - c₂ * S₁), sq_nonneg (c₁ * S₃ - c₃ * S₁),
        sq_nonneg (c₂ * S₃ - c₃ * S₂)] :
      (c₁ * S₁ + c₂ * S₂ + c₃ * S₃) ^ 2 ≤
        (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) * (S₁ ^ 2 + S₂ ^ 2 + S₃ ^ 2)).trans
      (mul_le_mul_of_nonneg_right h1 (by positivity))⟩

private lemma ciSup_bool_eq (g : Bool → ℝ) : ⨆ b : Bool, g b = max (g true) (g false) :=
  le_antisymm (ciSup_le fun b ↦ by cases b <;> simp)
    (max_le (le_ciSup (Finite.bddAbove_range _) true) (le_ciSup (Finite.bddAbove_range _) false))

private lemma ciInf_bool_eq (g : Bool → ℝ) : ⨅ b : Bool, g b = min (g true) (g false) :=
  le_antisymm (le_min (ciInf_le (Finite.bddBelow_range _) true)
      (ciInf_le (Finite.bddBelow_range _) false))
    (le_ciInf fun b ↦ by cases b <;> simp)

private lemma gpNoiseMatrix_inv_fin1 {Z : Type*} (k : Z → Z → ℝ) (z₀ : Z) (hz : k z₀ z₀ = 1) :
    (gpNoiseMatrix k 1 (fun _ : Fin 1 ↦ z₀))⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) :=
  Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, gpNoiseMatrix_apply, hz]; norm_num)

/-- Joint `T = 2` non-vacuity witness on `Bool` instantiating EVERY hypothesis of
`theorem11_tv_regret_prob_bounded_noise`: `f ≠ 0`, `η 0 ≠ 0` enters the `t = 1` GP posterior mean
and variance update, `alphaTV` at `t = 1` is non-constant in `x`, `x ω 1` depends nontrivially on
`ω`, `p 0` is nontrivial, and `0 < P(good)`. -/
theorem exists_nontrivial_drbo_regret_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (k : Bool × Bool → Bool × Bool → ℝ) (p : ℕ → Measure Bool) (ε : ℕ → ℝ)
      (x : (Bool × Bool) → ℕ → Bool) (c : (Bool × Bool) → ℕ → Bool)
      (η : (Bool × Bool) → ℕ → ℝ) (f : Bool → Bool → ℝ) (xStar : ℕ → Bool),
      IsCovarianceKernel k ∧ (∀ z, k z z ≤ 1) ∧ IsRKHSBounded k (Function.uncurry f) 1 ∧
      (∀ x' c', |f x' c'| ≤ 1) ∧ f ≠ 0 ∧ (∃ ω, η ω 0 ≠ 0) ∧
      (∃ ω₁ ω₂, x ω₁ 1 ≠ x ω₂ 1) ∧
      (∃ c₁ c₂, p 0 {c₁} ≠ 0 ∧ p 0 {c₂} ≠ 0 ∧ c₁ ≠ c₂) ∧
      (∀ t, Measurable[ℱ t] fun ω ↦ x ω t) ∧ (∀ t, Measurable[ℱ (t + 1)] fun ω ↦ c ω t) ∧
      (∀ t, P.map (fun ω ↦ c ω t) = p t) ∧
      (∀ t, Indep (MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance) (ℱ t) P) ∧
      (∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t) ∧
      (∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t, P[fun ω ↦ η ω t | ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance] =ᵐ[P]
        0) ∧ gpDrboMaxAcq k 1 1 (1 / 2) x c η f 2 (fun t ↦ alphaTV (p t) (ε t)) ∧
      0 < ENNReal.ofReal (1 - (1 / 2 : ℝ)) ∧
      gpDrboRegretBound P phiTV k 1 1 1 (1 / 2) p ε f xStar x 2 (∑ t ∈ Finset.range 2, ε t) := by
  let Ω := Bool × Bool; let P : Measure Ω := (4⁻¹ : ENNReal) • Measure.count
  have hP : IsProbabilityMeasure P := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finite _ Set.finite_univ,
      Set.Finite.toFinset_univ, Finset.card_univ, show (Fintype.card Ω : ENNReal) = 4 by simp [Ω]]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun t ↦ if t = 0 then ⊥ else ⊤, fun s t _ ↦ by
      by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp_all, fun _ _ _ ↦ .of_discrete⟩
  let φ₁ : Bool × Bool → ℝ := fun z ↦ if !z.1 && z.2 then 1 else 0
  let φ₂ : Bool × Bool → ℝ := fun z ↦ if !z.1 && !z.2 then 1 else 0
  let φ₃ : Bool × Bool → ℝ := fun z ↦ if z.1 then 3 / 4 else 0
  let k : Bool × Bool → Bool × Bool → ℝ :=
    fun z₁ z₂ ↦ φ₁ z₁ * φ₁ z₂ + φ₂ z₁ * φ₂ z₂ + φ₃ z₁ * φ₃ z₂
  let f : Bool → Bool → ℝ := fun b₁ b₂ ↦ (1 / 2 : ℝ) * φ₂ (b₁, b₂)
  have hk_in : k = fun z₁ z₂ ↦ ⟪φ₁ z₁, φ₁ z₂⟫_ℝ + ⟪φ₂ z₁, φ₂ z₂⟫_ℝ + ⟪φ₃ z₁, φ₃ z₂⟫_ℝ := by
    ext z₁ z₂; simp [k, mul_comm]
  have hk : IsCovarianceKernel k :=
    hk_in ▸ ((isCovarianceKernel_inner φ₁).add (isCovarianceKernel_inner φ₂)).add
      (isCovarianceKernel_inner φ₃)
  have hdiag : ∀ z, k z z ≤ 1 := fun ⟨b₁, b₂⟩ ↦ by
    cases b₁ <;> cases b₂ <;> norm_num [k, φ₁, φ₂, φ₃]
  have hRKHS : IsRKHSBounded k (Function.uncurry f) 1 :=
    isRKHSBounded_three_feat k φ₁ φ₂ φ₃ (fun _ _ ↦ rfl) (Function.uncurry f) 0 (1 / 2) 0 1
      zero_le_one (fun ⟨b₁, b₂⟩ ↦ by simp [f]) (by norm_num)
  let p : ℕ → Measure Bool := fun t ↦
    if t = 0 then (2⁻¹ : ENNReal) • Measure.count else Measure.dirac true
  have hp_prob : ∀ t, IsProbabilityMeasure (p t)
    | 0 => ⟨by
      rw [show p 0 = (2⁻¹ : ENNReal) • Measure.count by rfl, smul_apply, smul_eq_mul,
        Measure.count_apply_finite _ Set.finite_univ, Set.Finite.toFinset_univ, Finset.card_univ,
        show (Fintype.card Bool : ENNReal) = 2 by simp]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
    | _ + 1 => by
      simp only [p, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; infer_instance
  let ε : ℕ → ℝ := fun _ ↦ 1 / 4
  let x : Ω → ℕ → Bool := fun ω t ↦ if t = 0 then false else ω.1 && !ω.2
  let c : Ω → ℕ → Bool := fun ω t ↦ if t = 0 then ω.1 else true
  let η : Ω → ℕ → ℝ := fun ω t ↦ if t = 0 then (if ω.2 then 1 else -1) else 0
  let xStar : ℕ → Bool := fun _ ↦ false
  have hx : ∀ t, Measurable[ℱ t] fun ω ↦ x ω t
    | 0 => by simp only [x, ↓reduceIte]; exact measurable_const
    | s + 1 => by rw [show ℱ (s + 1) = ⊤ by simp [ℱ]]; exact fun _ _ ↦ trivial
  have hc : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ c ω t :=
    fun t ↦ by rw [show ℱ (t + 1) = ⊤ by simp [ℱ]]; exact fun _ _ ↦ trivial
  have hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t :=
    fun t ↦ by rw [show ℱ (t + 1) = ⊤ by simp [ℱ]]; exact fun _ _ ↦ trivial
  have hlaw : ∀ t, P.map (fun ω ↦ c ω t) = p t
    | 0 => Measure.ext_of_singleton fun b ↦ by
      rw [Measure.map_apply (measurable_of_countable _) (.singleton b)]
      simp only [P, p, smul_apply, smul_eq_mul, ↓reduceIte, Measure.count_singleton]
      have hpre : (fun ω : Ω ↦ c ω 0) ⁻¹' {b} = {(b, true), (b, false)} := by
        ext ⟨a, _ | _⟩ <;> cases a <;> cases b <;> simp only [Set.mem_preimage,
          Set.mem_singleton_iff, Set.mem_insert_iff, c, ↓reduceIte] <;> decide
      rw [hpre, Measure.count_apply_finite _ (Set.toFinite _),
        show (Set.toFinite ({(b, true), (b, false)} : Set Ω)).toFinset.card = 2 by
          rw [Set.toFinite_toFinset, Set.toFinset_insert, Set.toFinset_singleton,
            Finset.card_insert_of_notMem (by cases b <;> decide), Finset.card_singleton],
        Nat.cast_ofNat, show (4 : ENNReal) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    | t + 1 => Measure.ext_of_singleton fun b ↦ by
      rw [Measure.map_apply (measurable_of_countable _) (.singleton b)]
      simp only [c, p, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Measure.dirac_apply' _ (.singleton b)]
      by_cases hb : b = true
      · subst hb; simp [show (fun _ : Ω ↦ true) ⁻¹' {true} = Set.univ by ext; simp]
      · rw [show (fun _ : Ω ↦ true) ⁻¹' {b} = ∅ by ext; simp [Ne.symm hb], measure_empty,
          Set.indicator_of_notMem (by simp [hb])]
  have hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance) (ℱ t) P
    | 0 => by rw [show ℱ 0 = ⊥ by simp [ℱ]]; exact indep_bot_right _
    | t + 1 => by
      rw [show (fun ω : Ω ↦ c ω (t + 1)) = fun _ ↦ true from funext fun _ ↦ by simp [c],
        MeasurableSpace.comap_const]; exact indep_bot_left _
  have hbound : ∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦ Eventually.of_forall fun ω ↦ by
    rcases eq_or_ne t 0 with rfl | ht <;> [cases h2 : ω.2; skip] <;> simp [η, *]
  have hmean : ∀ t,
      P[fun ω ↦ η ω t | ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance] =ᵐ[P] 0
    | s + 1 => by rw [show (fun ω ↦ η ω (s + 1)) = 0 by ext; simp [η], condExp_zero]
    | 0 => by
      rw [show ℱ 0 ⊔ MeasurableSpace.comap (fun ω ↦ c ω 0) inferInstance =
        MeasurableSpace.comap (fun ω ↦ ω.1) inferInstance by
          rw [show ℱ 0 = ⊥ by simp [ℱ], bot_sup_eq]; rfl]
      refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq
        (m := MeasurableSpace.comap (fun ω : Ω ↦ ω.1) inferInstance) measurable_fst.comap_le
        .of_finite (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      rcases hs with ⟨A, _, rfl⟩
      rw [integral_zero, ← integral_indicator (measurable_fst.comap_le _ ⟨A, .of_discrete, rfl⟩),
        integral_fintype .of_finite]
      simp only [P, η, Fintype.sum_prod_type, smul_apply, smul_eq_mul, measureReal_def,
        Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte]
      exact (Finset.sum_eq_zero fun b₁ _ ↦ by
        rw [Fintype.sum_bool]; by_cases hb : b₁ ∈ A <;> simp [hb]).symm
  have hmig1_le : maxInfoGain k 1 1 ≤ Real.log 2 := by
    rw [maxInfoGain_def]
    refine ciSup_le fun D ↦ ?_
    simpa [Nat.cast_one, one_mul, inv_one, mul_one, show (1 : ℝ) + 1 = 2 by norm_num] using
      datasetInfoGain_le_mul_log hk one_ne_zero hdiag D
  have hmig1_nn : 0 ≤ maxInfoGain k 1 1 := maxInfoGain_nonneg hk 1 hdiag 1
  let β₁ : ℝ := repairedBetaParam 1 (maxInfoGain k 1 1) ((1 / 2 : ℝ) / 2)
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsqrt_β₁_ge1 : 1 ≤ Real.sqrt β₁ := by
    dsimp only [β₁]
    rw [sqrt_repairedBetaParam_eq zero_le_one]
    linarith [Real.sqrt_nonneg (maxInfoGain k 1 1 + 2 * Real.log (1 / ((1 / 2 : ℝ) / 2)))]
  have hsqrt_β₁_lt3 : Real.sqrt β₁ < 3 := by
    dsimp only [β₁]
    rw [sqrt_repairedBetaParam_eq zero_le_one]
    have hlog4 : Real.log (1 / ((1 / 2 : ℝ) / 2)) = 2 * Real.log 2 := by
      rw [show (1 : ℝ) / ((1 / 2 : ℝ) / 2) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlt4 : maxInfoGain k 1 1 + 2 * Real.log (1 / ((1 / 2 : ℝ) / 2)) < 4 := by
      rw [hlog4]; linarith [Real.log_two_lt_d9]
    have hsq2 : Real.sqrt (maxInfoGain k 1 1 + 2 * Real.log (1 / ((1 / 2 : ℝ) / 2))) < 2 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (lt_of_lt_of_eq hlt4 (by norm_num))
    linarith
  have hsqrt2_hi : Real.sqrt 2 < 48 / 29 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 48 / 29)).mpr (by norm_num)
  have hsqrt2_lo : 4 / 3 < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hinv_sqrt2 : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hmax : gpDrboMaxAcq k 1 1 (1 / 2) x c η f 2 (fun t ↦ alphaTV (p t) (ε t)) := fun ω t ht ↦ by
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · refine isMaxOn_iff.mpr fun y _ ↦ ?_
      have _ := hp_prob 0
      let β₀ := repairedBetaParam 1 (maxInfoGain k 1 0) ((1 / 2 : ℝ) / 2)
      have hβ₀_nn : 0 ≤ Real.sqrt β₀ := Real.sqrt_nonneg _
      have hval : ∀ z_x : Bool, alphaTV (p 0) (ε 0)
          (fun x' c' ↦ gpPosteriorMean k 1 (prefixDataset (fun i ↦ (x ω i, c ω i)) 0)
            (prefixDataset (fun i ↦ f (x ω i) (c ω i) + η ω i) 0) (x', c'))
          (fun x' c' ↦ gpPosteriorStd k 1 (prefixDataset (fun i ↦ (x ω i, c ω i)) 0) (x', c'))
          β₀ z_x = if z_x then (3 / 4 : ℝ) * Real.sqrt β₀ else Real.sqrt β₀ := fun z_x ↦ by
        simp only [alphaTV_def, gpUcbSurrogate_apply, gpPosteriorMean_zero, zero_add,
          ciSup_const, ciInf_const, sub_self, mul_zero, sub_zero, gpPosteriorStd_def,
          gpPosteriorVar_zero]
        have hconst : ∀ c' : Bool,
            Real.sqrt (k (z_x, c') (z_x, c')) = if z_x then (3 / 4 : ℝ) else 1 := fun c' ↦ by
          cases z_x <;> cases c'
          · rw [show k (false, false) (false, false) = 1 by norm_num [k, φ₁, φ₂, φ₃]]
            exact Real.sqrt_one
          · rw [show k (false, true) (false, true) = 1 by norm_num [k, φ₁, φ₂, φ₃]]
            exact Real.sqrt_one
          · rw [show k (true, false) (true, false) = (3 / 4) * (3 / 4) by
              norm_num [k, φ₁, φ₂, φ₃]]
            exact Real.sqrt_mul_self (by norm_num)
          · rw [show k (true, true) (true, true) = (3 / 4) * (3 / 4) by
              norm_num [k, φ₁, φ₂, φ₃]]
            exact Real.sqrt_mul_self (by norm_num)
        simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
        cases z_x <;> simp [mul_comm]
      dsimp only
      rw [hval y, hval (x ω 0)]
      cases y <;> simp [x]; linarith
    · refine isMaxOn_iff.mpr fun y _ ↦ ?_
      have _ := hp_prob 1
      let D₁ := prefixDataset (fun i ↦ (x ω i, c ω i)) 1
      let y₁ := prefixDataset (fun i ↦ f (x ω i) (c ω i) + η ω i) 1
      have hD₁_eq : D₁ = fun _ : Fin 1 ↦ (false, ω.1) := by
        funext i; fin_cases i; simp [D₁, prefixDataset_apply, x, c]
      have hinv := hD₁_eq ▸ gpNoiseMatrix_inv_fin1 k (false, ω.1)
        (by cases ω.1 <;> norm_num [k, φ₁, φ₂, φ₃])
      have hmean_true : ∀ c' : Bool, gpPosteriorMean k 1 D₁ y₁ (true, c') = 0 := fun c' ↦ by
        rw [gpPosteriorMean_def, hinv]; simp [dotProduct, kernelVec_apply, hD₁_eq, k, φ₁, φ₂, φ₃]
      have hk_tf : ∀ c' : Bool, k (true, c') (false, ω.1) = 0 := fun c' ↦ by
        cases ω.1 <;> norm_num [k, φ₁, φ₂, φ₃]
      have hk_ts : ∀ c' : Bool, k (true, c') (true, c') = 9 / 16 := fun c' ↦ by
        norm_num [k, φ₁, φ₂, φ₃]
      have hstd_true : ∀ c' : Bool, gpPosteriorStd k 1 D₁ (true, c') = 3 / 4 := fun c' ↦ by
        rw [gpPosteriorStd_def, gpPosteriorVar_def, hinv]
        simp only [dotProduct, Matrix.mulVec, kernelVec_apply, hD₁_eq, hk_tf, hk_ts,
          Matrix.of_apply, mul_zero, Finset.sum_const_zero, sub_zero]
        rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have halpha_true : alphaTV (p 1) (ε 1)
          (fun x' c' ↦ gpPosteriorMean k 1 D₁ y₁ (x', c'))
          (fun x' c' ↦ gpPosteriorStd k 1 D₁ (x', c')) β₁ true = (3 / 4 : ℝ) * Real.sqrt β₁ := by
        simp only [alphaTV_def, gpUcbSurrogate_apply, hmean_true, hstd_true, zero_add,
          ciSup_const, ciInf_const, sub_self, mul_zero, sub_zero, p, Nat.one_ne_zero, ↓reduceIte,
          integral_dirac' _ _ measurable_const.stronglyMeasurable]
        ring
      have hmean_false : ∀ c' : Bool, gpPosteriorMean k 1 D₁ y₁ (false, c') =
          if c' = ω.1 then y₁ 0 / 2 else 0 := fun c' ↦ by
        rw [gpPosteriorMean_def, hinv]
        simp only [dotProduct, Matrix.mulVec, kernelVec_apply, hD₁_eq, Matrix.of_apply,
          Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
        cases h1 : ω.1 <;> cases h2 : c' <;> norm_num [k, φ₁, φ₂, φ₃, h1, h2] <;> ring
      have hstd_false_true : gpPosteriorStd k 1 D₁ (false, true) =
          if ω.1 then Real.sqrt (1 / 2) else 1 := by
        rw [gpPosteriorStd_def, gpPosteriorVar_def, hinv]
        simp only [dotProduct, Matrix.mulVec, kernelVec_apply, hD₁_eq, Matrix.of_apply,
          Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
        cases h1 : ω.1 <;> norm_num [k, φ₁, φ₂, φ₃, h1]
      have hy₁_val : y₁ 0 = (if ω.1 then 0 else 1 / 2) + (if ω.2 then 1 else -1) := by
        simp [y₁, prefixDataset_apply, x, c, f, φ₂, η]; cases ω.1 <;> cases ω.2 <;> norm_num
      have halpha_false : alphaTV (p 1) (ε 1)
          (fun x' c' ↦ gpPosteriorMean k 1 D₁ y₁ (x', c'))
          (fun x' c' ↦ gpPosteriorStd k 1 D₁ (x', c')) β₁ false =
          (if ω.1 then y₁ 0 / 2 else 0) +
            Real.sqrt β₁ * (if ω.1 then Real.sqrt (1 / 2) else 1) -
            (1 / 8 : ℝ) * (max (if ω.1 then y₁ 0 / 2 else 0) (if !ω.1 then y₁ 0 / 2 else 0) -
              min (if ω.1 then y₁ 0 / 2 else 0) (if !ω.1 then y₁ 0 / 2 else 0)) := by
        rw [alphaTV_def, show p 1 = Measure.dirac true by simp [p],
          integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable,
          ciSup_bool_eq, ciInf_bool_eq]
        simp only [gpUcbSurrogate_apply, hmean_false, hstd_false_true, ε, one_div]
        cases ω.1 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.true_eq_false, Bool.false_eq_true] <;> ring
      change alphaTV (p 1) (ε 1)
          (fun x' c' ↦ gpPosteriorMean k 1 D₁ y₁ (x', c'))
          (fun x' c' ↦ gpPosteriorStd k 1 D₁ (x', c')) β₁ y ≤
        alphaTV (p 1) (ε 1)
          (fun x' c' ↦ gpPosteriorMean k 1 D₁ y₁ (x', c'))
          (fun x' c' ↦ gpPosteriorStd k 1 D₁ (x', c')) β₁ (x ω 1)
      by_cases hyx : y = x ω 1
      · rw [hyx]
      · have hx1 : x ω 1 = (ω.1 && !ω.2) := rfl
        cases h1 : ω.1 <;> cases h2 : ω.2
        · have hy_eq : y = true := by cases y <;> simp_all
          rw [hy_eq, hx1, h1, h2]; simp only [Bool.false_and]
          rw [halpha_true, halpha_false, hy₁_val, h1, h2]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          rw [max_eq_left (by norm_num), min_eq_right (by norm_num)]; linarith
        · have hy_eq : y = true := by cases y <;> simp_all
          rw [hy_eq, hx1, h1, h2]; simp only [Bool.false_and]
          rw [halpha_true, halpha_false, hy₁_val, h1, h2]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          rw [max_eq_right (by norm_num), min_eq_left (by norm_num)]; linarith
        · have hy_eq : y = false := by cases y <;> simp_all
          rw [hy_eq, hx1, h1, h2]; simp only [Bool.not_false, Bool.and_self]
          rw [halpha_true, halpha_false, hy₁_val, h1, h2]
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          rw [max_eq_right (by norm_num), min_eq_left (by norm_num), ← hinv_sqrt2]
          have hnonpos : (1 / Real.sqrt 2 - 3 / 4) * Real.sqrt β₁ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by
              rw [sub_nonpos, div_le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)]
              linarith) (Real.sqrt_nonneg _)
          nlinarith
        · have hy_eq : y = true := by cases y <;> simp_all
          rw [hy_eq, hx1, h1, h2]; simp only [Bool.not_true, Bool.and_false]
          rw [halpha_true, halpha_false, hy₁_val, h1, h2]
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          rw [max_eq_left (by norm_num), min_eq_right (by norm_num), ← hinv_sqrt2]
          have hdiv : (3 / 4 - 1 / Real.sqrt 2) * Real.sqrt β₁ < 7 / 16 := by
            have hs1 : 0 < 3 / 4 - 1 / Real.sqrt 2 := by
              rw [sub_pos, div_lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)]
              linarith
            have hs2 : (3 / 4 - 1 / Real.sqrt 2) * Real.sqrt β₁ < (3 / 4 - 1 / Real.sqrt 2) * 3 :=
              mul_lt_mul_of_pos_left hsqrt_β₁_lt3 hs1
            have hs3 : (3 / 4 - 1 / Real.sqrt 2) * 3 < 7 / 16 := by
              have hlt : 29 / 16 < 3 / Real.sqrt 2 := by
                rw [lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]; linarith
              linarith [mul_one_div (3 : ℝ) (Real.sqrt 2)]
            exact hs2.trans hs3
          nlinarith
  exact ⟨P, hP, ℱ, k, p, ε, x, c, η, f, xStar, hk, hdiag, hRKHS,
    fun x' c' ↦ by cases x' <;> cases c' <;> norm_num [f, φ₂],
    fun h ↦ by simpa [f, φ₂] using congrFun (congrFun h false) false, ⟨(true, true), by simp [η]⟩,
    ⟨(true, true), (true, false), by simp [x]⟩,
    ⟨true, false, by simp [p], by simp [p], by decide⟩, hx, hc, hlaw, hindep, hη, hbound, hmean,
    hmax, ENNReal.ofReal_pos.mpr (by norm_num),
    theorem11_tv_regret_prob_bounded_noise hk (measurable_of_countable _) hdiag zero_lt_one p x hx
      c hc hlaw hindep η hη (fun _ ↦ measurable_of_countable _) hRKHS
      (fun x' c' ↦ by cases x' <;> cases c' <;> norm_num [f, φ₂]) xStar 2 (by norm_num) ε
      (fun _ _ ↦ by norm_num [ε]) hbound
      (fun t ↦ by simpa only [contextAugmentedFiltration_seq_def] using hmean t) hmax⟩

end ErrataAndWitness

end Papers.arxiv_2203_02128

end

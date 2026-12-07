module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v2), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.Alg2Policy
public import Papers.arxiv_2209_08657.Alg2ConsDepletion
public import Papers.arxiv_2209_08657.DualConvergence
public import Papers.arxiv_2209_08657.RegretDefinitions
public import Papers.arxiv_2209_08657.RegretFramework

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 4.7: `O(√n log n)` Regenerative Regret for Algorithm 2

Proof of Theorem 4.7 (`main.tex` L752–757, L1598–1710) from Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v2`), under standard Lean axioms:

- Both the `DualBasedPolicy` execution `alg2Policy` and the literal warmup-zero rule
  `alg2LiteralAction` (`alg2LiteralRegret`) achieve `O(√n log n)` expected regret for all
  horizons `n ≥ 2` under `IsRegenerativeOLP` (`m : ℕ`, `T ≥ 1`).
- The martingale/Doob gap in `main.tex` L1679–1687 is replaced by direct pathwise depletion and
  leftover control (`Alg2ConsDepletion`) combined with `L¹`/`L²` regenerative dual convergence.

## Main declarations
- Explicit parameterized bound: `alg2_regret_and_literal_of_dualConv`.
- Horizon-zero identity: `alg2_regret_zero`.
- Theorem 4.7 (`DualBasedPolicy`): `thm_72_dynamicLearning_regret`.
- Theorem 4.7 (literal warmup-zero rule): `thm_72_dynamicLearning_regret_literal`.
- 2-dimensional non-vacuity instantiation: `thm_72_dynamicLearning_regret_dimTwo_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

universe u

/-! ### 1. Schedule, Log, and Geometric-Series Helpers -/

section Alg2Helpers

private lemma norm_mem_omegaP_le_r2 {m : ℕ} {d_under rbar : ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ omegaP d_under rbar) : ‖p‖ ≤ rbar / d_under := by
  obtain ⟨hnn, hsum⟩ := mem_omegaP_iff.mp hp
  refine (le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ ↦ hnn i)).trans hsum
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hnn i

private lemma piLp_sum_apply_r2 {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma dualPolicyLeftover_apply_r2 {m n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : ℕ) (i : Fin m) :
    dualPolicyLeftover a r d π t i =
      (n : ℝ) * d i -
        ∑ j : Fin n, if j.1 < t then dualPolicyAction a r d π j * a j i else 0 := by
  rw [dualPolicyLeftover_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply_r2]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma log_le_two_sqrt_r2 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    nth_rw 1 [← Real.sq_sqrt hx.le]; simp [Real.log_pow]
  have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  linarith

private lemma one_le_two_sqrt_mul_log_r2 {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ 2 * (Real.sqrt n * Real.log n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : (7 / 5 : ℝ) ≤ Real.sqrt n := by
    refine le_trans ?_ (Real.sqrt_le_sqrt hn2)
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hlog : (69 / 100 : ℝ) ≤ Real.log n :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn2)
  nlinarith

private lemma one_lt_log_of_three_le_r2 {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have hexp : Real.exp 1 < (n : ℝ) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma sqrt_log_log_le_log_r2 {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ Real.log (Real.log n) ∧ Real.log (Real.log n) ≤ Real.log n ∧
      Real.sqrt (Real.log (Real.log n)) ≤ Real.log n := by
  have hln := one_lt_log_of_three_le_r2 hn
  have hll_nn : 0 ≤ Real.log (Real.log n) := (Real.log_pos hln).le
  have hll_le : Real.log (Real.log n) ≤ Real.log n := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hln)]
  have hsqrt_le : Real.sqrt (Real.log (Real.log n)) ≤ Real.log n := by
    refine (Real.sqrt_le_sqrt hll_le).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact ⟨hll_nn, hll_le, hsqrt_le⟩

private lemma alg2_tinySet_card_le {m n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun t : Fin n ↦
      alg2EpochStart n (alg2EpochIdx n (by omega) t.1).1 < max m 3).card ≤ 2 * max m 3 := by
  have hn2 : 2 ≤ n := by omega
  have hcard : (Finset.univ.filter fun t : Fin n ↦
      alg2EpochStart n (alg2EpochIdx n hn2 t.1).1 < max m 3).card ≤
      (Finset.range (2 * max m 3)).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at ht ⊢
    set k := alg2EpochIdx n hn2 t.1
    have hlt_succ := lt_alg2EpochStart_succ_of_lt hn2 t.2
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk1
    · have hu1 := alg2EpochStart_one_le_two n
      rw [hk0, zero_add] at hlt_succ
      have hm3 : 3 ≤ max m 3 := le_max_right m 3
      omega
    · have huk_lt : alg2EpochStart n k.1 < n := alg2EpochStart_lt hn2 k.2
      have hδ_nn : 0 ≤ alg2Delta n := zero_le_one.trans (one_lt_alg2Delta hn2).le
      have hpow_lt : alg2Delta n ^ k.1 < (alg2EpochStart n k.1 : ℝ) + 1 := by
        have hmin : alg2EpochStart n k.1 = Nat.floor (alg2Delta n ^ k.1) := by
          have hk0 : k.1 ≠ 0 := by omega
          rw [alg2EpochStart_def] at huk_lt ⊢
          simp only [hk0, ↓reduceIte] at huk_lt ⊢
          exact min_eq_left (Nat.le_of_lt ((min_lt_iff.mp huk_lt).resolve_right (lt_irrefl n)))
        rw [hmin]; exact Nat.lt_floor_add_one _
      have hpow_M : alg2Delta n ^ k.1 < (max m 3 : ℝ) :=
        hpow_lt.trans_le (by exact_mod_cast (by omega : alg2EpochStart n k.1 + 1 ≤ max m 3))
      have hsucc_le : (alg2EpochStart n (k.1 + 1) : ℝ) ≤ alg2Delta n ^ (k.1 + 1) := by
        rw [alg2EpochStart_def]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (pow_nonneg hδ_nn _))
      have ht_real : (t.1 : ℝ) < (2 * (max m 3 : ℝ)) := calc
        (t.1 : ℝ) < alg2EpochStart n (k.1 + 1) := by exact_mod_cast hlt_succ
        _ ≤ alg2Delta n ^ (k.1 + 1) := hsucc_le
        _ = alg2Delta n * alg2Delta n ^ k.1 := by rw [pow_succ']
        _ ≤ 2 * alg2Delta n ^ k.1 :=
            mul_le_mul_of_nonneg_right (alg2Delta_le_two hn2) (pow_nonneg hδ_nn _)
        _ < 2 * (max m 3 : ℝ) := by linarith
      exact Nat.cast_lt (α := ℝ).mp
        (by simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_max] using ht_real)
  simpa only [Finset.card_range] using hcard

private lemma alg2_fiber_bounds {n : ℕ} (hn : 3 ≤ n) (k : Fin (alg2NumEpochs n)) (hk : 1 ≤ k.1) :
    let u := alg2EpochStart n
    let fiber := Finset.univ.filter fun t : Fin n ↦ alg2EpochIdx n (by omega) t.1 = k
    (fiber.card : ℝ) ≤ 4 * (u k.1 : ℝ) ∧
      (fiber.card : ℝ) / Real.sqrt (u k.1 : ℝ) ≤
        2 * Real.sqrt 2 * (Real.sqrt (alg2Delta n)) ^ k.1 := by
  intro u fiber
  have hn2 : 2 ≤ n := by omega
  have huk_lt : u k.1 < n := alg2EpochStart_lt hn2 k.2
  have hk0 : k.1 ≠ 0 := by omega
  have hδ_nn : 0 ≤ alg2Delta n := zero_le_one.trans (one_lt_alg2Delta hn2).le
  have hmin : u k.1 = Nat.floor (alg2Delta n ^ k.1) := by
    change alg2EpochStart n k.1 < n at huk_lt
    change alg2EpochStart n k.1 = _
    rw [alg2EpochStart_def] at huk_lt ⊢
    simp only [hk0, ↓reduceIte] at huk_lt ⊢
    exact min_eq_left (Nat.le_of_lt ((min_lt_iff.mp huk_lt).resolve_right (lt_irrefl n)))
  have hpow_lt : alg2Delta n ^ k.1 < 2 * (u k.1 : ℝ) := by
    have h1 : alg2Delta n ^ k.1 < (u k.1 : ℝ) + 1 := by rw [hmin]; exact Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ u k.1 := by exact_mod_cast one_le_alg2EpochStart hn2 hk
    linarith
  have hsucc_le : (u (k.1 + 1) : ℝ) ≤ 2 * alg2Delta n ^ k.1 := by
    have h1 : (u (k.1 + 1) : ℝ) ≤ alg2Delta n ^ (k.1 + 1) := by
      change (alg2EpochStart n (k.1 + 1) : ℝ) ≤ _
      rw [alg2EpochStart_def]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (pow_nonneg hδ_nn _))
    calc (u (k.1 + 1) : ℝ) ≤ alg2Delta n ^ (k.1 + 1) := h1
      _ = alg2Delta n * alg2Delta n ^ k.1 := by rw [pow_succ']
      _ ≤ 2 * alg2Delta n ^ k.1 :=
          mul_le_mul_of_nonneg_right (alg2Delta_le_two hn2) (pow_nonneg hδ_nn _)
  have hcard_le : fiber.card ≤ u (k.1 + 1) := by
    have hcard : fiber.card ≤ (Finset.range (u (k.1 + 1))).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at ht ⊢
      have hlt := lt_alg2EpochStart_succ_of_lt hn2 t.2
      rw [ht] at hlt; exact hlt
    simpa only [Finset.card_range] using hcard
  have hcard_pow : (fiber.card : ℝ) ≤ 2 * alg2Delta n ^ k.1 :=
    (Nat.cast_le.mpr hcard_le).trans hsucc_le
  refine ⟨hcard_pow.trans (by linarith), ?_⟩
  have huk_pos : (0 : ℝ) < u k.1 := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_alg2EpochStart hn2 hk)
  have hsqrt_pos : 0 < Real.sqrt (u k.1 : ℝ) := Real.sqrt_pos.mpr huk_pos
  have hsδ_pow : (Real.sqrt (alg2Delta n)) ^ k.1 * (Real.sqrt (alg2Delta n)) ^ k.1 =
      alg2Delta n ^ k.1 := by
    rw [← mul_pow, Real.mul_self_sqrt hδ_nn]
  have hpow : (Real.sqrt (alg2Delta n)) ^ k.1 = Real.sqrt (alg2Delta n ^ k.1) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hδ_nn _) (pow_nonneg (Real.sqrt_nonneg _) _),
      ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hδ_nn]
  have hratio : (Real.sqrt (alg2Delta n)) ^ k.1 ≤ Real.sqrt 2 * Real.sqrt (u k.1 : ℝ) := by
    rw [hpow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hpow_lt.le
  calc (fiber.card : ℝ) / Real.sqrt (u k.1 : ℝ)
      ≤ (2 * ((Real.sqrt (alg2Delta n)) ^ k.1 * (Real.sqrt (alg2Delta n)) ^ k.1)) /
          Real.sqrt (u k.1 : ℝ) :=
        div_le_div_of_nonneg_right (hsδ_pow.symm ▸ hcard_pow) hsqrt_pos.le
    _ = 2 * (Real.sqrt (alg2Delta n)) ^ k.1 *
          ((Real.sqrt (alg2Delta n)) ^ k.1 / Real.sqrt (u k.1 : ℝ)) := by ring
    _ ≤ 2 * (Real.sqrt (alg2Delta n)) ^ k.1 * Real.sqrt 2 := by
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hsqrt_pos).mpr hratio) (by positivity)
    _ = 2 * Real.sqrt 2 * (Real.sqrt (alg2Delta n)) ^ k.1 := by ring

private lemma alg2_geom_sqrt_delta_sum_le {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range (alg2NumEpochs n), (Real.sqrt (alg2Delta n)) ^ k ≤ 10 * Real.sqrt n := by
  have hn2 : 2 ≤ n := by omega
  have hδ_pos : 0 ≤ alg2Delta n := zero_le_one.trans (one_lt_alg2Delta hn2).le
  have hlo : (11 / 10 : ℝ) ≤ Real.sqrt (alg2Delta n) := by
    refine le_trans ?_ (Real.sqrt_le_sqrt (sqrt_two_le_alg2Delta hn))
    have h121 : (121 / 100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    simpa [show (121 / 100 : ℝ) = (11 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)] using Real.sqrt_le_sqrt h121
  have hne : Real.sqrt (alg2Delta n) ≠ 1 := by linarith
  have hpowL : (Real.sqrt (alg2Delta n)) ^ alg2NumEpochs n = Real.sqrt n := by
    have hsq : ((Real.sqrt (alg2Delta n)) ^ alg2NumEpochs n) ^ 2 = (n : ℝ) := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hδ_pos, alg2Delta_pow_alg2NumEpochs hn2]
    exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg n)
      (pow_nonneg (Real.sqrt_nonneg _) _)).mpr hsq.symm).symm
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
  rw [geom_sum_eq hne, hpowL]
  calc (Real.sqrt n - 1) / (Real.sqrt (alg2Delta n) - 1)
      ≤ (Real.sqrt n - 1) / (1 / 10) :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    _ ≤ 10 * Real.sqrt n := by linarith

end Alg2Helpers

/-! ### 2. Integrated L², Consumption-Deviation, and Depletion Bounds -/

section Alg2CoreBounds

private def alg2EpochPriceFn {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (n : ℕ)
    (k : Fin (alg2NumEpochs n))
    (h : Fin (alg2EpochStart n k.1) → EuclideanSpace ℝ (Fin m) × ℝ) : EuclideanSpace ℝ (Fin m) :=
  if k.1 = 0 then 0
  else olpDualOptSelector d d_under rbar (fun j ↦ (h j).1) (fun j ↦ (h j).2)

private lemma alg2EpochPriceFn_congr {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ)
    (n : ℕ) {k₁ k₂ : Fin (alg2NumEpochs n)} (hk : k₁ = k₂)
    (f : ℕ → EuclideanSpace ℝ (Fin m) × ℝ) :
    alg2EpochPriceFn d d_under rbar n k₁ (fun j ↦ f j.1) =
      alg2EpochPriceFn d d_under rbar n k₂ (fun j ↦ f j.1) := by
  subst hk; rfl

private lemma measurable_alg2EpochPriceFn {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ)
    (n : ℕ) (k : Fin (alg2NumEpochs n)) : Measurable (alg2EpochPriceFn d d_under rbar n k) := by
  unfold alg2EpochPriceFn
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte]; exact measurable_const
  · simp only [hk0, ↓reduceIte]
    exact (measurable_olpDualOptSelector d d_under rbar).comp
      ((measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j)))

private lemma alg2EpochPriceFn_mem_omegaP {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (n : ℕ) (k : Fin (alg2NumEpochs n))
    (h : Fin (alg2EpochStart n k.1) → EuclideanSpace ℝ (Fin m) × ℝ) :
    alg2EpochPriceFn d d_under rbar n k h ∈ omegaP d_under rbar := by
  by_cases hk0 : k.1 = 0
  · simp [alg2EpochPriceFn, hk0, mem_omegaP_iff, div_nonneg hrbar hd_pos.le]
  · simp only [alg2EpochPriceFn, hk0, ↓reduceIte]
    exact olpDualOptSelector_mem_omegaP d hd_pos hrbar _ _

private lemma dualPolicyPrice_alg2_match {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m T n : ℕ} (hn : 3 ≤ n)
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : Fin n) (ω : Ω) :
    dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
        d (alg2Policy d d_under rbar n) t =
      alg2EpochPriceFn d d_under rbar n (alg2EpochIdx n (by omega) t.1)
        (fun j : Fin (alg2EpochStart n (alg2EpochIdx n (by omega) t.1).1) ↦ P.value j.1 ω) := by
  rw [dualPolicyPrice_alg2_eq hn]; rfl

private def mLogScale (m : ℕ) : ℝ := max ((m : ℝ) * Real.log m) 1

private lemma one_le_mLogScale (m : ℕ) : 1 ≤ mLogScale m := le_max_right _ _

private lemma mLogScale_eq_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    mLogScale m = (m : ℝ) * Real.log m := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  have hlogm : (1 / 2 : ℝ) < Real.log m :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hm2)
  exact max_eq_left (by nlinarith)

private lemma alg2_l2_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ} (_hm : 1 ≤ m) (hn : max m 3 ≤ n)
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens C_dc : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hC_pos : 0 < C_dc)
    (hDC_l2 : ∀ {u₀ : ℕ}, max m 3 ≤ u₀ →
      ∫ ω, ‖olpDualOptSelector d d_under rbar
          (fun j : Fin u₀ ↦ (P.value j.1 ω).1) (fun j : Fin u₀ ↦ (P.value j.1 ω).2) -
          pStar‖ ^ 2 ∂μ ≤
        C_dc * (mLogScale m * Real.log (Real.log u₀) / (u₀ : ℝ))) :
    ∑ t : Fin n, ∫ ω, ‖dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg2Policy d d_under rbar n) t - pStar‖ ^ 2 ∂μ ≤
      (4 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2 +
        24 * C_dc * mLogScale m) * (Real.sqrt n * Real.log n) := by
  have hn3 : 3 ≤ n := le_trans (le_max_right m 3) hn
  have hn2 : 2 ≤ n := by omega
  let L := alg2NumEpochs n
  let ep : Fin n → Fin L := fun t ↦ alg2EpochIdx n hn2 t.1
  let u : ℕ → ℕ := alg2EpochStart n
  let tinySet : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ u (ep t).1 < max m 3
  let p_t (t : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
    dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg2Policy d d_under rbar n) t
  have hpt_bd (t : Fin n) : ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ ≤ (2 * (rbar / d_under)) ^ 2 := by
    have hmem (ω : Ω) : p_t t ω ∈ omegaP d_under rbar :=
      dualPolicyPrice_alg2_mem_omegaP hOLP.hd_under_pos hOLP.hrbar_pos.le _ _ t
    have hm_pt : Measurable (fun ω ↦ ‖p_t t ω - pStar‖ ^ 2) :=
      ((continuous_norm.measurable.comp (((measurable_dualPolicyPrice d _ t).comp
        (measurable_procPair P n)).sub measurable_const)).pow_const 2)
    have hint : Integrable (fun ω ↦ ‖p_t t ω - pStar‖ ^ 2) μ :=
      Integrable.of_bound hm_pt.aestronglyMeasurable ((2 * (rbar / d_under)) ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_sub_le_two_div_omegaP (hmem ω) hOLP.pStar_mem_omegaP) 2)
    refine (integral_mono hint (integrable_const _) fun ω ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_two_div_omegaP (hmem ω) hOLP.pStar_mem_omegaP) 2).trans_eq (by simp)
  have htiny_le : ∑ t ∈ tinySet, ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ ≤
      4 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2 * (Real.sqrt n * Real.log n) := by
    have hcard : (tinySet.card : ℝ) ≤ 2 * (max m 3 : ℝ) := by
      exact_mod_cast alg2_tinySet_card_le (m := m) hn3
    have hbd1 : ∑ t ∈ tinySet, ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ ≤
        2 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2 :=
      (Finset.sum_le_sum fun t _ ↦ hpt_bd t).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
    have hsqrtlog := one_le_two_sqrt_mul_log_r2 hn2
    calc ∑ t ∈ tinySet, ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ
        ≤ (2 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2) * 1 := by linarith
      _ ≤ (2 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2) *
            (2 * (Real.sqrt n * Real.log n)) :=
          mul_le_mul_of_nonneg_left hsqrtlog (by positivity)
      _ = 4 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2 * (Real.sqrt n * Real.log n) := by ring
  let largeSet : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ ¬ u (ep t).1 < max m 3
  have hml_nn : 0 ≤ mLogScale m := le_trans zero_le_one (one_le_mLogScale m)
  have hlog_m_le := sqrt_log_log_le_log_r2 hn3
  have hlarge_fiber (k : Fin L) :
      ∑ t ∈ largeSet.filter (fun t ↦ ep t = k), ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ ≤
        4 * C_dc * mLogScale m * Real.log n := by
    by_cases hkn : max m 3 ≤ u k.1
    · have hk1 : 1 ≤ k.1 := by
        by_contra hk0
        have : k.1 = 0 := by omega
        have : u k.1 = 0 := by simp [u, this]
        omega
      have huk_pos : (0 : ℝ) < u k.1 := by
        have : 3 ≤ u k.1 := (le_max_right m 3).trans hkn
        exact_mod_cast (by omega : 0 < u k.1)
      have hterm (t : Fin n) (ht : t ∈ largeSet.filter (fun t ↦ ep t = k)) :
          ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ ≤
            C_dc * (mLogScale m * Real.log n / (u k.1 : ℝ)) := by
        have hep : ep t = k := (Finset.mem_filter.mp ht).2
        have hp_eq (ω : Ω) : p_t t ω = olpDualOptSelector d d_under rbar
            (fun j : Fin (u k.1) ↦ (P.value j.1 ω).1)
            (fun j : Fin (u k.1) ↦ (P.value j.1 ω).2) := by
          have hmt := dualPolicyPrice_alg2_match hn3 P d d_under rbar t ω
          change p_t t ω = _ at hmt
          have hk0 : k.1 ≠ 0 := by omega
          have hep' : alg2EpochIdx n (by omega) t.1 = k := hep
          rw [hmt, hep', alg2EpochPriceFn]; simp only [hk0, ↓reduceIte]; rfl
        simp_rw [hp_eq]
        refine (hDC_l2 hkn).trans ?_
        have hu3 : 3 ≤ u k.1 := (le_max_right m 3).trans hkn
        have huk_le_n : u k.1 ≤ n := alg2EpochStart_le_self n k.1
        have hll_le : Real.log (Real.log (u k.1 : ℝ)) ≤ Real.log n := by
          have hln_u := one_lt_log_of_three_le_r2 hu3
          have hlog_mono : Real.log (u k.1 : ℝ) ≤ Real.log n :=
            Real.log_le_log (by positivity) (by exact_mod_cast huk_le_n)
          exact (Real.log_le_log (zero_lt_one.trans hln_u) hlog_mono).trans hlog_m_le.2.1
        gcongr
      have hfib_sub : largeSet.filter (fun t ↦ ep t = k) ⊆
          Finset.univ.filter (fun t : Fin n ↦ ep t = k) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hcard_le : ((largeSet.filter (fun t ↦ ep t = k)).card : ℝ) ≤ 4 * (u k.1 : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hfib_sub)).trans (alg2_fiber_bounds hn3 k hk1).1
      calc ∑ t ∈ largeSet.filter (fun t ↦ ep t = k), ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ
          ≤ ∑ _t ∈ largeSet.filter (fun t ↦ ep t = k),
              C_dc * (mLogScale m * Real.log n / (u k.1 : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((largeSet.filter (fun t ↦ ep t = k)).card : ℝ) *
              (C_dc * (mLogScale m * Real.log n / (u k.1 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (u k.1 : ℝ)) *
              (C_dc * (mLogScale m * Real.log n / (u k.1 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 4 * C_dc * mLogScale m * Real.log n := by
            field_simp [huk_pos.ne']
    · have hemp : largeSet.filter (fun t ↦ ep t = k) = ∅ := by
        ext t; simp only [largeSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨ht1, ht2⟩; exact ht1 (by rw [ht2]; exact not_le.mp hkn)
      rw [hemp, Finset.sum_empty]
      have : 0 ≤ Real.log n := (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
      positivity
  have hlarge_le : ∑ t ∈ largeSet, ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ ≤
      24 * C_dc * mLogScale m * (Real.sqrt n * Real.log n) := by
    have hsplit_fib : ∑ t ∈ largeSet, ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ =
        ∑ k : Fin L, ∑ t ∈ largeSet.filter (fun t ↦ ep t = k),
          ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := ep) (fun _ _ ↦ Finset.mem_univ _)]
    have hln_nn : 0 ≤ Real.log n := (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
    have hL_le : (L : ℝ) ≤ 3 * Real.log n := alg2NumEpochs_le_three_log hn3
    have hlog_sq : Real.log n * Real.log n ≤ 2 * Real.sqrt n * Real.log n :=
      mul_le_mul_of_nonneg_right (log_le_two_sqrt_r2 (by positivity)) hln_nn
    calc ∑ t ∈ largeSet, ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ
        = ∑ k : Fin L, ∑ t ∈ largeSet.filter (fun t ↦ ep t = k),
            ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ := hsplit_fib
      _ ≤ (L : ℝ) * (4 * C_dc * mLogScale m * Real.log n) :=
          (Finset.sum_le_sum fun k _ ↦ hlarge_fiber k).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      _ ≤ 12 * C_dc * mLogScale m * (Real.log n * Real.log n) :=
          (mul_le_mul_of_nonneg_right hL_le (by positivity)).trans_eq (by ring)
      _ ≤ 24 * C_dc * mLogScale m * (Real.sqrt n * Real.log n) :=
          (mul_le_mul_of_nonneg_left hlog_sq (by positivity)).trans_eq (by ring)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : Fin n ↦ u (ep t).1 < max m 3)]
  exact (add_le_add htiny_le hlarge_le).trans_eq (by ring)

private lemma alg2_consDiff_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ} (_hm : 1 ≤ m) (hT : 1 ≤ T) (hn : max m 3 ≤ n)
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens C_dc : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hC_pos : 0 < C_dc)
    (hDC_l1 : ∀ {u₀ : ℕ}, max m 3 ≤ u₀ →
      ∫ ω, ‖olpDualOptSelector d d_under rbar
          (fun j : Fin u₀ ↦ (P.value j.1 ω).1) (fun j : Fin u₀ ↦ (P.value j.1 ω).2) - pStar‖ ∂μ ≤
        C_dc * Real.sqrt (mLogScale m * Real.log (Real.log u₀) / (u₀ : ℝ)))
    (i : Fin m) :
    ∑ t : Fin n, ∫ ω, |alg2CoordCons (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg2Policy d d_under rbar n) t) i (P.value t.1 ω) -
        alg2CoordCons pStar i (P.value t.1 ω)| ∂μ ≤
      ((4 * (max m 3 : ℝ) + 6 * (T : ℝ)) * abar +
        20 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m)) *
        (Real.sqrt n * Real.log n) := by
  have hn3 : 3 ≤ n := le_trans (le_max_right m 3) hn
  have hn2 : 2 ≤ n := by omega
  let L := alg2NumEpochs n
  let ep : Fin n → Fin L := fun t ↦ alg2EpochIdx n hn2 t.1
  let u : ℕ → ℕ := alg2EpochStart n
  let p_t (t : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
    dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg2Policy d d_under rbar n) t
  let f (t : Fin n) (ω : Ω) : ℝ :=
    |alg2CoordCons (p_t t ω) i (P.value t.1 ω) - alg2CoordCons pStar i (P.value t.1 ω)|
  have hf_meas (t : Fin n) : Measurable (f t) := by
    have hpt_m : Measurable (p_t t) :=
      (measurable_dualPolicyPrice d (alg2Policy d d_under rbar n) t).comp (measurable_procPair P n)
    have hvt_m : Measurable (fun ω ↦ P.value t.1 ω) := P.measurable_value t.1
    have hcons_pt : Measurable (fun ω ↦ alg2CoordCons (p_t t ω) i (P.value t.1 ω)) := by
      simp_rw [alg2CoordCons_def]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
        (measurable_fst.comp hvt_m)).mul (Measurable.ite (measurableSet_lt
          (continuous_inner.measurable.comp ((measurable_fst.comp hvt_m).prodMk hpt_m))
          (measurable_snd.comp hvt_m)) measurable_const measurable_const)
    exact continuous_abs.measurable.comp
      (hcons_pt.sub ((measurable_alg2CoordCons pStar i).comp hvt_m))
  have hf_bd (t : Fin n) : ∫ ω, f t ω ∂μ ≤ abar := by
    have hae : ∀ᵐ ω ∂μ, ‖(P.value t.1 ω).1‖ ≤ abar := (hOLP.value_ae_bounded t.1).mono fun _ h ↦ h.1
    have hint : Integrable (f t) μ := Integrable.of_bound (hf_meas t).aestronglyMeasurable abar
      (hae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_alg2CoordCons_sub_le _ _ i hω)
    exact (integral_mono_ae hint (integrable_const abar)
      (hae.mono fun ω hω ↦ abs_alg2CoordCons_sub_le _ _ i hω)).trans_eq (by simp)
  let nonPost : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦
    u (ep t).1 < max m 3 ∨ t.1 < u (ep t).1 + T
  have hnonPost_card : nonPost.card ≤ 2 * max m 3 + T * L := by
    let tinySet := Finset.univ.filter fun t : Fin n ↦ u (ep t).1 < max m 3
    let transSet := Finset.univ.filter fun t : Fin n ↦ t.1 < u (ep t).1 + T
    have hsub : nonPost ⊆ tinySet ∪ transSet := fun t ht ↦ by
      simp only [nonPost, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        tinySet, transSet] at ht ⊢; exact ht
    have htrans_card : transSet.card ≤ T * L := by
      have hsub2 : transSet ⊆ (Finset.univ : Finset (Fin L)).biUnion fun k ↦
          Finset.univ.filter fun t : Fin n ↦ ep t = k ∧ t.1 < u k.1 + T := fun t ht ↦
        Finset.mem_biUnion.mpr ⟨ep t, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp ht).2⟩⟩
      have hck (k : Fin L) :
          (Finset.univ.filter fun t : Fin n ↦ ep t = k ∧ t.1 < u k.1 + T).card ≤ T := by
        have hsub_ico : (Finset.univ.filter fun t : Fin n ↦ ep t = k ∧ t.1 < u k.1 + T).card ≤
            (Finset.Ico (u k.1) (u k.1 + T)).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico] at ht ⊢
          have hle := alg2EpochStart_alg2EpochIdx_le hn2 t.1
          change u (ep t).1 ≤ t.1 at hle
          rw [ht.1] at hle
          exact ⟨hle, ht.2⟩
        simpa [Nat.card_Ico] using hsub_ico
      exact (Finset.card_le_card hsub2).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun k _ ↦ hck k).trans_eq (by simp [mul_comm])))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add (alg2_tinySet_card_le hn3) htrans_card))
  have hnonPost_sum : ∑ t ∈ nonPost, ∫ ω, f t ω ∂μ ≤
      (4 * (max m 3 : ℝ) + 6 * (T : ℝ)) * abar * (Real.sqrt n * Real.log n) := by
    have hsqrt_1 : 1 ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
    have hTL : ((T * L : ℕ) : ℝ) ≤ 3 * (T : ℝ) * (Real.sqrt n * Real.log n) := by
      have hL_le := alg2NumEpochs_le_three_log hn3
      have hln_nn : 0 ≤ Real.log n := (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
      calc ((T * L : ℕ) : ℝ) = (T : ℝ) * (L : ℝ) := by push_cast; ring
        _ ≤ (T : ℝ) * (3 * Real.log n) := mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg T)
        _ = 3 * (T : ℝ) * (1 * Real.log n) := by ring
        _ ≤ 3 * (T : ℝ) * (Real.sqrt n * Real.log n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_1 hln_nn) (by positivity)
    have hcard_r : (nonPost.card : ℝ) ≤
        (4 * (max m 3 : ℝ) + 6 * (T : ℝ)) * (Real.sqrt n * Real.log n) := by
      have htiny_r : ((2 * max m 3 : ℕ) : ℝ) ≤
          4 * (max m 3 : ℝ) * (Real.sqrt n * Real.log n) := by
        have := one_le_two_sqrt_mul_log_r2 hn2
        calc ((2 * max m 3 : ℕ) : ℝ) = (2 * (max m 3 : ℝ)) * 1 := by
              push_cast [Nat.cast_max]; ring
          _ ≤ (2 * (max m 3 : ℝ)) * (2 * (Real.sqrt n * Real.log n)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 4 * (max m 3 : ℝ) * (Real.sqrt n * Real.log n) := by ring
      have hTL2 : ((T * L : ℕ) : ℝ) ≤ 6 * (T : ℝ) * (Real.sqrt n * Real.log n) :=
        hTL.trans (by
          have : 0 ≤ Real.sqrt n * Real.log n :=
            mul_nonneg (Real.sqrt_nonneg _) (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
          nlinarith)
      have hcast_le : (nonPost.card : ℝ) ≤ ((2 * max m 3 : ℕ) : ℝ) + ((T * L : ℕ) : ℝ) := by
        exact_mod_cast hnonPost_card
      linarith
    calc ∑ t ∈ nonPost, ∫ ω, f t ω ∂μ ≤ ∑ _t ∈ nonPost, abar := Finset.sum_le_sum fun t _ ↦ hf_bd t
      _ = (nonPost.card : ℝ) * abar := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((4 * (max m 3 : ℝ) + 6 * (T : ℝ)) * (Real.sqrt n * Real.log n)) * abar :=
          mul_le_mul_of_nonneg_right hcard_r hOLP.habar_pos.le
      _ = (4 * (max m 3 : ℝ) + 6 * (T : ℝ)) * abar * (Real.sqrt n * Real.log n) := by ring
  let postSet := Finset.univ.filter fun t : Fin n ↦ ¬ (u (ep t).1 < max m 3 ∨ t.1 < u (ep t).1 + T)
  have hml_nn : 0 ≤ mLogScale m := le_trans zero_le_one (one_le_mLogScale m)
  have hlog_m_le := sqrt_log_log_le_log_r2 hn3
  have hmu_pos := hOLP.hmuDens_pos
  have ha_pos := hOLP.habar_pos
  have hpost_fiber (k : Fin L) :
      ∑ t ∈ postSet.filter (fun t ↦ ep t = k), ∫ ω, f t ω ∂μ ≤
        2 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m) *
          Real.log n * (Real.sqrt (alg2Delta n)) ^ k.1 := by
    by_cases hkn : max m 3 ≤ u k.1
    · have hk1 : 1 ≤ k.1 := by
        by_contra hk0
        have : k.1 = 0 := by omega
        have : u k.1 = 0 := by simp [u, this]
        omega
      have hterm (t : Fin n) (ht : t ∈ postSet.filter (fun t ↦ ep t = k)) :
          ∫ ω, f t ω ∂μ ≤ muDens * abar ^ 2 *
            (C_dc * Real.sqrt (mLogScale m) * Real.log n / Real.sqrt (u k.1 : ℝ)) := by
        obtain ⟨ht_post, hep⟩ := Finset.mem_filter.mp ht
        have hpost_props : max m 3 ≤ u k.1 ∧ u k.1 + T ≤ t.1 := by
          simp only [postSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
            not_lt] at ht_post
          rw [← hep]; exact ht_post
        have hep' : alg2EpochIdx n (by omega) t.1 = k := hep
        have hpc := alg2Epoch_consDiff_postCycle_bound hOLP
          (alg2EpochPriceFn d d_under rbar n k) (measurable_alg2EpochPriceFn d d_under rbar n k)
          (alg2EpochPriceFn_mem_omegaP d hOLP.hd_under_pos hOLP.hrbar_pos.le n k) t
          hpost_props.2 i (p_t t) (Eventually.of_forall fun ω ↦
            (dualPolicyPrice_alg2_match hn3 P d d_under rbar t ω).trans
              (alg2EpochPriceFn_congr d d_under rbar n hep' fun j ↦ P.value j ω))
        have hp_eq (ω : Ω) : p_t t ω = olpDualOptSelector d d_under rbar
            (fun j : Fin (u k.1) ↦ (P.value j.1 ω).1)
            (fun j : Fin (u k.1) ↦ (P.value j.1 ω).2) := by
          have hmt := dualPolicyPrice_alg2_match hn3 P d d_under rbar t ω
          change p_t t ω = _ at hmt
          have hk0 : k.1 ≠ 0 := by omega
          rw [hmt, hep', alg2EpochPriceFn]; simp only [hk0, ↓reduceIte]; rfl
        have hl1 : ∫ ω, ‖p_t t ω - pStar‖ ∂μ ≤
            C_dc * Real.sqrt (mLogScale m) * Real.log n / Real.sqrt (u k.1 : ℝ) := by
          simp_rw [hp_eq]
          refine (hDC_l1 hkn).trans ?_
          have hu3 : 3 ≤ u k.1 := (le_max_right m 3).trans hkn
          have huk_le_n : u k.1 ≤ n := alg2EpochStart_le_self n k.1
          have hll_nn : 0 ≤ Real.log (Real.log (u k.1 : ℝ)) :=
            (Real.log_pos (one_lt_log_of_three_le_r2 hu3)).le
          have hll_le : Real.log (Real.log (u k.1 : ℝ)) ≤ Real.log (Real.log n) :=
            Real.log_le_log (zero_lt_one.trans (one_lt_log_of_three_le_r2 hu3))
              (Real.log_le_log (by positivity) (by exact_mod_cast huk_le_n))
          have hnum : Real.sqrt (mLogScale m * Real.log (Real.log (u k.1 : ℝ)) /
              (u k.1 : ℝ)) ≤
              Real.sqrt (mLogScale m) * Real.log n / Real.sqrt (u k.1 : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul hml_nn]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((Real.sqrt_le_sqrt hll_le).trans hlog_m_le.2.2) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
          exact (mul_le_mul_of_nonneg_left hnum hC_pos.le).trans_eq (by ring)
        exact hpc.trans (mul_le_mul_of_nonneg_left hl1 (by positivity))
      have hfib_sub : postSet.filter (fun t ↦ ep t = k) ⊆
          Finset.univ.filter (fun t : Fin n ↦ ep t = k) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hcard_div := (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card hfib_sub)) (Real.sqrt_nonneg _)).trans
        (alg2_fiber_bounds hn3 k hk1).2
      calc ∑ t ∈ postSet.filter (fun t ↦ ep t = k), ∫ ω, f t ω ∂μ
          ≤ ∑ _t ∈ postSet.filter (fun t ↦ ep t = k), muDens * abar ^ 2 *
              (C_dc * Real.sqrt (mLogScale m) * Real.log n / Real.sqrt (u k.1 : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((postSet.filter (fun t ↦ ep t = k)).card : ℝ) / Real.sqrt (u k.1 : ℝ) *
              (muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m) * Real.log n) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * Real.sqrt 2 * (Real.sqrt (alg2Delta n)) ^ k.1) *
              (muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m) * Real.log n) :=
            mul_le_mul_of_nonneg_right hcard_div (by
              have : 0 ≤ Real.log n := (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
              positivity)
        _ = 2 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m) *
              Real.log n * (Real.sqrt (alg2Delta n)) ^ k.1 := by ring
    · have hemp : postSet.filter (fun t ↦ ep t = k) = ∅ := by
        ext t; simp only [postSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨ht1, _⟩, ht2⟩; exact hkn (ht2 ▸ ht1)
      rw [hemp, Finset.sum_empty]
      have : 0 ≤ Real.log n := (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
      positivity
  have hpost_sum : ∑ t ∈ postSet, ∫ ω, f t ω ∂μ ≤
      20 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m) *
        (Real.sqrt n * Real.log n) := by
    have hsplit_fib : ∑ t ∈ postSet, ∫ ω, f t ω ∂μ =
        ∑ k : Fin L, ∑ t ∈ postSet.filter (fun t ↦ ep t = k), ∫ ω, f t ω ∂μ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := ep) (fun _ _ ↦ Finset.mem_univ _)]
    have hgeom : ∑ k : Fin L, (Real.sqrt (alg2Delta n)) ^ k.1 ≤ 10 * Real.sqrt n := by
      rw [Fin.sum_univ_eq_sum_range]; exact alg2_geom_sqrt_delta_sum_le hn3
    have hcoeff_nn : 0 ≤ 2 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc *
        Real.sqrt (mLogScale m) * Real.log n := by
      have : 0 ≤ Real.log n := (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
      positivity
    calc ∑ t ∈ postSet, ∫ ω, f t ω ∂μ
        = ∑ k : Fin L, ∑ t ∈ postSet.filter (fun t ↦ ep t = k), ∫ ω, f t ω ∂μ := hsplit_fib
      _ ≤ ∑ k : Fin L, (2 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc *
            Real.sqrt (mLogScale m) * Real.log n) * (Real.sqrt (alg2Delta n)) ^ k.1 :=
          Finset.sum_le_sum fun k _ ↦ hpost_fiber k
      _ = (2 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m) *
            Real.log n) * ∑ k : Fin L, (Real.sqrt (alg2Delta n)) ^ k.1 := by rw [← Finset.mul_sum]
      _ ≤ (2 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m) *
            Real.log n) * (10 * Real.sqrt n) := mul_le_mul_of_nonneg_left hgeom hcoeff_nn
      _ = 20 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m) *
            (Real.sqrt n * Real.log n) := by ring
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : Fin n ↦ u (ep t).1 < max m 3 ∨ t.1 < u (ep t).1 + T)]
  exact (add_le_add hnonPost_sum hpost_sum).trans_eq (by ring)

private lemma alg2_rem_and_leftover_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ} (_hm : 1 ≤ m) (hT : 1 ≤ T) (hn : max m 3 ≤ n)
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (w : ℕ) (hw : w ≤ 2) (remTime leftoverSum : Ω → ℝ)
    (hrem_int : Integrable remTime μ) (hleft_int : Integrable leftoverSum μ)
    (hrem_path : ∀ᵐ ω ∂μ, remTime ω ≤ (abar + ∑ i : Fin m, (alg2CoordMaxDev P pStar n i ω +
      ((w : ℝ) * abar + ∑ t : Fin n,
        |alg2CoordCons (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg2Policy d d_under rbar n) t) i (P.value t.1 ω) -
          alg2CoordCons pStar i (P.value t.1 ω)|))) / d_under)
    (hleft_path : ∀ᵐ ω ∂μ, leftoverSum ω ≤ 2 * (m : ℝ) * abar * remTime ω +
      ∑ i : Fin m, (alg2CoordMaxDev P pStar n i ω + ((w : ℝ) * abar + ∑ t : Fin n,
        |alg2CoordCons (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg2Policy d d_under rbar n) t) i (P.value t.1 ω) -
          alg2CoordCons pStar i (P.value t.1 ω)|)))
    {C_cd : ℝ} (_hC_cd_nn : 0 ≤ C_cd)
    (hcd : ∀ i : Fin m, ∑ t : Fin n, ∫ ω, |alg2CoordCons
        (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg2Policy d d_under rbar n) t) i (P.value t.1 ω) -
        alg2CoordCons pStar i (P.value t.1 ω)| ∂μ ≤ C_cd * (Real.sqrt n * Real.log n)) :
    let B_sum := (m : ℝ) * (6 * abar * (T : ℝ) + 4 * abar + C_cd)
    let B_rem := (2 * abar + B_sum) / d_under
    (∫ ω, remTime ω ∂μ ≤ B_rem * (Real.sqrt n * Real.log n)) ∧
      (∫ ω, leftoverSum ω ∂μ ≤ (2 * (m : ℝ) * abar * B_rem + B_sum) *
        (Real.sqrt n * Real.log n)) := by
  intro B_sum B_rem
  have hn3 : 3 ≤ n := le_trans (le_max_right m 3) hn
  have hn2 : 2 ≤ n := by omega
  have h1n : 1 ≤ n := by omega
  have hsqrt1 : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast h1n : (1 : ℝ) ≤ n)
  have hlog1 : 1 ≤ Real.log n := (one_lt_log_of_three_le_r2 hn3).le
  have hsl_1 : 1 ≤ Real.sqrt n * Real.log n := one_le_mul_of_one_le_of_one_le hsqrt1 hlog1
  let p_t (t : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
    dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg2Policy d d_under rbar n) t
  let g_i (i : Fin m) (ω : Ω) : ℝ := ∑ t : Fin n,
    |alg2CoordCons (p_t t ω) i (P.value t.1 ω) - alg2CoordCons pStar i (P.value t.1 ω)|
  have hg_term_int (i : Fin m) (t : Fin n) : Integrable (fun ω ↦
      |alg2CoordCons (p_t t ω) i (P.value t.1 ω) - alg2CoordCons pStar i (P.value t.1 ω)|) μ := by
    have hpt_m : Measurable (p_t t) :=
      (measurable_dualPolicyPrice d (alg2Policy d d_under rbar n) t).comp (measurable_procPair P n)
    have hvt_m : Measurable (fun ω ↦ P.value t.1 ω) := P.measurable_value t.1
    have hc_m : Measurable (fun ω ↦ alg2CoordCons (p_t t ω) i (P.value t.1 ω)) := by
      simp_rw [alg2CoordCons_def]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
        (measurable_fst.comp hvt_m)).mul (Measurable.ite (measurableSet_lt
          (continuous_inner.measurable.comp ((measurable_fst.comp hvt_m).prodMk hpt_m))
          (measurable_snd.comp hvt_m)) measurable_const measurable_const)
    exact Integrable.of_bound (continuous_abs.measurable.comp
      (hc_m.sub ((measurable_alg2CoordCons pStar i).comp hvt_m))).aestronglyMeasurable abar
      ((hOLP.value_ae_bounded t.1).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_alg2CoordCons_sub_le _ _ i hω.1)
  have hg_int (i : Fin m) : Integrable (g_i i) μ :=
    integrable_finsetSum Finset.univ fun t _ ↦ hg_term_int i t
  let D_i (i : Fin m) (ω : Ω) : ℝ :=
    alg2CoordMaxDev P pStar n i ω + ((w : ℝ) * abar + g_i i ω)
  have hD_int (i : Fin m) : Integrable (D_i i) μ :=
    (integrable_alg2CoordMaxDev hOLP n i).add ((integrable_const _).add (hg_int i))
  have hsumD_int : Integrable (fun ω ↦ ∑ i : Fin m, D_i i ω) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hD_int i
  have hD_exp (i : Fin m) :
      ∫ ω, D_i i ω ∂μ ≤ (6 * abar * (T : ℝ) + 4 * abar + C_cd) * (Real.sqrt n * Real.log n) := by
    have ha_pos := hOLP.habar_pos
    dsimp only [D_i]
    have hint_cwg : Integrable (fun ω ↦ (w : ℝ) * abar + g_i i ω) μ :=
      (integrable_const ((w : ℝ) * abar)).add (hg_int i)
    rw [integral_add (integrable_alg2CoordMaxDev hOLP n i) hint_cwg,
      integral_add (integrable_const ((w : ℝ) * abar)) (hg_int i),
      integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_finsetSum Finset.univ fun t _ ↦ hg_term_int i t]
    have hm1 := (integral_alg2CoordMaxDev_le hOLP h1n i).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.sqrt_nonneg _) hlog1)
        (by positivity))
    have hw_le : (w : ℝ) * abar ≤ 4 * abar * (Real.sqrt n * Real.log n) := by
      have hw2 : (w : ℝ) ≤ 2 := by exact_mod_cast hw
      calc (w : ℝ) * abar ≤ 2 * abar * 1 := by
            linarith [mul_le_mul_of_nonneg_right hw2 ha_pos.le]
        _ ≤ 2 * abar * (2 * (Real.sqrt n * Real.log n)) :=
            mul_le_mul_of_nonneg_left (one_le_two_sqrt_mul_log_r2 hn2) (by positivity)
        _ = 4 * abar * (Real.sqrt n * Real.log n) := by ring
    linarith [hcd i]
  have hsumD_exp : ∫ ω, (∑ i : Fin m, D_i i ω) ∂μ ≤ B_sum * (Real.sqrt n * Real.log n) := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hD_int i]
    calc ∑ i : Fin m, ∫ ω, D_i i ω ∂μ
        ≤ ∑ _i : Fin m, (6 * abar * (T : ℝ) + 4 * abar + C_cd) * (Real.sqrt n * Real.log n) :=
          Finset.sum_le_sum fun i _ ↦ hD_exp i
      _ = B_sum * (Real.sqrt n * Real.log n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hrem_le : ∫ ω, remTime ω ∂μ ≤ B_rem * (Real.sqrt n * Real.log n) := by
    have hint_rhs : Integrable (fun ω ↦ (abar + ∑ i : Fin m, D_i i ω) / d_under) μ :=
      ((integrable_const abar).add hsumD_int).div_const d_under
    have hmono := integral_mono_ae hrem_int hint_rhs hrem_path
    rw [integral_div, integral_add (integrable_const _) hsumD_int, integral_const, probReal_univ,
      one_smul] at hmono
    have ha_le : abar ≤ 2 * abar * (Real.sqrt n * Real.log n) := by
      have := one_le_two_sqrt_mul_log_r2 hn2
      calc abar = abar * 1 := (mul_one _).symm
        _ ≤ abar * (2 * (Real.sqrt n * Real.log n)) :=
            mul_le_mul_of_nonneg_left this hOLP.habar_pos.le
        _ = 2 * abar * (Real.sqrt n * Real.log n) := by ring
    have hnum_le : abar + ∫ ω, (∑ i : Fin m, D_i i ω) ∂μ ≤
        (2 * abar + B_sum) * (Real.sqrt n * Real.log n) := by linarith
    exact hmono.trans ((div_le_div_of_nonneg_right hnum_le hOLP.hd_under_pos.le).trans_eq
      (by dsimp [B_rem]; ring))
  have hleft_le : ∫ ω, leftoverSum ω ∂μ ≤
      (2 * (m : ℝ) * abar * B_rem + B_sum) * (Real.sqrt n * Real.log n) := by
    have ha_pos := hOLP.habar_pos
    have hint_rhs : Integrable (fun ω ↦ 2 * (m : ℝ) * abar * remTime ω + ∑ i : Fin m, D_i i ω) μ :=
      (hrem_int.const_mul _).add hsumD_int
    have hmono := integral_mono_ae hleft_int hint_rhs hleft_path
    rw [integral_add (hrem_int.const_mul _) hsumD_int, integral_const_mul] at hmono
    have hcm_nn : 0 ≤ 2 * (m : ℝ) * abar := by positivity
    calc ∫ ω, leftoverSum ω ∂μ
        ≤ 2 * (m : ℝ) * abar * (B_rem * (Real.sqrt n * Real.log n)) +
            B_sum * (Real.sqrt n * Real.log n) :=
          hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hrem_le hcm_nn) hsumD_exp)
      _ = (2 * (m : ℝ) * abar * B_rem + B_sum) * (Real.sqrt n * Real.log n) := by ring
  exact ⟨hrem_le, hleft_le⟩

private lemma alg2_leftoverSum_pathwise_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m T n : ℕ} (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (pStar : EuclideanSpace ℝ (Fin m)) {abar rem : ℝ} (habar_nn : 0 ≤ abar) (hrem_nn : 0 ≤ rem)
    (p_t : Fin n → EuclideanSpace ℝ (Fin m)) (w : ℕ) (ω : Ω) (left_i : Fin m → ℝ)
    (hbl : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
      left_i i ≤ 2 * abar * rem + (alg2CoordMaxDev P pStar n i ω + ((w : ℝ) * abar +
        ∑ t : Fin n, |alg2CoordCons (p_t t) i (P.value t.1 ω) -
          alg2CoordCons pStar i (P.value t.1 ω)|))) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i), left_i i ≤
      2 * (m : ℝ) * abar * rem + ∑ i : Fin m, (alg2CoordMaxDev P pStar n i ω +
        ((w : ℝ) * abar + ∑ t : Fin n, |alg2CoordCons (p_t t) i (P.value t.1 ω) -
          alg2CoordCons pStar i (P.value t.1 ω)|)) := by
  have hcard : ((Finset.univ.filter fun i : Fin m ↦ 0 < pStar i).card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
      (alg2CoordMaxDev P pStar n i ω + ((w : ℝ) * abar + ∑ t : Fin n,
        |alg2CoordCons (p_t t) i (P.value t.1 ω) - alg2CoordCons pStar i (P.value t.1 ω)|)) ≤
      ∑ i : Fin m, (alg2CoordMaxDev P pStar n i ω + ((w : ℝ) * abar + ∑ t : Fin n,
        |alg2CoordCons (p_t t) i (P.value t.1 ω) - alg2CoordCons pStar i (P.value t.1 ω)|)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      add_nonneg (alg2CoordMaxDev_nonneg _ _ _ _ _) (add_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i), left_i i
      ≤ ↑(Finset.univ.filter fun i : Fin m ↦ 0 < pStar i).card * (2 * abar * rem) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
            (alg2CoordMaxDev P pStar n i ω + ((w : ℝ) * abar + ∑ t : Fin n,
              |alg2CoordCons (p_t t) i (P.value t.1 ω) -
                alg2CoordCons pStar i (P.value t.1 ω)|)) := by
        simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum hbl
    _ ≤ 2 * (m : ℝ) * abar * rem + ∑ i : Fin m, (alg2CoordMaxDev P pStar n i ω +
          ((w : ℝ) * abar + ∑ t : Fin n, |alg2CoordCons (p_t t) i (P.value t.1 ω) -
            alg2CoordCons pStar i (P.value t.1 ω)|)) :=
        add_le_add ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)) h2

end Alg2CoreBounds

/-! ### 3. Main Theorems (Theorem 4.7) and Non-Vacuity Witness -/

section MainTheorem

/-- At horizon `n = 0`, Algorithm 2 incurs zero regret
(both `alg2Policy` and `alg2LiteralRegret`). -/
theorem alg2_regret_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) :
    regret P d (alg2Policy d d_under rbar 0) 0 = 0 ∧
      alg2LiteralRegret P d d_under rbar 0 = 0 := by
  have hopt (a : Fin 0 → EuclideanSpace ℝ (Fin m)) (r : Fin 0 → ℝ) : offlineOptRev a r d = 0 := by
    rw [offlineOptRev_def]
    refine IsGreatest.csSup_eq ⟨⟨0, olpPrimalFeasible_iff.mpr
      ⟨fun i ↦ by simp, fun j ↦ Fin.elim0 j⟩, by simp [olpPrimalObj_def]⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩; simp [olpPrimalObj_def]
  simp [regret_def, alg2LiteralRegret_def, dualPolicyRev_def, alg2LiteralRev_def, hopt]

private lemma alg2_regret_and_literal_of_dualConv_pos {m T : ℕ} (hm : 1 ≤ m) (hT : 1 ≤ T)
    {d_under rbar abar lamMin lamDens muDens C_dc : ℝ}
    (hd_under : 0 < d_under) (hrbar : 0 < rbar) (habar : 0 < abar) (hmuDens : 0 < muDens)
    (hC_dc_pos : 0 < C_dc)
    {d_bar : ℝ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m))
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hDC : ∀ {u₀ : ℕ}, max m 3 ≤ u₀ →
      (∫ ω, ‖olpDualOptSelector d d_under rbar
          (fun j : Fin u₀ ↦ (P.value j.1 ω).1) (fun j : Fin u₀ ↦ (P.value j.1 ω).2) -
          pStar‖ ^ 2 ∂μ ≤
        C_dc * (mLogScale m * Real.log (Real.log u₀) / (u₀ : ℝ))) ∧
      (∫ ω, ‖olpDualOptSelector d d_under rbar
          (fun j : Fin u₀ ↦ (P.value j.1 ω).1) (fun j : Fin u₀ ↦ (P.value j.1 ω).2) - pStar‖ ∂μ ≤
        C_dc * Real.sqrt (mLogScale m * Real.log (Real.log u₀) / (u₀ : ℝ))))
    {n : ℕ} (hn : 2 ≤ n) :
    let C_l2 : ℝ := 4 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2 +
      24 * C_dc * mLogScale m
    let C_cd : ℝ := (4 * (max m 3 : ℝ) + 6 * (T : ℝ)) * abar +
      20 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m)
    let B_sum : ℝ := (m : ℝ) * (6 * abar * (T : ℝ) + 4 * abar + C_cd)
    let B_rem : ℝ := (2 * abar + B_sum) / d_under
    let B_left : ℝ := 2 * (m : ℝ) * abar * B_rem + B_sum
    let K_reg : ℝ := rbar + rbar * abar / d_under
    let C_big : ℝ := (muDens * abar ^ 2) * C_l2 + K_reg * B_rem + (rbar / d_under) * B_left +
      6 * K_reg * (T : ℝ) + 4 * K_reg + 4 * ((max m 3 : ℕ) : ℝ) * rbar
    regret P d (alg2Policy d d_under rbar n) n ≤ C_big * (Real.sqrt n * Real.log n) ∧
      alg2LiteralRegret P d d_under rbar n ≤ C_big * (Real.sqrt n * Real.log n) := by
  intro C_l2 C_cd B_sum B_rem B_left K_reg C_big
  have ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar :=
    fun s _ ↦ (hOLP.value_ae_bounded s).mono fun _ h ↦ h.1
  have hr_bdd : ∀ s < n, ∀ᵐ ω ∂μ, |(P.value s ω).2| ≤ rbar :=
    fun s _ ↦ (hOLP.value_ae_bounded s).mono fun _ h ↦ h.2
  have hae_all : ∀ᵐ ω ∂μ, ∀ t < n, ‖(P.value t ω).1‖ ≤ abar ∧ |(P.value t ω).2| ≤ rbar := by
    have h : ∀ᵐ ω ∂μ, ∀ t ∈ ↑(Finset.range n),
        ‖(P.value t ω).1‖ ≤ abar ∧ |(P.value t ω).2| ≤ rbar :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
        fun t _ ↦ hOLP.value_ae_bounded t
    exact h.mono fun ω hω t ht ↦ hω t (Finset.mem_coe.mpr (Finset.mem_range.mpr ht))
  have hd0 : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hd_under (hOLP.hd_bounds i).1.le
  have hint_lit_rev : Integrable (fun ω ↦ alg2LiteralRev
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
      d d_under rbar) μ := by
    have hm_rev : Measurable (fun ω ↦ alg2LiteralRev (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d d_under rbar) := by
      simp_rw [alg2LiteralRev_def]
      exact Finset.measurable_sum Finset.univ fun t _ ↦
        (measurable_snd.comp (P.measurable_value t.1)).mul
          ((measurable_alg2LiteralAction d d_under rbar t).comp (measurable_procPair P n))
    exact Integrable.of_bound hm_rev.aestronglyMeasurable ((n : ℝ) * rbar)
      (hae_all.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, alg2LiteralRev_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
        rw [abs_mul, abs_of_nonneg (alg2LiteralAction_nonneg _ _ _ _ _ t)]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (alg2LiteralAction_le_one _ _ _ _ _ t)).trans (hω t.1 t.2).2)
  have hml_nn : 0 ≤ mLogScale m := le_trans zero_le_one (one_le_mLogScale m)
  let aF (ω : Ω) : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ (P.value j.1 ω).1
  let rF (ω : Ω) : Fin n → ℝ := fun j ↦ (P.value j.1 ω).2
  by_cases hn_big : max m 3 ≤ n
  · have hn3 : 3 ≤ n := le_trans (le_max_right m 3) hn_big
    let L := alg2NumEpochs n
    let π := alg2Policy d d_under rbar n
    let p_t (t : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
      dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t
    have hl2_sum : ∑ t : Fin n, ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ ≤
        C_l2 * (Real.sqrt n * Real.log n) :=
      alg2_l2_sum_le hm hn_big hOLP hC_dc_pos (fun h ↦ (hDC h).1)
    have hcd_bound (i : Fin m) :
        ∑ t : Fin n, ∫ ω, |alg2CoordCons (p_t t ω) i (P.value t.1 ω) -
            alg2CoordCons pStar i (P.value t.1 ω)| ∂μ ≤
          C_cd * (Real.sqrt n * Real.log n) :=
      alg2_consDiff_sum_le hm hT hn_big hOLP hC_dc_pos (fun h ↦ (hDC h).2) i
    have hC_cd_nn : 0 ≤ C_cd := by positivity
    have hC_l2_nn : 0 ≤ C_l2 := by positivity
    have hB_rem_nn : 0 ≤ B_rem := by positivity
    have hB_left_nn : 0 ≤ B_left := by positivity
    have hK_reg_nn : 0 ≤ K_reg := by positivity
    have hsqrt1 : 1 ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
    have hlog1 : 1 ≤ Real.log n := (one_lt_log_of_three_le_r2 hn3).le
    have hL_bound : K_reg * ((T : ℝ) * (L : ℝ)) ≤
        (3 * K_reg * (T : ℝ)) * (Real.sqrt n * Real.log n) := by
      have h1 : (L : ℝ) ≤ 3 * (Real.sqrt n * Real.log n) :=
        (alg2NumEpochs_le_three_log hn3).trans
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
            (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le hsqrt1) (by norm_num))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T))
        hK_reg_nn).trans_eq (by ring)
    -- Bound for `alg2Policy` via `thm_R2_repaired_epoch_sharp`
    have hpol : regret P d π n ≤ C_big * (Real.sqrt n * Real.log n) := by
      have hr2 := thm_R2_repaired_epoch_sharp P d pStar π hd_under
        (fun i ↦ (hOLP.hd_bounds i).1.le) hrbar.le habar.le hmuDens.le hOLP.pStar_mem_omegaP
        ha_bdd hr_bdd (fun s _ q hq ↦ hOLP.value_condDistrib_lipschitz s q hq)
        L (fun k ↦ alg2EpochStart n k.1) (fun t ↦ alg2EpochIdx n hn t.1)
        (alg2EpochPriceFn d d_under rbar n) (fun t ↦ alg2EpochStart_alg2EpochIdx_le hn t.1)
        (measurable_alg2EpochPriceFn d d_under rbar n)
        (fun k ↦ alg2EpochPriceFn_mem_omegaP d hd_under hrbar.le n k)
        (fun t ↦ Eventually.of_forall fun ω ↦ dualPolicyPrice_alg2_match hn3 P d d_under rbar t ω)
      let τPol (ω : Ω) := depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar
      let leftPol (ω : Ω) := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i
      have hrem_int : Integrable (fun ω ↦ ((n - τPol ω : ℕ) : ℝ)) μ :=
        integrable_remTime_proc (μ := μ) n
          ((measurable_depletionTime d π abar).comp (measurable_procPair P n))
      have hleft_int : Integrable leftPol μ :=
        integrable_leftoverSum_proc P d pStar π (fun i ↦ (hd0 i).le) habar.le ha_bdd
      have hrl := alg2_rem_and_leftover_integral_le hm hT hn_big hOLP 0 (by norm_num)
        (fun ω ↦ ((n - τPol ω : ℕ) : ℝ)) leftPol hrem_int hleft_int
        (hae_all.mono fun ω hω ↦ by
          refine (alg2Pathwise_remTime_le hOLP (fun t ht ↦ (hω t ht).1) _ _ 0 (τPol ω)
            (depletionTime_le _ _ _ _ _) (fun _ ht ↦ absurd ht (Nat.not_lt_zero _))
            (fun t _ ht ↦ dualPolicyAction_eq_candidate_of_lt_depletionTime ht (hω t.1 t.2).1)
            fun hτn ↦ ?_).trans_eq rfl
          have hτn' := hτn; dsimp only [τPol] at hτn'; rw [depletionTime_def] at hτn'
          have hmem := Finset.min'_mem (insert n ((Finset.range n).filter fun t ↦
            ∃ i : Fin m, dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
              (fun j : Fin n ↦ (P.value j.1 ω).2) d π t i < abar))
            (Finset.insert_nonempty _ _)
          rcases Finset.mem_insert.mp hmem with htop | hfilt
          · exact absurd htop hτn'.ne
          · obtain ⟨_, i₀, hi₀⟩ := Finset.mem_filter.mp hfilt
            rw [← depletionTime_def, dualPolicyLeftover_apply_r2] at hi₀
            exact ⟨i₀, hi₀⟩)
        (hae_all.mono fun ω hω ↦
          alg2_leftoverSum_pathwise_le P pStar habar.le (Nat.cast_nonneg _) (fun t ↦ p_t t ω)
            0 ω _ fun i hi ↦ by
              have hbl := alg2Pathwise_bindingLeftover_le hOLP (fun t ht ↦ (hω t ht).1)
                (dualPolicyAction (fun j : Fin n ↦ (P.value j.1 ω).1)
                  (fun j : Fin n ↦ (P.value j.1 ω).2) d π) (fun t ↦ p_t t ω) 0 (τPol ω)
                (depletionTime_le _ _ _ _ _)
                (fun t ↦ dualPolicyAction_zero_or_one _ _ _ _ _)
                (fun _ ht ↦ absurd ht (Nat.not_lt_zero _))
                (fun t _ ht ↦ dualPolicyAction_eq_candidate_of_lt_depletionTime ht (hω t.1 t.2).1)
                (Finset.mem_filter.mp hi).2
              rw [dualPolicyLeftover_apply_r2]
              simpa only [Fin.is_lt, ↓reduceIte, Nat.cast_zero, add_assoc] using hbl) hC_cd_nn
          hcd_bound
      have h0 : 0 ≤ (3 * K_reg * (T : ℝ) + 4 * K_reg + 4 * ((max m 3 : ℕ) : ℝ) * rbar) *
          (Real.sqrt n * Real.log n) := by
        have : 0 ≤ Real.log n := (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hl2_sum (by positivity : 0 ≤ muDens * abar ^ 2),
        mul_le_mul_of_nonneg_left hrl.1 hK_reg_nn,
        mul_le_mul_of_nonneg_left hrl.2 (div_nonneg hrbar.le hd_under.le), hL_bound]
    -- Bound for `alg2LiteralRegret` via `alg2Literal_pathwise_decomp`
    have hlit : alg2LiteralRegret P d d_under rbar n ≤ C_big * (Real.sqrt n * Real.log n) := by
      let w := alg2EpochStart n 1
      let τLit (ω : Ω) := alg2LiteralDepletion (aF ω) (rF ω) d d_under rbar abar
      let leftLit (ω : Ω) := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        alg2LiteralLeftover (aF ω) (rF ω) d d_under rbar n i
      let gap (ω : Ω) : ℝ := ∑ t : Fin n,
        (stageLagrangian d pStar (aF ω t) (rF ω t) pStar -
          stageLagrangian d pStar (aF ω t) (rF ω t) (p_t t ω))
      have hint_term (t : Fin n) : Integrable (fun ω ↦
          stageLagrangian d pStar (aF ω t) (rF ω t) pStar -
            stageLagrangian d pStar (aF ω t) (rF ω t) (p_t t ω)) μ :=
        Integrable.of_bound (((measurable_stageLagrangian d pStar pStar).comp
          (P.measurable_value t.1)).sub ((measurable_stageLagrangian_unc d pStar).comp
            (((measurable_fst.comp (P.measurable_value t.1)).prodMk
              (measurable_snd.comp (P.measurable_value t.1))).prodMk
              ((measurable_dualPolicyPrice d π t).comp
                (measurable_procPair P n))))).aestronglyMeasurable
          (abar * (2 * (rbar / d_under))) ((ha_bdd t.1 t.2).mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (stageLagrangian_self_sub_nonneg _ _ _ _ _)]
            exact (stageLagrangian_self_sub_le_abs_inner _ _ _ _ _).trans
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul hω
                (norm_sub_le_two_div_omegaP
                  (dualPolicyPrice_alg2_mem_omegaP hd_under hrbar.le _ _ t)
                  hOLP.pStar_mem_omegaP) (norm_nonneg _) habar.le)))
      have hint_gap : Integrable gap μ := integrable_finsetSum Finset.univ fun t _ ↦ hint_term t
      have hint_rem : Integrable (fun ω ↦ ((n - τLit ω : ℕ) : ℝ)) μ :=
        integrable_remTime_proc (μ := μ) n
          ((measurable_alg2LiteralDepletion d d_under rbar abar).comp (measurable_procPair P n))
      have hint_left : Integrable leftLit μ := by
        refine integrable_finsetSum _ fun i _ ↦ Integrable.of_bound
          (((measurable_alg2LiteralLeftover d d_under rbar n i).comp
            (measurable_procPair P n))).aestronglyMeasurable
          ((n : ℝ) * d i + (n : ℝ) * abar) (hae_all.mono fun ω haω ↦ by
            rw [Real.norm_of_nonneg
              (alg2LiteralLeftover_nonneg (aF ω) (rF ω) (fun j ↦ (hd0 j).le) d_under rbar n i),
              alg2LiteralLeftover_def]
            have hneg : -(∑ j : Fin n, if j.1 < n then
                alg2LiteralAction (aF ω) (rF ω) d d_under rbar j * (aF ω j) i else 0) ≤
                (n : ℝ) * abar := by
              rw [← Finset.sum_neg_distrib]
              refine (Finset.sum_le_sum (g := fun _ ↦ abar) fun j _ ↦ ?_).trans_eq
                (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
              have hni : |(aF ω j) i| ≤ abar := by
                simpa only [Real.norm_eq_abs] using
                  (PiLp.norm_apply_le (aF ω j) i).trans (haω j.1 j.2).1
              rcases alg2LiteralAction_zero_or_one (aF ω) (rF ω) d d_under rbar j with hx | hx
              · simp [hx, habar.le]
              · simp [j.2, hx, (neg_le_abs _).trans hni]
            linarith)
      have hgap_exp : ∫ ω, gap ω ∂μ ≤
          (muDens * abar ^ 2) * C_l2 * (Real.sqrt n * Real.log n) +
            3 * K_reg * (T : ℝ) * (Real.sqrt n * Real.log n) := by
        rw [MeasureTheory.integral_finsetSum Finset.univ fun t _ ↦ hint_term t]
        let u : Fin L → ℕ := fun k ↦ alg2EpochStart n k.1
        let ep : Fin n → Fin L := fun t ↦ alg2EpochIdx n hn t.1
        let transSet : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ t.1 < u (ep t) + T
        have htrans_card : transSet.card ≤ T * L := by
          have hsub : transSet ⊆ (Finset.univ : Finset (Fin L)).biUnion fun k ↦
              Finset.univ.filter fun t : Fin n ↦ ep t = k ∧ t.1 < u k + T := fun t ht ↦
            Finset.mem_biUnion.mpr ⟨ep t, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp ht).2⟩⟩
          have hck (k : Fin L) :
              (Finset.univ.filter fun t : Fin n ↦ ep t = k ∧ t.1 < u k + T).card ≤ T := by
            have hsub_ico : (Finset.univ.filter fun t : Fin n ↦ ep t = k ∧ t.1 < u k + T).card ≤
                (Finset.Ico (u k) (u k + T)).card := by
              refine Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ ?_)
                (fun _ _ _ _ h ↦ Fin.ext h)
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Ico] at ht ⊢
              have hle := alg2EpochStart_alg2EpochIdx_le hn t.1
              change u (ep t) ≤ t.1 at hle
              rw [ht.1] at hle
              exact ⟨hle, ht.2⟩
            simpa [Nat.card_Ico] using hsub_ico
          exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
            ((Finset.sum_le_sum fun k _ ↦ hck k).trans_eq (by simp [mul_comm])))
        have htrans_bd (t : Fin n) :
            ∫ ω, (stageLagrangian d pStar (aF ω t) (rF ω t) pStar -
              stageLagrangian d pStar (aF ω t) (rF ω t) (p_t t ω)) ∂μ ≤ K_reg := by
          refine (integral_mono_ae (hint_term t) (integrable_const K_reg)
            (hae_all.mono fun ω hω ↦ ?_)).trans_eq (by simp)
          dsimp only
          rw [stageLagrangian_def d pStar (aF ω t) (rF ω t) (p_t t ω), stageLagrangian_self,
            olpH_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
          set xT := if ⟪aF ω t, p_t t ω⟫_ℝ < rF ω t then (1 : ℝ) else 0
          have hc : |rF ω t - ⟪aF ω t, pStar⟫_ℝ| ≤ K_reg := (abs_sub _ _).trans (add_le_add
            (hω t.1 t.2).2 ((abs_real_inner_le_norm _ _).trans ((mul_le_mul (hω t.1 t.2).1
              (norm_mem_omegaP_le_r2 hOLP.pStar_mem_omegaP)
              (norm_nonneg _) habar.le).trans_eq (by ring))))
          have hx0 : 0 ≤ xT := by dsimp [xT]; split_ifs <;> norm_num
          have hx1 : xT ≤ 1 := by dsimp [xT]; split_ifs <;> norm_num
          rw [show ⟪d, pStar⟫_ℝ + max (rF ω t - ⟪aF ω t, pStar⟫_ℝ) 0 -
              (rF ω t * xT + (⟪d, pStar⟫_ℝ - xT * ⟪aF ω t, pStar⟫_ℝ)) =
            max (rF ω t - ⟪aF ω t, pStar⟫_ℝ) 0 - (rF ω t - ⟪aF ω t, pStar⟫_ℝ) * xT by ring]
          rcases le_total 0 (rF ω t - ⟪aF ω t, pStar⟫_ℝ) with h | h
          · rw [max_eq_left h]; rw [abs_of_nonneg h] at hc; nlinarith
          · rw [max_eq_right h]; rw [abs_of_nonpos h] at hc; nlinarith
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t ∈ transSet)]
        have h1 : ∑ t ∈ Finset.univ.filter (· ∈ transSet),
              ∫ ω, (stageLagrangian d pStar (aF ω t) (rF ω t) pStar -
                stageLagrangian d pStar (aF ω t) (rF ω t) (p_t t ω)) ∂μ ≤
            3 * K_reg * (T : ℝ) * (Real.sqrt n * Real.log n) := by
          have h1' : ∑ t ∈ Finset.univ.filter (· ∈ transSet),
                ∫ ω, (stageLagrangian d pStar (aF ω t) (rF ω t) pStar -
                  stageLagrangian d pStar (aF ω t) (rF ω t) (p_t t ω)) ∂μ ≤
              K_reg * ((T : ℝ) * (L : ℝ)) :=
            (Finset.sum_le_sum fun t _ ↦ htrans_bd t).trans (by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter,
                mul_comm]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast htrans_card) hK_reg_nn)
          linarith
        have h2 : ∑ t ∈ Finset.univ.filter (· ∉ transSet),
              ∫ ω, (stageLagrangian d pStar (aF ω t) (rF ω t) pStar -
                stageLagrangian d pStar (aF ω t) (rF ω t) (p_t t ω)) ∂μ ≤
            (muDens * abar ^ 2) * C_l2 * (Real.sqrt n * Real.log n) := by
          have hsub : ∑ t ∈ Finset.univ.filter (· ∉ transSet),
                ∫ ω, (stageLagrangian d pStar (aF ω t) (rF ω t) pStar -
                  stageLagrangian d pStar (aF ω t) (rF ω t) (p_t t ω)) ∂μ ≤
              (muDens * abar ^ 2) * ∑ t : Fin n, ∫ ω, ‖p_t t ω - pStar‖ ^ 2 ∂μ := by
            refine (Finset.sum_le_sum fun t ht ↦ alg2Epoch_lagrangian_postCycle_bound hOLP
              (alg2EpochPriceFn d d_under rbar n (ep t))
              (measurable_alg2EpochPriceFn d d_under rbar n (ep t))
              (alg2EpochPriceFn_mem_omegaP d hd_under hrbar.le n (ep t)) t
              (by simpa [transSet] using (Finset.mem_filter.mp ht).2) (p_t t)
              (Eventually.of_forall fun ω ↦ by
                simpa only [p_t] using
                  dualPolicyPrice_alg2_match hn3 P d d_under rbar t ω)).trans ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          exact hsub.trans ((mul_le_mul_of_nonneg_left hl2_sum (by positivity)).trans_eq (by ring))
        linarith
      have hrl := alg2_rem_and_leftover_integral_le hm hT hn_big hOLP w
        (alg2EpochStart_one_le_two n) (fun ω ↦ ((n - τLit ω : ℕ) : ℝ)) leftLit hint_rem hint_left
        (hae_all.mono fun ω hω ↦ alg2Pathwise_remTime_le hOLP (fun t ht ↦ (hω t ht).1)
          (alg2LiteralAction (aF ω) (rF ω) d d_under rbar) (fun t ↦ p_t t ω) w (τLit ω)
          (alg2LiteralDepletion_le _ _ _ _ _ _)
          (fun t ht ↦ alg2LiteralAction_eq_zero_of_lt _ _ _ _ _ ht)
          (fun t hw ht ↦ alg2LiteralAction_eq_cand_of_ge_lt _ _ _ hw ht (hω t.1 t.2).1)
          fun hτn ↦ by
            obtain ⟨i₀, hi₀⟩ := exists_alg2LiteralLeftover_lt_of_lt _ _ _ hτn
            rw [alg2LiteralLeftover_def] at hi₀; exact ⟨i₀, hi₀⟩)
        (hae_all.mono fun ω hω ↦
          alg2_leftoverSum_pathwise_le P pStar habar.le (Nat.cast_nonneg _) (fun t ↦ p_t t ω)
            w ω _ fun i hi ↦ by
              have hbl := alg2Pathwise_bindingLeftover_le hOLP (fun t ht ↦ (hω t ht).1)
                (alg2LiteralAction (aF ω) (rF ω) d d_under rbar) (fun t ↦ p_t t ω) w (τLit ω)
                (alg2LiteralDepletion_le _ _ _ _ _ _)
                (fun t ↦ alg2LiteralAction_zero_or_one _ _ _ _ _ t)
                (fun t ht ↦ alg2LiteralAction_eq_zero_of_lt _ _ _ _ _ ht)
                (fun t hw ht ↦ alg2LiteralAction_eq_cand_of_ge_lt _ _ _ hw ht (hω t.1 t.2).1)
                (Finset.mem_filter.mp hi).2
              rw [alg2LiteralLeftover_def]; dsimp only [aF]; rw [add_assoc] at hbl
              simpa only [Fin.is_lt, ↓reduceIte] using hbl) hC_cd_nn hcd_bound
      have hint1 : Integrable (fun ω ↦ gap ω + K_reg * (2 : ℝ)) μ :=
        hint_gap.add (integrable_const (K_reg * 2))
      have hint2 : Integrable (fun ω ↦ gap ω + K_reg * (2 : ℝ) +
          K_reg * ((n - τLit ω : ℕ) : ℝ)) μ := hint1.add (hint_rem.const_mul K_reg)
      have h_rhs_int : Integrable (fun ω ↦ gap ω + K_reg * (2 : ℝ) +
          K_reg * ((n - τLit ω : ℕ) : ℝ) + (rbar / d_under) * leftLit ω) μ :=
        hint2.add (hint_left.const_mul (rbar / d_under))
      have hmono := integral_mono_ae
        ((integrable_offlineOptRev_proc P d hd0 hr_bdd).sub hint_lit_rev)
        h_rhs_int (hae_all.mono fun ω hω ↦
          alg2Literal_pathwise_decomp (aF ω) (rF ω) hd_under (fun i ↦ (hOLP.hd_bounds i).1.le)
            hrbar.le habar.le (fun t ↦ (hω t.1 t.2).1) (fun t ↦ (hω t.1 t.2).2)
            hOLP.pStar_mem_omegaP)
      rw [alg2LiteralRegret_def]
      simp only [Pi.sub_apply] at hmono
      rw [integral_add hint2 (hint_left.const_mul (rbar / d_under)),
        integral_add hint1 (hint_rem.const_mul K_reg),
        integral_add hint_gap (integrable_const (K_reg * 2)),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hmono
      have h2K : K_reg * 2 ≤ 4 * K_reg * (Real.sqrt n * Real.log n) := by
        have := one_le_two_sqrt_mul_log_r2 hn
        calc K_reg * 2 = 2 * K_reg * 1 := by ring
          _ ≤ 2 * K_reg * (2 * (Real.sqrt n * Real.log n)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 4 * K_reg * (Real.sqrt n * Real.log n) := by ring
      have h0 : 0 ≤ (3 * K_reg * (T : ℝ) + 4 * ((max m 3 : ℕ) : ℝ) * rbar) *
          (Real.sqrt n * Real.log n) := by
        have : 0 ≤ Real.log n := (zero_lt_one.trans (one_lt_log_of_three_le_r2 hn3)).le
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hrl.1 hK_reg_nn,
        mul_le_mul_of_nonneg_left hrl.2 (div_nonneg hrbar.le hd_under.le)]
    exact ⟨hpol, hlit⟩
  · have hn_lt : n < max m 3 := not_le.mp hn_big
    have hsqrt_2 : 0 ≤ Real.sqrt n * Real.log n :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    have hrem_nn : 0 ≤ (muDens * abar ^ 2) * C_l2 + K_reg * B_rem + (rbar / d_under) * B_left +
        6 * K_reg * (T : ℝ) + 4 * K_reg := by
      dsimp only [C_l2, C_cd, B_sum, B_rem, B_left, K_reg]; positivity
    have hbd_2n : 2 * (n : ℝ) * rbar ≤ C_big * (Real.sqrt n * Real.log n) := by
      have h1 : 2 * (n : ℝ) * rbar ≤ 2 * ((max m 3 : ℕ) : ℝ) * rbar :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hn_lt.le)
          (by norm_num)) hrbar.le
      have h2 : 2 * ((max m 3 : ℕ) : ℝ) * rbar ≤
          4 * ((max m 3 : ℕ) : ℝ) * rbar * (Real.sqrt n * Real.log n) := by
        calc 2 * ((max m 3 : ℕ) : ℝ) * rbar = (2 * ((max m 3 : ℕ) : ℝ) * rbar) * 1 := by ring
          _ ≤ (2 * ((max m 3 : ℕ) : ℝ) * rbar) * (2 * (Real.sqrt n * Real.log n)) :=
              mul_le_mul_of_nonneg_left (one_le_two_sqrt_mul_log_r2 hn) (by positivity)
          _ = 4 * ((max m 3 : ℕ) : ℝ) * rbar * (Real.sqrt n * Real.log n) := by ring
      have h3 : 0 ≤ ((muDens * abar ^ 2) * C_l2 + K_reg * B_rem + (rbar / d_under) * B_left +
          6 * K_reg * (T : ℝ) + 4 * K_reg) * (Real.sqrt n * Real.log n) :=
        mul_nonneg hrem_nn hsqrt_2
      nlinarith
    have hgap_triv (rev : (Fin n → EuclideanSpace ℝ (Fin m)) → (Fin n → ℝ) → ℝ)
        (hrev_bd : ∀ a r, (∀ t, |r t| ≤ rbar) → -rev a r ≤ (n : ℝ) * rbar)
        (ω : Ω) (hω : ∀ t < n, ‖(P.value t ω).1‖ ≤ abar ∧ |(P.value t ω).2| ≤ rbar) :
        offlineOptRev (aF ω) (rF ω) d - rev (aF ω) (rF ω) ≤ 2 * (n : ℝ) * rbar := by
      have hopt : offlineOptRev (aF ω) (rF ω) d ≤ (n : ℝ) * rbar :=
        (offlineOptRev_le_sum_abs (aF ω) (rF ω) fun i ↦ (hd0 i).le).trans
          ((Finset.sum_le_sum fun t _ ↦ (hω t.1 t.2).2).trans_eq (by simp))
      linarith [hrev_bd (aF ω) (rF ω) fun t ↦ (hω t.1 t.2).2]
    have hpol :
        regret P d (alg2Policy d d_under rbar n) n ≤ C_big * (Real.sqrt n * Real.log n) := by
      rw [regret_def]
      refine ((integral_mono_ae ((integrable_offlineOptRev_proc P d hd0 hr_bdd).sub
        (integrable_dualPolicyRev_proc P d (alg2Policy d d_under rbar n) hr_bdd))
        (integrable_const (2 * (n : ℝ) * rbar)) (hae_all.mono fun ω hω ↦
          hgap_triv (fun a r ↦ dualPolicyRev a r d (alg2Policy d d_under rbar n))
            (fun a r hr ↦ by
              rw [dualPolicyRev_def, ← Finset.sum_neg_distrib]
              refine (Finset.sum_le_sum (g := fun _ ↦ rbar) fun t _ ↦ ?_).trans_eq (by simp)
              have h1 := neg_le_abs
                (r t * dualPolicyAction a r d (alg2Policy d d_under rbar n) t)
              rw [abs_mul, abs_of_nonneg (dualPolicyAction_nonneg _ _ _ _ _)] at h1
              exact h1.trans ((mul_le_of_le_one_right (abs_nonneg _)
                (dualPolicyAction_le_one _ _ _ _ _)).trans (hr t)))
            ω hω)).trans_eq (by simp)).trans hbd_2n
    have hlit : alg2LiteralRegret P d d_under rbar n ≤ C_big * (Real.sqrt n * Real.log n) := by
      rw [alg2LiteralRegret_def]
      refine ((integral_mono_ae ((integrable_offlineOptRev_proc P d hd0 hr_bdd).sub hint_lit_rev)
        (integrable_const (2 * (n : ℝ) * rbar)) (hae_all.mono fun ω hω ↦
          hgap_triv (fun a r ↦ alg2LiteralRev a r d d_under rbar)
            (fun a r hr ↦ by
              rw [alg2LiteralRev_def, ← Finset.sum_neg_distrib]
              refine (Finset.sum_le_sum (g := fun _ ↦ rbar) fun t _ ↦ ?_).trans_eq (by simp)
              have h1 := neg_le_abs (r t * alg2LiteralAction a r d d_under rbar t)
              rw [abs_mul, abs_of_nonneg (alg2LiteralAction_nonneg _ _ _ _ _ _)] at h1
              exact h1.trans ((mul_le_of_le_one_right (abs_nonneg _)
                (alg2LiteralAction_le_one _ _ _ _ _ _)).trans (hr t)))
            ω hω)).trans_eq (by simp)).trans hbd_2n
    exact ⟨hpol, hlit⟩

/-- **Explicit Parameterized Regret Bound for Algorithm 2 (Theorem 4.7)**: given any
`C_dc > 0` satisfying the `L²`/`L¹` bounds of `dual_convergence_regenerative`, both `alg2Policy`
(`regret`) and the literal warmup-zero rule (`alg2LiteralRegret`) satisfy an explicit
`C * (√n * log n)` bound for every horizon `n ≥ 2`. -/
theorem alg2_regret_and_literal_of_dualConv {m T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    {d_under rbar abar lamMin lamDens muDens C_dc : ℝ}
    (hd_under : 0 < d_under) (hrbar : 0 < rbar) (habar : 0 < abar) (hmuDens : 0 < muDens)
    (hC_dc_pos : 0 < C_dc)
    {d_bar : ℝ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m))
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hDC : ∀ {u₀ : ℕ}, max m 3 ≤ u₀ →
      (∫ ω, ‖olpDualOptSelector d d_under rbar
          (fun j : Fin u₀ ↦ (P.value j.1 ω).1) (fun j : Fin u₀ ↦ (P.value j.1 ω).2) -
          pStar‖ ^ 2 ∂μ ≤
        C_dc * ((m : ℝ) * Real.log m * Real.log (Real.log u₀) / (u₀ : ℝ))) ∧
      (∫ ω, ‖olpDualOptSelector d d_under rbar
          (fun j : Fin u₀ ↦ (P.value j.1 ω).1) (fun j : Fin u₀ ↦ (P.value j.1 ω).2) - pStar‖ ∂μ ≤
        C_dc * Real.sqrt ((m : ℝ) * Real.log m * Real.log (Real.log u₀) / (u₀ : ℝ))))
    {n : ℕ} (hn : 2 ≤ n) :
    let C_l2 : ℝ := 4 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2 +
      24 * C_dc * (m : ℝ) * Real.log m
    let C_cd : ℝ := (4 * (max m 3 : ℝ) + 6 * (T : ℝ)) * abar +
      20 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt ((m : ℝ) * Real.log m)
    let B_sum : ℝ := (m : ℝ) * (6 * abar * (T : ℝ) + 4 * abar + C_cd)
    let B_rem : ℝ := (2 * abar + B_sum) / d_under
    let B_left : ℝ := 2 * (m : ℝ) * abar * B_rem + B_sum
    let K_reg : ℝ := rbar + rbar * abar / d_under
    let C_big : ℝ := (muDens * abar ^ 2) * C_l2 + K_reg * B_rem + (rbar / d_under) * B_left +
      6 * K_reg * (T : ℝ) + 4 * K_reg + 4 * ((max m 3 : ℕ) : ℝ) * rbar
    regret P d (alg2Policy d d_under rbar n) n ≤ C_big * (Real.sqrt n * Real.log n) ∧
      alg2LiteralRegret P d d_under rbar n ≤ C_big * (Real.sqrt n * Real.log n) := by
  have h := alg2_regret_and_literal_of_dualConv_pos (by omega : 1 ≤ m) hT hd_under hrbar habar
    hmuDens hC_dc_pos P d pStar hOLP
    (fun hu₀ ↦ by rw [mLogScale_eq_of_two_le hm]; exact hDC hu₀) hn
  simpa only [mLogScale_eq_of_two_le hm, mul_assoc] using h

private def alg2UniformBound (m T : ℕ) (d_under rbar abar muDens C_dc : ℝ) : ℝ :=
  let C_l2 : ℝ := 4 * (max m 3 : ℝ) * (2 * (rbar / d_under)) ^ 2 +
    24 * C_dc * mLogScale m
  let C_cd : ℝ := (4 * (max m 3 : ℝ) + 6 * (T : ℝ)) * abar +
    20 * Real.sqrt 2 * muDens * abar ^ 2 * C_dc * Real.sqrt (mLogScale m)
  let B_sum : ℝ := (m : ℝ) * (6 * abar * (T : ℝ) + 4 * abar + C_cd)
  let B_rem : ℝ := (2 * abar + B_sum) / d_under
  let B_left : ℝ := 2 * (m : ℝ) * abar * B_rem + B_sum
  let K_reg : ℝ := rbar + rbar * abar / d_under
  (muDens * abar ^ 2) * C_l2 + K_reg * B_rem + (rbar / d_under) * B_left +
    6 * K_reg * (T : ℝ) + 4 * K_reg + 4 * ((max m 3 : ℕ) : ℝ) * rbar

private lemma alg2UniformBound_pos (m T : ℕ)
    {d_under rbar abar muDens C_dc : ℝ} (hd_under : 0 < d_under) (hrbar : 0 < rbar)
    (habar : 0 < abar) (hmuDens : 0 < muDens) (hC_dc_pos : 0 < C_dc) :
    0 < alg2UniformBound m T d_under rbar abar muDens C_dc := by
  have hml : 0 ≤ mLogScale m := le_trans zero_le_one (one_le_mLogScale m)
  dsimp only [alg2UniformBound]; positivity

private lemma thm_72_dynamicLearning_regret_joint_zero {T : ℕ} {rbar abar lamMin lamDens muDens : ℝ}
    {d_under : ℝ} (hrbar : 0 < rbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d_bar : ℝ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ]
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 0) × ℝ) T)
      (d pStar : EuclideanSpace ℝ (Fin 0)),
      IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens →
      ∀ {n : ℕ}, 2 ≤ n →
        regret P d (alg2Policy d d_under rbar n) n ≤ C * (Real.sqrt n * Real.log n) ∧
        alg2LiteralRegret P d d_under rbar n ≤ C * (Real.sqrt n * Real.log n) := by
  refine ⟨4 * rbar, by positivity, fun {d_bar Ω} _ {μ} _ P d pStar hOLP {n} hn ↦ ?_⟩
  have hae_r : ∀ᵐ ω ∂μ, ∀ t : Fin n, |(P.value t.1 ω).2| ≤ rbar :=
    ((ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
      fun t _ ↦ (hOLP.value_ae_bounded t).mono fun _ h ↦ h.2).mono
        fun ω hω t ↦ hω t.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr t.2))
  have hopt_le (a : Fin n → EuclideanSpace ℝ (Fin 0)) (r : Fin n → ℝ) :
      offlineOptRev a r d ≤ ∑ t : Fin n, max (r t) 0 := by
    rw [offlineOptRev_def]
    refine csSup_le ⟨0, 0, olpPrimalFeasible_iff.mpr ⟨fun i ↦ Fin.elim0 i,
      fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, by simp [olpPrimalObj_def]⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; rw [olpPrimalObj_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have h01 := (olpPrimalFeasible_iff.mp hx).2 t
    rcases le_total (r t) 0 with hr | hr
    · rw [max_eq_right hr]; exact mul_nonpos_of_nonpos_of_nonneg hr h01.1
    · rw [max_eq_left hr]; exact mul_le_of_le_one_right hr h01.2
  have hpol_rev (a : Fin n → EuclideanSpace ℝ (Fin 0)) (r : Fin n → ℝ) (π : DualBasedPolicy 0) :
      dualPolicyRev a r d π = ∑ t : Fin n, max (r t) 0 := by
    rw [dualPolicyRev_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hp0 : dualPolicyPrice a r d π t = 0 := by ext i; exact Fin.elim0 i
    rw [dualPolicyAction_eq_ite_leftover, hp0, inner_zero_right]
    simp only [IsEmpty.forall_iff, ↓reduceIte]
    split_ifs with hlt <;> [simp [max_eq_left hlt.le]; simp [max_eq_right (not_lt.mp hlt)]]
  have hpol : regret P d (alg2Policy d d_under rbar n) n ≤
      4 * rbar * (Real.sqrt n * Real.log n) := by
    rw [regret_def]
    exact (integral_nonpos fun ω ↦ by
      rw [hpol_rev]; exact sub_nonpos.mpr (hopt_le _ _)).trans (by positivity)
  have hlit_act (a : Fin n → EuclideanSpace ℝ (Fin 0)) (r : Fin n → ℝ) (t : Fin n)
      (ht : alg2EpochStart n 1 ≤ t.1) :
      alg2LiteralAction a r d d_under rbar t = if 0 < r t then 1 else 0 := by
    have ha0 : a t = 0 := by ext i; exact Fin.elim0 i
    have hτ : t.1 < alg2LiteralDepletion a r d d_under rbar 0 := by
      by_contra! hle
      obtain ⟨i, _⟩ := exists_alg2LiteralLeftover_lt_of_lt a r d (hle.trans_lt t.2)
      exact Fin.elim0 i
    rw [alg2LiteralAction_eq_cand_of_ge_lt a r d ht hτ (by simp [ha0]), ha0, inner_zero_left]
  have hint_lit : Integrable (fun ω ↦ alg2LiteralRev (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d d_under rbar) μ := by
    have hm_lit : Measurable (fun ω ↦ alg2LiteralRev (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d d_under rbar) := by
      simp_rw [alg2LiteralRev_def]
      exact Finset.measurable_sum Finset.univ fun t _ ↦
        (measurable_snd.comp (P.measurable_value t.1)).mul ((measurable_alg2LiteralAction
          d d_under rbar t).comp (measurable_procPair P n))
    exact Integrable.of_bound hm_lit.aestronglyMeasurable ((n : ℝ) * rbar)
      (hae_r.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, alg2LiteralRev_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
        rw [abs_mul, abs_of_nonneg (alg2LiteralAction_nonneg _ _ _ _ _ t)]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (alg2LiteralAction_le_one _ _ _ _ _ t)).trans (hω t))
  have hint_diff : Integrable (fun ω ↦ offlineOptRev (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d - alg2LiteralRev (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d d_under rbar) μ :=
    (integrable_offlineOptRev_proc P d (fun i ↦ Fin.elim0 i)
      (fun s _ ↦ (hOLP.value_ae_bounded s).mono fun _ h ↦ h.2)).sub hint_lit
  have hbd_2r : alg2LiteralRegret P d d_under rbar n ≤ 2 * rbar := by
    rw [alg2LiteralRegret_def]
    refine (integral_mono_ae hint_diff (integrable_const (2 * rbar))
      (hae_r.mono fun ω hω ↦ ?_)).trans_eq (by simp)
    refine (sub_le_sub_right (hopt_le _ _) _).trans ?_
    rw [alg2LiteralRev_def, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun t _ ↦ show max (P.value t.1 ω).2 0 - (P.value t.1 ω).2 *
        alg2LiteralAction _ _ d d_under rbar t ≤ if t.1 < 2 then rbar else 0 from ?_).trans ?_
    · by_cases ht : t.1 < alg2EpochStart n 1
      · have ht2 : t.1 < 2 := ht.trans_le (alg2EpochStart_one_le_two n)
        rw [alg2LiteralAction_eq_zero_of_lt _ _ _ _ _ ht, mul_zero, sub_zero]
        simp only [ht2, ↓reduceIte]; exact max_le ((le_abs_self _).trans (hω t)) hrbar.le
      · rw [hlit_act _ _ t (not_lt.mp ht)]
        have h0 : max (P.value t.1 ω).2 0 -
            (P.value t.1 ω).2 * (if 0 < (P.value t.1 ω).2 then (1 : ℝ) else 0) = 0 := by
          split_ifs with hlt <;> [simp [max_eq_left hlt.le]; simp [max_eq_right (not_lt.mp hlt)]]
        rw [h0]; split_ifs <;> linarith [hrbar]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun t : Fin n ↦ t.1 < 2).card ≤ 2 :=
        (Finset.card_le_card_of_injOn Fin.val
          (fun t ht ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp ht).2))
          (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (by simp)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hrbar.le
  exact ⟨hpol, hbd_2r.trans (by nlinarith [one_le_two_sqrt_mul_log_r2 hn, hrbar.le])⟩

private lemma thm_72_dynamicLearning_regret_joint {m T : ℕ} (hT : 1 ≤ T)
    {d_under rbar abar lamMin lamDens muDens : ℝ} (hd_under : 0 < d_under) (hrbar : 0 < rbar)
    (habar : 0 < abar) (hlamMin : 0 < lamMin) (hlamDens : 0 < lamDens) (hmuDens : 0 < muDens) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d_bar : ℝ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ]
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
      (d pStar : EuclideanSpace ℝ (Fin m)),
      IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens →
      ∀ {n : ℕ}, 2 ≤ n →
        regret P d (alg2Policy d d_under rbar n) n ≤ C * (Real.sqrt n * Real.log n) ∧
        alg2LiteralRegret P d d_under rbar n ≤ C * (Real.sqrt n * Real.log n) := by
  rcases m with _ | _ | m'
  · exact thm_72_dynamicLearning_regret_joint_zero.{u} hrbar
  · obtain ⟨C_dc, hC_dc_pos, hDC⟩ := dual_convergence_regenerative_one.{u}
      hd_under hrbar habar hlamMin hlamDens hmuDens hT
    refine ⟨alg2UniformBound 1 T d_under rbar abar muDens C_dc,
      alg2UniformBound_pos 1 T hd_under hrbar habar hmuDens hC_dc_pos,
      fun {d_bar Ω} _ {μ} _ P d pStar hOLP {n} hn ↦ ?_⟩
    exact alg2_regret_and_literal_of_dualConv_pos le_rfl hT hd_under hrbar habar hmuDens
      hC_dc_pos P d pStar hOLP (fun {u₀} hu₀ ↦ by
        have hm1 : mLogScale 1 = 1 := by simp [mLogScale]
        rw [hm1, one_mul]; exact hDC (le_trans (le_max_right 1 3) hu₀) P d pStar hOLP) hn
  · have hm : 2 ≤ m' + 2 := by omega
    obtain ⟨C_dc, hC_dc_pos, hDC⟩ := dual_convergence_regenerative.{u}
      hd_under hrbar habar hlamMin hlamDens hmuDens hT
    refine ⟨alg2UniformBound (m' + 2) T d_under rbar abar muDens C_dc,
      alg2UniformBound_pos (m' + 2) T hd_under hrbar habar hmuDens hC_dc_pos,
      fun {d_bar Ω} _ {μ} _ P d pStar hOLP {n} hn ↦ ?_⟩
    have h := alg2_regret_and_literal_of_dualConv hm hT hd_under hrbar habar hmuDens hC_dc_pos
      P d pStar hOLP (fun {u₀} hu₀ ↦ hDC hm hu₀ P d pStar hOLP) hn
    simpa only [alg2UniformBound, mLogScale_eq_of_two_le hm, mul_assoc] using h

/-- **Theorem 4.7 (Regenerative Regret for Algorithm 2)**: for fixed `T ≥ 1` and
positive regularity constants `(d_under, rbar, abar, lamMin, lamDens, muDens)`, there exists a
uniform constant `C > 0` such that every compatible `IsRegenerativeOLP` process satisfies
`regret P d (alg2Policy d d_under rbar n) n ≤ C * (Real.sqrt n * Real.log n)` for all `n ≥ 2`. -/
theorem thm_72_dynamicLearning_regret {m T : ℕ} (hT : 1 ≤ T)
    {d_under rbar abar lamMin lamDens muDens : ℝ} (hd_under : 0 < d_under) (hrbar : 0 < rbar)
    (habar : 0 < abar) (hlamMin : 0 < lamMin) (hlamDens : 0 < lamDens) (hmuDens : 0 < muDens) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d_bar : ℝ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ]
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
      (d pStar : EuclideanSpace ℝ (Fin m)),
      IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens →
      ∀ {n : ℕ}, 2 ≤ n →
        regret P d (alg2Policy d d_under rbar n) n ≤ C * (Real.sqrt n * Real.log n) := by
  obtain ⟨C, hC, hboth⟩ := thm_72_dynamicLearning_regret_joint.{u} hT
    hd_under hrbar habar hlamMin hlamDens hmuDens
  exact ⟨C, hC, fun {d_bar Ω} _ {μ} _ P d pStar hOLP {n} hn ↦ (hboth P d pStar hOLP hn).1⟩

/-- **Theorem 4.7 (Literal Warmup-Zero Algorithm 2 Regret)**: for fixed `T ≥ 1`
and positive regularity constants `(d_under, rbar, abar, lamMin, lamDens, muDens)`, there exists a
uniform constant `C > 0` such that the literal warmup-zero execution satisfies
`alg2LiteralRegret P d d_under rbar n ≤ C * (Real.sqrt n * Real.log n)` for all `n ≥ 2`. -/
theorem thm_72_dynamicLearning_regret_literal {m T : ℕ} (hT : 1 ≤ T)
    {d_under rbar abar lamMin lamDens muDens : ℝ} (hd_under : 0 < d_under) (hrbar : 0 < rbar)
    (habar : 0 < abar) (hlamMin : 0 < lamMin) (hlamDens : 0 < lamDens) (hmuDens : 0 < muDens) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d_bar : ℝ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ]
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
      (d pStar : EuclideanSpace ℝ (Fin m)),
      IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens →
      ∀ {n : ℕ}, 2 ≤ n →
        alg2LiteralRegret P d d_under rbar n ≤ C * (Real.sqrt n * Real.log n) := by
  obtain ⟨C, hC, hboth⟩ := thm_72_dynamicLearning_regret_joint.{u} hT
    hd_under hrbar habar hlamMin hlamDens hmuDens
  exact ⟨C, hC, fun {d_bar Ω} _ {μ} _ P d pStar hOLP {n} hn ↦ (hboth P d pStar hOLP hn).2⟩

/-- Joint non-vacuity witness for Theorem 4.7: in dimension `m = 2`, `T = 1`, the
`Uniform[-1, 1]` basis-vector regenerative OLP process satisfies `IsRegenerativeOLP` and achieves
`O(√n log n)` regret under both `alg2Policy` and `alg2LiteralRegret` for all `n ≥ 2`. -/
theorem thm_72_dynamicLearning_regret_dimTwo_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 2) × ℝ) 1)
      (d pStar : EuclideanSpace ℝ (Fin 2)),
      IsRegenerativeOLP P d pStar 1 2 1 1 (1 / 2) (1 / 2) (1 / 2) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n →
        regret P d (alg2Policy d 1 1 n) n ≤ C * (Real.sqrt n * Real.log n) ∧
        alg2LiteralRegret P d 1 1 n ≤ C * (Real.sqrt n * Real.log n) := by
  obtain ⟨Ω, hM, μ, hP, P, d, pStar, hOLP⟩ := exists_isRegenerativeOLP_dimTwo
  obtain ⟨C1, hC1, h1⟩ := thm_72_dynamicLearning_regret.{0} (m := 2) (T := 1) le_rfl
    (d_under := 1) (rbar := 1) (abar := 1) (lamMin := 1 / 2) (lamDens := 1 / 2) (muDens := 1 / 2)
    one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := thm_72_dynamicLearning_regret_literal.{0} (m := 2) (T := 1) le_rfl
    (d_under := 1) (rbar := 1) (abar := 1) (lamMin := 1 / 2) (lamDens := 1 / 2) (muDens := 1 / 2)
    one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Ω, hM, μ, hP, P, d, pStar, hOLP, max C1 C2, lt_max_of_lt_left hC1, fun {n} hn ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.sqrt n * Real.log n :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
  exact ⟨(h1 P d pStar hOLP hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn),
    (h2 P d pStar hOLP hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn)⟩

end MainTheorem

end Papers.arxiv_2209_08657

end
end

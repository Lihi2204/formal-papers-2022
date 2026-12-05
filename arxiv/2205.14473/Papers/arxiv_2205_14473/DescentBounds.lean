module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan
   Luo, "Efficient-Adam: Communication-Efficient Distributed Adam", arXiv:2205.14473 (v1),
   https://arxiv.org/abs/2205.14473. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14473.ConditionalDrift

import Mathlib.Algebra.Order.Chebyshev

/-!
# Efficient-Adam: Cumulative Drift and Uniform-Pick Bounds (`arXiv:2205.14473v1`)

Geometric drift recursion unrolling, cumulative virtual-descent drift bound
(`sum_adamNotationMt_le`, Repaired Lemma `\ref{Mtmulbit}`), and uniform-pick expected
squared gradient norm bound (`expected_grad_norm_sq_uniform_le`, Lemma `\ref{multitau}`)
for Congliang Chen, Li Shen, Wei Liu, and Zhi-Quan Luo, *"Efficient-Adam: Communication-Efficient
Distributed Adam"* (`arXiv:2205.14473v1`).
-/

@[expose] public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace Topology

private lemma unroll_drift_rec {M D N : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hD : ∀ t, 0 ≤ D t) (hN : ∀ t, 0 ≤ N t)
    (hrec : ∀ t, M t + D t ≤ (if t = 0 then 0 else r * M (t - 1)) + N t) (T : ℕ) :
    ∑ t ∈ Finset.range T, M t + ∑ t ∈ Finset.range T, D t ≤
      (1 / (1 - r)) * ∑ t ∈ Finset.range T, N t := by
  have hpt : ∀ t, M t + D t ≤ ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * N k := by
    intro t
    induction t with
    | zero => simpa using hrec 0
    | succ s ih =>
      have hMs : r * M s ≤ r * ∑ k ∈ Finset.range (s + 1), r ^ (s - k) * N k :=
        mul_le_mul_of_nonneg_left (by linarith [hD s]) hr0
      have hshift : r * ∑ k ∈ Finset.range (s + 1), r ^ (s - k) * N k =
          ∑ k ∈ Finset.range (s + 1), r ^ (s + 1 - k) * N k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show s + 1 - k = (s - k) + 1 by omega, pow_succ']
        ring
      have hstep : M (s + 1) + D (s + 1) ≤ r * M s + N (s + 1) := by
        simpa using hrec (s + 1)
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      linarith
  have hsum1 : ∑ t ∈ Finset.range T, M t + ∑ t ∈ Finset.range T, D t ≤
      ∑ k ∈ Finset.range T, ∑ t ∈ Finset.range T,
        (if k ≤ t then r ^ (t - k) * N k else 0) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range T) (t := Finset.range T)]
    refine Finset.sum_le_sum fun t ht ↦ le_trans (hpt t) (le_of_eq ?_)
    have ht_lt : t < T := Finset.mem_range.mp ht
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht_lt),
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)
      (fun _ _ _ _ h ↦ h)
      (fun k hk ↦ ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hk).2), rfl⟩)
      (fun _ _ ↦ rfl)
  have hgeom : ∑ m ∈ Finset.range T, r ^ m ≤ 1 / (1 - r) := by
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    rw [le_div_iff₀ h1mr]
    linarith [geom_sum_mul r T, pow_nonneg hr0 T]
  have hsum2 : (∑ k ∈ Finset.range T, ∑ t ∈ Finset.range T,
      (if k ≤ t then r ^ (t - k) * N k else 0)) ≤
      (1 / (1 - r)) * ∑ k ∈ Finset.range T, N k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_eq : (∑ t ∈ Finset.range T, (if k ≤ t then r ^ (t - k) * N k else 0)) =
        (∑ t ∈ (Finset.range T).filter (fun t ↦ k ≤ t), r ^ (t - k)) * N k := by
      rw [Finset.sum_mul, ← Finset.sum_filter]
    have hsub : (∑ t ∈ (Finset.range T).filter (fun t ↦ k ≤ t), r ^ (t - k)) ≤
        ∑ m ∈ Finset.range T, r ^ m := by
      rw [← Finset.sum_image (f := fun m ↦ r ^ m) (g := fun t ↦ t - k)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          dsimp only at h
          omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pow_nonneg hr0 _)
      intro m hm
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le t k)
        (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))
    rw [hk_eq]
    exact mul_le_mul_of_nonneg_right (le_trans hsub hgeom) (hN k)
  exact le_trans hsum1 hsum2

private lemma sum_mt_err_le_of_quant {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ k i, Measurable (g k i)) (hg_bound : ∀ k i ω, ‖g k i ω‖ ≤ G)
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs_err : ∀ l < T, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' l)
    (hQs_norm : ∀ l < T, ∀ ω, QsNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s l)
    (hQw_err : ∀ l < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' l i)
    (hQw_norm : ∀ l < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w l i) :
    let st : Ω → ℕ → EfficientAdamState d N :=
      fun ω k ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) k
    let Δ : Ω → ℕ → Fin N → EuclideanSpace ℝ (Fin d) :=
      fun ω k i ↦ adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) k i
    let N_term : ℕ → ℝ := fun t ↦
      (2 * adamC1 β θ T * G * α / Real.sqrt θ) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ∑ j : Fin d,
          (1 - adamThetaStep θ T) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j ∂volume) +
      (L * (2 - δ_s) / (N : ℝ)) *
        ∑ i : Fin N, ∫ ω, ‖(st ω t).eServer‖ * ‖Δ ω t i‖ ∂volume +
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) *
        ∑ i : Fin N, ∫ ω, ‖Δ ω t i‖ ^ 2 ∂volume +
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j : Fin N, ∫ ω, ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖ ∂volume
    (∀ t, 0 ≤ N_term t) ∧
      ∑ t ∈ Finset.range T, N_term t ≤
        (1 - Real.sqrt (adamGamma β θ T)) *
          (adamC2 d α β θ eps L G δ_s δ_w T +
            L * (2 - δ_s) * adamC3 d β θ eps G T * α * Real.sqrt T *
              (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w))) := by
  intro st Δ N_term
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθT : θ < (T : ℝ) := lt_of_lt_of_le hθ1 (by exact_mod_cast hT)
  let θ₁ := adamThetaStep θ T
  have hθ_pos : 0 < θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_pos, div_lt_one hT_pos]; exact hθT
  have h1mθ_pos : 0 < 1 - θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_sub_cancel]; exact div_pos hθ0 hT_pos
  have hγ_nn : 0 ≤ adamGamma β θ T := by
    rw [adamGamma_def]; exact div_nonneg hβ0 hθ_pos.le
  have hγ_lt1 : adamGamma β θ T < 1 := by
    rw [adamGamma_def, ← adamThetaStep_def, div_lt_one hθ_pos]; exact hγ
  have h1msq_pos : 0 < 1 - Real.sqrt (adamGamma β θ T) :=
    sub_pos.mpr (by simpa using Real.sqrt_lt_sqrt hγ_nn hγ_lt1)
  have h2ms_nn : 0 ≤ 2 - δ_s := by linarith
  have h2mw_nn : 0 ≤ 2 - δ_w := by linarith
  have hv_lb : ∀ k i j ω, θ₁ ^ k * eps ≤ (st ω k).v i j := fun k i j ω ↦ by
    have h0 := theta_pow_mul_v_le_v x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω)
      (hθ_pos := hθ_pos)
      (hθ_lt1 := by rw [adamThetaStep_def, sub_lt_self_iff]; exact div_pos hθ0 hT_pos)
      (Nat.zero_le k) i j
    simpa only [Nat.sub_zero, efficientAdamRun_v_zero] using h0
  have hv_pos : ∀ k i j ω, 0 < (st ω k).v i j := fun k i j ω ↦
    lt_of_lt_of_le (mul_pos (pow_pos hθ_pos _) heps) (hv_lb k i j ω)
  have hc1_nn : 0 ≤ adamC1 β θ T := by rw [adamC1_def]; exact sq_nonneg _
  have hN_nn : ∀ t, 0 ≤ N_term t := fun t ↦ by
    have h1 : ∀ i, 0 ≤ ∫ ω, ∑ j : Fin d,
        (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j ∂volume := fun i ↦
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun j _ ↦
        div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg _)) (hv_pos (t + 1) i j ω).le
    have h2 : ∀ i, 0 ≤ ∫ ω, ‖(st ω t).eServer‖ * ‖Δ ω t i‖ ∂volume := fun i ↦
      integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h3 : ∀ i, 0 ≤ ∫ ω, ‖Δ ω t i‖ ^ 2 ∂volume := fun i ↦
      integral_nonneg fun ω ↦ sq_nonneg _
    have h4 : ∀ i j, 0 ≤ ∫ ω, ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖ ∂volume := fun i j ↦
      integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp only [N_term]
    have hc0 : 0 ≤ 2 * adamC1 β θ T * G * α / Real.sqrt θ :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc1_nn) hG) hα)
        (Real.sqrt_nonneg θ)
    have hsum1_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ∑ j : Fin d,
        (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j ∂volume :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ h1 i)
    have hsum2_nn : 0 ≤ ∑ i : Fin N, ∫ ω, ‖(st ω t).eServer‖ * ‖Δ ω t i‖ ∂volume :=
      Finset.sum_nonneg fun i _ ↦ h2 i
    have hsum3_nn : 0 ≤ ∑ i : Fin N, ∫ ω, ‖Δ ω t i‖ ^ 2 ∂volume :=
      Finset.sum_nonneg fun i _ ↦ h3 i
    have hsum4_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
        ∫ ω, ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖ ∂volume :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h4 i j
    positivity
  refine ⟨hN_nn, ?_⟩
  let N_ω : ℕ → Ω → ℝ := fun t ω ↦
    (2 * adamC1 β θ T * G * α / Real.sqrt θ) *
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d,
        (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j) +
    (L * (2 - δ_s) / (N : ℝ)) * ∑ i : Fin N, ‖(st ω t).eServer‖ * ‖Δ ω t i‖ +
    (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, ‖Δ ω t i‖ ^ 2 +
    (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
      ∑ i : Fin N, ∑ j : Fin N, ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖
  have hNω_props : ∀ t < T, Integrable (N_ω t) volume ∧ N_term t = ∫ ω, N_ω t ω ∂volume := by
    intro t ht
    have hst_t := measurable_efficientAdamState_lt (constFiltration inferInstance)
      x₁ α β θ eps T hQs_meas hQw_meas g
      (fun k _ i ↦ (hg_meas k i).stronglyMeasurable) (Nat.le_refl t)
    have hst_succ := measurable_efficientAdamState_lt (constFiltration inferInstance)
      x₁ α β θ eps T hQs_meas hQw_meas g
      (fun k _ i ↦ (hg_meas k i).stronglyMeasurable) (Nat.le_refl (t + 1))
    have hm_Δ := measurable_adamDelta_lt x₁ α β θ eps T hQs_meas hQw_meas g ht
      (fun k _ i ↦ hg_meas k i)
    obtain ⟨_, B_eS, B_eW, B_Δ, _, hBeS, hBeW, hBΔ, hbd⟩ :=
      trajectory_bounds_of_quant (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
        x₁ α β θ eps 0 T Q_s Q_w (fun _ _ ↦ by simp)
        hT hβ0 hβ1 hθ0 heps.le hγ hδs0 hδs1 hδs' hδw0 hδw1 hδw' t
    have hbd_ω : ∀ ω,
        ‖(st ω t).eServer‖ ≤ B_eS ∧
          (∀ i, ‖(st ω t).eWorker i‖ ≤ B_eW) ∧
          (∀ i, ‖Δ ω t i‖ ≤ B_Δ) := fun ω ↦ by
      have h0 := hbd (fun k i' ↦ g k i' ω) (fun l hl ↦ hQs_err l (lt_trans hl ht) ω)
        (fun l hl i ↦ hQw_err l (lt_trans hl ht) i ω)
        (fun l hl i ↦ hQw_norm l (lt_trans hl ht) i ω)
      exact ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1⟩
    have hint_sg : ∀ i j,
        Integrable (fun ω ↦ (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j) volume :=
      fun i j ↦ by
        have hgj_m : Measurable fun ω ↦ g t i ω j :=
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp (hg_meas t i)
        refine Integrable.of_bound
          ((measurable_const.mul (hgj_m.pow_const 2)).div
            (hst_succ.2.2.2.2 i j)).aestronglyMeasurable
          ((1 - θ₁) * G ^ 2 / (θ₁ ^ (t + 1) * eps)) (ae_of_all volume fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg _))
          (hv_pos (t + 1) i j ω).le)]
        have hgj_sq : (g t i ω j) ^ 2 ≤ G ^ 2 := le_trans
          (show (g t i ω j) ^ 2 ≤ ‖g t i ω‖ ^ 2 from by
            rw [norm_sq_eq_sum_sq]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ j))
          (pow_le_pow_left₀ (norm_nonneg _) (hg_bound t i ω) 2)
        exact div_le_div₀ (mul_nonneg h1mθ_pos.le (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hgj_sq h1mθ_pos.le)
          (mul_pos (pow_pos hθ_pos _) heps) (hv_lb (t + 1) i j ω)
    have hint_eS : ∀ i, Integrable (fun ω ↦ ‖(st ω t).eServer‖ * ‖Δ ω t i‖) volume := fun i ↦
      Integrable.of_bound (hst_t.2.1.norm.mul (hm_Δ i).norm).aestronglyMeasurable (B_eS * B_Δ)
        (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul (hbd_ω ω).1 ((hbd_ω ω).2.2 i) (norm_nonneg _) hBeS)
    have hint_Δ2 : ∀ i, Integrable (fun ω ↦ ‖Δ ω t i‖ ^ 2) volume := fun i ↦
      Integrable.of_bound ((hm_Δ i).norm.pow_const 2).aestronglyMeasurable (B_Δ ^ 2)
        (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hbd_ω ω).2.2 i) 2)
    have hint_eW : ∀ i j, Integrable (fun ω ↦ ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖) volume :=
      fun i j ↦ Integrable.of_bound
        ((hst_t.2.2.1 i).norm.mul (hm_Δ j).norm).aestronglyMeasurable (B_eW * B_Δ)
        (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul ((hbd_ω ω).2.1 i) ((hbd_ω ω).2.2 j) (norm_nonneg _) hBeW)
    have hI1 : Integrable (fun ω ↦ (2 * adamC1 β θ T * G * α / Real.sqrt θ) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d,
          (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j)) volume :=
      ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        hint_sg i j).const_mul _).const_mul _
    have hI2 : Integrable (fun ω ↦ (L * (2 - δ_s) / (N : ℝ)) *
        ∑ i : Fin N, ‖(st ω t).eServer‖ * ‖Δ ω t i‖) volume :=
      (integrable_finsetSum _ fun i _ ↦ hint_eS i).const_mul _
    have hI3 : Integrable (fun ω ↦ (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) *
        ∑ i : Fin N, ‖Δ ω t i‖ ^ 2) volume :=
      (integrable_finsetSum _ fun i _ ↦ hint_Δ2 i).const_mul _
    have hI4 : Integrable (fun ω ↦ (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j : Fin N, ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖) volume :=
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        hint_eW i j).const_mul _
    refine ⟨((hI1.add hI2).add hI3).add hI4, ?_⟩
    have h12 : Integrable (fun ω ↦
        (2 * adamC1 β θ T * G * α / Real.sqrt θ) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d,
            (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j) +
        (L * (2 - δ_s) / (N : ℝ)) *
          ∑ i : Fin N, ‖(st ω t).eServer‖ * ‖Δ ω t i‖) volume := hI1.add hI2
    have h123 : Integrable (fun ω ↦
        ((2 * adamC1 β θ T * G * α / Real.sqrt θ) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d,
            (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j) +
        (L * (2 - δ_s) / (N : ℝ)) *
          ∑ i : Fin N, ‖(st ω t).eServer‖ * ‖Δ ω t i‖) +
        (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, ‖Δ ω t i‖ ^ 2) volume :=
      h12.add hI3
    dsimp only [N_ω, N_term]
    rw [integral_add h123 hI4, integral_add h12 hI3, integral_add hI1 hI2,
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        hint_sg i j,
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_eS i,
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_Δ2 i,
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_eW i j]
    dsimp only [θ₁]
    refine congrArg (_ + ·) (congrArg (_ * ·)
      (Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_eW i j).symm))
  let C_rhs : ℝ :=
    (1 - Real.sqrt (adamGamma β θ T)) *
      (adamC2 d α β θ eps L G δ_s δ_w T +
        L * (2 - δ_s) * adamC3 d β θ eps G T * α * Real.sqrt T *
          (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)))
  have hpath : ∀ ω, ∑ t ∈ Finset.range T, N_ω t ω ≤ C_rhs := by
    intro ω
    by_cases hN : N = 0
    · subst hN
      have h0 : ∑ t ∈ Finset.range T, N_ω t ω = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [N_ω]
      rw [h0]
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp [C_rhs, adamC2_def]
      · obtain ⟨_, hc2, hc3, _⟩ := adam_constants_nonneg hT hα_pos hβ0 hβ1 hθ0 hθ1 heps hγ
          hL hG hδs0 (by linarith) hδw0 (by linarith)
        have herr_nn : 0 ≤ δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w) :=
          add_nonneg (div_nonneg hδs' hδs0.le)
            (div_nonneg (mul_nonneg h2mw_nn hδw') (mul_pos hδs0 hδw0).le)
        exact mul_nonneg h1msq_pos.le (add_nonneg hc2 (by positivity))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let g_ω : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun k i ↦ g k i ω
    let B_log : ℝ := Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)
    let S_sg : Fin N → ℝ := fun i ↦ ∑ t ∈ Finset.range T, ∑ j : Fin d,
      (1 - θ₁) * (g_ω t i j) ^ 2 / (st ω (t + 1)).v i j
    let S_Δ2 : Fin N → ℝ := fun i ↦ ∑ t ∈ Finset.range T, ‖Δ ω t i‖ ^ 2
    let S_Δ1 : Fin N → ℝ := fun i ↦ ∑ t ∈ Finset.range T, ‖Δ ω t i‖
    have hS_sg : ∀ i, S_sg i ≤ (d : ℝ) * B_log := fun i ↦
      sum_scaled_grad_le x₁ α β θ eps T Q_s Q_w g_ω hT hθ0 hθ1 heps i
        (fun t _ ↦ hg_bound t i ω)
    have hS_Δ2 : ∀ i,
        S_Δ2 i ≤ (α ^ 2 / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) * ((d : ℝ) * B_log) :=
      fun i ↦ le_trans
        (sum_adamDelta_norm_sq_le x₁ α β θ eps T Q_s Q_w g_ω hT hβ0 hβ1 hθ0 heps.le hγ i)
        (mul_le_mul_of_nonneg_left (hS_sg i) (by positivity))
    have hS_Δ1 : ∀ i, S_Δ1 i ≤ Real.sqrt T *
        Real.sqrt ((α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) * B_log) :=
      fun i ↦ sum_adamDelta_norm_le x₁ α β θ eps T Q_s Q_w g_ω
        hT hβ0 hβ1 hθ0 hθ1 heps hγ i (fun t _ ↦ hg_bound t i ω)
    have heS_sum := sum_eServer_mul_delta_le_of_quant x₁ α β θ eps T Q_s Q_w g_ω
      hδs0 hδs1 hδs' hδw0 hδw1 hδw' (fun l hl ↦ hQs_err l hl ω)
      (fun l hl i ↦ hQw_err l hl i ω) (fun l hl i ↦ hQw_norm l hl i ω)
    have heW_sum := sum_eWorker_mul_delta_le_of_quant x₁ α β θ eps T Q_s Q_w g_ω
      hδw0 hδw1 hδw' (fun l hl i ↦ hQw_err l hl i ω)
    have hsplit_sum : ∑ t ∈ Finset.range T, N_ω t ω =
        (2 * adamC1 β θ T * G * α / Real.sqrt θ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, S_sg i) +
        (L * (2 - δ_s)) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N,
          ‖(st ω t).eServer‖ * ‖Δ ω t i‖) +
        (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * (∑ i : Fin N, S_Δ2 i) +
        (L * (2 - δ_s) * (2 - δ_w)) * (((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range T,
          ∑ i : Fin N, ∑ j : Fin N, ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖) := by
      simp only [N_ω, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun t i ↦ ‖Δ ω t i‖ ^ 2),
        Finset.sum_comm (f := fun t i ↦ ∑ j : Fin d, (1 - θ₁) * (g t i ω j) ^ 2 /
          (st ω (t + 1)).v i j)]
      ring
    have hcomb : ∑ t ∈ Finset.range T, N_ω t ω ≤
        (2 * adamC1 β θ T * G * α / Real.sqrt θ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, S_sg i) +
        ((2 - δ_w) * (2 - δ_s) * L / (δ_w * δ_s)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, S_Δ2 i) +
        (L * (2 - δ_s) * (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w))) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, S_Δ1 i) := by
      have h_eS_scaled := mul_le_mul_of_nonneg_left heS_sum (mul_nonneg hL h2ms_nn)
      have h_eW_scaled := mul_le_mul_of_nonneg_left heW_sum
        (mul_nonneg (mul_nonneg hL h2ms_nn) h2mw_nn)
      have halg :
          (L * (2 - δ_s)) * (((2 - δ_w) * (1 - δ_s) / ((N : ℝ) * δ_s * δ_w)) *
              (∑ t ∈ Finset.range T, ∑ i : Fin N, ‖Δ ω t i‖ ^ 2) +
            (N : ℝ)⁻¹ * (δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w)) *
              (∑ t ∈ Finset.range T, ∑ i : Fin N, ‖Δ ω t i‖)) +
          (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * (∑ i : Fin N, S_Δ2 i) +
          (L * (2 - δ_s) * (2 - δ_w)) * (((1 - δ_w) / (δ_w * (N : ℝ))) *
              (∑ t ∈ Finset.range T, ∑ i : Fin N, ‖Δ ω t i‖ ^ 2) +
            (δ_w' / (δ_w * (N : ℝ))) *
              (∑ t ∈ Finset.range T, ∑ i : Fin N, ‖Δ ω t i‖)) =
          ((2 - δ_w) * (2 - δ_s) * L / (δ_w * δ_s)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, S_Δ2 i) +
          (L * (2 - δ_s) * (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w))) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, S_Δ1 i) := by
        dsimp only [S_Δ2, S_Δ1]
        rw [Finset.sum_comm (f := fun t i ↦ ‖Δ ω t i‖ ^ 2),
          Finset.sum_comm (f := fun t i ↦ ‖Δ ω t i‖)]
        field_simp [hN_pos.ne', hδs0.ne', hδw0.ne']
        ring
      linarith
    have havg_sg : (N : ℝ)⁻¹ * ∑ i : Fin N, S_sg i ≤ (d : ℝ) * B_log := by
      rw [inv_mul_le_iff₀ hN_pos, mul_comm (N : ℝ)]
      exact (sum_univ_le ((d : ℝ) * B_log) hS_sg).trans_eq (mul_comm _ _)
    have havg_Δ2 : (N : ℝ)⁻¹ * ∑ i : Fin N, S_Δ2 i ≤
        (α ^ 2 / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) * ((d : ℝ) * B_log) := by
      rw [inv_mul_le_iff₀ hN_pos, mul_comm (N : ℝ)]
      exact (sum_univ_le _ hS_Δ2).trans_eq (mul_comm _ _)
    have havg_Δ1 : (N : ℝ)⁻¹ * ∑ i : Fin N, S_Δ1 i ≤ Real.sqrt T *
        Real.sqrt ((α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) * B_log) := by
      rw [inv_mul_le_iff₀ hN_pos, mul_comm (N : ℝ)]
      exact (sum_univ_le _ hS_Δ1).trans_eq (mul_comm _ _)
    have hsqrt_id :
        Real.sqrt ((α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) * B_log) =
          (1 - Real.sqrt (adamGamma β θ T)) * α * adamC3 d β θ eps G T := by
      have hrad :
          (α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) * B_log =
            ((1 - Real.sqrt (adamGamma β θ T)) * α) ^ 2 *
              (((d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 4)) * B_log) := by
        field_simp [h1msq_pos.ne', hθ0.ne']
      rw [hrad, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg h1msq_pos.le hα), adamC3_def]
    have hc2_id :
        (2 * adamC1 β θ T * G * α / Real.sqrt θ) * ((d : ℝ) * B_log) +
          ((2 - δ_w) * (2 - δ_s) * L / (δ_w * δ_s)) *
            ((α ^ 2 / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) * ((d : ℝ) * B_log)) =
          (1 - Real.sqrt (adamGamma β θ T)) * adamC2 d α β θ eps L G δ_s δ_w T := by
      rw [adamC2_def]
      dsimp only [B_log]
      field_simp [h1msq_pos.ne', hθ0.ne', hδs0.ne', hδw0.ne']
      ring
    have hc2_coeff_nn : 0 ≤ (2 - δ_w) * (2 - δ_s) * L / (δ_w * δ_s) :=
      div_nonneg (mul_nonneg (mul_nonneg h2mw_nn h2ms_nn) hL) (mul_pos hδw0 hδs0).le
    have herr_coeff_nn :
        0 ≤ L * (2 - δ_s) * (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) :=
      mul_nonneg (mul_nonneg hL h2ms_nn)
        (add_nonneg (div_nonneg hδs' hδs0.le)
          (div_nonneg (mul_nonneg h2mw_nn hδw') (mul_pos hδs0 hδw0).le))
    have hbound1 := mul_le_mul_of_nonneg_left havg_sg
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc1_nn) hG) hα)
        (Real.sqrt_nonneg θ))
    have hbound2 := mul_le_mul_of_nonneg_left havg_Δ2 hc2_coeff_nn
    have hbound3 := mul_le_mul_of_nonneg_left (havg_Δ1.trans_eq (by rw [hsqrt_id])) herr_coeff_nn
    dsimp only [C_rhs]
    linarith
  have hsum_eq : ∑ t ∈ Finset.range T, N_term t =
      ∫ ω, (∑ t ∈ Finset.range T, N_ω t ω) ∂volume := by
    rw [Finset.sum_congr rfl fun t ht ↦ (hNω_props t (Finset.mem_range.mp ht)).2]
    exact (integral_finsetSum _ fun t ht ↦ (hNω_props t (Finset.mem_range.mp ht)).1).symm
  rw [hsum_eq]
  exact (integral_mono
    (integrable_finsetSum _ fun t ht ↦ (hNω_props t (Finset.mem_range.mp ht)).1)
    (integrable_const C_rhs) hpath).trans_eq (by simp [C_rhs])

/-- Cumulative virtual-descent drift bound under trajectory-restricted quantization conditions. -/
theorem sum_adamNotationMt_le_of_quant {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs_err : ∀ t < T, ∀ ω,
      ‖(adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eServer) -
        Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eServer)‖ ≤
        (1 - δ_s) *
          ‖adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eServer‖ + δ_s')
    (hQs_norm : ∀ t < T, ∀ ω,
      ‖Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eServer)‖ ≤
        (2 - δ_s) *
          ‖adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eServer‖)
    (hQw_err : ∀ t < T, ∀ i : Fin N, ∀ ω,
      ‖(-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eWorker i) -
        Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eWorker i)‖ ≤
        (1 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eWorker i‖ + δ_w')
    (hQw_norm : ∀ t < T, ∀ i : Fin N, ∀ ω,
      ‖Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eWorker i)‖ ≤
        (2 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eWorker i‖) :
    ∑ t ∈ Finset.range T,
      adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t ≤
      adamC2 d α β θ eps L G δ_s δ_w T -
        ((1 - β) / (2 * (N : ℝ))) *
          ∑ t ∈ Finset.range T, ∑ i : Fin N,
            ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
              (gradient F
                (efficientAdamRun x₁ α β θ eps T Q_s Q_w
                  (fun k i' ↦ g k i' ω) t).x) ∂volume +
        L * (2 - δ_s) * adamC3 d β θ eps G T * α * Real.sqrt T *
          (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) := by
  let gT : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k i ω ↦ truncGrad T (fun m i' ↦ g m i' ω) k i
  have hgT_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (gT k i) := fun k i ↦ by
    by_cases hk : k < T
    · convert hg_meas k hk i using 2 with ω; simp [gT, hk]
    · convert (stronglyMeasurable_const :
          StronglyMeasurable[ℱ (k + 1)] (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))))
        using 2 with ω; simp [gT, hk]
  have hgT_bound : ∀ k i ω, ‖gT k i ω‖ ≤ G := fun k i ω ↦ by
    dsimp only [gT]; rw [truncGrad_apply]; split_ifs with hk
    · exact hg_bound k hk i ω
    · simpa using hG
  have hrun_eq : ∀ s ≤ T, ∀ ω,
      efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) s =
        efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s :=
    fun s hs ω ↦ efficientAdamRun_truncGrad_eq x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s hs
  have hΔ_eq : ∀ t < T, ∀ ω,
      adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t =
        adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t := fun t ht ω ↦ by
    ext i j; simp only [adamDelta_apply, hrun_eq (t + 1) ht ω]
  have hΔbar_eq : ∀ t < T, ∀ ω,
      adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t =
        adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t := fun t ht ω ↦ by
    simp only [adamDeltaBar_def, hΔ_eq t ht ω]
  have hsavg_eq : ∀ t < T, ∀ ω,
      adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t =
        adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t := fun t ht ω ↦ by
    simp only [adamServerAvg_def, adamWorkerDelta_def, hΔ_eq t ht ω, hrun_eq t ht.le ω]
  have hgT_unbiased : ∀ t < T, ∀ i,
      volume[gT t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t).x := fun t ht i ↦ by
    have hg_eq : gT t i = g t i := by ext ω j; simp [gT, ht]
    rw [hg_eq]
    filter_upwards [hg_unbiased t ht i] with ω hω
    simpa only [hrun_eq t ht.le ω] using hω
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθT : θ < (T : ℝ) := lt_of_lt_of_le hθ1 (by exact_mod_cast hT)
  let θ₁ := adamThetaStep θ T
  have hθ_pos : 0 < θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_pos, div_lt_one hT_pos]; exact hθT
  have h1mθ_pos : 0 < 1 - θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_sub_cancel]; exact div_pos hθ0 hT_pos
  let stT : Ω → ℕ → EfficientAdamState d N :=
    fun ω k ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i' ↦ gT m i' ω) k
  have hv_lb : ∀ k i j ω, θ₁ ^ k * eps ≤ (stT ω k).v i j := fun k i j ω ↦ by
    have h0 := theta_pow_mul_v_le_v x₁ α β θ eps T Q_s Q_w (fun m i' ↦ gT m i' ω)
      (hθ_pos := hθ_pos)
      (hθ_lt1 := by rw [adamThetaStep_def, sub_lt_self_iff]; exact div_pos hθ0 hT_pos)
      (Nat.zero_le k) i j
    simpa only [Nat.sub_zero, efficientAdamRun_v_zero] using h0
  have hv_pos : ∀ k i j ω, 0 < (stT ω k).v i j := fun k i j ω ↦
    lt_of_lt_of_le (mul_pos (pow_pos hθ_pos _) heps) (hv_lb k i j ω)
  let N_raw : ℕ → ℝ := fun t ↦
    (2 * adamC1 β θ T * G * α / Real.sqrt θ) *
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ∑ j : Fin d,
        (1 - θ₁) * (gT t i ω j) ^ 2 / (stT ω (t + 1)).v i j ∂volume) +
    (L * (2 - δ_s) / (N : ℝ)) * ∑ i : Fin N,
      ∫ ω, ‖(stT ω t).eServer‖ * ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖
        ∂volume +
    (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ∑ i : Fin N,
      ∫ ω, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖ ^ 2 ∂volume +
    (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
      ∫ ω, ‖(stT ω t).eWorker i‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t j‖ ∂volume
  have hQs_err_T : ∀ l < T, ∀ ω,
      QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) δ_s δ_s' l := fun l hl ω ↦ by
    rw [QsErrAt_def]
    simpa only [QsErrAt_def, hsavg_eq l hl ω, hrun_eq l (Nat.le_of_lt hl) ω] using hQs_err l hl ω
  have hQs_norm_T : ∀ l < T, ∀ ω,
      QsNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) δ_s l := fun l hl ω ↦ by
    rw [QsNormAt_def]
    simpa only [QsNormAt_def, hsavg_eq l hl ω, hrun_eq l (Nat.le_of_lt hl) ω] using
      hQs_norm l hl ω
  have hQw_err_T : ∀ l < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) δ_w δ_w' l i := fun l hl i ω ↦ by
    rw [QwErrAt_def]
    simpa only [QwErrAt_def, hΔ_eq l hl ω, hrun_eq l (Nat.le_of_lt hl) ω] using
      hQw_err l hl i ω
  have hQw_norm_T : ∀ l < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) δ_w l i := fun l hl i ω ↦ by
    rw [QwNormAt_def]
    simpa only [QwNormAt_def, hΔ_eq l hl ω, hrun_eq l (Nat.le_of_lt hl) ω] using
      hQw_norm l hl i ω
  obtain ⟨hN_nn, hN_sum⟩ := sum_mt_err_le_of_quant x₁ α β θ eps L T gT
    hL hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hQs_meas hQw_meas
    (fun k i ↦ (hgT_meas k i).measurable.mono (ℱ.le (k + 1)) le_rfl) hgT_bound
    hδs0 hδs1 hδs' hδw0 hδw1 hδw' hQs_err_T hQs_norm_T hQw_err_T hQw_norm_T
  let M_raw : ℕ → ℝ := fun t ↦ adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w gT t
  let D_raw : ℕ → ℝ := fun t ↦
    ((1 - β) / (2 * (N : ℝ))) * ∑ i : Fin N,
      ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w gT t i j ω)
        (gradient F (stT ω t).x) ∂volume
  have hMD_lt : ∀ t < T, M_raw t + D_raw t ≤
      (if t = 0 then 0 else (β / Real.sqrt θ₁) * M_raw (t - 1)) + N_raw t := by
    intro t ht
    have hcond := expected_inner_grad_delta_cond_le ℱ F x₁ α β θ eps L T gT
      hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hQs_meas hQw_meas
      hgT_meas hgT_bound hgT_unbiased hδs0 hδs1 hδs' hδw0 hδw1 hδw'
      hQs_err_T hQs_norm_T hQw_err_T hQw_norm_T t ht
    have hst_t := measurable_efficientAdamState_lt (constFiltration inferInstance)
      x₁ α β θ eps T hQs_meas hQw_meas gT
      (fun k _ i ↦ ((hgT_meas k i).measurable.mono (ℱ.le (k + 1)) le_rfl).stronglyMeasurable)
      (Nat.le_refl t)
    have hm_Δ := measurable_adamDelta_lt x₁ α β θ eps T hQs_meas hQw_meas gT ht
      (fun k _ i ↦ (hgT_meas k i).measurable.mono (ℱ.le (k + 1)) le_rfl)
    have hm_Δbar : Measurable fun ω ↦
        adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t := by
      simp_rw [adamDeltaBar_def]
      exact Measurable.const_smul (Finset.measurable_sum Finset.univ fun i _ ↦ hm_Δ i) ((N : ℝ)⁻¹)
    obtain ⟨B_grad, B_eS, B_eW, B_Δ, hBg, hBeS, hBeW, hBΔ, hbd⟩ :=
      trajectory_bounds_of_quant F x₁ α β θ eps L T Q_s Q_w hF_lip
        hT hβ0 hβ1 hθ0 heps.le hγ hδs0 hδs1 hδs' hδw0 hδw1 hδw' t
    have hbd_ω : ∀ ω,
        ‖gradient F (stT ω t).x‖ ≤ B_grad ∧
          ‖(stT ω t).eServer‖ ≤ B_eS ∧
          (∀ i, ‖(stT ω t).eWorker i‖ ≤ B_eW) ∧
          (∀ i, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖ ≤ B_Δ) ∧
          ‖adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t‖ ≤ B_Δ := fun ω ↦
      hbd (fun k i' ↦ gT k i' ω)
        (fun l hl ↦ hQs_err_T l (lt_trans hl ht) ω)
        (fun l hl i ↦ hQw_err_T l (lt_trans hl ht) i ω)
        (fun l hl i ↦ hQw_norm_T l (lt_trans hl ht) i ω)
    have h2ms : 0 ≤ 2 - δ_s := by linarith
    have h2mw : 0 ≤ 2 - δ_w := by linarith
    have hi0 : Integrable (fun ω ↦
        ⟪gradient F (stT ω t).x,
          adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t⟫_ℝ) volume :=
      Integrable.of_bound (Continuous.measurable2 continuous_inner
        ((continuous_gradient_of_lip hL hF_lip).measurable.comp hst_t.1)
        hm_Δbar).aestronglyMeasurable (B_grad * B_Δ) (ae_of_all volume fun ω ↦
          le_trans (norm_inner_le_norm _ _)
            (mul_le_mul (hbd_ω ω).1 (hbd_ω ω).2.2.2.2 (norm_nonneg _) hBg))
    have hi1 : ∀ i, Integrable (fun ω ↦ ‖(stT ω t).eServer‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖) volume := fun i ↦
      Integrable.of_bound (hst_t.2.1.norm.mul (hm_Δ i).norm).aestronglyMeasurable (B_eS * B_Δ)
        (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul (hbd_ω ω).2.1 ((hbd_ω ω).2.2.2.1 i) (norm_nonneg _) hBeS)
    have hi2 : ∀ i, Integrable (fun ω ↦
        ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖ ^ 2) volume := fun i ↦
      Integrable.of_bound ((hm_Δ i).norm.pow_const 2).aestronglyMeasurable (B_Δ ^ 2)
        (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hbd_ω ω).2.2.2.1 i) 2)
    have hi3 : ∀ i j, Integrable (fun ω ↦ ‖(stT ω t).eWorker i‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t j‖) volume := fun i j ↦
      Integrable.of_bound ((hst_t.2.2.1 i).norm.mul (hm_Δ j).norm).aestronglyMeasurable
        (B_eW * B_Δ) (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul ((hbd_ω ω).2.2.1 i) ((hbd_ω ω).2.2.2.1 j) (norm_nonneg _) hBeW)
    have hI1 := (integrable_finsetSum Finset.univ fun i _ ↦ hi1 i).const_mul
      (L * (2 - δ_s) / (N : ℝ))
    have hI2 := (integrable_finsetSum Finset.univ fun i _ ↦ hi2 i).const_mul
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ))
    have hI3 := (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hi3 i j).const_mul
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2)
    have hmt_split : M_raw t =
        (∫ ω, ⟪gradient F (stT ω t).x,
          adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t⟫_ℝ ∂volume) +
        (L * (2 - δ_s) / (N : ℝ)) * ∑ i : Fin N,
          ∫ ω, ‖(stT ω t).eServer‖ *
            ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖ ∂volume +
        (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ∑ i : Fin N,
          ∫ ω, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖ ^ 2 ∂volume +
        (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
          ∫ ω, ‖(stT ω t).eWorker i‖ *
            ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t j‖ ∂volume := by
      have h12 : Integrable (fun ω ↦
          ⟪gradient F (stT ω t).x,
            adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t⟫_ℝ +
          (L * (2 - δ_s) / (N : ℝ)) * ∑ i : Fin N,
            ‖(stT ω t).eServer‖ *
              ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖) volume :=
        hi0.add hI1
      have h123 : Integrable (fun ω ↦
          (⟪gradient F (stT ω t).x,
            adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t⟫_ℝ +
          (L * (2 - δ_s) / (N : ℝ)) * ∑ i : Fin N,
            ‖(stT ω t).eServer‖ *
              ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖) +
          (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ∑ i : Fin N,
            ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t i‖ ^ 2) volume :=
        h12.add hI2
      dsimp only [M_raw, adamNotationMt_def, stT]
      rw [integral_add h123 hI3, integral_add h12 hI2, integral_add hi0 hI1,
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi1 i,
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi2 i,
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hi3 i j]
      refine congrArg (_ + ·) (congrArg (_ * ·)
        (Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hi3 i j))
    dsimp only [D_raw, N_raw]
    linarith
  let r : ℝ := β / Real.sqrt θ₁
  have hr0 : 0 ≤ r := div_nonneg hβ0 (Real.sqrt_nonneg _)
  have hγ_nn : 0 ≤ adamGamma β θ T := by rw [adamGamma_def]; exact div_nonneg hβ0 hθ_pos.le
  have hγ_lt1 : adamGamma β θ T < 1 := by
    rw [adamGamma_def, ← adamThetaStep_def, div_lt_one hθ_pos]; exact hγ
  have hr_le : r ≤ Real.sqrt (adamGamma β θ T) := by
    rw [← Real.sqrt_sq hr0]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, Real.sq_sqrt hθ_pos.le, adamGamma_def]
    exact div_le_div_of_nonneg_right (by nlinarith) hθ_pos.le
  have hr1 : r < 1 := lt_of_le_of_lt hr_le (by simpa using Real.sqrt_lt_sqrt hγ_nn hγ_lt1)
  let M' : ℕ → ℝ := fun t ↦ if t < T then M_raw t else 0
  let D' : ℕ → ℝ := fun t ↦ if t < T then D_raw t else 0
  let N' : ℕ → ℝ := fun t ↦ if t < T then N_raw t else |r * M' (t - 1)|
  have hD'_nn : ∀ t, 0 ≤ D' t := fun t ↦ by
    dsimp only [D']; split_ifs
    · refine mul_nonneg (div_nonneg (sub_nonneg.mpr hβ1.le) (by positivity))
        (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ ?_)
      rw [weightedSqNorm_def]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (adamCondEtaHat_nonneg ℱ x₁ α β θ eps T Q_s Q_w gT hα t i j ω) (sq_nonneg _)
    · exact le_rfl
  have hN'_nn : ∀ t, 0 ≤ N' t := fun t ↦ by
    dsimp only [N']; split_ifs
    · exact hN_nn t
    · exact abs_nonneg _
  have hrec : ∀ t, M' t + D' t ≤ (if t = 0 then 0 else r * M' (t - 1)) + N' t := by
    intro t
    by_cases ht : t < T
    · simp only [M', D', N', ht, ↓reduceIte]
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa [r] using hMD_lt 0 ht
      · have ht1 : t - 1 < T := lt_of_le_of_lt (Nat.sub_le t 1) ht
        simpa [ht0, ht1, r] using hMD_lt t ht
    · have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ hT)
      simp only [M', D', N', ht, ↓reduceIte, ht0, add_zero]
      linarith [neg_le_abs (r * M' (t - 1))]
  have hunroll := unroll_drift_rec hr0 hr1 hD'_nn hN'_nn hrec T
  have hM'_sum : ∑ t ∈ Finset.range T, M' t =
      ∑ t ∈ Finset.range T, adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.mp ht
    simp only [M', M_raw, ht_lt, ↓reduceIte, adamNotationMt_def]
    exact integral_congr_ae (ae_of_all volume fun ω ↦ by
      simp only [hrun_eq t ht_lt.le ω, hΔ_eq t ht_lt ω, hΔbar_eq t ht_lt ω])
  have hD'_sum : ∑ t ∈ Finset.range T, D' t =
      ((1 - β) / (2 * (N : ℝ))) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
          (gradient F
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x) ∂volume := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.mp ht
    simp only [D', D_raw, ht_lt, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all volume fun ω ↦ ?_)
    dsimp only [stT]
    have hη_eq : (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w gT t i j ω) =
        fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω := by
      ext j
      have hg_eq : gT t i = g t i := by ext ω' j'; simp [gT, ht_lt]
      simp only [adamCondEtaHat_def, adamCondVHat_def, adamCondSecondMoment_def,
        hrun_eq t (Nat.le_of_lt ht_lt) ω, hg_eq]
    rw [hη_eq, hrun_eq t (Nat.le_of_lt ht_lt) ω]
  have hN'_sum : ∑ t ∈ Finset.range T, N' t = ∑ t ∈ Finset.range T, N_raw t :=
    Finset.sum_congr rfl fun t ht ↦ by simp only [N', Finset.mem_range.mp ht, ↓reduceIte]
  have h1msq_pos : 0 < 1 - Real.sqrt (adamGamma β θ T) := sub_pos.mpr (by
    simpa using Real.sqrt_lt_sqrt hγ_nn hγ_lt1)
  have hinv_le : 1 / (1 - r) ≤ 1 / (1 - Real.sqrt (adamGamma β θ T)) :=
    one_div_le_one_div_of_le h1msq_pos (by linarith)
  have hsum_N_nn : 0 ≤ ∑ t ∈ Finset.range T, N_raw t :=
    Finset.sum_nonneg fun t _ ↦ hN_nn t
  have hstep1 : (1 / (1 - r)) * ∑ t ∈ Finset.range T, N_raw t ≤
      (1 / (1 - Real.sqrt (adamGamma β θ T))) * ∑ t ∈ Finset.range T, N_raw t :=
    mul_le_mul_of_nonneg_right hinv_le hsum_N_nn
  have hstep2 : (1 / (1 - Real.sqrt (adamGamma β θ T))) * ∑ t ∈ Finset.range T, N_raw t ≤
      adamC2 d α β θ eps L G δ_s δ_w T +
        L * (2 - δ_s) * adamC3 d β θ eps G T * α * Real.sqrt T *
          (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) := by
    have h1 := mul_le_mul_of_nonneg_left hN_sum
      (div_nonneg zero_le_one h1msq_pos.le)
    have h2 : (1 / (1 - Real.sqrt (adamGamma β θ T))) *
        ((1 - Real.sqrt (adamGamma β θ T)) *
          (adamC2 d α β θ eps L G δ_s δ_w T +
            L * (2 - δ_s) * adamC3 d β θ eps G T * α * Real.sqrt T *
              (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)))) =
        adamC2 d α β θ eps L G δ_s δ_w T +
          L * (2 - δ_s) * adamC3 d β θ eps G T * α * Real.sqrt T *
            (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) := by
      field_simp [h1msq_pos.ne']
    linarith
  rw [hM'_sum, hD'_sum, hN'_sum] at hunroll
  linarith

/-- Cumulative virtual-descent drift bound (`Repaired Lemma 7`) under global two-way
quantization maps. -/
theorem sum_adamNotationMt_le {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero d]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hQs : IsQuantizationMap Q_s δ_s δ_s')
    (hQw : IsQuantizationMap Q_w δ_w δ_w') :
    ∑ t ∈ Finset.range T,
      adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t ≤
      adamC2 d α β θ eps L G δ_s δ_w T -
        ((1 - β) / (2 * (N : ℝ))) *
          ∑ t ∈ Finset.range T, ∑ i : Fin N,
            ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
              (gradient F
                (efficientAdamRun x₁ α β θ eps T Q_s Q_w
                  (fun k i' ↦ g k i' ω) t).x) ∂volume +
        L * (2 - δ_s) * adamC3 d β θ eps G T * α * Real.sqrt T *
          (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) :=
  sum_adamNotationMt_le_of_quant ℱ F x₁ α β θ eps L T Q_s Q_w g
    hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hQs_meas hQw_meas
    hg_meas hg_bound hg_unbiased
    hQs.1 hQs.delta_le_one_euclidean hQs.2.1
    hQw.1 hQw.delta_le_one_euclidean hQw.2.1
    (fun _ _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ ↦ hQs.2.2.2 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))

/-! ### Uniform-Pick Expected Squared Gradient Norm Bound (Lemma 8) -/

/-- Uniform-pick expected squared gradient norm bound (`Lemma 8`) under trajectory-restricted
two-way quantization conditions. -/
theorem expected_grad_norm_sq_uniform_le_of_quant {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs_err : ∀ t < T, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' t)
    (hQw_err : ∀ t < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' t i)
    (hQw_norm : ∀ t < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w t i) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      (Real.sqrt (G ^ 2 + eps * (d : ℝ)) / (α * Real.sqrt T * (N : ℝ))) *
        ∑ t ∈ Finset.range T, ∑ i : Fin N,
          ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
            (gradient F
              (efficientAdamRun x₁ α β θ eps T Q_s Q_w
                (fun k i' ↦ g k i' ω) t).x) ∂volume := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hθT : θ < (T : ℝ) := lt_of_lt_of_le hθ1 (by exact_mod_cast hT)
  have hθ_pos : 0 < adamThetaStep θ T := by
    rw [adamThetaStep_def, sub_pos, div_lt_one hT_pos]; exact hθT
  have h1mθ_pos : 0 < 1 - adamThetaStep θ T := by
    rw [adamThetaStep_def, sub_sub_cancel]; exact div_pos hθ0 hT_pos
  have hstep : ∀ t < T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
        (Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / (α * (N : ℝ))) *
          ∑ i : Fin N,
            ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
              (gradient F
                (efficientAdamRun x₁ α β θ eps T Q_s Q_w
                  (fun k i' ↦ g k i' ω) t).x) ∂volume := by
    intro t ht
    let st : Ω → ℕ → EfficientAdamState d N :=
      fun ω k ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) k
    have hst_t := measurable_efficientAdamState_lt ℱ x₁ α β θ eps T hQs_meas hQw_meas g
      (fun k hk i ↦ hg_meas k (lt_trans hk ht) i) le_rfl
    obtain ⟨B_grad, _, _, _, hBg, _, _, _, hbd⟩ :=
      trajectory_bounds_of_quant F x₁ α β θ eps L T Q_s Q_w hF_lip
        hT hβ0 hβ1 hθ0 heps.le hγ hδs0 hδs1 hδs' hδw0 hδw1 hδw' t
    have hgrad_bd : ∀ ω, ‖gradient F (st ω t).x‖ ≤ B_grad := fun ω ↦
      (hbd (fun k i' ↦ g k i' ω) (fun l hl ↦ hQs_err l (lt_trans hl ht) ω)
        (fun l hl i ↦ hQw_err l (lt_trans hl ht) i ω)
        (fun l hl i ↦ hQw_norm l (lt_trans hl ht) i ω)).1
    have hgrad_m : Measurable fun ω ↦ gradient F (st ω t).x :=
      (continuous_gradient_of_lip hL hF_lip).measurable.comp (hst_t.1.mono (ℱ.le t) le_rfl)
    have hint_grad : Integrable (fun ω ↦ ‖gradient F (st ω t).x‖ ^ 2) volume :=
      Integrable.of_bound (hgrad_m.norm.pow_const 2).aestronglyMeasurable (B_grad ^ 2)
        (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd ω) 2)
    have hi_le : ∀ i : Fin N,
        ∫ ω, ‖gradient F (st ω t).x‖ ^ 2 ∂volume ≤
          (Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / α) *
            ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
              (gradient F (st ω t).x) ∂volume := by
      intro i
      let M_η : ℝ := (α / Real.sqrt T) / Real.sqrt (adamThetaStep θ T ^ (t + 1) * eps)
      have hMη_nn : 0 ≤ M_η := by positivity
      have hη_bd : ∀ j ω,
          0 ≤ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω ∧
            adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω ≤ M_η := fun j ω ↦ by
        refine ⟨adamCondEtaHat_nonneg ℱ x₁ α β θ eps T Q_s Q_w g hα.le t i j ω, ?_⟩
        rw [adamCondEtaHat_def, adamAlphaStep_def]
        refine div_le_div_of_nonneg_left (div_nonneg hα.le (Real.sqrt_nonneg T))
          (Real.sqrt_pos.mpr (mul_pos (pow_pos hθ_pos _) heps)) (Real.sqrt_le_sqrt ?_)
        rw [adamCondVHat_def]
        have hv0 := theta_pow_mul_v_le_v x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω)
          (hθ_pos := hθ_pos)
          (hθ_lt1 := by rw [adamThetaStep_def, sub_lt_self_iff]; exact div_pos hθ0 hT_pos)
          (Nat.zero_le t) i j
        simp only [Nat.sub_zero, efficientAdamRun_v_zero] at hv0
        have h1 : adamThetaStep θ T ^ (t + 1) * eps ≤ adamThetaStep θ T * (st ω t).v i j := by
          rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left hv0 hθ_pos.le
        linarith [mul_nonneg h1mθ_pos.le (adamCondSecondMoment_nonneg ℱ g t i j ω)]
      have hint_w : Integrable (fun ω ↦
          weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
            (gradient F (st ω t).x)) volume := by
        have hm_j : ∀ j : Fin d, Measurable fun ω ↦
            adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω *
              (gradient F (st ω t).x j) ^ 2 := fun j ↦
          ((stronglyMeasurable_adamCondEtaHat ℱ x₁ α β θ eps T hQs_meas hQw_meas g t
            (fun k hk i' ↦ hg_meas k (lt_trans hk ht) i') i j).measurable.mono
            (ℱ.le t) le_rfl).mul
            (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
              hgrad_m).pow_const 2)
        have hm_w : Measurable fun ω ↦
            weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
              (gradient F (st ω t).x) := by
          simp_rw [weightedSqNorm_def]; exact Finset.measurable_sum Finset.univ fun j _ ↦ hm_j j
        refine Integrable.of_bound hm_w.aestronglyMeasurable ((d : ℝ) * (M_η * B_grad ^ 2))
          (ae_of_all volume fun ω ↦ ?_)
        rw [weightedSqNorm_def, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hη_bd j ω).1 (sq_nonneg _))]
        refine sum_univ_le (M_η * B_grad ^ 2) fun j ↦ mul_le_mul (hη_bd j ω).2 ?_
          (sq_nonneg _) hMη_nn
        exact le_trans (show (gradient F (st ω t).x j) ^ 2 ≤ ‖gradient F (st ω t).x‖ ^ 2 from by
          rw [norm_sq_eq_sum_sq]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j)) (pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd ω) 2)
      have hvhat_sum := sum_adamCondVHat_ae_le ℱ x₁ α β θ eps T Q_s Q_w g
        hT hθ0.le hθT.le heps.le t i
        ((hg_meas t ht i).measurable.mono (ℱ.le (t + 1)) le_rfl)
        (fun k hk ω ↦ hg_bound k (lt_of_le_of_lt hk ht) i ω)
      have hae : (fun ω ↦ ‖gradient F (st ω t).x‖ ^ 2) ≤ᵐ[volume]
          fun ω ↦ (Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / α) *
            weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
              (gradient F (st ω t).x) := by
        filter_upwards [hvhat_sum] with ω hω
        rw [norm_sq_eq_sum_sq, weightedSqNorm_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hv_pos : 0 < adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω :=
          adamCondVHat_pos ℱ x₁ α β θ eps T Q_s Q_w g hT hθ0 hθT heps t i j ω
        have hv_le : adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω ≤ G ^ 2 + eps * (d : ℝ) :=
          le_trans (Finset.single_le_sum (fun k _ ↦ (adamCondVHat_pos ℱ x₁ α β θ eps T Q_s Q_w g
            hT hθ0 hθT heps t i k ω).le) (Finset.mem_univ j)) hω
        have hsq_le : Real.sqrt (adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω) ≤
            Real.sqrt (G ^ 2 + eps * (d : ℝ)) := Real.sqrt_le_sqrt hv_le
        have h_eq : (gradient F (st ω t).x j) ^ 2 =
            (Real.sqrt (adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω) * Real.sqrt T / α) *
              (adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω *
                (gradient F (st ω t).x j) ^ 2) := by
          rw [adamCondEtaHat_def, adamAlphaStep_def]
          field_simp [hα.ne', (Real.sqrt_pos.mpr hT_pos).ne', (Real.sqrt_pos.mpr hv_pos).ne']
        have h_coeff : Real.sqrt (adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω) *
            Real.sqrt T / α ≤ Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / α :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg T)) hα.le
        conv_lhs => rw [h_eq]
        exact mul_le_mul_of_nonneg_right h_coeff
          (mul_nonneg (hη_bd j ω).1 (sq_nonneg _))
      have h_int_mono := integral_mono_ae hint_grad
        (hint_w.const_mul (Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / α)) hae
      rwa [integral_const_mul] at h_int_mono
    have hsum_i' : (N : ℝ) * ∫ ω, ‖gradient F (st ω t).x‖ ^ 2 ∂volume ≤
        (Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / α) *
          ∑ i : Fin N, ∫ ω, weightedSqNorm
            (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
            (gradient F (st ω t).x) ∂volume := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum] using Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
          hi_le i
    have hdiv := mul_le_mul_of_nonneg_left hsum_i' (inv_nonneg.mpr hN_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hdiv
    have hcoeff : (N : ℝ)⁻¹ * (Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / α) =
        Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / (α * (N : ℝ)) := by ring
    rwa [← mul_assoc, hcoeff] at hdiv
  have hsum_t : ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      (Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / (α * (N : ℝ))) *
        ∑ t ∈ Finset.range T, ∑ i : Fin N,
          ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
            (gradient F
              (efficientAdamRun x₁ α β θ eps T Q_s Q_w
                (fun k i' ↦ g k i' ω) t).x) ∂volume := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  have hmul_T := mul_le_mul_of_nonneg_left hsum_t (inv_nonneg.mpr hT_pos.le)
  have hcoeff_T :
      (T : ℝ)⁻¹ * (Real.sqrt (G ^ 2 + eps * (d : ℝ)) * Real.sqrt T / (α * (N : ℝ))) =
        Real.sqrt (G ^ 2 + eps * (d : ℝ)) / (α * Real.sqrt T * (N : ℝ)) := by
    conv_lhs => rw [← Real.mul_self_sqrt hT_pos.le]
    field_simp [hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hα.ne', hN_pos.ne']
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  rwa [← mul_assoc, hcoeff_T] at hmul_T

/-- Uniform-pick expected squared gradient norm bound (`Lemma 8`) under global two-way
quantization maps:
`(1 / T) ∑_{t=0}^{T-1} 𝔼[‖∇F(x_t)‖^2] ≤`
`(√(G^2 + ε d) / (α √T N)) ∑_{t=0}^{T-1} ∑_{i=1}^N 𝔼[‖∇F(x_t)‖_{η̂_{t,i}}^2]`. -/
theorem expected_grad_norm_sq_uniform_le {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero d] [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hQs : IsQuantizationMap Q_s δ_s δ_s')
    (hQw : IsQuantizationMap Q_w δ_w δ_w') :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      (Real.sqrt (G ^ 2 + eps * (d : ℝ)) / (α * Real.sqrt T * (N : ℝ))) *
        ∑ t ∈ Finset.range T, ∑ i : Fin N,
          ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
            (gradient F
              (efficientAdamRun x₁ α β θ eps T Q_s Q_w
                (fun k i' ↦ g k i' ω) t).x) ∂volume :=
  expected_grad_norm_sq_uniform_le_of_quant ℱ F x₁ α β θ eps L T Q_s Q_w g
    hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hQs_meas hQw_meas hg_meas hg_bound
    hQs.1 hQs.delta_le_one_euclidean hQs.2.1
    hQw.1 hQw.delta_le_one_euclidean hQw.2.1
    (fun _ _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))

end Papers.arxiv_2205_14473

